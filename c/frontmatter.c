#include <lean/lean.h>
#include <fcntl.h>
#include <fnmatch.h>
#include <string.h>
#include <unistd.h>
#include <yaml.h>

LEAN_EXPORT uint8_t leanpi_match_component(b_lean_obj_arg pattern, b_lean_obj_arg name) {
    return fnmatch(lean_string_cstr(pattern), lean_string_cstr(name), FNM_PERIOD) == 0;
}

LEAN_EXPORT lean_obj_res leanpi_private_config_file(b_lean_obj_arg path) {
    int fd = open(lean_string_cstr(path), O_CREAT | O_EXCL | O_WRONLY, 0600);
    if (fd == -1)
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("Could not create settings staging file")));
    close(fd);
    return lean_io_result_mk_ok(lean_box(0));
}

static lean_object *scalar_string(const yaml_node_t *node) {
    return lean_mk_string_from_bytes((const char *)node->data.scalar.value,
                                     node->data.scalar.length);
}

LEAN_EXPORT lean_obj_res leanpi_yaml_fields(b_lean_obj_arg input) {
    yaml_parser_t parser;
    yaml_document_t document;
    const char *error = NULL;
    if (!yaml_parser_initialize(&parser))
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("Could not initialize YAML parser")));

    lean_object *fields = lean_mk_empty_array();
    yaml_parser_set_input_string(&parser, (const unsigned char *)lean_string_cstr(input),
                                 lean_string_size(input) - 1);
    if (!yaml_parser_load(&parser, &document)) {
        error = parser.problem;
        goto done;
    }
    yaml_node_t *root = yaml_document_get_root_node(&document);
    if (root && root->type == YAML_MAPPING_NODE) {
        for (yaml_node_pair_t *pair = root->data.mapping.pairs.start;
             pair < root->data.mapping.pairs.top; ++pair) {
            yaml_node_t *key = yaml_document_get_node(&document, pair->key);
            yaml_node_t *value = yaml_document_get_node(&document, pair->value);
            if (key->type != YAML_SCALAR_NODE)
                continue;
            lean_object *entry = lean_alloc_ctor(0, 2, 0);
            lean_object *scalar = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(entry, 0, scalar_string(key));
            lean_ctor_set(entry, 1, scalar);
            unsigned kind = 0;
            if (value->type == YAML_SCALAR_NODE) {
                if (strcmp((const char *)value->tag, YAML_BOOL_TAG) == 0)
                    kind = 3;
                else if (strcmp((const char *)value->tag, YAML_STR_TAG) == 0)
                    kind = value->data.scalar.style == YAML_PLAIN_SCALAR_STYLE ? 1 : 2;
            }
            lean_ctor_set(scalar, 0, kind ? scalar_string(value) : lean_mk_string(""));
            lean_ctor_set(scalar, 1, lean_box(kind));
            fields = lean_array_push(fields, entry);
        }
    }
    yaml_document_delete(&document);
    if (!yaml_parser_load(&parser, &document)) {
        error = parser.problem;
        goto done;
    }
    if (yaml_document_get_root_node(&document))
        error = "Expected a single YAML document";
    yaml_document_delete(&document);

done:;
    lean_object *result;
    if (error) {
        lean_dec(fields);
        result = lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(error)));
    } else {
        result = lean_io_result_mk_ok(fields);
    }
    yaml_parser_delete(&parser);
    return result;
}
