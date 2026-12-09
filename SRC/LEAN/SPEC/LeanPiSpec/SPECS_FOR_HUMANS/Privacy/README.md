# Privacy

LeanPi has no verified privacy specification in this catalog.

## Open obligations

The catalog still needs a proof of which data each provider request can send and which
commands can persist session data. LeanPi sends conversation data to the selected
provider and writes session records when session saving is enabled. Provider requests
and session writes cross I/O boundaries. `tests/mock.py` exercises provider requests and
error redaction with local endpoints. `tests/oauth.py` exercises credential updates with
a temporary auth file.

## Trust

Any future end-to-end privacy proof needs to account for the provider adapters, libcurl,
the C file I/O in `CODE.LeanPi.FileIO`, and the filesystem. The catalog currently makes
no claim about the provider's handling of data.
