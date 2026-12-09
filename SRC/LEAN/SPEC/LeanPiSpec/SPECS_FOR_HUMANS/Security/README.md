# Security

The tool gate requires a permit for the specific call. The project trust rules omit
untrusted project input from the checked settings and resource decisions. The package
source check constrains the text of accepted Git and npm sources.

## Open obligations

The catalog still needs a proof that package installation and file access stay within
their intended directories in the presence of symbolic links and concurrent changes.
The parser proof establishes properties of text. The local Git and npm fixtures in
`tests/packages.py` and the file tests in `tests/datasafety.py` exercise some runtime cases.

The catalog has no proof of provider host selection or TLS behavior. The provider tests
in `tests/mock.py` use local fixtures.

## Trust

The proofs use Lean's kernel and the standard axioms listed in `FV-LEDGER.md`. The
constructor audit checks the link between the permit and project-access proofs and their
runtime callers. These proofs cover the pure Lean decisions. Operating-system file
resolution, the C shims, Git, npm and libcurl are outside those decisions.
