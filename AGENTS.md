# LeanCro changes

Each commit that changes the DSL must include the affected examples, documentation,
formatter behavior, and Lean language-server support for the same syntax. Keep
editor behavior in step with the parser and elaborator.

Before committing a DSL change, run the checks in the README. Check that the CLI
formatter and formatting LSP accept the migrated examples. Check hover and Go to
Definition for any changed declarations and references.

The GitHub workflow builds the default Lake targets, which include the examples.
Extend it later to run the explicit regression and editor checks from the README.
