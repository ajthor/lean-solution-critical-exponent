# The critical exponent is at most 3 when the gain is unknown

A Lean proof of the part `AtMostThree` of problem ctrl:2612.00003v3 in the control problems registry.

- [SOLUTION_AtMostThree.md](SOLUTION_AtMostThree.md) explains the proof.
- [Solution.lean](Solution.lean) holds the final theorem, `solution_AtMostThree`.
- `Solution/Bridge.lean` links the problem's definitions to those used in the proof.
- `Solution/Controls/` holds copies of files from lean-controls. Only their import lines differ.
- [certify.yml](.github/workflows/certify.yml) starts the registry's checker.

`Problem.lean` comes from the registry and is not kept here.

The registry is not online yet, so the certify workflow cannot finish. The proof has passed the
[checker](https://github.com/ajthor/lean-controls-checker) on a local copy of the registry only. No
license has been chosen.
