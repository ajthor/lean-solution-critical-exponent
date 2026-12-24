# An open problem in adaptative nonlinear control theory

Problem 6.8 by Leonid S. Zhiteckij
asks for a triple of update maps and the endpoint of its growth interval.
The registry supplies `Problem.lean` for ctrl:2612.00003v5.

[Solution.lean](Solution.lean) proves the feasible set is empty and concludes
`solution : ¬ CTRL0003.Problem`. [SOLUTION.md](SOLUTION.md) explains the counterexample.
[certify.yml](.github/workflows/certify.yml) checks that disproof.

## Earlier variant

Version 3 assumes a nonzero gain and continuity and allows estimate-dependent updates.
[Solution/Bridge.lean](Solution/Bridge.lean) retains its separate scalar upper bound
and [SOLUTION_AtMostThree.md](SOLUTION_AtMostThree.md) explains it.
The original v3 submission is at commit `85262d42f31711c5b5732170bbbab1e2dcc79cc8`.
The upper bound alone does not evaluate the threshold for that variant.

No license has been chosen.
