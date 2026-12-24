# An open problem in adaptive nonlinear control theory

A Lean 4 disproof of Problem 6.8 of Leonid S. Zhiteckij in the form that allows a zero input gain, and an
upper bound on the critical exponent for nonzero gain.

| | |
|---|---|
| Source | Problem 6.8 in *Unsolved Problems in Mathematical Systems and Control Theory* |
| Lean and Mathlib | v4.37.1 |

| Registered statement | Result | Explanation |
|---|---|---|
| [ctrl:2612.00003v5](https://lean-controls-site-staging.adam-thorpe-g.workers.dev/problems/2612.00003v5) | Disproved. With zero gain, no adaptive scheme satisfies the requirement | [SOLUTION.md](SOLUTION.md) |
| [ctrl:2612.00003v3/AtMostThree](https://lean-controls-site-staging.adam-thorpe-g.workers.dev/problems/2612.00003v3/AtMostThree) | Proved. In the scalar case with unknown nonzero gain, the critical exponent is at most 3 | [SOLUTION_AtMostThree.md](SOLUTION_AtMostThree.md) |

Neither result settles the problem for nonzero gain. Version 6 of the registered statement excludes zero gain,
so the disproof does not apply to it.

## Contents

| Path | Content |
|---|---|
| [Solution.lean](Solution.lean) | The disproof, `solution : ¬ CTRL0003.Problem` |
| [Solution/Bridge.lean](Solution/Bridge.lean) | The upper bound for version 3 |
| [Solution/Controls/](Solution/Controls) | Supporting results, copied from the lean-controls library with adjusted imports |
| [certify.yml](.github/workflows/certify.yml) | The workflow that checks the disproof |

The files certified for version 3 are at commit
[`85262d4`](https://github.com/ajthor/lean-solution-critical-exponent/tree/85262d42f31711c5b5732170bbbab1e2dcc79cc8).

## Verify the proof

The [Actions tab](https://github.com/ajthor/lean-solution-critical-exponent/actions) shows the checks run on GitHub.

To check the proof locally, set up
[lean-controls-checker](https://github.com/ajthor/lean-controls-checker#run-the-checker-locally) and run this
command from its folder, with this repository cloned beside it:

```bash
python3 checker.py check \
  --registry https://lean-controls-site-staging.adam-thorpe-g.workers.dev \
  --problem 2612.00003v5 \
  --solution ../lean-solution-critical-exponent --out out --no-sandbox
```

The result is written to `out/result.json`.

## License

No license has been chosen yet.
