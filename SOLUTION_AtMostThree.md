---
title: The critical exponent is at most 3 when the gain is unknown
authors: lean-controls contributors
license: not chosen yet
ai-use: Written with an AI assistant
steps:
  - CTRL0003.run_toLibrary
  - DiscreteTime.AdaptiveNonlinear.exists_unbounded_of_three_le_of_unknown_gain
  - DiscreteTime.AdaptiveNonlinear.not_stabilizesGlobally_of_three_le
  - CTRL0003.cubic_mem
  - solution_AtMostThree
---

This supplemental result concerns v3, with $d=N=1$ and $\eta>0$. For the plant $y_{t+1} = \theta |y_t|^3 + b u_t + v_{t+1}$ with unknown
$\theta$ and unknown $b \neq 0$, no update scheme keeps the output bounded for all allowed parameters and disturbances.

## Idea of the proof

An adversary picks the plant while the controller runs. It keeps a segment of parameters
$(\theta, b)$ that agree with all outputs so far. If the controller holds the ratio of control to
nonlinearity, the unknown gain makes the next output large. If it changes the ratio to learn the
gain, that change makes the output large. From exponent 3 on, the segment never shrinks fast enough
to stop the growth.

## Earlier work

Li and Guo (Automatica 46, 2010, 999–1007) are reported to find the threshold 3 for unknown gain. That
paper was not read. The proof adapts the nested-set argument of Li and Xie (Systems & Control
Letters 55, 2006, 452–458), who treat a known gain.

## Limitations

This covers one unknown parameter and one past output. The parts `OneScheme` and
`ReachesThree` are not solved here.
