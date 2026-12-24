---
title: With zero gain, no adaptive scheme can work
authors: lean-controls contributors
license: not chosen yet
ai-use: Written with an AI assistant
steps:
  - CTRL0003.criticalExponent_eq_bot
  - solution
---

For Problem 6.8 with $b\in\mathbb R$ and the full growth class (2), no triple works on any interval $1<\beta<\beta^\star$ with $\beta^\star>1$. The feasible set is empty in every dimension, so its supremum in the extended reals is $-\infty$.

## Counterexample

Fix $d,N\geq1$ and $\eta\geq0$. Set $b=0$, $v_t=0$, $\theta=e_1$ and take every
component of $\varphi(x)$ equal to $x_1+1$, where $x_1$ is the newest output.
For $\|x\|\geq1$ the sup norm of this regressor is at most $2\|x\|^\beta$ for
every $\beta>1$. Thus it belongs to each required class.

Start from the zero history. For every estimator and every $P_0$, equation (1)
reduces to $y_t=y_{t-1}+1$. Induction gives $y_t=t$, contradicting the finite
limsup in the definition on p. 230. This argument is independent of the updates
and of the convention at a zero estimated gain.

The proof first evaluates the supremum for all dimensions, then specializes to
$d=N=1$ and $\eta=0$ to refute the universal existence statement. It leaves the
nonzero-gain variant in v3 open.
