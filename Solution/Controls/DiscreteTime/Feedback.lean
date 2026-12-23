module

public import Solution.Controls.DiscreteTime.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Closed loops under causal feedback

A causal feedback law chooses the input at time `t` from the states observed up to time `t`:
`u t = h t (x 0, …, x t)`. Under such a law the system `x (k + 1) = f k (x k) (u k)` becomes the
closed-loop recursion `x (k + 1) = f k (x k) (h k (x 0, …, x k))`. The feedback may depend on the
whole past, as adaptive controllers do, and not only on the current state.

## Main definitions

* `DiscreteTime.FeedbackLaw X U`: causal feedback laws from states in `X` to inputs in `U`.
* `DiscreteTime.closedLoop f h x₀`: the state sequence of the closed loop from `x₀`.

## Main results

* `DiscreteTime.eq_closedLoop_iff`: a sequence is the closed loop if and only if it starts at
  `x₀` and solves the difference equation for the input that the feedback law produces from it.
* `DiscreteTime.closedLoop_eq_solution`: a feedback law that ignores the states is an open-loop
  input, and the closed loop is the solution of `DiscreteTime.Basic`.
-/

@[expose] public section

open Set

namespace DiscreteTime

/-- A causal feedback law from states in `X` to inputs in `U`: at each time `t` it maps the states
`x 0, …, x t`, given as a function `Fin (t + 1) → X`, to the input at time `t`. For output
feedback, take `X` to be the output space and the system's state to be the output. -/
abbrev FeedbackLaw (X U : Type*) : Type _ := (t : ℕ) → (Fin (t + 1) → X) → U

variable {X U : Type*}

/-- The closed loop of `x (k + 1) = f k (x k) (u k)` under the causal feedback law `h`, started
at `x₀`: the sequence with `x 0 = x₀` and `x (k + 1) = f k (x k) (h k (x 0, …, x k))`. -/
def closedLoop (f : ℕ → X → U → X) (h : FeedbackLaw X U) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => f k (closedLoop f h x₀ k) (h k fun i ↦ closedLoop f h x₀ i)
decreasing_by all_goals omega

variable {f : ℕ → X → U → X} {h : FeedbackLaw X U} {x₀ : X} {x : ℕ → X}

/-- The closed loop is at `x₀` at time `0`. -/
@[simp]
lemma closedLoop_zero (f : ℕ → X → U → X) (h : FeedbackLaw X U) (x₀ : X) :
    closedLoop f h x₀ 0 = x₀ := by
  rw [closedLoop]

/-- The closed loop at time `k + 1` is the update map applied to the state at time `k` and the
input that the feedback law computes from the states up to time `k`. -/
lemma closedLoop_succ (f : ℕ → X → U → X) (h : FeedbackLaw X U) (x₀ : X) (k : ℕ) :
    closedLoop f h x₀ (k + 1) =
      f k (closedLoop f h x₀ k) (h k fun i ↦ closedLoop f h x₀ i) := by
  rw [closedLoop]

/-- The closed loop solves the difference equation at all times, for the input that the feedback
law produces from it. -/
theorem isSolutionOn_closedLoop (f : ℕ → X → U → X) (h : FeedbackLaw X U) (x₀ : X) :
    IsSolutionOn (closedLoop f h x₀) f (fun k ↦ h k fun i ↦ closedLoop f h x₀ i) univ :=
  fun k _ ↦ closedLoop_succ f h x₀ k

/-- A sequence is the closed loop under `h` from `x₀` if and only if it starts at `x₀` and solves
the difference equation at all times for the input `k ↦ h k (x 0, …, x k)` that the feedback law
produces from the sequence itself. In particular the closed loop exists and is unique. -/
theorem eq_closedLoop_iff :
    x = closedLoop f h x₀ ↔ x 0 = x₀ ∧ IsSolutionOn x f (fun k ↦ h k fun i ↦ x i) univ := by
  refine ⟨fun hx ↦ hx ▸ ⟨closedLoop_zero f h x₀, isSolutionOn_closedLoop f h x₀⟩,
    fun ⟨h0, hx⟩ ↦ funext fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simpa using h0
    · rw [hx k (mem_univ k), closedLoop_succ, ih k (by omega)]
      congr 1
      exact congrArg (h k) (funext fun (i : Fin (k + 1)) ↦ ih i i.isLt)

/-- A feedback law that ignores the states is the open-loop input `u`, and the closed loop is the
solution of `x (k + 1) = f k (x k) (u k)` from `x₀`. -/
theorem closedLoop_eq_solution (f : ℕ → X → U → X) (u : ℕ → U) (x₀ : X) :
    closedLoop f (fun t _ ↦ u t) x₀ = solution f u x₀ := by
  exact (eq_closedLoop_iff (h := fun t _ ↦ u t).2 ⟨rfl, isSolutionOn_solution f u x₀⟩).symm

/-- A hand-solved closed loop: deadbeat control. For `x (k + 1) = 2 x k + u k` on `ℚ` with the
feedback `u k = -2 x k`, every state after time `0` is `0`. -/
example (x₀ : ℚ) (k : ℕ) :
    closedLoop (fun _ x u ↦ 2 * x + u) (fun t xs ↦ -2 * xs (Fin.last t)) x₀ (k + 1) = 0 := by
  rw [closedLoop_succ]
  simp only [Fin.val_last]
  ring

end DiscreteTime
