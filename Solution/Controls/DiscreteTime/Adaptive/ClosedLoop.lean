module

public import Solution.Controls.DiscreteTime.Feedback
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Robust stabilization of a scalar plant with an unknown parameter

The scalar plant of Li and Xie (and of Xie and Guo) is
`y (t + 1) = θ * f (y t) + u t + w (t + 1)`, where `f : ℝ → ℝ` is a known nonlinearity, `θ` is
an unknown parameter and `w` is a disturbance. A causal feedback law `h` robustly stabilizes the
plant for a set of parameters `Θ` and a disturbance bound `η` when the closed-loop output is
bounded for every initial output, every `θ ∈ Θ` and every disturbance with `|w t| ≤ η`.

The closed loop is `DiscreteTime.closedLoop` with the update map
`fun t y u ↦ θ * f y + u + w (t + 1)`; no other notion of closed loop is introduced.

## Main definitions

* `DiscreteTime.AdaptiveNonlinear.RobustlyStabilizes h f Θ η`: Definition 2.2 of Li and Xie.
-/

@[expose] public section

open Set

namespace DiscreteTime.AdaptiveNonlinear

/-- The feedback law `h` robustly stabilizes the scalar plant
`y (t + 1) = θ * f (y t) + u t + w (t + 1)` for the parameters `Θ` and the disturbance bound `η`:
for every initial output `y₀`, every `θ ∈ Θ` and every disturbance `w` with `|w t| ≤ η` for all
`t`, the closed-loop output is bounded. The bound may depend on `y₀`, `θ` and `w`.

This is Definition 2.2 of Li and Xie (*Systems & Control Letters* 55 (2006) 452–458), with the
feedback law a function of the outputs
`y 0, …, y t` as in their Definition 2.1. -/
def RobustlyStabilizes (h : FeedbackLaw ℝ ℝ) (f : ℝ → ℝ) (Θ : Set ℝ) (η : ℝ) : Prop :=
  ∀ y₀ : ℝ, ∀ θ ∈ Θ, ∀ w : ℕ → ℝ, (∀ t, |w t| ≤ η) →
    BddAbove (range fun t ↦ |closedLoop (fun t y u ↦ θ * f y + u + w (t + 1)) h y₀ t|)

/-- With a known parameter, certainty equivalence stabilizes: the feedback
`u t = -θ * f (y t)` cancels the nonlinearity, so `y (t + 1) = w (t + 1)` and the output stays
within `max |y₀| η`. -/
theorem robustlyStabilizes_cancel (f : ℝ → ℝ) (θ η : ℝ) :
    RobustlyStabilizes (fun t ys ↦ -(θ * f (ys (Fin.last t)))) f {θ} η := by
  rintro y₀ θ' rfl w hw
  refine ⟨max |y₀| η, ?_⟩
  rintro _ ⟨t, rfl⟩
  rcases t with _ | t
  · simp
  · simp only []
    rw [closedLoop_succ]
    simp only [Fin.val_last, add_neg_cancel, zero_add]
    exact le_max_of_le_right (hw (t + 1))

/-- Without the nonlinearity and without control, the output is the disturbance:
`y (t + 1) = w (t + 1)`, which is bounded. So the zero feedback law robustly stabilizes the plant
with `f = 0` for every set of parameters. -/
example (Θ : Set ℝ) (η : ℝ) : RobustlyStabilizes (fun _ _ ↦ 0) (fun _ ↦ 0) Θ η := by
  intro y₀ θ _ w hw
  refine ⟨max |y₀| η, ?_⟩
  rintro _ ⟨t, rfl⟩
  rcases t with _ | t
  · simp
  · simp only []
    rw [closedLoop_succ]
    simp only [mul_zero, add_zero, zero_add]
    exact le_max_of_le_right (hw (t + 1))

/-- A hand-solved failure: without control, `y (t + 1) = 2 y t` from `y 0 = 1` gives
`y t = 2 ^ t`, which is unbounded. So the zero feedback law does not stabilize `f = id` for
`Θ = {2}`, even without disturbance. -/
example : ¬ RobustlyStabilizes (fun _ _ ↦ 0) id {2} 0 := by
  intro h
  obtain ⟨M, hM⟩ := h 1 2 rfl (fun _ ↦ 0) (by simp)
  have hpow (t : ℕ) :
      closedLoop (fun t y u ↦ 2 * id y + u + (fun _ ↦ (0 : ℝ)) (t + 1)) (fun _ _ ↦ 0) 1 t =
        2 ^ t := by
    induction t with
    | zero => simp
    | succ t ih => rw [closedLoop_succ, ih]; simp [pow_succ]; ring
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have := hM ⟨t, rfl⟩
  simp only [hpow, abs_pow, abs_two] at this
  linarith

end DiscreteTime.AdaptiveNonlinear
