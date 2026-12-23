module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A quarter of an interval avoids the zero of an affine map

Li and Xie's necessity argument for the scalar plant `y (t + 1) = θ * f (y t) + u t + w (t + 1)`
shrinks the interval of possible parameters `θ` by a factor of at most `4` at each step, so that
the size of the next output `|θ * f (y t) + u t|` stays large whatever the control `u t` is.
This file contains that one step.

## Main results

* `DiscreteTime.AdaptiveNonlinear.exists_subinterval_le_abs_mul_add`: for every `a` and `u`, the
  interval `[p, q]` contains a closed subinterval of length at least `(q - p) / 4` on which
  `|θ * a + u| ≥ (q - p) * |a| / 4`.

## References

* L. Li and L.-L. Xie, *On robust stability of discrete-time adaptive nonlinear control*,
  *Systems & Control Letters* 55 (2006) 452–458 (theorem numbers as in the revised preprint of
  September 2005), proof of Theorem 2.1.
-/

@[expose] public section

namespace DiscreteTime.AdaptiveNonlinear

/-- For every `a` and `u`, a real interval `[p, q]` contains a closed subinterval `[p', q']` of
length at least `(q - p) / 4` on which `|θ * a + u| ≥ (q - p) * |a| / 4`. The affine map
`θ ↦ θ * a + u` has at most one zero `θ₀`, and the outer quarter of `[p, q]` that lies on the
farther side of the midpoint from `θ₀` stays at distance `(q - p) / 4` from it. -/
theorem exists_subinterval_le_abs_mul_add {p q : ℝ} (hpq : p ≤ q) (a u : ℝ) :
    ∃ p' q' : ℝ, p ≤ p' ∧ q' ≤ q ∧ (q - p) / 4 ≤ q' - p' ∧
      ∀ θ ∈ Set.Icc p' q', (q - p) * |a| / 4 ≤ |θ * a + u| := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨p, q, le_rfl, le_rfl, by linarith, fun θ _ ↦ by simp⟩
  have ha' : 0 < |a| := abs_pos.2 ha
  have key : ∀ θ θ₀ : ℝ, θ₀ = -u / a → |θ * a + u| = |a| * |θ - θ₀| := by
    intro θ θ₀ h
    rw [← abs_mul]
    congr 1
    rw [h]
    field_simp
    ring
  set θ₀ := -u / a with hθ₀
  by_cases h : θ₀ ≤ (p + q) / 2
  · refine ⟨p + 3 * (q - p) / 4, q, by linarith, le_rfl, by linarith, fun θ hθ ↦ ?_⟩
    rw [key θ θ₀ hθ₀]
    have : (q - p) / 4 ≤ |θ - θ₀| := by
      rw [abs_of_nonneg (by linarith [hθ.1])]
      linarith [hθ.1]
    nlinarith
  · push Not at h
    refine ⟨p, p + (q - p) / 4, le_rfl, by linarith, by linarith, fun θ hθ ↦ ?_⟩
    rw [key θ θ₀ hθ₀]
    have : (q - p) / 4 ≤ |θ - θ₀| := by
      rw [abs_of_nonpos (by linarith [hθ.2])]
      linarith [hθ.2]
    nlinarith

end DiscreteTime.AdaptiveNonlinear
