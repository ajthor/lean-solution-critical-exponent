import Problem

open Asymptotics Bornology Filter Matrix

namespace CTRL0003

/-- With zero gain, an affine nonlinearity makes the output count upwards, whatever the scheme does.
So no scheme works up to any exponent above `1`. -/
theorem criticalExponent_eq_bot (d m : ℕ) (η : ℝ) (hd : 1 ≤ d) (hη : 0 ≤ η) :
    criticalExponent (printedSchemes d) (growthClass d m) η Set.univ = ⊥ := by
  apply le_bot_iff.mp
  apply sSup_le
  rintro b ⟨E, _, hb⟩
  exfalso
  obtain ⟨β, hβ, hu⟩ := EReal.exists_between_coe_real hb.1
  have hβ' : 1 < β := by exact_mod_cast hβ
  let φ := fun x : Fin (m + 1) → ℝ => fun _ : Fin d => x 0 + 1
  let i : Fin d := ⟨0, hd⟩
  let θ : Fin d → ℝ := Pi.single i 1
  have hg : φ ∈ growthClass d m β := by
    apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with x hx
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have h := Real.self_le_rpow_of_one_le hx hβ'.le
    change ‖x 0 + 1‖ ≤ 2 * ‖‖x‖ ^ β‖
    rw [Real.norm_eq_abs (‖x‖ ^ β)]
    have h₁ := norm_le_pi_norm x 0
    have h₂ := norm_add_le (x 0) (1 : ℝ)
    rw [norm_one] at h₂
    linarith [le_abs_self (‖x‖ ^ β)]
  obtain ⟨P, _, h⟩ := hb.2 β hβ' hu φ hg 0 0 1
  let s : State d m := ⟨0, 0, 1, P⟩
  let y := fun t => (run E φ θ 0 0 s t).x 0
  have hy : ∀ t : ℕ, y t = (t : ℝ) := by
    intro t
    induction t with
    | zero => simp [y, run, s]
    | succ t ih =>
      have : y (t + 1) = θ ⬝ᵥ φ (run E φ θ 0 0 s t).x +
          0 * (run E φ θ 0 0 s t).control φ + 0 := rfl
      rw [this]
      simp only [θ, single_dotProduct, φ, one_mul, zero_mul, add_zero, Nat.cast_succ]
      exact congrArg (· + 1) ih
  obtain ⟨B, hbb⟩ := (h (θ, 0) (Set.mem_univ _) 0 (by simpa using hη)).2
  obtain ⟨n, hn⟩ := exists_nat_gt B
  obtain ⟨t, ht, ht'⟩ :=
    ((eventually_ge_atTop n).and (show ∀ᶠ t in atTop, |y t| ≤ B from hbb)).exists
  rw [hy, abs_of_nonneg (Nat.cast_nonneg _)] at ht'
  exact hn.not_ge ((Nat.cast_le.mpr ht).trans ht')

end CTRL0003

/-- Problem 6.8 has no solution for the full growth class with unrestricted real gain. -/
theorem solution : ¬ CTRL0003.Problem := by
  intro H
  obtain ⟨E, β, h⟩ := H 1 0 0 le_rfl le_rfl
  have h1 := h.solvesUpTo.1
  rw [h.eq_criticalExponent, CTRL0003.criticalExponent_eq_bot 1 0 0 le_rfl le_rfl] at h1
  exact not_lt_of_ge bot_le h1
