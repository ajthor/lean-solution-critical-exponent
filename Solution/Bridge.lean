import Problem
import Solution.Controls.DiscreteTime.Adaptive.SchemeNecessity

/-! # The closed loop of the problem is the closed loop of the library -/

open Asymptotics Bornology Filter Matrix DiscreteTime.AdaptiveNonlinear

namespace CTRL0003

/-- A scheme of the problem as a scheme of the library. -/
def Scheme.toLibrary {d : ℕ} (E : Scheme d) : EstimatorScheme d := ⟨E.Ωθ, E.ΩP, E.Ωα, E.Ωα_nonneg⟩

/-- A state of the problem as a state of the library. -/
def State.toLibrary {d m : ℕ} (s : State d m) : CEState d m := ⟨s.x, s.θ, s.b, s.P⟩

/-- Both closed loops pass through the same states. -/
theorem run_toLibrary {d m : ℕ} (E : Scheme d) (φ : (Fin (m + 1) → ℝ) → Fin d → ℝ) (θ : Fin d → ℝ)
    (b : ℝ) (v : ℕ → ℝ) (s₀ : State d m) (t : ℕ) :
    (run E φ θ b v s₀ t).toLibrary = ceState E.toLibrary φ θ b v s₀.toLibrary t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ceState, DiscreteTime.solution_succ, ← ceState, ← ih]
    rfl

/-- A scheme that stabilizes in the sense of the problem does so in the sense of the library. -/
theorem Stabilizes.toLibrary {d m : ℕ} {E : Scheme d} {φ : (Fin (m + 1) → ℝ) → Fin d → ℝ} {η : ℝ}
    {params : Set ((Fin d → ℝ) × ℝ)} (h : Stabilizes E φ η params) :
    StabilizesGlobally E.toLibrary φ η params := by
  intro x₀ θ₀ b₀
  obtain ⟨P₀, hP₀, hs⟩ := h x₀ θ₀ b₀
  refine ⟨P₀, hP₀, fun p hp v hv ↦ ?_⟩
  have := (hs p hp v hv).2
  have e : ∀ t, (run E φ p.1 p.2 v ⟨x₀, θ₀, b₀, P₀⟩ t).x =
      (ceState E.toLibrary φ p.1 p.2 v ⟨x₀, θ₀, b₀, P₀⟩ t).x := fun t ↦
    congrArg CEState.x (run_toLibrary E φ p.1 p.2 v ⟨x₀, θ₀, b₀, P₀⟩ t)
  simpa only [e] using this

/-! ### Supplement for the nonzero-gain variant in v3 -/

/-- The continuous nonlinearities of growth rate `β`. -/
def continuousGrowthClass (d m : ℕ) (β : ℝ) : Set ((Fin (m + 1) → ℝ) → Fin d → ℝ) :=
  {φ | Continuous φ ∧ φ ∈ growthClass d m β}

/-- All `θ`, and every gain `b` except zero. -/
def nonzeroGain (d : ℕ) : Set ((Fin d → ℝ) × ℝ) := Set.univ ×ˢ {b | b ≠ 0}

/-- For `d = 1`, one past output and every positive disturbance bound, the critical exponent over all
schemes is at most `3`. -/
def AtMostThree : Prop :=
  ∀ η : ℝ, 0 < η →
    criticalExponent (m := 0) (Set.univ : Set (Scheme 1)) (continuousGrowthClass 1 0) η
      (nonzeroGain 1) ≤ 3

/-- The cubic nonlinearity is continuous and has growth rate `3`. -/
theorem cubic_mem : (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ |x 0| ^ (3 : ℝ)) ∈
    continuousGrowthClass 1 0 3 := by
  refine ⟨continuous_pi fun _ ↦ ((continuous_apply 0).abs).rpow_const fun _ ↦ Or.inr (by norm_num),
    isBigO_of_le _ fun x ↦ ?_⟩
  have h0 : ‖x‖ = |x 0| := by
    rw [Pi.norm_def]
    simp
  rw [h0]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ ↦ le_rfl

end CTRL0003

open CTRL0003 DiscreteTime.AdaptiveNonlinear in
/-- The scalar upper bound from v3, a separate result for nonzero gain. -/
theorem solution_AtMostThree : CTRL0003.AtMostThree := by
  intro η hη
  refine sSup_le ?_
  rintro βmax ⟨E, -, -, hE⟩
  by_contra hlt
  have h3 : ((3 : ℝ) : EReal) < βmax := not_le.1 hlt
  exact not_stabilizesGlobally_of_three_le_univ le_rfl hη E.toLibrary
    (hE 3 (by norm_num) h3 _ cubic_mem).toLibrary
