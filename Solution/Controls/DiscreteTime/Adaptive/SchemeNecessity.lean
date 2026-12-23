module

public import Solution.Controls.DiscreteTime.Adaptive.Necessity
public import Solution.Controls.DiscreteTime.Adaptive.Scheme
public import Solution.Controls.DiscreteTime.Adaptive.UnknownGain
import Mathlib.Order.Filter.IsBounded

/-!
# No estimator scheme stabilizes growth rate four or more

Problem 6.8 of Blondel and Megretski asks for which growth rates `β` some certainty-equivalence
scheme stabilizes the plant `y (t + 1) = θ |y t|^β + b u t + v (t + 1)`. This file proves that
none does for `β ≥ 4`, by viewing the scheme as a causal feedback law and applying
`DiscreteTime.AdaptiveNonlinear.exists_unbounded_of_four_le`.

Problem 6.8 is not solved here: no adaptation algorithm is given for the entry's system, in which
the gain `b` is unknown, and the critical exponent is not evaluated; see `reports/claims/6.8.md`.

## Main results

* `DiscreteTime.AdaptiveNonlinear.not_stabilizesGlobally`: for `β ≥ 4` no scheme is globally
  stabilizing.
* `DiscreteTime.AdaptiveNonlinear.not_stabilizesGlobally_of_three_le`: for `β ≥ 3` no scheme is
  globally stabilizing when the input gain ranges over an interval; the second version takes
  the book's class, every nonzero gain.
-/

@[expose] public section

open Asymptotics Filter Matrix

namespace DiscreteTime.AdaptiveNonlinear

/-- The controller update of `ceStep` once the newest output `y` is known. -/
private noncomputable def ceNext {d n : ℕ} (E : EstimatorScheme d)
    (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (s : CEState d n) (y : ℝ) : CEState d n :=
  let u := s.control φ
  let ϕ : Fin (d + 1) → ℝ := Fin.snoc (φ s.x) u
  let α := E.Ωα y (φ s.x)
  let P' := s.P - E.ΩP s.P ϕ α
  let θ' : Fin (d + 1) → ℝ := Fin.snoc s.θ s.b + α • E.Ωθ P' y ϕ (Fin.snoc s.θ s.b)
  { x := Fin.cons y (Fin.init s.x), θ := Fin.init θ', b := θ' (Fin.last d), P := P' }

private lemma ceStep_eq {d n : ℕ} (E : EstimatorScheme d) (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (t : ℕ) (s : CEState d n) :
    ceStep E φ θ b v t s = ceNext E φ s (θ ⬝ᵥ φ s.x + b * s.control φ + v (t + 1)) := rfl

/-- The controller state reached after the outputs `ys`, from `x₀ = (ys 0, …, ys 0)`, `θ̄₀ = 0`,
`b̄₀ = 1` and `P₀ = Pf (ys 0)`: the controller as a function of the output history. -/
private noncomputable def hist (E : EstimatorScheme 1) (φ : (Fin 1 → ℝ) → Fin 1 → ℝ)
    (Pf : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : (t : ℕ) → (Fin (t + 1) → ℝ) → CEState 1 0
  | 0, ys => ⟨fun _ => ys 0, 0, 1, Pf (ys 0)⟩
  | t + 1, ys => ceNext E φ (hist E φ Pf t fun i => ys i.castSucc) (ys (Fin.last _))

private lemma hist_x (E : EstimatorScheme 1) (φ : (Fin 1 → ℝ) → Fin 1 → ℝ)
    (Pf : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) (ys : Fin (t + 1) → ℝ) :
    (hist E φ Pf t ys).x 0 = ys (Fin.last t) := by
  cases t with
  | zero => simp [hist]
  | succ t => simp [hist, ceNext]

/-- **No certainty-equivalence scheme stabilizes growth rate four or more** (`β* ≤ 4`).
For `φ x = |x|^β` with `β ≥ 4`, a noise bound `η > 0` and the book's plant class
`d = N = 1`, `b ≠ 0`, no estimator scheme `(Ω_θ, Ω_P, Ω_α)` is globally stabilizing.

Proof: a scheme with initial data determined by `y₀` is a causal feedback law of the output
history, so Li and Xie's necessity theorem (`exists_unbounded_of_four_le`), applied with the
plants `θ ∈ [0, 1]`, `b = 1`, gives a plant and a noise with unbounded output.

This answers the book only for the growth class containing `|x|^β`: it shows the threshold `β*`
of Problem 6.8 is at most `4`, by our derivation from Li and Xie
(*Systems & Control Letters* 55 (2006) 452–458), who treat
known gain `b = 1`. The literature has a sharper threshold, `3`, for unknown input gain (Li and Guo,
Automatica 46 (2010) 999–1007, seen second-hand only, not checked). -/
theorem not_stabilizesGlobally {β : ℝ} (hβ : 4 ≤ β) {η : ℝ} (hη : 0 < η)
    (E : EstimatorScheme 1) :
    ¬ StabilizesGlobally E (fun x : Fin 1 → ℝ => fun _ : Fin 1 => |x 0| ^ β) η
      (Set.univ ×ˢ {b | b ≠ 0}) := by
  intro hE
  set φ : (Fin (0 + 1) → ℝ) → Fin 1 → ℝ := fun x _ => |x 0| ^ β with hφ
  choose Pf hPf using fun y₀ : ℝ => hE (fun _ => y₀) 0 1
  obtain ⟨Y, hY⟩ := exists_unbounded_of_four_le (f := fun x : ℝ => |x| ^ β) hβ
    (Asymptotics.isBigO_refl _ _) (θ₁ := 0) (θ₂ := 1) zero_lt_one hη
  set h : DiscreteTime.FeedbackLaw ℝ ℝ := fun t ys => (hist E φ Pf t ys).control φ with hh
  obtain ⟨θ, -, w, hw, hunb⟩ := hY h |Y| (by rw [abs_abs]; exact le_abs_self Y)
  apply hunb
  have key : ∀ t, ceState E φ (fun _ => θ) 1 w ⟨fun _ => |Y|, 0, 1, Pf |Y|⟩ t =
      hist E φ Pf t (fun i : Fin (t + 1) =>
        DiscreteTime.closedLoop (fun t y u ↦ θ * |y| ^ β + u + w (t + 1)) h |Y| i) := by
    intro t
    induction t with
    | zero => simp [ceState, hist]
    | succ t ih =>
      show ceStep E φ _ 1 w t (ceState E φ _ 1 w _ t) = _
      rw [ih, ceStep_eq, hist, Fin.val_last, DiscreteTime.closedLoop_succ]
      have hx := hist_x E φ Pf t (fun i : Fin (t + 1) =>
        DiscreteTime.closedLoop (fun t y u ↦ θ * |y| ^ β + u + w (t + 1)) h |Y| i)
      rw [Fin.val_last] at hx
      congr 1
      simp only [hφ] at hx ⊢
      simp only [dotProduct, Fin.sum_univ_one, one_mul, hx]
      rfl
  obtain ⟨-, hb⟩ := hPf |Y|
  have hb' : IsBoundedUnder (· ≤ ·) cofinite fun t : ℕ =>
      |(ceState E φ (fun _ => θ) 1 w ⟨fun _ => |Y|, 0, 1, Pf |Y|⟩ t).x 0| := by
    rw [Nat.cofinite_eq_atTop]
    exact hb ((fun _ => θ), 1) ⟨trivial, one_ne_zero⟩ w hw
  obtain ⟨M, hM⟩ := IsBoundedUnder.bddAbove_range_of_cofinite hb'
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  have := hM ⟨t, rfl⟩
  simp only [key t, hist_x, Fin.val_last] at this
  exact this
/-- The certainty-equivalence closed loop with true parameters `(θ, g)` is the closed loop of the
causal law `fun t ys ↦ (hist E φ Pf t ys).control φ`: the controller state is a function of the
output history. -/
private lemma ce_closedLoop {β : ℝ} (E : EstimatorScheme 1)
    (φ : (Fin (0 + 1) → ℝ) → Fin 1 → ℝ) (hφ : φ = fun x _ => |x 0| ^ β)
    (Pf : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (y₀ θ g : ℝ) (w : ℕ → ℝ) (t : ℕ) :
    ceState E φ (fun _ => θ) g w ⟨fun _ => y₀, 0, 1, Pf y₀⟩ t =
      hist E φ Pf t (fun i : Fin (t + 1) =>
        DiscreteTime.closedLoop (fun t y u ↦ θ * |y| ^ β + g * u + w (t + 1))
          (fun t ys => (hist E φ Pf t ys).control φ) y₀ i) := by
  induction t with
  | zero => simp [ceState, hist]
  | succ t ih =>
    show ceStep E φ _ g w t (ceState E φ _ g w _ t) = _
    rw [ih, ceStep_eq, hist, Fin.val_last, DiscreteTime.closedLoop_succ]
    have hx := hist_x E φ Pf t (fun i : Fin (t + 1) =>
      DiscreteTime.closedLoop (fun t y u ↦ θ * |y| ^ β + g * u + w (t + 1))
        (fun t ys => (hist E φ Pf t ys).control φ) y₀ i)
    rw [Fin.val_last] at hx
    congr 1
    simp only [hφ] at hx ⊢
    simp only [dotProduct, Fin.sum_univ_one, hx]

/-- **No certainty-equivalence scheme stabilizes growth rate three or more when the input gain
is unknown in an interval** (`β* ≤ 3` for such plant classes). For `φ x = |x| ^ β` with `β ≥ 3`,
a noise bound `η > 0` and plants with `θ ∈ [θ₁, θ₂]`, `b ∈ [b₁, b₂]`, `0 < b₁ < b₂`, no estimator
scheme `(Ω_θ, Ω_P, Ω_α)` is globally stabilizing.

Proof: as for `not_stabilizesGlobally`, a scheme with initial data determined by `y₀` is a causal
feedback law of the output history; the threshold is now given by
`exists_unbounded_of_three_le_of_unknown_gain`. The case `β ≥ 4` recovers
`not_stabilizesGlobally` (via `not_stabilizesGlobally_of_three_le_univ`), whose proof uses only
the plant with `b = 1`. -/
theorem not_stabilizesGlobally_of_three_le {β : ℝ} (hβ : 3 ≤ β) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₂) {η : ℝ} (hη : 0 < η) (E : EstimatorScheme 1) :
    ¬ StabilizesGlobally E (fun x : Fin 1 → ℝ => fun _ : Fin 1 => |x 0| ^ β) η
      {p | p.1 0 ∈ Set.Icc θ₁ θ₂ ∧ p.2 ∈ Set.Icc b₁ b₂} := by
  intro hE
  set φ : (Fin (0 + 1) → ℝ) → Fin 1 → ℝ := fun x _ => |x 0| ^ β with hφ
  choose Pf hPf using fun y₀ : ℝ => hE (fun _ => y₀) 0 1
  obtain ⟨Y, hY⟩ := exists_unbounded_of_three_le_of_unknown_gain hβ hθ hb₁ hb hη
  set h : DiscreteTime.FeedbackLaw ℝ ℝ := fun t ys => (hist E φ Pf t ys).control φ with hh
  obtain ⟨θ, hθI, g, hgI, w, hw, hunb⟩ := hY h |Y| (by rw [abs_abs]; exact le_abs_self Y)
  apply hunb
  have key := ce_closedLoop E φ hφ Pf |Y| θ g w
  obtain ⟨-, hb'⟩ := hPf |Y|
  have hb'' : IsBoundedUnder (· ≤ ·) cofinite fun t : ℕ =>
      |(ceState E φ (fun _ => θ) g w ⟨fun _ => |Y|, 0, 1, Pf |Y|⟩ t).x 0| := by
    rw [Nat.cofinite_eq_atTop]
    exact hb' ((fun _ => θ), g) ⟨hθI, hgI⟩ w hw
  obtain ⟨M, hM⟩ := IsBoundedUnder.bddAbove_range_of_cofinite hb''
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  have := hM ⟨t, rfl⟩
  simp only [key t, hist_x, Fin.val_last] at this
  exact this

/-- **The book's class.** For `β ≥ 3` and a noise bound `η > 0`, no estimator scheme is globally
stabilizing for `φ x = |x| ^ β` over the plants with arbitrary `θ` and every nonzero input gain
`b`. So the threshold `β*` of Problem 6.8 is at most `3` for this scheme class; this is the
upper bound that matches the threshold Li and Guo (*Automatica* 46 (2010) 999–1007) report for
an unknown gain, read second-hand only. -/
theorem not_stabilizesGlobally_of_three_le_univ {β : ℝ} (hβ : 3 ≤ β) {η : ℝ} (hη : 0 < η)
    (E : EstimatorScheme 1) :
    ¬ StabilizesGlobally E (fun x : Fin 1 → ℝ => fun _ : Fin 1 => |x 0| ^ β) η
      (Set.univ ×ˢ {b | b ≠ 0}) := by
  intro hE
  have hsub : {p : (Fin 1 → ℝ) × ℝ | p.1 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (1 : ℝ) 2} ⊆
      Set.univ ×ˢ {b : ℝ | b ≠ 0} := fun p hp ↦
    Set.mem_prod.2 ⟨Set.mem_univ _, ne_of_gt (lt_of_lt_of_le one_pos hp.2.1)⟩
  exact not_stabilizesGlobally_of_three_le hβ (θ₁ := 0) (θ₂ := 1) zero_lt_one (b₁ := 1) (b₂ := 2)
    one_pos one_lt_two hη E (StabilizesGlobally.mono hsub hE)

end DiscreteTime.AdaptiveNonlinear
