module

public import Solution.Controls.DiscreteTime.Feedback
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# No feedback law stabilizes growth rate three or more when the input gain is unknown

Problem 6.8 of Blondel and Megretski concerns the plant
`y (t + 1) = θ |y t| ^ β + b u t + v (t + 1)` with unknown `θ` and unknown input gain `b`.
When the gain is known, Li and Xie's threshold is `β < 4`
(`DiscreteTime.AdaptiveNonlinear.exists_unbounded_of_four_le`). This file shows that with the gain
only known to lie in an interval `[b₁, b₂] ⊂ (0, ∞)` no causal feedback law works already for
`β ≥ 3`.

## The adversary

Write `F t = |y t| ^ β` and `κ t = -u t / F t`, so that `y (t + 1) = F t (θ - κ t g) + w (t + 1)`
for the parameter `p = (θ, g)`. At each time the adversary keeps a segment of parameters
`p + s (κ_{t-1}, 1)`, `|s| ≤ G t`, on which the previous strip is exactly consistent. On it
`θ - κ t g` is an affine function of `g` with offset `c t = y t / F (t - 1)` and slope
`Δ t = κ t - κ (t - 1)`. An end quarter of the segment makes `|θ - κ t g|` at least
`max (|Δ t| G t / 2) (|c t| G t / 4 b₂)` (`exists_quarter`). The adversary picks the centre of that
quarter, uses no noise there, and continues with a segment of half-length
`G (t + 1) = min (G t / 4, η / (2 F (t - 1) |Δ t|))` through the new point.

Taking logarithms, the two lower bounds on `|y (t + 1)|` and the rule for `G (t + 1)` combine in
`core_step`: the probing slope `Δ t` cancels, and the quantity
`log G t - β log |y (t - 1)| + (β - 1) log |y t|` stays above a constant exactly when
`(β - 2) (β + 1) ≥ (β - 1) ^ 2`, that is `β ≥ 3`. The parameters that remain consistent with all
strips form compact nested sets, whose intersection gives the parameter and the noise.

## Main results

* `DiscreteTime.AdaptiveNonlinear.exists_unbounded_of_three_le_of_unknown_gain`.

## References

* The segment adversary and the threshold `3` follow Li and Guo, *Automatica* 46 (2010)
  999–1007 as reported second-hand; this proof is our own, adapting the nested-set argument of
  Li and Xie, *Systems & Control Letters* 55 (2006) 452–458.
-/

open Set

namespace DiscreteTime.AdaptiveNonlinear

/-- The data of the plant class: the exponent, the noise bound and the parameter boxes. -/
private structure Par where
  β : ℝ
  η : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  hβ : 3 ≤ β
  hη : 0 < η
  hθ : θ₁ < θ₂
  hb₁ : 0 < b₁
  hb : b₁ < b₂

namespace Par

/-- The common additive constant of the logarithmic recursion. -/
private noncomputable def C (P : Par) : ℝ :=
  max 0 (max (Real.log 4) (max (Real.log (2 / P.η)) (Real.log (4 * P.b₂))))

/-- The room left in the `θ`-direction at the start, in units of `1 / 20` of the box. -/
private noncomputable def ν (P : Par) : ℝ := (P.θ₂ - P.θ₁) / 20

/-- The size from which the outputs must start. -/
private noncomputable def B (P : Par) : ℝ :=
  max (4 * P.C) (max (Real.log 16) (Real.log (P.η / P.ν)))

private lemma ν_pos (P : Par) : 0 < P.ν := by
  unfold ν; linarith [P.hθ]

private lemma C_nonneg (P : Par) : 0 ≤ P.C := le_max_left _ _
private lemma log4_le_C (P : Par) : Real.log 4 ≤ P.C :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_refl _))
private lemma log2η_le_C (P : Par) : Real.log (2 / P.η) ≤ P.C :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_refl _)))
private lemma log4b_le_C (P : Par) : Real.log (4 * P.b₂) ≤ P.C :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_refl _)))
private lemma log2_le_C (P : Par) : Real.log 2 ≤ P.C :=
  le_trans (Real.log_le_log (by norm_num) (by norm_num)) P.log4_le_C
private lemma four_C_le_B (P : Par) : 4 * P.C ≤ P.B := le_max_left _ _
private lemma log16_le_B (P : Par) : Real.log 16 ≤ P.B :=
  (le_max_left _ _).trans (le_max_right _ _)
private lemma log_ην_le_B (P : Par) : Real.log (P.η / P.ν) ≤ P.B :=
  (le_max_right _ _).trans (le_max_right _ _)
private lemma B_pos (P : Par) : 0 < P.B :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) P.log16_le_B

/-- The centre of the initial `g`-interval. -/
private noncomputable def g₀ (P : Par) : ℝ := (P.b₁ + P.b₂) / 2

/-- The half-length of the initial `g`-interval. -/
private noncomputable def G₀ (P : Par) : ℝ := (P.b₂ - P.b₁) / 2

private lemma G₀_pos (P : Par) : 0 < P.G₀ := by unfold G₀; linarith [P.hb]

/-- A constant in the lower bound of the first output. -/
private noncomputable def a₁ (P : Par) : ℝ :=
  Real.log (P.G₀ * (P.θ₂ - P.θ₁) / (16 * P.b₂))

/-- The size of the initial output from which the construction starts. -/
private noncomputable def L (P : Par) : ℝ :=
  max P.B (|P.a₁| + |Real.log P.G₀| + |Real.log P.ν| + 2 * P.C + P.β * P.C)

end Par

/-- The adversary state: the outputs so far, the centre `(θ, g)` of the current segment and its
half-length `G` in the `g`-direction. -/
private structure St where
  y : ℕ → ℝ
  θ : ℝ
  g : ℝ
  G : ℝ

section Defs

variable (P : Par) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (y : ℕ → ℝ)

/-- `|y u| ^ β`, the size of the nonlinearity at time `u`. -/
private noncomputable def Fn (u : ℕ) : ℝ := |y u| ^ P.β

/-- The control applied at time `u`. -/
private noncomputable def Uc (u : ℕ) : ℝ := h u (fun j : Fin (u + 1) ↦ y j)

/-- The ratio `κ u = -u_t / f_t`. -/
private noncomputable def kap (u : ℕ) : ℝ := -Uc h y u / Fn P y u

/-- The noise that the parameter `(θ, g)` needs at time `u + 1` to explain `y (u + 1)`. -/
private noncomputable def res (u : ℕ) (θ g : ℝ) : ℝ := y (u + 1) - θ * Fn P y u - g * Uc h y u

end Defs

section Lemmas

variable {P : Par} {h : DiscreteTime.FeedbackLaw ℝ ℝ} {y : ℕ → ℝ} {u : ℕ}

private lemma one_lt_abs {x : ℝ} (hx : 0 < Real.log |x|) : 1 < |x| := by
  by_contra hc
  push Not at hc
  exact absurd (Real.log_nonpos (abs_nonneg x) hc) (not_le.2 hx)

private lemma Fn_pos (hx : 1 < |y u|) : 0 < Fn P y u :=
  Real.rpow_pos_of_pos (by linarith) _

private lemma log_Fn (hx : 1 < |y u|) : Real.log (Fn P y u) = P.β * Real.log |y u| :=
  Real.log_rpow (by linarith) _

private lemma Uc_eq (hF : 0 < Fn P y u) : Uc h y u = -kap P h y u * Fn P y u := by
  unfold kap; field_simp

/-- Moving the parameter along the direction `(κ, 1)` changes the residual of strip `u` by a
multiple of `κ - κ u`. -/
private lemma res_shift (hF : 0 < Fn P y u) (θ g σ κ : ℝ) :
    res P h y u (θ + σ * κ) (g + σ) =
      res P h y u θ g - σ * Fn P y u * (κ - kap P h y u) := by
  unfold res
  rw [Uc_eq hF]
  ring

private lemma Fn_update (m : ℕ) (v : ℝ) (hu : u ≠ m) :
    Fn P (Function.update y m v) u = Fn P y u := by
  unfold Fn; rw [Function.update_of_ne hu]

private lemma Uc_update (m : ℕ) (v : ℝ) (hu : u < m) :
    Uc h (Function.update y m v) u = Uc h y u := by
  unfold Uc
  congr 1
  funext j
  exact Function.update_of_ne (by have := j.2; omega) _ _

private lemma kap_update (m : ℕ) (v : ℝ) (hu : u < m) :
    kap P h (Function.update y m v) u = kap P h y u := by
  unfold kap
  rw [Uc_update m v hu, Fn_update m v hu.ne]

private lemma res_update (m : ℕ) (v : ℝ) (hu : u + 1 < m) (θ g : ℝ) :
    res P h (Function.update y m v) u θ g = res P h y u θ g := by
  unfold res
  rw [Uc_update m v (by omega), Fn_update m v (by omega), Function.update_of_ne (by omega)]

private lemma sq_le_of_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 2 * Real.log a ≤ Real.log b) : a ^ 2 ≤ b := by
  have : Real.log (a ^ 2) ≤ Real.log b := by
    rw [Real.log_pow]; push_cast; linarith
  exact (Real.log_le_log_iff (by positivity) hb).1 this

/-- The sizes `|y j| ^ β` grow by a factor of at least `16` per step. -/
private lemma fn_chain {m : ℕ} (hbig : ∀ j ≤ m, P.B ≤ Real.log |y j|)
    (hgrow : ∀ j < m, 2 * Real.log |y j| ≤ Real.log |y (j + 1)|) :
    ∀ k u, u + k ≤ m → 16 ^ k * Fn P y u ≤ Fn P y (u + k) := by
  intro k
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hk
    have h1 := ih u (by omega)
    have ha : 1 < |y (u + k)| := one_lt_abs (lt_of_lt_of_le P.B_pos (hbig _ (by omega)))
    have hb : 1 < |y (u + k + 1)| := one_lt_abs (lt_of_lt_of_le P.B_pos (hbig _ (by omega)))
    have h16 : 16 ≤ |y (u + k)| := by
      have := hbig (u + k) (by omega)
      have h2 : Real.log 16 ≤ Real.log |y (u + k)| := P.log16_le_B.trans this
      exact (Real.log_le_log_iff (by norm_num) (by linarith)).1 h2
    have hsq := sq_le_of_log (by linarith) (by linarith) (hgrow (u + k) (by omega))
    have hβ1 : 1 ≤ P.β := by linarith [P.hβ]
    have hFa : 16 ≤ Fn P y (u + k) :=
      h16.trans (Real.self_le_rpow_of_one_le ha.le hβ1)
    have hFb : Fn P y (u + k) * Fn P y (u + k) ≤ Fn P y (u + k + 1) := by
      unfold Fn at *
      rw [← Real.rpow_add (by linarith)]
      have : |y (u + k)| ^ (P.β + P.β) = (|y (u + k)| ^ 2) ^ P.β := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      rw [this]
      exact Real.rpow_le_rpow (by positivity) hsq (by linarith)
    have hFpos : 0 < Fn P y u := by
      have := Fn_pos (P := P) (y := y) (u := u) (one_lt_abs
        (lt_of_lt_of_le P.B_pos (hbig _ (by omega))))
      exact this
    calc 16 ^ (k + 1) * Fn P y u = 16 * (16 ^ k * Fn P y u) := by ring
      _ ≤ 16 * Fn P y (u + k) := by gcongr
      _ ≤ Fn P y (u + k) * Fn P y (u + k) := by nlinarith
      _ ≤ Fn P y (u + k + 1) := hFb

end Lemmas

/-- The invariant of the segment adversary at time `n + 1`: the segment through `(θ, g)` with
direction `(κ_n, 1)` and half-length `G` in the `g`-direction is consistent with all earlier
strips, lies in the parameter box, and the outputs grow fast enough. -/
private structure Inv (P : Par) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (n : ℕ) (s : St) : Prop where
  G_pos : 0 < s.G
  g_lo : P.b₁ ≤ s.g - s.G
  g_hi : s.g + s.G ≤ P.b₂
  big : ∀ j ≤ n + 1, P.B ≤ Real.log |s.y j|
  grow : ∀ j ≤ n, 2 * Real.log |s.y j| ≤ Real.log |s.y (j + 1)|
  J : 0 ≤ Real.log |s.y (n + 1)| + Real.log s.G
  X : P.β * P.C ≤ Real.log s.G - P.β * Real.log |s.y n| + (P.β - 1) * Real.log |s.y (n + 1)|
  room_lo : P.θ₁ + 3 * (|kap P h s.y n| * s.G) + 2 * P.ν / 16 ^ n ≤ s.θ
  room_hi : s.θ ≤ P.θ₂ - 3 * (|kap P h s.y n| * s.G) - 2 * P.ν / 16 ^ n
  W : ∀ u ≤ n, |res P h s.y u s.θ s.g| + |kap P h s.y n - kap P h s.y u| * Fn P s.y u * s.G ≤
    3 * P.η / 4 * (1 - 1 / 3 ^ (n - u))
  Q : ∀ u ≤ n, |kap P h s.y n - kap P h s.y u| * Fn P s.y u * s.G ≤ 3 * P.η / 2 / 3 ^ (n - u)

/-- The next half-length: at most a quarter of the old one, and small enough that the change of
direction `Δ` moves the previous strip by at most `ε`. -/
private lemma exists_newG {G ε Δ : ℝ} (hG : 0 < G) (hε : 0 < ε) :
    ∃ G' : ℝ, 0 < G' ∧ G' ≤ G / 4 ∧ |Δ| * G' ≤ ε ∧ (Δ = 0 → G' = G / 4) ∧
      (Δ ≠ 0 → G' = min (G / 4) (ε / |Δ|)) := by
  by_cases hΔ : Δ = 0
  · exact ⟨G / 4, by positivity, le_rfl, by simp [hΔ, hε.le], fun _ ↦ rfl, fun h ↦ absurd hΔ h⟩
  · have hΔ' : 0 < |Δ| := abs_pos.2 hΔ
    refine ⟨min (G / 4) (ε / |Δ|), lt_min (by positivity) (by positivity), min_le_left _ _, ?_,
      fun h ↦ absurd h hΔ, fun _ ↦ rfl⟩
    calc |Δ| * min (G / 4) (ε / |Δ|) ≤ |Δ| * (ε / |Δ|) := by
          gcongr; exact min_le_right _ _
      _ = ε := by field_simp



/-- The numeric core of the growth induction (logarithmic variables). -/
private lemma core_step {β C bp b γ b' γ' δ : ℝ} (hβ : 3 ≤ β) (hC : 0 ≤ C)
    (hb0 : 4 * C ≤ b) (hJ : 0 ≤ b + γ)
    (hX : β * C ≤ γ - β * bp + (β - 1) * b)
    (hFc : β * b + γ + (b - β * bp) - C ≤ b')
    (hFd : β * b + γ + δ - C ≤ b')
    (hG : min (γ - C) (-C - β * bp - δ) ≤ γ') :
    2 * b ≤ b' ∧ 0 ≤ b' + γ' ∧ β * C ≤ γ' - β * b + (β - 1) * b' := by
  have hstar : γ - b' + β * (b - bp) - 2 * C ≤ γ' := by
    refine le_trans ?_ hG
    refine le_min ?_ ?_ <;> linarith
  have hR' : 2 * b ≤ b' := by nlinarith
  refine ⟨hR', ?_, ?_⟩
  · nlinarith
  · nlinarith

private lemma abs_add_mul_aligned {r Δ m : ℝ} (hm : 0 < m) (h : 0 ≤ r * Δ) :
    |r + Δ * m| = |r| + |Δ| * m := by
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 Δ with hΔ | hΔ
  · rw [abs_of_nonneg hr, abs_of_nonneg hΔ, abs_of_nonneg (by positivity)]
  · have h0 : r * Δ = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hr hΔ) h
    rcases mul_eq_zero.1 h0 with h1 | h1 <;> simp [h1, abs_mul, abs_of_pos hm]
  · have h0 : r * Δ = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hr hΔ) h
    rcases mul_eq_zero.1 h0 with h1 | h1 <;> simp [h1, abs_mul, abs_of_pos hm]
  · rw [abs_of_nonpos hr, abs_of_nonpos hΔ, abs_of_nonpos (by nlinarith)]
    ring

/-- The affine quarter lemma: on the interval `[ĝ - G, ĝ + G] ⊂ (0, b₂]` the function
`g ↦ c - Δ g` is large at one of the points `ĝ ± 3 G / 4`. -/
private lemma exists_quarter {c Δ ĝ G b₂ : ℝ} (hG : 0 < G) (hlow : 0 < ĝ - G) (hup : ĝ + G ≤ b₂) :
    ∃ s : ℝ, |s| = 3 * G / 4 ∧
      max (|Δ| * G / 2) (|c| * G / (4 * b₂)) ≤ |c - Δ * (ĝ + s)| := by
  have hb₂ : 0 < b₂ := by linarith
  set r := c - Δ * ĝ with hr
  have hm : 0 < 3 * G / 4 := by positivity
  obtain ⟨s, hs, hsg⟩ : ∃ s : ℝ, |s| = 3 * G / 4 ∧ |r - Δ * s| = |r| + |Δ| * (3 * G / 4) := by
    by_cases h : 0 ≤ r * Δ
    · refine ⟨-(3 * G / 4), by rw [abs_neg, abs_of_pos hm], ?_⟩
      rw [show r - Δ * -(3 * G / 4) = r + Δ * (3 * G / 4) by ring]
      exact abs_add_mul_aligned hm h
    · refine ⟨3 * G / 4, abs_of_pos hm, ?_⟩
      rw [show r - Δ * (3 * G / 4) = r + (-Δ) * (3 * G / 4) by ring,
        abs_add_mul_aligned hm (by nlinarith [not_le.1 h]), abs_neg]
  refine ⟨s, hs, ?_⟩
  have e : c - Δ * (ĝ + s) = r - Δ * s := by rw [hr]; ring
  rw [e, hsg]
  have hΔ0 := abs_nonneg Δ
  have hr0 := abs_nonneg r
  refine max_le ?_ ?_
  · nlinarith
  · have hc : |c| ≤ |r| + |Δ| * ĝ := by
      have : c = r + Δ * ĝ := by rw [hr]; ring
      rw [this]
      calc |r + Δ * ĝ| ≤ |r| + |Δ * ĝ| := abs_add_le _ _
        _ = |r| + |Δ| * ĝ := by rw [abs_mul, abs_of_pos (by linarith : 0 < ĝ)]
    rw [div_le_iff₀ (by positivity)]
    have hGb : G ≤ b₂ := by linarith
    have hĝ : ĝ ≤ b₂ := by linarith
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 hGb), mul_nonneg hΔ0 hG.le, mul_nonneg hΔ0 hr0,
      mul_nonneg (mul_nonneg hΔ0 hG.le) (sub_nonneg.2 hĝ)]


private lemma pow_four_three_le (k : ℕ) (hk : 1 ≤ k) : 4 * (3 : ℝ) ^ k ≤ 16 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]

/-- One step of the old-strip bound `Q`: `Q' ≤ (3 η / 2) / 3 ^ (k + 1)`. -/
private lemma q_step {η Q Q' E : ℝ} (hη : 0 < η) (k : ℕ)
    (hQ : (k = 0 ∧ Q = 0) ∨ (1 ≤ k ∧ Q ≤ 3 * η / 2 / 3 ^ k))
    (hE : E ≤ η / 2 / 16 ^ k) (hQ' : Q' ≤ E + Q / 4) :
    Q' ≤ 3 * η / 2 / 3 ^ (k + 1) := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have h16 : (0 : ℝ) < 16 ^ k := by positivity
  rcases hQ with ⟨rfl, rfl⟩ | ⟨hk, hQ⟩
  · norm_num at hE ⊢
    linarith
  · have h4 := pow_four_three_le k hk
    have : η / 2 / 16 ^ k ≤ η / 2 / (4 * 3 ^ k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h4
    have e1 : η / 2 / (4 * 3 ^ k) = η / 8 / 3 ^ k := by field_simp; ring
    have e2 : 3 * η / 2 / 3 ^ (k + 1) = η / 2 / 3 ^ k := by rw [pow_succ]; field_simp
    have e3 : 3 * η / 2 / 3 ^ k / 4 = 3 * η / 8 / 3 ^ k := by field_simp; ring
    rw [e2]
    have : Q / 4 ≤ 3 * η / 2 / 3 ^ k / 4 := by linarith
    rw [e3] at this
    have e4 : η / 8 / 3 ^ k + 3 * η / 8 / 3 ^ k = η / 2 / 3 ^ k := by field_simp; ring
    linarith

/-- One step of the strip-residual bound `W`. -/
private lemma w_step {η W Q' : ℝ} (hη : 0 < η) (k : ℕ)
    (hW : W ≤ 3 * η / 4 * (1 - 1 / 3 ^ k)) (hQ' : Q' ≤ 3 * η / 2 / 3 ^ (k + 1)) :
    W + Q' ≤ 3 * η / 4 * (1 - 1 / 3 ^ (k + 1)) := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have e : 3 * η / 4 * (1 - 1 / 3 ^ (k + 1)) =
      3 * η / 4 * (1 - 1 / 3 ^ k) + 3 * η / 2 / 3 ^ (k + 1) := by
    rw [pow_succ]; field_simp; ring
  linarith

/-- The logarithmic data of one step, extracted from the size of the new output. -/
private lemma new_output_bounds {Ft Fp yt c Δ G b₂ : ℝ} {σ : ℝ}
    (hFt : 0 < Ft) (hG : 0 < G) (hb₂ : 0 < b₂) (hyt : 0 < yt) (hFp : 0 < Fp) (hcy : |c| = yt / Fp)
    {y1 : ℝ} (hy1 : |y1| = Ft * |c - Δ * σ|)
    (hq : max (|Δ| * G / 2) (|c| * G / (4 * b₂)) ≤ |c - Δ * σ|) :
    Real.log Ft + (Real.log yt - Real.log Fp) + Real.log G - Real.log (4 * b₂) ≤ Real.log |y1| ∧
      (Δ ≠ 0 → Real.log Ft + Real.log |Δ| + Real.log G - Real.log 2 ≤ Real.log |y1|) := by
  have hc0 : 0 < |c| := by rw [hcy]; positivity
  constructor
  · have h1 : Ft * (|c| * G / (4 * b₂)) ≤ |y1| := by
      rw [hy1]; exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hq) hFt.le
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hFt.ne' (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul hc0.ne' hG.ne', hcy, Real.log_div hyt.ne' hFp.ne'] at h2
    linarith
  · intro hΔ
    have hΔ' : 0 < |Δ| := abs_pos.2 hΔ
    have h1 : Ft * (|Δ| * G / 2) ≤ |y1| := by
      rw [hy1]; exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hq) hFt.le
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hFt.ne' (by positivity), Real.log_div (by positivity) (by norm_num),
      Real.log_mul hΔ'.ne' hG.ne'] at h2
    linarith

/-- The lower bound for the logarithm of the new half-length. -/
private lemma newG_log {P : Par} {G G' ε Δ Fp bp δ : ℝ} (hG : 0 < G) (hη : 0 < P.η)
    (hFp : 0 < Fp) (hlogFp : Real.log Fp = P.β * bp) (hε : ε = P.η / (2 * Fp))
    (h0 : Δ = 0 → G' = G / 4) (h1 : Δ ≠ 0 → G' = min (G / 4) (ε / |Δ|))
    (hδ : Δ ≠ 0 → δ = Real.log |Δ|) :
    min (Real.log G - P.C) (-P.C - P.β * bp - δ) ≤ Real.log G' := by
  have hlog4 : Real.log (G / 4) = Real.log G - Real.log 4 := Real.log_div hG.ne' (by norm_num)
  by_cases hΔ : Δ = 0
  · rw [h0 hΔ, hlog4]
    exact (min_le_left _ _).trans (by linarith [P.log4_le_C])
  · have hΔ' : 0 < |Δ| := abs_pos.2 hΔ
    have hε0 : 0 < ε := by rw [hε]; positivity
    have hlogε : -P.C - P.β * bp ≤ Real.log ε := by
      rw [hε, Real.log_div hη.ne' (by positivity), Real.log_mul (by norm_num) hFp.ne', hlogFp]
      have := P.log2η_le_C
      rw [Real.log_div (by norm_num) hη.ne'] at this
      linarith
    rw [h1 hΔ]
    rcases min_choice (G / 4) (ε / |Δ|) with h | h
    · rw [h, hlog4]
      have := P.log4_le_C
      exact (min_le_left _ _).trans (by linarith)
    · rw [h, Real.log_div hε0.ne' hΔ'.ne', hδ hΔ]
      exact (min_le_right _ _).trans (by linarith)

/-- The size `ε = η / (2 F_n)` of the allowed change of direction is tiny compared with the
sizes `F_u` of the earlier strips and with the room `ν` in the `θ`-direction. -/
private lemma eps_facts {P : Par} {y : ℕ → ℝ} {n : ℕ}
    (hbig : ∀ j ≤ n + 1, P.B ≤ Real.log |y j|)
    (hgrow : ∀ j ≤ n, 2 * Real.log |y j| ≤ Real.log |y (j + 1)|) :
    (∀ u ≤ n, P.η / (2 * Fn P y n) * Fn P y u ≤ P.η / 2 / 16 ^ (n - u)) ∧
      P.η / (2 * Fn P y n) ≤ P.ν / (2 * 16 ^ n) := by
  have hpos : ∀ j ≤ n + 1, 1 < |y j| := fun j hj ↦
    one_lt_abs (lt_of_lt_of_le P.B_pos (hbig j hj))
  have hchain := fn_chain (P := P) (y := y) (m := n + 1) hbig (fun j hj ↦ hgrow j (by omega))
  have hFp : 0 < Fn P y n := Fn_pos (hpos n (by omega))
  have hη := P.hη
  constructor
  · intro u hu
    have h1 := hchain (n - u) u (by omega)
    rw [show u + (n - u) = n by omega] at h1
    have h2 : 0 < Fn P y u := Fn_pos (hpos u (by omega))
    have h16 : (0 : ℝ) < 16 ^ (n - u) := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hη.le]
  · have h1 := hchain n 0 (by omega)
    rw [zero_add] at h1
    have h0 : P.η / P.ν ≤ |y 0| := by
      have := (P.log_ην_le_B).trans (hbig 0 (by omega))
      exact (Real.log_le_log_iff (div_pos hη P.ν_pos) (by linarith [hpos 0 (by omega)])).1 this
    have h0' : |y 0| ≤ Fn P y 0 :=
      Real.self_le_rpow_of_one_le (hpos 0 (by omega)).le (by linarith [P.hβ])
    have h16 : (0 : ℝ) < 16 ^ n := by positivity
    have hν := P.ν_pos
    have h2 : 16 ^ n * (P.η / P.ν) ≤ Fn P y n := by
      calc 16 ^ n * (P.η / P.ν) ≤ 16 ^ n * Fn P y 0 := by gcongr; exact h0.trans h0'
        _ ≤ Fn P y n := h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : P.η / P.ν * P.ν = P.η := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 hν.le]

/-- The bounds on the strip `u` after one step. -/
private lemma strip_step {η Dκ Dp Δa F G G' ε res0 res1 σ : ℝ} (hη : 0 < η) (k : ℕ)
    (hDκ : Dκ ≤ Δa + Dp) (hΔG : Δa * G' ≤ ε) (hG'0 : 0 ≤ G') (hG' : G' ≤ G / 4) (hF : 0 ≤ F)
    (hDp : 0 ≤ Dp) (hεF : ε * F ≤ η / 2 / 16 ^ k) (hσ : |σ| ≤ G)
    (hQ : (k = 0 ∧ Dp * F * G = 0) ∨ (1 ≤ k ∧ Dp * F * G ≤ 3 * η / 2 / 3 ^ k))
    (hW : res0 + Dp * F * G ≤ 3 * η / 4 * (1 - 1 / 3 ^ k))
    (hres : res1 ≤ res0 + |σ| * F * Dp) :
    Dκ * F * G' ≤ 3 * η / 2 / 3 ^ (k + 1) ∧
      res1 + Dκ * F * G' ≤ 3 * η / 4 * (1 - 1 / 3 ^ (k + 1)) := by
  have hQ' : Dκ * F * G' ≤ ε * F + Dp * F * G / 4 := by
    have h1 : Dκ * F * G' ≤ (Δa + Dp) * F * G' := by gcongr
    have h2 : (Δa + Dp) * F * G' = (Δa * G') * F + Dp * F * G' := by ring
    have h3 : Dp * F * G' ≤ Dp * F * (G / 4) := by gcongr
    have h4 : (Δa * G') * F ≤ ε * F := by gcongr
    linarith
  have hQ'' := q_step hη k hQ hεF hQ'
  refine ⟨hQ'', ?_⟩
  have h5 : res1 ≤ res0 + Dp * F * G := by
    have : |σ| * F * Dp ≤ G * F * Dp := by gcongr
    nlinarith
  have := w_step hη k (W := res0 + Dp * F * G) hW hQ''
  linarith

/-- The room left in the `θ`-direction after one step. -/
private lemma room_step {θ θ' θ₁ θ₂ ω ω' ε τ : ℝ} (hω : 0 ≤ ω) (hlo : θ₁ + 3 * ω + τ ≤ θ)
    (hhi : θ ≤ θ₂ - 3 * ω - τ) (hθ' : |θ' - θ| ≤ 3 / 4 * ω) (hω' : ω' ≤ ω / 4 + ε)
    (hε : ε ≤ τ / 4) (hτ : 0 ≤ τ) :
    θ₁ + 3 * ω' + τ / 16 ≤ θ' ∧ θ' ≤ θ₂ - 3 * ω' - τ / 16 := by
  have := abs_le.1 hθ'
  constructor <;> linarith

/-- The choices of one step: the offset `σ` along the segment, the new output `y1` and the
new half-length `G'`, with the logarithmic bounds that the induction needs. -/
private lemma step_choices (P : Par) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ g G : ℝ) (hs : Inv P h n ⟨y, θ, g, G⟩) :
    ∃ σ y1 G' : ℝ, |σ| = 3 * G / 4 ∧ 0 < G' ∧ G' ≤ G / 4 ∧
      |kap P h y (n + 1) - kap P h y n| * G' ≤ P.η / (2 * Fn P y n) ∧
      y1 = (θ + σ * kap P h y n) * Fn P y (n + 1) + (g + σ) * Uc h y (n + 1) ∧
      2 * Real.log |y (n + 1)| ≤ Real.log |y1| ∧ 0 ≤ Real.log |y1| + Real.log G' ∧
      P.β * P.C ≤ Real.log G' - P.β * Real.log |y (n + 1)| + (P.β - 1) * Real.log |y1| := by
  classical
  obtain ⟨hG, hglo, hghi, hbig, hgrow, hJ, hX, hrlo, hrhi, hW, hQ⟩ := hs
  dsimp only at *
  have hβ0 : 0 < P.β := by linarith [P.hβ]
  have hpos : ∀ j ≤ n + 1, 1 < |y j| := fun j hj ↦
    one_lt_abs (lt_of_lt_of_le P.B_pos (hbig j hj))
  have hFpos : ∀ j ≤ n + 1, 0 < Fn P y j := fun j hj ↦ Fn_pos (hpos j hj)
  have hy0 : 0 < |y (n + 1)| := by linarith [hpos (n + 1) le_rfl]
  have hFp := hFpos n (by omega)
  have hFt := hFpos (n + 1) le_rfl
  set Fp := Fn P y n with hFpdef
  set Ft := Fn P y (n + 1) with hFtdef
  set κp := kap P h y n with hκp
  set κ := kap P h y (n + 1) with hκ
  set Ut := Uc h y (n + 1) with hUt
  set Δ := κ - κp with hΔ
  set c := θ - κp * g with hc
  have hres0 : res P h y n θ g = 0 := by
    have h0 := hW n le_rfl
    rw [sub_self, abs_zero, zero_mul, zero_mul, add_zero, Nat.sub_self, pow_zero, div_one,
      sub_self, mul_zero] at h0
    exact abs_nonpos_iff.1 h0
  have hyt : y (n + 1) = Fp * c := by
    have := hres0
    unfold res at this
    rw [Uc_eq hFp] at this
    rw [hc]
    linarith
  have hcy : |c| = |y (n + 1)| / Fp := by
    rw [hyt, abs_mul, abs_of_pos hFp]; field_simp
  -- the quarter
  obtain ⟨σ, hσ, hσb⟩ := exists_quarter (c := c) (Δ := Δ) (ĝ := g) (b₂ := P.b₂) hG
    (by linarith [hglo, P.hb₁]) hghi
  -- the new output
  set θ' := θ + σ * κp with hθ'
  set g' := g + σ with hg'
  set y1 := θ' * Ft + g' * Ut with hy1def
  have hy1 : y1 = Ft * (c - Δ * (g + σ)) := by
    rw [hy1def, hUt, Uc_eq hFt, hθ', hg', hc, hΔ]
    ring
  have hy1abs : |y1| = Ft * |c - Δ * (g + σ)| := by rw [hy1, abs_mul, abs_of_pos hFt]
  -- the new half-length
  set ε := P.η / (2 * Fp) with hε
  have hεpos : 0 < ε := by rw [hε]; have := P.hη; positivity
  obtain ⟨G', hG'pos, hG'le, hΔG', hG'0, hG'1⟩ := exists_newG (Δ := Δ) hG hεpos
  -- logarithms
  obtain ⟨hFc, hFd⟩ := new_output_bounds (Ft := Ft) (Fp := Fp) (yt := |y (n + 1)|) (c := c)
    (Δ := Δ) (G := G) (b₂ := P.b₂) (σ := g + σ) hFt hG (by linarith [hglo, P.hb₁, hG]) hy0 hFp hcy
    hy1abs hσb
  have hlogFt : Real.log Ft = P.β * Real.log |y (n + 1)| := log_Fn (hpos _ le_rfl)
  have hlogFp : Real.log Fp = P.β * Real.log |y n| := log_Fn (hpos n (by omega))
  set δ : ℝ := if Δ = 0 then Real.log |y1| - P.β * Real.log |y (n + 1)| - Real.log G + P.C
    else Real.log |Δ| with hδ
  have hFc' : P.β * Real.log |y (n + 1)| + Real.log G +
      (Real.log |y (n + 1)| - P.β * Real.log |y n|) - P.C ≤ Real.log |y1| := by
    have := P.log4b_le_C
    rw [hlogFt, hlogFp] at hFc
    linarith
  have hFd' : P.β * Real.log |y (n + 1)| + Real.log G + δ - P.C ≤ Real.log |y1| := by
    by_cases hΔ0 : Δ = 0
    · simp only [hδ, hΔ0, ite_true]; linarith
    · have := hFd hΔ0
      have h2 := P.log2_le_C
      simp only [hδ, hΔ0, ite_false]
      rw [hlogFt] at this
      linarith
  have hGl : min (Real.log G - P.C) (-P.C - P.β * Real.log |y n| - δ) ≤ Real.log G' :=
    newG_log hG P.hη hFp hlogFp hε hG'0 hG'1 (fun hne ↦ by simp [hδ, hne])
  have hbn : P.B ≤ Real.log |y (n + 1)| := hbig (n + 1) le_rfl
  obtain ⟨hR', hJ', hX'⟩ := core_step P.hβ P.C_nonneg
    ((P.four_C_le_B).trans hbn) hJ hX hFc' hFd' hGl
  exact ⟨σ, y1, G', hσ, hG'pos, hG'le, by rw [hε] at hΔG'; exact hΔG', hy1def, hR', hJ', hX'⟩

/-- One step of the adversary: from the invariant at time `n + 1` it produces the next output
and the segment for time `n + 2`, keeping the outputs seen so far. -/
private lemma step (P : Par) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (n : ℕ) (s : St)
    (hs : Inv P h n s) :
    ∃ s' : St, Inv P h (n + 1) s' ∧ ∀ j ≤ n + 1, s'.y j = s.y j := by
  classical
  obtain ⟨y, θ, g, G⟩ := s
  obtain ⟨σ, y1, G', hσ, hG'pos, hG'le, hΔG', hy1def, hR', hJ', hX'⟩ :=
    step_choices P h n y θ g G hs
  obtain ⟨hG, hglo, hghi, hbig, hgrow, hJ, hX, hrlo, hrhi, hW, hQ⟩ := hs
  dsimp only at *
  have hpos : ∀ j ≤ n + 1, 1 < |y j| := fun j hj ↦
    one_lt_abs (lt_of_lt_of_le P.B_pos (hbig j hj))
  have hFpos : ∀ j ≤ n + 1, 0 < Fn P y j := fun j hj ↦ Fn_pos (hpos j hj)
  have hFp := hFpos n (by omega)
  have hFt := hFpos (n + 1) le_rfl
  set Fp := Fn P y n with hFpdef
  set Ft := Fn P y (n + 1) with hFtdef
  set κp := kap P h y n with hκp
  set κ := kap P h y (n + 1) with hκ
  set Ut := Uc h y (n + 1) with hUt
  set Δ := κ - κp with hΔ
  set ε := P.η / (2 * Fp) with hε
  set θ' := θ + σ * κp with hθ'
  set g' := g + σ with hg'
  have hGnn : 0 ≤ G := hG.le
  have hσ' := abs_le.1 (le_of_eq hσ)
  obtain ⟨hFu, hε0⟩ := eps_facts hbig hgrow
  set y' : ℕ → ℝ := Function.update y (n + 1 + 1) y1 with hy'
  have hy'old : ∀ j ≤ n + 1, y' j = y j := fun j hj ↦ Function.update_of_ne (by omega) _ _
  have hy'new : y' (n + 1 + 1) = y1 := Function.update_self _ _ _
  have hkap' : ∀ u ≤ n + 1, kap P h y' u = kap P h y u := fun u hu ↦
    kap_update (n + 1 + 1) y1 (by omega)
  have hFn' : ∀ u ≤ n + 1, Fn P y' u = Fn P y u := fun u hu ↦
    Fn_update (n + 1 + 1) y1 (by omega)
  have hres' : ∀ u ≤ n, ∀ a b, res P h y' u a b = res P h y u a b := fun u hu a b ↦
    res_update (n + 1 + 1) y1 (by omega) a b
  -- the segment at time `n + 2`
  have hω' : |κ| * G' ≤ |κp| * G / 4 + ε := by
    have h1 : |κ| ≤ |κp| + |Δ| := by
      have : κ = κp + Δ := by rw [hΔ]; ring
      rw [this]; exact abs_add_le _ _
    have h2 : |κ| * G' ≤ (|κp| + |Δ|) * G' := by gcongr
    have h3 : |κp| * G' ≤ |κp| * (G / 4) := by gcongr
    nlinarith
  have hτ : 0 ≤ 2 * P.ν / 16 ^ n := by have := P.ν_pos; positivity
  have hεt : ε ≤ 2 * P.ν / 16 ^ n / 4 := by
    refine hε0.trans (le_of_eq ?_)
    field_simp
    ring
  have hθ'b : |θ' - θ| ≤ 3 / 4 * (|κp| * G) := by
    rw [hθ', add_sub_cancel_left, abs_mul, hσ]
    nlinarith [abs_nonneg κp]
  have hωnn : 0 ≤ |κp| * G := by positivity
  obtain ⟨hrlo', hrhi'⟩ := room_step (ω' := |κ| * G') hωnn hrlo hrhi hθ'b (by linarith [hω']) hεt hτ
  have strip_aux : ∀ u ≤ n, |κ - kap P h y u| * Fn P y u * G' ≤ 3 * P.η / 2 / 3 ^ (n - u + 1) ∧
      |res P h y u θ' g'| + |κ - kap P h y u| * Fn P y u * G' ≤
        3 * P.η / 4 * (1 - 1 / 3 ^ (n - u + 1)) := fun u hun ↦ by
    have hFu0 : 0 < Fn P y u := hFpos u (by omega)
    refine strip_step P.hη (n - u) ?_ hΔG' hG'pos.le hG'le hFu0.le (abs_nonneg _) (hFu u hun)
      (by rw [hσ]; linarith) ?_ (hW u hun) ?_
    · have : κ - kap P h y u = Δ + (κp - kap P h y u) := by rw [hΔ]; ring
      rw [this]; exact abs_add_le _ _
    · by_cases hu : u = n
      · left; refine ⟨by omega, ?_⟩; subst hu; simp [hκp]
      · right; exact ⟨by omega, hQ u hun⟩
    · have := res_shift (h := h) (u := u) hFu0 θ g σ κp
      rw [hθ', hg'] at *
      calc |res P h y u (θ + σ * κp) (g + σ)| =
          |res P h y u θ g - σ * Fn P y u * (κp - kap P h y u)| := by rw [this]
        _ ≤ |res P h y u θ g| + |σ| * Fn P y u * |κp - kap P h y u| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hFu0]
  refine ⟨⟨y', θ', g', G'⟩, ⟨hG'pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hy'old⟩
  · show P.b₁ ≤ g + σ - G'
    linarith
  · show g + σ + G' ≤ P.b₂
    linarith
  · intro j hj
    show P.B ≤ Real.log |y' j|
    rcases Nat.lt_or_ge j (n + 1 + 1) with hlt | hge
    · rw [hy'old j (by omega)]; exact hbig j (by omega)
    · obtain rfl : j = n + 1 + 1 := by omega
      rw [hy'new]
      linarith [P.B_pos, hbig (n + 1) le_rfl, hR']
  · intro j hj
    show 2 * Real.log |y' j| ≤ Real.log |y' (j + 1)|
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · rw [hy'old j (by omega), hy'old (j + 1) (by omega)]; exact hgrow j (by omega)
    · obtain rfl : j = n + 1 := by omega
      rw [hy'old _ le_rfl, hy'new]; exact hR'
  · show 0 ≤ Real.log |y' (n + 1 + 1)| + Real.log G'
    rw [hy'new]; exact hJ'
  · show P.β * P.C ≤ Real.log G' - P.β * Real.log |y' (n + 1)| +
      (P.β - 1) * Real.log |y' (n + 1 + 1)|
    rw [hy'old _ le_rfl, hy'new]; exact hX'
  · show P.θ₁ + 3 * (|kap P h y' (n + 1)| * G') + 2 * P.ν / 16 ^ (n + 1) ≤ θ'
    rw [hkap' _ le_rfl, pow_succ]
    have : 2 * P.ν / (16 ^ n * 16) = 2 * P.ν / 16 ^ n / 16 := by rw [div_div]
    rw [this]; exact hrlo'
  · show θ' ≤ P.θ₂ - 3 * (|kap P h y' (n + 1)| * G') - 2 * P.ν / 16 ^ (n + 1)
    rw [hkap' _ le_rfl, pow_succ]
    have : 2 * P.ν / (16 ^ n * 16) = 2 * P.ν / 16 ^ n / 16 := by rw [div_div]
    rw [this]; exact hrhi'
  · intro u hu
    show |res P h y' u θ' g'| +
      |kap P h y' (n + 1) - kap P h y' u| * Fn P y' u * G' ≤
        3 * P.η / 4 * (1 - 1 / 3 ^ (n + 1 - u))
    rcases Nat.lt_or_ge u (n + 1) with hlt | hge
    · have hun : u ≤ n := by omega
      rw [hres' u hun, hkap' _ le_rfl, hkap' u (by omega), hFn' u (by omega),
        show n + 1 - u = n - u + 1 by omega]
      exact (strip_aux u hun).2
    · obtain rfl : u = n + 1 := by omega
      rw [hFn' _ le_rfl, hkap' _ le_rfl, sub_self, abs_zero, zero_mul, zero_mul, add_zero,
        Nat.sub_self, pow_zero, div_one, sub_self, mul_zero, abs_nonpos_iff]
      unfold res
      rw [hy'new, hFn' _ le_rfl, show Uc h y' (n + 1) = Uc h y (n + 1) from
        Uc_update (n + 1 + 1) y1 (by omega), hy1def]
      ring
  · intro u hu
    show |kap P h y' (n + 1) - kap P h y' u| * Fn P y' u * G' ≤ 3 * P.η / 2 / 3 ^ (n + 1 - u)
    rcases Nat.lt_or_ge u (n + 1) with hlt | hge
    · have hun : u ≤ n := by omega
      rw [hkap' _ le_rfl, hkap' u (by omega), hFn' u (by omega),
        show n + 1 - u = n - u + 1 by omega]
      exact (strip_aux u hun).1
    · obtain rfl : u = n + 1 := by omega
      rw [sub_self, abs_zero, zero_mul, zero_mul, Nat.sub_self, pow_zero, div_one]
      have := P.hη
      positivity

/-- A `θ`-value in the middle half of the box, of size at least a quarter of its width. -/
private lemma exists_theta0 {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    ∃ θ₀ : ℝ, θ₁ + (θ₂ - θ₁) / 4 ≤ θ₀ ∧ θ₀ ≤ θ₂ - (θ₂ - θ₁) / 4 ∧ (θ₂ - θ₁) / 4 ≤ |θ₀| := by
  by_cases h : (θ₂ - θ₁) / 4 ≤ |θ₁ + (θ₂ - θ₁) / 4|
  · exact ⟨θ₁ + (θ₂ - θ₁) / 4, le_rfl, by linarith, h⟩
  · refine ⟨θ₂ - (θ₂ - θ₁) / 4, by linarith, le_rfl, ?_⟩
    push Not at h
    have := abs_lt.1 h
    rw [abs_of_pos (by linarith [this.1])]
    linarith [this.1]

/-- The choices of the first step, made from the initial output `y₀` alone. -/
private lemma base_choices (P : Par) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (y₀ : ℝ)
    (hy : P.L ≤ Real.log |y₀|) :
    ∃ θ₀ σ y1 G₁ : ℝ, P.θ₁ + (P.θ₂ - P.θ₁) / 4 ≤ θ₀ ∧ θ₀ ≤ P.θ₂ - (P.θ₂ - P.θ₁) / 4 ∧
      |σ| = 3 * P.G₀ / 4 ∧ 0 < G₁ ∧ G₁ ≤ P.G₀ / 4 ∧
      |kap P h (fun _ ↦ y₀) 0| * G₁ ≤ P.ν ∧
      y1 = θ₀ * Fn P (fun _ ↦ y₀) 0 + (P.g₀ + σ) * Uc h (fun _ ↦ y₀) 0 ∧
      P.B ≤ Real.log |y1| ∧ 2 * Real.log |y₀| ≤ Real.log |y1| ∧
      0 ≤ Real.log |y1| + Real.log G₁ ∧
      P.β * P.C ≤ Real.log G₁ - P.β * Real.log |y₀| + (P.β - 1) * Real.log |y1| := by
  classical
  set y : ℕ → ℝ := fun _ ↦ y₀ with hyd
  have hLB : P.B ≤ Real.log |y₀| := (le_max_left _ _).trans hy
  have hL : |P.a₁| + |Real.log P.G₀| + |Real.log P.ν| + 2 * P.C + P.β * P.C ≤ Real.log |y₀| :=
    (le_max_right _ _).trans hy
  have hb0 : 0 ≤ Real.log |y₀| := le_trans P.B_pos.le hLB
  have hy0 : 1 < |y₀| := one_lt_abs (lt_of_lt_of_le P.B_pos hLB)
  have hF : 0 < Fn P y 0 := Fn_pos (y := y) (u := 0) hy0
  have hlogF : Real.log (Fn P y 0) = P.β * Real.log |y₀| := log_Fn (y := y) (u := 0) hy0
  obtain ⟨θ₀, hθ₀lo, hθ₀hi, hθ₀⟩ := exists_theta0 P.hθ
  set κ₀ := kap P h y 0 with hκ₀
  have hG₀ := P.G₀_pos
  have hgG : P.g₀ - P.G₀ = P.b₁ := by unfold Par.g₀ Par.G₀; ring
  have hgG' : P.g₀ + P.G₀ = P.b₂ := by unfold Par.g₀ Par.G₀; ring
  obtain ⟨σ, hσ, hσb⟩ := exists_quarter (c := θ₀) (Δ := κ₀) (ĝ := P.g₀) (G := P.G₀) (b₂ := P.b₂)
    hG₀ (by rw [hgG]; exact P.hb₁) (by rw [hgG']) 
  have hν := P.ν_pos
  obtain ⟨G₁, hG₁pos, hG₁le, hΔG, hG₁0, hG₁1⟩ := exists_newG (Δ := κ₀) hG₀ hν
  set y1 := θ₀ * Fn P y 0 + (P.g₀ + σ) * Uc h y 0 with hy1def
  have hy1 : y1 = Fn P y 0 * (θ₀ - κ₀ * (P.g₀ + σ)) := by
    rw [hy1def, Uc_eq hF]; ring
  have hy1abs : |y1| = Fn P y 0 * |θ₀ - κ₀ * (P.g₀ + σ)| := by
    rw [hy1, abs_mul, abs_of_pos hF]
  have hb₂ : 0 < P.b₂ := by linarith [P.hb₁, P.hb]
  have hΔθ : 0 < P.θ₂ - P.θ₁ := by linarith [P.hθ]
  have hq : 0 < P.G₀ * (P.θ₂ - P.θ₁) / (16 * P.b₂) := by positivity
  -- the first lower bound
  have hA : P.β * Real.log |y₀| + P.a₁ ≤ Real.log |y1| := by
    have h1 : Fn P y 0 * (P.G₀ * (P.θ₂ - P.θ₁) / (16 * P.b₂)) ≤ |y1| := by
      rw [hy1abs]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ ((le_max_right _ _).trans hσb)) hF.le
      have : P.G₀ * (P.θ₂ - P.θ₁) / (16 * P.b₂) = (P.θ₂ - P.θ₁) / 4 * P.G₀ / (4 * P.b₂) := by
        field_simp; ring
      rw [this]
      gcongr
    have h2 := Real.log_le_log (mul_pos hF hq) h1
    rw [Real.log_mul hF.ne' hq.ne', hlogF] at h2
    unfold Par.a₁
    linarith
  -- the second lower bound, using the size of the control
  have hD : κ₀ ≠ 0 → P.β * Real.log |y₀| + Real.log |κ₀| + Real.log P.G₀ - Real.log 2 ≤
      Real.log |y1| := by
    intro hκ
    have hκ' : 0 < |κ₀| := abs_pos.2 hκ
    have h1 : Fn P y 0 * (|κ₀| * P.G₀ / 2) ≤ |y1| := by
      rw [hy1abs]
      exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hσb) hF.le
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hF.ne' (by positivity), hlogF, Real.log_div (by positivity) (by norm_num),
      Real.log_mul hκ'.ne' hG₀.ne'] at h2
    linarith
  -- the new half-length
  have hG : Real.log |y1| + Real.log G₁ ≥ P.β * Real.log |y₀| - (|P.a₁| + |Real.log P.G₀| +
      |Real.log P.ν| + 2 * P.C) := by
    have hl4 := P.log4_le_C
    have hl2 := P.log2_le_C
    have hC0 := P.C_nonneg
    have h4 : Real.log (P.G₀ / 4) = Real.log P.G₀ - Real.log 4 :=
      Real.log_div hG₀.ne' (by norm_num)
    have := abs_nonneg P.a₁
    have := abs_nonneg (Real.log P.G₀)
    have := abs_nonneg (Real.log P.ν)
    have e1 := le_abs_self P.a₁
    have e2 := neg_abs_le P.a₁
    have e3 := le_abs_self (Real.log P.G₀)
    have e4 := neg_abs_le (Real.log P.G₀)
    have e5 := le_abs_self (Real.log P.ν)
    have e6 := neg_abs_le (Real.log P.ν)
    by_cases hκ : κ₀ = 0
    · rw [hG₁0 hκ, h4]; linarith
    · rw [hG₁1 hκ]
      have hκ' : 0 < |κ₀| := abs_pos.2 hκ
      have hD' := hD hκ
      rcases min_choice (P.G₀ / 4) (P.ν / |κ₀|) with hm | hm
      · rw [hm, h4]; linarith
      · rw [hm, Real.log_div hν.ne' hκ'.ne']; linarith
  have hCβ : 0 ≤ P.β * P.C := mul_nonneg (by linarith [P.hβ]) P.C_nonneg
  have hC0 := P.C_nonneg
  have ha1 := abs_nonneg P.a₁
  have ha2 := abs_nonneg (Real.log P.G₀)
  have ha3 := abs_nonneg (Real.log P.ν)
  have e1 := neg_abs_le P.a₁
  have hβb : 3 * Real.log |y₀| ≤ P.β * Real.log |y₀| := by nlinarith [P.hβ]
  have hb1 : 2 * Real.log |y₀| ≤ Real.log |y1| := by linarith
  have hb1' : 0 ≤ Real.log |y1| := by linarith
  have hX : P.β * P.C ≤ Real.log G₁ - P.β * Real.log |y₀| + (P.β - 1) * Real.log |y1| := by
    have : Real.log |y1| ≤ (P.β - 2) * Real.log |y1| := by nlinarith [P.hβ]
    nlinarith
  exact ⟨θ₀, σ, y1, G₁, hθ₀lo, hθ₀hi, hσ, hG₁pos, hG₁le, hΔG, hy1def, by linarith, hb1,
    by linarith, hX⟩

/-- The state at time `1`: the first output and the first segment. -/
private lemma base (P : Par) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (y₀ : ℝ)
    (hy : P.L ≤ Real.log |y₀|) :
    ∃ s : St, Inv P h 0 s ∧ s.y 0 = y₀ := by
  classical
  obtain ⟨θ₀, σ, y1, G₁, hθlo, hθhi, hσ, hG₁pos, hG₁le, hΔG, hy1def, hBy1, hR, hJ', hX'⟩ :=
    base_choices P h y₀ hy
  have hLB : P.B ≤ Real.log |y₀| := (le_max_left _ _).trans hy
  set y : ℕ → ℝ := fun _ ↦ y₀ with hyd
  set y' : ℕ → ℝ := Function.update y 1 y1 with hy'
  have h0 : y' 0 = y₀ := Function.update_of_ne (by omega) _ _
  have h1 : y' 1 = y1 := Function.update_self _ _ _
  have hk : kap P h y' 0 = kap P h y 0 := kap_update 1 y1 (by omega)
  have hF : Fn P y' 0 = Fn P y 0 := Fn_update 1 y1 (by omega)
  have hU : Uc h y' 0 = Uc h y 0 := Uc_update 1 y1 (by omega)
  have hσ' := abs_le.1 (le_of_eq hσ)
  have hG₀ := P.G₀_pos
  have hgG : P.g₀ - P.G₀ = P.b₁ := by unfold Par.g₀ Par.G₀; ring
  have hgG' : P.g₀ + P.G₀ = P.b₂ := by unfold Par.g₀ Par.G₀; ring
  have hres : res P h y' 0 θ₀ (P.g₀ + σ) = 0 := by
    unfold res
    rw [h1, hF, hU, hy1def]
    ring
  refine ⟨⟨y', θ₀, P.g₀ + σ, G₁⟩, ⟨hG₁pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h0⟩
  · show P.b₁ ≤ P.g₀ + σ - G₁
    linarith
  · show P.g₀ + σ + G₁ ≤ P.b₂
    linarith
  · intro j hj
    show P.B ≤ Real.log |y' j|
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [h0]; exact hLB
    · rw [h1]; exact hBy1
  · intro j hj
    obtain rfl : j = 0 := by omega
    show 2 * Real.log |y' 0| ≤ Real.log |y' (0 + 1)|
    rw [h0, zero_add, h1]; exact hR
  · show 0 ≤ Real.log |y' (0 + 1)| + Real.log G₁
    rw [zero_add, h1]; exact hJ'
  · show P.β * P.C ≤ Real.log G₁ - P.β * Real.log |y' 0| + (P.β - 1) * Real.log |y' (0 + 1)|
    rw [h0, zero_add, h1]; exact hX'
  · show P.θ₁ + 3 * (|kap P h y' 0| * G₁) + 2 * P.ν / 16 ^ 0 ≤ θ₀
    rw [hk]
    have : P.ν = (P.θ₂ - P.θ₁) / 20 := rfl
    rw [pow_zero, div_one]
    nlinarith
  · show θ₀ ≤ P.θ₂ - 3 * (|kap P h y' 0| * G₁) - 2 * P.ν / 16 ^ 0
    rw [hk]
    have : P.ν = (P.θ₂ - P.θ₁) / 20 := rfl
    rw [pow_zero, div_one]
    nlinarith
  · intro u hu
    obtain rfl : u = 0 := by omega
    show |res P h y' 0 θ₀ (P.g₀ + σ)| + |kap P h y' 0 - kap P h y' 0| * Fn P y' 0 * G₁ ≤
      3 * P.η / 4 * (1 - 1 / 3 ^ (0 - 0))
    rw [hres]
    simp
  · intro u hu
    obtain rfl : u = 0 := by omega
    show |kap P h y' 0 - kap P h y' 0| * Fn P y' 0 * G₁ ≤ 3 * P.η / 2 / 3 ^ (0 - 0)
    have := P.hη
    simp
    positivity

/-- The adversary's states: an infinite sequence satisfying the invariant, each extending the
outputs of the previous one. -/
private lemma exists_seq (P : Par) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (y₀ : ℝ)
    (hy : P.L ≤ Real.log |y₀|) :
    ∃ S : ℕ → St, (S 0).y 0 = y₀ ∧ (∀ n, Inv P h n (S n)) ∧
      ∀ n, ∀ j ≤ n + 1, (S (n + 1)).y j = (S n).y j := by
  obtain ⟨s₀, hs₀, hy₀⟩ := base P h y₀ hy
  have hnext : ∀ (n : ℕ) (s : {s : St // Inv P h n s}),
      ∃ s' : {s : St // Inv P h (n + 1) s}, ∀ j ≤ n + 1, s'.1.y j = s.1.y j := fun n s ↦ by
    obtain ⟨s', h1, h2⟩ := step P h n s.1 s.2
    exact ⟨⟨s', h1⟩, h2⟩
  choose nxt hnxt using hnext
  let seq : (n : ℕ) → {s : St // Inv P h n s} := fun n ↦
    Nat.rec ⟨s₀, hs₀⟩ (fun n s ↦ nxt n s) n
  refine ⟨fun n ↦ (seq n).1, hy₀, fun n ↦ (seq n).2, fun n j hj ↦ ?_⟩
  exact hnxt n (seq n) j hj

/-- The outputs of the adversary's states agree with a single sequence. -/
private lemma exists_outputs {S : ℕ → St}
    (hS : ∀ n, ∀ j ≤ n + 1, (S (n + 1)).y j = (S n).y j) :
    ∀ n, ∀ j ≤ n + 1, (S n).y j = (S j).y j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rfl
    · exact (hS 0 1 le_rfl).symm
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 2) with hlt | hge
    · rw [hS n j (by omega)]; exact ih j (by omega)
    · obtain rfl : j = n + 2 := by omega
      exact (hS (n + 1) (n + 2) le_rfl).symm

/-- The adversary's outputs: the parameter in the box, the noise and the unbounded output. -/
private lemma exists_adversary (P : Par) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (y₀ : ℝ)
    (hy : P.L ≤ Real.log |y₀|) :
    ∃ θ ∈ Icc P.θ₁ P.θ₂, ∃ g ∈ Icc P.b₁ P.b₂, ∃ w : ℕ → ℝ, (∀ t, |w t| ≤ P.η) ∧
      ¬ BddAbove (Set.range fun t ↦ |DiscreteTime.closedLoop
        (fun t y u ↦ θ * |y| ^ P.β + g * u + w (t + 1)) h y₀ t|) := by
  classical
  obtain ⟨S, hS0, hinv, hhist⟩ := exists_seq P h y₀ hy
  have hout := exists_outputs hhist
  set Y : ℕ → ℝ := fun j ↦ (S j).y j with hYdef
  have hbig : ∀ j, P.B ≤ Real.log |Y j| := fun j ↦ (hinv j).big j (by omega)
  have hgrow : ∀ j, 2 * Real.log |Y j| ≤ Real.log |Y (j + 1)| := fun j ↦ by
    have := (hinv j).grow j le_rfl
    rwa [hout j (j + 1) le_rfl] at this
  -- residuals computed from the state or from the limit sequence agree
  have hres : ∀ n u, u ≤ n → ∀ a b, res P h (S n).y u a b = res P h Y u a b := by
    intro n u hu a b
    have hU : (fun j : Fin (u + 1) ↦ (S n).y j) = fun j : Fin (u + 1) ↦ Y j :=
      funext fun j ↦ hout n j (by have := j.2; omega)
    unfold res Fn Uc
    rw [hout n (u + 1) (by omega), hout n u (by omega), hU]
  -- the consistent parameter sets
  set D : ℕ → Set (ℝ × ℝ) := fun n ↦
    (Icc P.θ₁ P.θ₂ ×ˢ Icc P.b₁ P.b₂) ∩ ⋂ (u : ℕ) (_ : u ≤ n), {p | |res P h Y u p.1 p.2| ≤ P.η}
    with hD
  have hDclosed : ∀ n, IsClosed (D n) := fun n ↦ by
    refine (isClosed_Icc.prod isClosed_Icc).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦ ?_)
    refine isClosed_le ?_ continuous_const
    unfold res
    fun_prop
  have hDanti : ∀ n, D (n + 1) ⊆ D n := fun n p hp ↦ by
    exact ⟨hp.1, Set.mem_iInter₂.2 fun u hu ↦ Set.mem_iInter₂.1 hp.2 u (by omega)⟩
  have hDne : ∀ n, (D n).Nonempty := fun n ↦ by
    have hI := hinv n
    have h1 : (0 : ℝ) ≤ |kap P h (S n).y n| * (S n).G := by have := hI.G_pos; positivity
    have h2 : (0 : ℝ) ≤ 2 * P.ν / 16 ^ n := by have := P.ν_pos; positivity
    refine ⟨((S n).θ, (S n).g), ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩⟩
    · linarith [hI.room_lo]
    · linarith [hI.room_hi]
    · linarith [hI.g_lo, hI.G_pos]
    · linarith [hI.g_hi, hI.G_pos]
    · refine Set.mem_iInter₂.2 fun u hu ↦ ?_
      show |res P h Y u (S n).θ (S n).g| ≤ P.η
      have := hI.W u hu
      rw [hres n u hu] at this
      have h3 : 0 ≤ |kap P h (S n).y n - kap P h (S n).y u| * Fn P (S n).y u * (S n).G := by
        have := hI.G_pos
        have : 0 ≤ Fn P (S n).y u := by
          refine (Real.rpow_nonneg (abs_nonneg _) _)
        positivity
      have h4 : 3 * P.η / 4 * (1 - 1 / 3 ^ (n - u)) ≤ 3 * P.η / 4 := by
        have := P.hη
        have : (0 : ℝ) ≤ 1 / 3 ^ (n - u) := by positivity
        nlinarith
      linarith [P.hη]
  have hD0 : IsCompact (D 0) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hDclosed 0) Set.inter_subset_left
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hDanti hDne
    hD0 hDclosed
  rw [mem_iInter] at hp
  have hpbox := (hp 0).1
  have hpres : ∀ u, |res P h Y u p.1 p.2| ≤ P.η := fun u ↦
    Set.mem_iInter₂.1 (hp u).2 u le_rfl
  set w : ℕ → ℝ := fun n ↦ if n = 0 then 0 else res P h Y (n - 1) p.1 p.2 with hw
  have hwsucc : ∀ u, w (u + 1) = res P h Y u p.1 p.2 := fun u ↦ by simp [hw]
  have hwb : ∀ t, |w t| ≤ P.η := by
    intro t
    rcases t with _ | t
    · simp [hw, P.hη.le]
    · rw [hwsucc]; exact hpres t
  have hloop : (fun t ↦ DiscreteTime.closedLoop
      (fun t y u ↦ p.1 * |y| ^ P.β + p.2 * u + w (t + 1)) h y₀ t) = Y := by
    symm
    refine DiscreteTime.eq_closedLoop_iff.2 ⟨?_, fun k _ ↦ ?_⟩
    · exact hS0
    · show Y (k + 1) = p.1 * |Y k| ^ P.β + p.2 * h k (fun i : Fin (k + 1) ↦ Y i) + w (k + 1)
      rw [hwsucc]
      unfold res Fn Uc
      ring
  refine ⟨p.1, hpbox.1, p.2, hpbox.2, w, hwb, ?_⟩
  -- unbounded
  have hlin : ∀ j : ℕ, ((j : ℝ) + 1) * P.B ≤ Real.log |Y j| := by
    intro j
    induction j with
    | zero => simpa using hbig 0
    | succ j ih =>
      have := hgrow j
      have := hbig j
      push_cast
      nlinarith [P.B_pos]
  rintro ⟨M, hM⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (M / P.B)
  have hcl := congrFun hloop j
  have hb := hM ⟨j, rfl⟩
  have hb' : |Y j| ≤ M := by rw [← hcl]; exact hb
  have hpos : 0 < |Y j| := by
    have := one_lt_abs (lt_of_lt_of_le P.B_pos (hbig j)); linarith
  have h1 : Real.log |Y j| ≤ Real.log M := Real.log_le_log hpos hb'
  have h2 : M < (j : ℝ) * P.B := by rw [div_lt_iff₀ P.B_pos] at hj; exact hj
  have hMpos : 0 < M := lt_of_lt_of_le hpos hb'
  have h3 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hMpos).trans (by linarith)
  nlinarith [hlin j, P.B_pos]

end DiscreteTime.AdaptiveNonlinear

@[expose] public section

namespace DiscreteTime.AdaptiveNonlinear

/-- **No causal feedback law keeps the output bounded when the input gain is unknown and
`β ≥ 3`.** For the scalar plant `y (t + 1) = θ |y t| ^ β + g u t + w (t + 1)` with the parameter
`θ ∈ [θ₁, θ₂]`, the input gain `g ∈ [b₁, b₂]` with `0 < b₁ < b₂`, and noise bounded by `η > 0`,
there is a threshold `Y`, independent of the feedback law, such that for every causal law and every
initial output with `|y₀| ≥ Y` some `θ`, some `g` and some noise make the output unbounded.

The quantifiers are those of `exists_unbounded_of_four_le`, where the gain is known and the
threshold is `4`; with the gain unknown the threshold drops to `3`. This matches the threshold
`3` that Li and Guo (*Automatica* 46 (2010) 999–1007) report for an unknown input gain, which we
have only read second-hand; the proof here is our own. -/
theorem exists_unbounded_of_three_le_of_unknown_gain {β : ℝ} (hβ : 3 ≤ β)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₂) {η : ℝ} (hη : 0 < η) :
    ∃ Y : ℝ, ∀ h : DiscreteTime.FeedbackLaw ℝ ℝ, ∀ y₀ : ℝ, Y ≤ |y₀| →
      ∃ θ ∈ Set.Icc θ₁ θ₂, ∃ g ∈ Set.Icc b₁ b₂, ∃ w : ℕ → ℝ, (∀ t, |w t| ≤ η) ∧
        ¬ BddAbove (Set.range fun t ↦
          |DiscreteTime.closedLoop (fun t y u ↦ θ * |y| ^ β + g * u + w (t + 1)) h y₀ t|) := by
  set P : Par := ⟨β, η, θ₁, θ₂, b₁, b₂, hβ, hη, hθ, hb₁, hb⟩ with hP
  refine ⟨Real.exp P.L, fun h y₀ hy ↦ ?_⟩
  have hlog : P.L ≤ Real.log |y₀| := by
    have := Real.log_le_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  exact exists_adversary P h y₀ hlog

/-- The hypotheses of the theorem are consistent: for instance `β = 3`, `θ ∈ [0, 1]`,
`g ∈ [1, 2]` and `η = 1`, and also the boundary case `β = 3`. -/
example : ∃ Y : ℝ, ∀ h : DiscreteTime.FeedbackLaw ℝ ℝ, ∀ y₀ : ℝ, Y ≤ |y₀| →
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∃ g ∈ Set.Icc (1 : ℝ) 2, ∃ w : ℕ → ℝ, (∀ t, |w t| ≤ 1) ∧
      ¬ BddAbove (Set.range fun t ↦
        |DiscreteTime.closedLoop (fun t y u ↦ θ * |y| ^ (3 : ℝ) + g * u + w (t + 1)) h y₀ t|) :=
  exists_unbounded_of_three_le_of_unknown_gain (le_refl _) zero_lt_one zero_lt_one one_lt_two
    zero_lt_one

end DiscreteTime.AdaptiveNonlinear
