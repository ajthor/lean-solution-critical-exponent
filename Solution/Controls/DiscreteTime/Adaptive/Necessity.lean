module

public import Solution.Controls.DiscreteTime.Adaptive.AffineSplit
public import Solution.Controls.DiscreteTime.Adaptive.ClosedLoop
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Necessity of growth rate below four for robust stabilization

Li and Xie show that for the scalar plant `y (t + 1) = θ * f (y t) + u t + w (t + 1)` with
`|f x| ≥ a |x| ^ β` for large `|x|` and `β ≥ 4`, no causal feedback law keeps the output
bounded against every `θ ∈ [θ₁, θ₂]` and every noise bounded by `η > 0`. This file builds the
adversary: along the closed loop it keeps a shrinking interval of parameters that are
indistinguishable from the data seen so far, and produces outputs that grow without bound.

## Main results

* `DiscreteTime.AdaptiveNonlinear.exists_unbounded_of_four_le`: the strong form, with a threshold
  on the initial output that does not depend on the feedback law.
* `DiscreteTime.AdaptiveNonlinear.not_robustlyStabilizes_of_four_le`: Li–Xie Theorem 2.3.

## References

* L. Li and L.-L. Xie, *On robust stability of discrete-time adaptive nonlinear control*,
  *Systems & Control Letters* 55 (2006) 452–458 (theorem numbers as in the revised preprint of
  September 2005), Theorem 2.1 (necessity) and Theorem 2.3.
-/

@[expose] public section

open Set

namespace DiscreteTime.AdaptiveNonlinear

/-- Adversary state: the outputs so far (`y`), the interval `[p, q]` of parameters consistent
with the data, and the logarithm `g` of the previous output size of `f`. -/
private structure St where
  y : ℕ → ℝ
  p : ℝ
  q : ℝ
  g : ℝ

section Step

variable (f : ℝ → ℝ) (h : DiscreteTime.FeedbackLaw ℝ ℝ) (θ₁ θ₂ η a M : ℝ)

/-- The margin that makes the doubling recursion start. -/
private noncomputable abbrev cK : ℝ := max 0 (-(Real.log a + 4 * Real.log (η / 4)))

/-- The size from which the recursion runs. -/
private noncomputable abbrev zStart : ℝ :=
  max (max (2 * Real.log (4 * M / η)) (2 * Real.log 4)) 1

/-- The invariant of the adversary at time `t`. -/
private structure Inv (t : ℕ) (s : St) : Prop where
  pq : s.p ≤ s.q
  lo : θ₁ ≤ s.p
  hi : s.q ≤ θ₂
  width : η ≤ (s.q - s.p) * Real.exp s.g
  big : M ≤ |s.y t|
  z1 : 2 * s.g + cK η a ≤ Real.log |f (s.y t)|
  z2 : zStart η M ≤ Real.log |f (s.y t)|
  cons : ∀ θ ∈ Icc s.p s.q, ∀ i < t,
    |s.y (i + 1) - θ * f (s.y i) - h i (fun j : Fin (i + 1) ↦ s.y j)| ≤ η

/-- What one step keeps from the previous state. -/
private structure Rel (t : ℕ) (s s' : St) : Prop where
  hist : ∀ i ≤ t, s'.y i = s.y i
  p_le : s.p ≤ s'.p
  q_le : s'.q ≤ s.q
  g_eq : s'.g = Real.log |f (s.y t)|
  grow : η / 4 * Real.exp (Real.log |f (s.y t)| - s.g) ≤ |s'.y (t + 1)|

variable {f θ₁ θ₂ η a M} {h}

/-- One step of the adversary. From a state satisfying the invariant at time `t` it produces the
next output `y (t + 1)` and a smaller interval of parameters for which the invariant holds at
time `t + 1`. The hypothesis `hA4` is the lower growth bound for `f` with exponent `4`. -/
private lemma step (hη : 0 < η) (ha : 0 < a) (hM : 1 ≤ M)
    (hA4 : ∀ x : ℝ, M ≤ |x| → a * |x| ^ 4 ≤ |f x|) (t : ℕ) (s : St) (hs : Inv f h θ₁ θ₂ η a M t s) :
    ∃ s' : St, Inv f h θ₁ θ₂ η a M (t + 1) s' ∧ Rel f η t s s' := by
  set yt := s.y t with hyt
  set F := |f yt| with hF
  set z := Real.log F with hz
  set u := h t (fun j : Fin (t + 1) ↦ s.y j) with hu
  have hMpos : 0 < M := by linarith
  have hyt0 : 0 < |yt| := lt_of_lt_of_le hMpos hs.big
  have hFpos : 0 < F := lt_of_lt_of_le (mul_pos ha (pow_pos hyt0 4)) (hA4 yt hs.big)
  have hzF : Real.exp z = F := Real.exp_log hFpos
  have hKnn : 0 ≤ cK η a := by unfold cK; exact le_max_left (0 : ℝ) _
  have hzs := hs.z2
  unfold zStart at hzs
  have hzs1 := max_le_iff.1 hzs
  have hzs2 := max_le_iff.1 hzs1.1
  have hz0 : 1 ≤ z := hzs1.2
  have hzD : 2 * Real.log (4 * M / η) ≤ z := hzs2.1
  have hz4 : 2 * Real.log 4 ≤ z := hzs2.2
  have hgz : z - s.g ≥ (z + cK η a) / 2 := by linarith [hs.z1]
  -- the previous size of `f` is much smaller than the current one
  have hG4 : 4 * Real.exp s.g ≤ F := by
    rw [← hzF, ← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have hGpos : 0 < Real.exp s.g := Real.exp_pos _
  -- the interval of the previous step
  obtain ⟨p', q', hp', hq', hlen, hbig⟩ := exists_subinterval_le_abs_mul_add hs.pq (f yt) u
  set m := (p' + q') / 2 with hm
  set δ := η / F with hδ
  have hδpos : 0 < δ := by positivity
  have hwidth : η / (4 * Real.exp s.g) ≤ (s.q - s.p) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := hs.width
    nlinarith
  have hδle : δ ≤ q' - p' := by
    have h1 : η / F ≤ η / (4 * Real.exp s.g) :=
      div_le_div_of_nonneg_left hη.le (by positivity) hG4
    linarith
  have hmI : m ∈ Icc p' q' := by constructor <;> linarith
  -- the new output
  set y' := m * f yt + u with hy'
  have hy'big : η / 4 * Real.exp (z - s.g) ≤ |y'| := by
    have h1 := hbig m hmI
    have h2 : η / 4 * Real.exp (z - s.g) ≤ (s.q - s.p) * F / 4 := by
      rw [Real.exp_sub, hzF]
      have : η / 4 * (F / Real.exp s.g) = (η * F / Real.exp s.g) / 4 := by ring
      rw [this]
      have : η ≤ (s.q - s.p) * Real.exp s.g := hs.width
      have : η * F / Real.exp s.g ≤ (s.q - s.p) * F := by
        rw [div_le_iff₀ hGpos]; nlinarith
      linarith
    have h3 : (s.q - s.p) * F / 4 ≤ |y'| := by
      have : (s.q - s.p) * |f yt| / 4 ≤ |m * f yt + u| := h1
      exact this
    linarith
  have hM' : M ≤ |y'| := by
    refine le_trans ?_ hy'big
    have h1 : Real.exp (Real.log (4 * M / η)) ≤ Real.exp (z - s.g) := by
      apply Real.exp_le_exp.2
      linarith
    rw [Real.exp_log (by positivity)] at h1
    calc M = η / 4 * (4 * M / η) := by field_simp
      _ ≤ _ := by gcongr
  have hf' : a * |y'| ^ 4 ≤ |f y'| := hA4 y' hM'
  -- the logarithmic recursion
  have hlog : 4 * (z - s.g) + (Real.log a + 4 * Real.log (η / 4)) ≤ Real.log |f y'| := by
    have hy'pos : 0 < |y'| := by linarith
    have h1 : Real.log (a * |y'| ^ 4) ≤ Real.log |f y'| :=
      Real.log_le_log (by positivity) hf'
    rw [Real.log_mul ha.ne' (by positivity), Real.log_pow] at h1
    have h2 : Real.log (η / 4 * Real.exp (z - s.g)) ≤ Real.log |y'| :=
      Real.log_le_log (by positivity) hy'big
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    push_cast at h1
    linarith
  have hcK : -(Real.log a + 4 * Real.log (η / 4)) ≤ cK η a := by
    unfold cK; exact le_max_right (0 : ℝ) _
  refine ⟨⟨Function.update s.y (t + 1) y', m - δ / 2, m + δ / 2, z⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only; linarith
  · simp only; linarith [hs.lo]
  · simp only; linarith [hs.hi]
  · simp only
    have : m + δ / 2 - (m - δ / 2) = δ := by ring
    rw [this, hδ, hzF]
    field_simp
    exact le_rfl
  · simpa using hM'
  · simp only [Function.update_self]
    linarith
  · simp only [Function.update_self]
    linarith
  · intro θ hθ i hi
    dsimp only at hθ ⊢
    have hθ' : θ ∈ Icc s.p s.q := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hprefix : ∀ k ≤ t, ∀ j : Fin (k + 1),
        Function.update s.y (t + 1) y' j = s.y j := fun k hk j ↦
      Function.update_of_ne (by omega) _ _
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hit
    · have := hs.cons θ hθ' i hi'
      have e1 : Function.update s.y (t + 1) y' (i + 1) = s.y (i + 1) :=
        Function.update_of_ne (by omega) _ _
      have e2 : Function.update s.y (t + 1) y' i = s.y i :=
        Function.update_of_ne (by omega) _ _
      have e3 : (fun j : Fin (i + 1) ↦ Function.update s.y (t + 1) y' j) =
          fun j : Fin (i + 1) ↦ s.y j :=
        funext fun j ↦ Function.update_of_ne (by omega) _ _
      rw [e1, e2, e3]
      exact this
    · rw [hit]
      have e2 : Function.update s.y (t + 1) y' t = s.y t :=
        Function.update_of_ne (by omega) _ _
      have e3 : (fun j : Fin (t + 1) ↦ Function.update s.y (t + 1) y' j) =
          fun j : Fin (t + 1) ↦ s.y j :=
        funext fun j ↦ Function.update_of_ne (by omega) _ _
      rw [Function.update_self, e2, e3]
      have : y' - θ * f (s.y t) - h t (fun j : Fin (t + 1) ↦ s.y j) = (m - θ) * f yt := by
        rw [hy']; ring
      rw [this, abs_mul]
      have : |m - θ| ≤ δ / 2 := by
        rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
      calc |m - θ| * |f yt| ≤ δ / 2 * F := by gcongr
        _ ≤ η := by rw [hδ]; field_simp; linarith
  · intro i hi
    exact Function.update_of_ne (by omega) _ _
  · simp only; linarith
  · simp only; linarith
  · show z = Real.log |f (s.y t)|
    rfl
  · show η / 4 * Real.exp (Real.log |f (s.y t)| - s.g) ≤ |Function.update s.y (t + 1) y' (t + 1)|
    rw [Function.update_self]
    exact hy'big

end Step

/-- The lower growth bound with exponent `β ≥ 4` implies one with exponent `4` and a threshold
`M ≥ 1`. -/
private lemma exists_pow_four_le {f : ℝ → ℝ} {β : ℝ} (hβ : 4 ≤ β)
    (hf : (fun x : ℝ ↦ |x| ^ β) =O[Filter.cocompact ℝ] f) :
    ∃ a M : ℝ, 0 < a ∧ 1 ≤ M ∧ ∀ x : ℝ, M ≤ |x| → a * |x| ^ 4 ≤ |f x| := by
  obtain ⟨c, hc, hcb⟩ := hf.exists_pos
  have ev := hcb.bound
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at ev
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atBot.1 ev.1
  obtain ⟨b₂, hb₂⟩ := Filter.eventually_atTop.1 ev.2
  refine ⟨1 / c, max 1 (max (-b₁) b₂), by positivity, le_max_left _ _, fun x hx ↦ ?_⟩
  have h1 : 1 ≤ |x| := (le_max_left _ _).trans hx
  have hm1 : -b₁ ≤ max 1 (max (-b₁) b₂) := (le_max_left (-b₁) b₂).trans (le_max_right _ _)
  have hm2 : b₂ ≤ max 1 (max (-b₁) b₂) := (le_max_right (-b₁) b₂).trans (le_max_right _ _)
  have hbd : ‖|x| ^ β‖ ≤ c * ‖f x‖ := by
    rcases le_abs'.1 hx with h | h
    · exact hb₁ x (by linarith)
    · exact hb₂ x (by linarith)
  have h4 : |x| ^ 4 ≤ |x| ^ β := by
    have := Real.rpow_le_rpow_of_exponent_le h1 hβ
    simpa using this
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs] at hbd
  calc 1 / c * |x| ^ 4 ≤ 1 / c * (c * |f x|) := by gcongr; linarith
    _ = |f x| := by field_simp

/-- **Li and Xie, Theorem 2.3** (strong form). If `|f x| ≥ a |x| ^ β` for large `|x|` and `β ≥ 4`,
there is a threshold `Y`, independent of the feedback law, such that for every causal law and every
initial output with `|y₀| ≥ Y` some parameter `θ ∈ [θ₁, θ₂]` and some noise bounded by `η > 0`
make the output of the closed loop unbounded. -/
theorem exists_unbounded_of_four_le {f : ℝ → ℝ} {β : ℝ} (hβ : 4 ≤ β)
    (hf : (fun x : ℝ ↦ |x| ^ β) =O[Filter.cocompact ℝ] f)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) {η : ℝ} (hη : 0 < η) :
    ∃ Y : ℝ, ∀ h : DiscreteTime.FeedbackLaw ℝ ℝ, ∀ y₀ : ℝ, Y ≤ |y₀| →
      ∃ θ ∈ Set.Icc θ₁ θ₂, ∃ w : ℕ → ℝ, (∀ t, |w t| ≤ η) ∧
        ¬ BddAbove (Set.range fun t ↦
          |DiscreteTime.closedLoop (fun t y u ↦ θ * f y + u + w (t + 1)) h y₀ t|) := by
  obtain ⟨a, M, ha, hM, hA4⟩ := exists_pow_four_le hβ hf
  set g₀ := Real.log (η / (θ₂ - θ₁)) with hg₀
  set T := max (2 * g₀ + cK η a) (zStart η M) with hT
  refine ⟨max M (Real.exp ((T - Real.log a) / 4)), fun h y₀ hy₀ ↦ ?_⟩
  have hyM : M ≤ |y₀| := (le_max_left _ _).trans hy₀
  have hyM0 : 0 < |y₀| := lt_of_lt_of_le (by linarith) hyM
  have hzy : T ≤ Real.log |f y₀| := by
    have h1 : (T - Real.log a) / 4 ≤ Real.log |y₀| := by
      rw [← Real.log_exp ((T - Real.log a) / 4)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hy₀)
    have h2 : Real.log (a * |y₀| ^ 4) ≤ Real.log |f y₀| :=
      Real.log_le_log (by positivity) (hA4 y₀ hyM)
    rw [Real.log_mul ha.ne' (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have hΔ : 0 < θ₂ - θ₁ := by linarith
  -- the initial state
  let s₀ : St := ⟨Function.update (fun _ ↦ 0) 0 y₀, θ₁, θ₂, g₀⟩
  have hs₀ : Inv f h θ₁ θ₂ η a M 0 s₀ := by
    refine ⟨le_of_lt hθ, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show η ≤ (θ₂ - θ₁) * Real.exp g₀
      rw [hg₀, Real.exp_log (by positivity)]
      field_simp
      exact le_rfl
    · simpa [s₀] using hyM
    · show 2 * g₀ + cK η a ≤ Real.log |f (Function.update (fun _ ↦ (0 : ℝ)) 0 y₀ 0)|
      rw [Function.update_self]
      exact (le_max_left _ _).trans hzy
    · show zStart η M ≤ Real.log |f (Function.update (fun _ ↦ (0 : ℝ)) 0 y₀ 0)|
      rw [Function.update_self]
      exact (le_max_right _ _).trans hzy
    · intro θ _ i hi
      omega
  -- the sequence of adversary states
  have hnext : ∀ (t : ℕ) (s : {s : St // Inv f h θ₁ θ₂ η a M t s}),
      ∃ s' : {s : St // Inv f h θ₁ θ₂ η a M (t + 1) s}, Rel f η t s.1 s'.1 := fun t s ↦ by
    obtain ⟨s', h1, h2⟩ := step hη ha hM hA4 t s.1 s.2
    exact ⟨⟨s', h1⟩, h2⟩
  choose nxt hnxt using hnext
  let seq : (t : ℕ) → {s : St // Inv f h θ₁ θ₂ η a M t s} := fun t ↦
    Nat.rec ⟨s₀, hs₀⟩ (fun t s ↦ nxt t s) t
  have hseq : ∀ t, seq (t + 1) = nxt t (seq t) := fun t ↦ rfl
  have hrel : ∀ t, Rel f η t (seq t).1 (seq (t + 1)).1 := fun t ↦ by
    rw [hseq]; exact hnxt t (seq t)
  set S : ℕ → St := fun t ↦ (seq t).1 with hS
  set Y : ℕ → ℝ := fun t ↦ (S t).y t with hY
  have hinv : ∀ t, Inv f h θ₁ θ₂ η a M t (S t) := fun t ↦ (seq t).2
  have hhist : ∀ t i, i ≤ t → (S t).y i = Y i := by
    intro t
    induction t with
    | zero => intro i hi; obtain rfl : i = 0 := by omega
              rfl
    | succ t ih =>
      intro i hi
      rcases Nat.lt_or_ge i (t + 1) with hlt | hge
      · rw [(hrel t).hist i (by omega), ih i (by omega)]
      · obtain rfl : i = t + 1 := by omega
        rfl
  -- a parameter consistent with all the data
  obtain ⟨θs, hθs⟩ : (⋂ t, Icc (S t).p (S t).q).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun t ↦ Icc (S t).p (S t).q) (fun t ↦ ?_) (fun t ↦ ?_) isCompact_Icc (fun t ↦ isClosed_Icc)
    · exact Icc_subset_Icc (hrel t).p_le (hrel t).q_le
    · exact nonempty_Icc.2 (hinv t).pq
  rw [mem_iInter] at hθs
  let w : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    Y n - θs * f (Y (n - 1)) - h (n - 1) (fun j : Fin (n - 1 + 1) ↦ Y j)
  have hw : ∀ t, w (t + 1) =
      Y (t + 1) - θs * f (Y t) - h t (fun j : Fin (t + 1) ↦ Y j) := fun t ↦ by
    simp [w]
  have hwb : ∀ t, |w t| ≤ η := by
    intro t
    rcases t with _ | t
    · simp [w, hη.le]
    · rw [hw]
      have := (hinv (t + 1)).cons θs (hθs (t + 1)) t (Nat.lt_succ_self t)
      have e1 : (S (t + 1)).y (t + 1) = Y (t + 1) := rfl
      have e2 : (S (t + 1)).y t = Y t := hhist (t + 1) t (by omega)
      have e3 : (fun j : Fin (t + 1) ↦ (S (t + 1)).y j) = fun j : Fin (t + 1) ↦ Y j :=
        funext fun j ↦ hhist (t + 1) j (by omega)
      rwa [e1, e2, e3] at this
  have hloop : (fun t ↦ DiscreteTime.closedLoop (fun t y u ↦ θs * f y + u + w (t + 1)) h y₀ t) =
      Y := by
    symm
    refine DiscreteTime.eq_closedLoop_iff.2 ⟨?_, fun k _ ↦ ?_⟩
    · show (S 0).y 0 = y₀
      simp [S, seq, s₀]
    · show Y (k + 1) = θs * f (Y k) + h k (fun i : Fin (k + 1) ↦ Y i) + w (k + 1)
      rw [hw]; ring
  refine ⟨θs, ⟨(hinv 0).lo.trans (hθs 0).1, (hθs 0).2.trans (hinv 0).hi⟩, w, hwb, ?_⟩
  -- the output grows without bound
  have hz : ∀ t : ℕ, (t : ℝ) + 1 ≤ Real.log |f (Y t)| := by
    intro t
    induction t with
    | zero => simpa using (le_max_right _ _).trans (hinv 0).z2
    | succ t ih =>
      have h1 := (hinv (t + 1)).z1
      have h2 := (hrel t).g_eq
      have h4 : (0 : ℝ) ≤ cK η a := le_max_left (0 : ℝ) _
      push_cast
      have h5 : (S (t + 1)).g = Real.log |f (Y t)| := h2
      show (t : ℝ) + 1 + 1 ≤ Real.log |f ((S (t + 1)).y (t + 1))|
      linarith
  have hgrow : ∀ t : ℕ, η / 4 * (((t : ℝ) + 1) / 2) ≤ |Y (t + 1)| := by
    intro t
    have h1 := (hrel t).grow
    have h2 := (hinv t).z1
    have h3 := hz t
    have h4 : (0 : ℝ) ≤ cK η a := le_max_left (0 : ℝ) _
    have h5 : ((t : ℝ) + 1) / 2 ≤ Real.exp (Real.log |f (Y t)| - (S t).g) := by
      have := Real.add_one_le_exp (((t : ℝ) + 1) / 2)
      have h6 : ((t : ℝ) + 1) / 2 ≤ Real.log |f (Y t)| - (S t).g := by
        have : Real.log |f (Y t)| = Real.log |f ((S t).y t)| := rfl
        linarith
      have := Real.exp_le_exp.2 h6
      linarith [Real.add_one_le_exp (((t : ℝ) + 1) / 2)]
    have h7 : η / 4 * (((t : ℝ) + 1) / 2) ≤
        η / 4 * Real.exp (Real.log |f (S t |>.y t)| - (S t).g) := by
      gcongr
    exact h7.trans h1
  rintro ⟨B, hB⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (8 * B / η)
  have hlt : η / 4 * (((t : ℝ) + 1) / 2) > B := by
    have : 8 * B / η < t := ht
    rw [div_lt_iff₀ hη] at this
    nlinarith
  have hcl := congrFun hloop (t + 1)
  have hb := hB ⟨t + 1, rfl⟩
  have hb' : |Y (t + 1)| ≤ B := by rw [← hcl]; exact hb
  linarith [hgrow t]

/-- **Li and Xie, Theorem 2.3.** If `|f x| ≥ a |x| ^ β` for large `|x|` and `β ≥ 4`, no causal
feedback law robustly stabilizes the scalar plant for the parameters `[θ₁, θ₂]`, `θ₁ < θ₂`, and the
noise bound `η > 0`. -/
theorem not_robustlyStabilizes_of_four_le {f : ℝ → ℝ} {β : ℝ} (hβ : 4 ≤ β)
    (hf : (fun x : ℝ ↦ |x| ^ β) =O[Filter.cocompact ℝ] f)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) {η : ℝ} (hη : 0 < η) (h : DiscreteTime.FeedbackLaw ℝ ℝ) :
    ¬ RobustlyStabilizes h f (Set.Icc θ₁ θ₂) η := by
  obtain ⟨Y, hY⟩ := exists_unbounded_of_four_le hβ hf hθ hη
  intro hrs
  obtain ⟨θ, hθI, w, hw, hunb⟩ := hY h |Y| ((le_abs_self Y).trans (le_abs_self _))
  exact hunb (hrs |Y| θ hθI w hw)

/-- The pure power `f x = |x| ^ β` with `β ≥ 4` satisfies the lower growth bound, so no causal law
robustly stabilizes it. -/
theorem not_robustlyStabilizes_pow {β : ℝ} (hβ : 4 ≤ β) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) {η : ℝ}
    (hη : 0 < η) (h : DiscreteTime.FeedbackLaw ℝ ℝ) :
    ¬ RobustlyStabilizes h (fun x : ℝ ↦ |x| ^ β) (Set.Icc θ₁ θ₂) η :=
  not_robustlyStabilizes_of_four_le hβ (Asymptotics.isBigO_refl _ _) hθ hη h

end DiscreteTime.AdaptiveNonlinear
