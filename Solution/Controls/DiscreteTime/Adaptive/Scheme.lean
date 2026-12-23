module

public import Solution.Controls.DiscreteTime.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.Filter.IsBounded
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Certainty-equivalence adaptive control (Problem 6.8 of Blondel and Megretski)

The plant is `y (t + 1) = θᵀ φ (x t) + b u t + v (t + 1)`, where `x t = (y t, …, y (t - n))`
collects the recent outputs, `θ ∈ ℝᵈ` and `b ∈ ℝ` are unknown, and `v` is a bounded disturbance. A
certainty-equivalence controller keeps estimates `θ_t, b_t` and a matrix `P_t`, applies
`u t = -b_t⁻¹ θ_tᵀ φ (x t)` (eq. (4) of the book), and updates the estimates by a scheme
`(Ω_θ, Ω_P, Ω_α)` (eqs. (5)–(7)).

The closed loop of plant and controller is a difference equation without input on the joint state
(recent outputs, estimates, `P`), so `DiscreteTime.ceState` is `DiscreteTime.solution` for that
equation. It is not a causal output feedback in the sense of `DiscreteTime.closedLoop`, because the
controller carries its own state.

Problem 6.8 is not solved here: no adaptation algorithm is given for the entry's system, in which
the gain `b` is unknown, and the critical exponent is not evaluated; see `reports/claims/6.8.md`.

## Main definitions

* `DiscreteTime.AdaptiveNonlinear.EstimatorScheme d`: an estimator update scheme.
* `DiscreteTime.AdaptiveNonlinear.CEState d n`: the joint state of plant and controller.
* `DiscreteTime.AdaptiveNonlinear.ceStep`, `DiscreteTime.AdaptiveNonlinear.ceState`: one step, and
  the state sequence, of the closed loop.
* `DiscreteTime.AdaptiveNonlinear.StabilizesGlobally E φ η Pcl`: the book's definition of a globally
  stabilizing scheme.
-/

@[expose] public section

open Filter Matrix

namespace DiscreteTime.AdaptiveNonlinear

/-- The triple `(Ω_θ, Ω_P, Ω_α)` of eqs. (5)–(7), for `d` parameters in `θ` plus the gain `b`.
Difference from the book: `Ω_θ` also receives the previous estimate `θ̄_{t-1}`, without which the
prediction error `y_t - θ̄ᵀϕ̄` of gradient and LS cannot be written. The book also requires
`P_t > 0` for every `t`; nothing here constrains `Ω_P`, so the class of schemes is larger than the
book's. Negative results over all schemes are therefore stronger than the book's, and a positive
result for a particular scheme has to check `P_t > 0` for it. -/
structure EstimatorScheme (d : ℕ) where
  /-- The estimate update direction `Ω_θ (P, y, ϕ̄, θ̄)` of eq. (5). -/
  Ωθ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
    (Fin (d + 1) → ℝ)
  /-- The decrement `Ω_P (P, ϕ̄, α)` of `P` in eq. (6). -/
  ΩP : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → (Fin (d + 1) → ℝ) → ℝ →
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  /-- The step size `Ω_α (y, φ)` of eq. (7). -/
  Ωα : ℝ → (Fin d → ℝ) → ℝ
  /-- The step size is nonnegative. -/
  Ωα_nonneg : ∀ y φ, 0 ≤ Ωα y φ

/-- Controller state at time `t`: `x = (y_t, …, y_{t-n})` (`N = n+1`), estimates `θ_t, b_t`,
and `P_t`. -/
structure CEState (d n : ℕ) where
  /-- The recent outputs `(y_t, …, y_{t-n})`. -/
  x : Fin (n + 1) → ℝ
  /-- The estimate of `θ`. -/
  θ : Fin d → ℝ
  /-- The estimate of the gain `b`. -/
  b : ℝ
  /-- The matrix `P_t`. -/
  P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ

/-- Eq. (4): `u_t = -b_t⁻¹ θ_tᵀ φ(x_t)`; Lean's `0⁻¹ = 0` gives `u_t = 0` when `b_t = 0`. -/
noncomputable def CEState.control {d n : ℕ} (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (s : CEState d n) : ℝ :=
  -(s.b⁻¹ * (s.θ ⬝ᵥ φ s.x))

/-- One step of plant (1) with true parameters `(θ, b)` and disturbance `v`, followed by
updates (5)–(7). -/
noncomputable def ceStep {d n : ℕ} (E : EstimatorScheme d) (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (t : ℕ) (s : CEState d n) : CEState d n :=
  let u := s.control φ
  let y := θ ⬝ᵥ φ s.x + b * u + v (t + 1)
  let ϕ : Fin (d + 1) → ℝ := Fin.snoc (φ s.x) u
  let α := E.Ωα y (φ s.x)
  let P' := s.P - E.ΩP s.P ϕ α
  let θ' : Fin (d + 1) → ℝ := Fin.snoc s.θ s.b + α • E.Ωθ P' y ϕ (Fin.snoc s.θ s.b)
  { x := Fin.cons y (Fin.init s.x), θ := Fin.init θ', b := θ' (Fin.last d), P := P' }

/-- The closed-loop controller state sequence, from initial state `s₀`. -/
noncomputable def ceState {d n : ℕ} (E : EstimatorScheme d) (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (s₀ : CEState d n) : ℕ → CEState d n :=
  DiscreteTime.solution (fun t s (_ : Unit) => ceStep E φ θ b v t s) (fun _ => ()) s₀

/-- The book's Definition for a given scheme `E`: for every initial `x₀`, `θ̄₀` there is a
`P₀ > 0` (chosen before the unknown plant) such that for every plant `(θ, b) ∈ Pcl` and every
disturbance with `|v t| ≤ η`, `limsup |y_t| < ∞`. The book leaves the unknown plant `(θ, b)`
implicit; a per-plant reading (`P₀` and the scheme chosen after `(θ, b)`) would be trivial, since
the scheme could then be the certainty-equivalence law with the true parameters. Reading: "given
sequence of disturbances" = every one; `α₀` never enters the recursion, so it is omitted. The
book's class is `Pcl = univ ×ˢ {b | b ≠ 0}`. -/
def StabilizesGlobally {d n : ℕ} (E : EstimatorScheme d)
    (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ) (η : ℝ) (Pcl : Set ((Fin d → ℝ) × ℝ)) : Prop :=
  ∀ (x₀ : Fin (n + 1) → ℝ) (θ₀ : Fin d → ℝ) (b₀ : ℝ),
    ∃ P₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, P₀.PosDef ∧
      ∀ p ∈ Pcl, ∀ v : ℕ → ℝ, (∀ t, |v t| ≤ η) →
        IsBoundedUnder (· ≤ ·) atTop
          (fun t => |(ceState E φ p.1 p.2 v ⟨x₀, θ₀, b₀, P₀⟩ t).x 0|)

/-- Stabilizing a larger plant class implies stabilizing a smaller one. -/
theorem StabilizesGlobally.mono {d n : ℕ} {E : EstimatorScheme d}
    {φ : (Fin (n + 1) → ℝ) → Fin d → ℝ} {η : ℝ} {Pcl Pcl' : Set ((Fin d → ℝ) × ℝ)}
    (h : Pcl ⊆ Pcl') (hs : StabilizesGlobally E φ η Pcl') : StabilizesGlobally E φ η Pcl :=
  fun x₀ θ₀ b₀ ↦ (hs x₀ θ₀ b₀).imp fun _ hP ↦ ⟨hP.1, fun p hp ↦ hP.2 p (h hp)⟩

/-- The newest output after a step is the plant equation `θᵀ φ (x t) + b u t + v (t + 1)`. -/
@[simp]
lemma ceStep_x_zero {d n : ℕ} (E : EstimatorScheme d) (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (t : ℕ) (s : CEState d n) :
    (ceStep E φ θ b v t s).x 0 = θ ⬝ᵥ φ s.x + b * s.control φ + v (t + 1) := rfl

/-! ### The closed loop satisfies the book's recursion

The following lemmas restate one step of `ceState` as eqs. (1), (4)–(7) of the book, written in
terms of the states at times `t` and `t + 1` only. With `s = ceState E φ θ b v s₀`, `y_{t+1}` is
`(s (t + 1)).x 0`, `u_t = (s t).control φ`, the regressor is `ϕ̄_t = (φ (x_t), u_t)`, and the joint
estimate is `(θ̄_t, b̄_t)`. -/

/-- Eq. (1) with the shift register: the newest output is
`y_{t+1} = θᵀ φ (x_t) + b u_t + v_{t+1}`, and the older outputs move down by one place. -/
theorem ceState_succ_x {d n : ℕ} (E : EstimatorScheme d) (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (s₀ : CEState d n) (t : ℕ) :
    (ceState E φ θ b v s₀ (t + 1)).x =
      Fin.cons (θ ⬝ᵥ φ (ceState E φ θ b v s₀ t).x + b * (ceState E φ θ b v s₀ t).control φ +
        v (t + 1)) (Fin.init (ceState E φ θ b v s₀ t).x) := by
  rw [ceState, solution_succ]
  rfl

/-- Eqs. (6)–(7): `P_{t+1} = P_t - Ω_P (P_t, ϕ̄_t, α_{t+1})` with the step size
`α_{t+1} = Ω_α (y_{t+1}, φ (x_t))`. -/
theorem ceState_succ_P {d n : ℕ} (E : EstimatorScheme d) (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (s₀ : CEState d n) (t : ℕ) :
    (ceState E φ θ b v s₀ (t + 1)).P =
      (ceState E φ θ b v s₀ t).P - E.ΩP (ceState E φ θ b v s₀ t).P
        (Fin.snoc (φ (ceState E φ θ b v s₀ t).x) ((ceState E φ θ b v s₀ t).control φ))
        (E.Ωα ((ceState E φ θ b v s₀ (t + 1)).x 0) (φ (ceState E φ θ b v s₀ t).x)) := by
  rw [ceState, solution_succ]
  rfl

/-- Eq. (5): the joint estimate moves by
`(θ̄_{t+1}, b̄_{t+1}) = (θ̄_t, b̄_t) + α_{t+1} Ω_θ (P_{t+1}, y_{t+1}, ϕ̄_t, (θ̄_t, b̄_t))`, with
`α_{t+1} = Ω_α (y_{t+1}, φ (x_t))`. The control is eq. (4) by `CEState.control`. -/
theorem ceState_succ_estimate {d n : ℕ} (E : EstimatorScheme d)
    (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ) (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (s₀ : CEState d n)
    (t : ℕ) :
    Fin.snoc (ceState E φ θ b v s₀ (t + 1)).θ (ceState E φ θ b v s₀ (t + 1)).b =
      Fin.snoc (ceState E φ θ b v s₀ t).θ (ceState E φ θ b v s₀ t).b +
        E.Ωα ((ceState E φ θ b v s₀ (t + 1)).x 0) (φ (ceState E φ θ b v s₀ t).x) •
          E.Ωθ (ceState E φ θ b v s₀ (t + 1)).P ((ceState E φ θ b v s₀ (t + 1)).x 0)
            (Fin.snoc (φ (ceState E φ θ b v s₀ t).x) ((ceState E φ θ b v s₀ t).control φ))
            (Fin.snoc (ceState E φ θ b v s₀ t).θ (ceState E φ θ b v s₀ t).b) := by
  rw [ceState, solution_succ]
  simp only [ceStep]
  exact Fin.snoc_init_self _

/-- The closed loop is time-invariant up to shifting the disturbance: running it `k + t` steps is
running it `k` steps and then `t` steps from the state reached, with the disturbance shifted by
`k`. -/
theorem ceState_add {d n : ℕ} (E : EstimatorScheme d) (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (s₀ : CEState d n) (k t : ℕ) :
    ceState E φ θ b v s₀ (k + t) =
      ceState E φ θ b (fun j ↦ v (j + k)) (ceState E φ θ b v s₀ k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← add_assoc, ceState, solution_succ, ← ceState, ih, ceState, solution_succ]
    simp only [ceStep]
    rw [show k + t + 1 = t + 1 + k by omega]

/-- The scheme that never updates: `Ω_θ = 0`, `Ω_P = 0`, `Ω_α = 0`. With it the controller keeps
`θ̄₀`, `b̄₀` and `P₀` forever: there is no learning. -/
def EstimatorScheme.frozen (d : ℕ) : EstimatorScheme d := ⟨0, 0, 0, fun _ _ ↦ le_rfl⟩

/-- Under the frozen scheme the estimates never move. -/
private lemma ceState_frozen_estimates {d n : ℕ} (φ : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (b : ℝ) (v : ℕ → ℝ) (s₀ : CEState d n) (t : ℕ) :
    (ceState (EstimatorScheme.frozen d) φ θ b v s₀ t).θ = s₀.θ ∧
      (ceState (EstimatorScheme.frozen d) φ θ b v s₀ t).b = s₀.b := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [ceState, solution_succ, ← ceState]
    simp only [ceStep, EstimatorScheme.frozen, Pi.zero_apply, zero_smul, add_zero,
      Fin.init_snoc, Fin.snoc_last]
    exact ih

private lemma abs_dotProduct_le {d : ℕ} (a w : Fin d → ℝ) {C : ℝ} (hw : ‖w‖ ≤ C) :
    |a ⬝ᵥ w| ≤ (∑ i, |a i|) * C := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ norm_le_pi_norm w i).trans hw)
    (abs_nonneg _)

/-- A holding example with unknown parameters: for a bounded regressor `φ` the frozen scheme
stabilizes globally, for every noise bound and every plant class. The control
`u t = -b̄₀⁻¹ θ̄₀ᵀ φ (x t)` and the term `θᵀ φ (x t)` are bounded, so the output is bounded. -/
theorem stabilizesGlobally_frozen_of_bounded {d n : ℕ} {φ : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hφ : ∃ C, ∀ x, ‖φ x‖ ≤ C) (η : ℝ) (Pcl : Set ((Fin d → ℝ) × ℝ)) :
    StabilizesGlobally (EstimatorScheme.frozen d) φ η Pcl := by
  obtain ⟨C, hC⟩ := hφ
  intro x₀ θ₀ b₀
  refine ⟨1, PosDef.one, fun p _ v hv ↦ ?_⟩
  refine ⟨max |x₀ 0| ((∑ i, |p.1 i|) * C + |p.2| * (|b₀⁻¹| * ((∑ i, |θ₀ i|) * C)) + η),
    eventually_map.2 (Eventually.of_forall fun t ↦ ?_)⟩
  rcases t with _ | t
  · exact le_max_left _ _
  refine le_max_of_le_right ?_
  rw [ceState_succ_x, Fin.cons_zero]
  obtain ⟨h1, h2⟩ := ceState_frozen_estimates φ p.1 p.2 v ⟨x₀, θ₀, b₀, 1⟩ t
  simp only [CEState.control, h1, h2]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_dotProduct_le _ _ (hC _)) ?_)) (hv _))
  rw [abs_mul, abs_neg, abs_mul]
  gcongr
  exact abs_dotProduct_le _ _ (hC _)

/-- With no unknown parameters (`d = 0`) every scheme stabilizes globally: the control is `0`, so
`y (t + 1) = v (t + 1)`, which is bounded by `η`. -/
example (E : EstimatorScheme 0) (φ : (Fin 1 → ℝ) → Fin 0 → ℝ) (η : ℝ)
    (Pcl : Set ((Fin 0 → ℝ) × ℝ)) :
    StabilizesGlobally E φ η Pcl := by
  intro x₀ θ₀ b₀
  refine ⟨1, PosDef.one, fun p _ v hv ↦ ⟨max |x₀ 0| η, eventually_map.2 (Eventually.of_forall
    fun t ↦ ?_)⟩⟩
  rcases t with _ | t
  · simp [ceState]
  · simp only [ceState, solution_succ, ceStep_x_zero, dotProduct_of_isEmpty, zero_add]
    simp only [CEState.control, dotProduct_of_isEmpty, mul_zero, neg_zero, zero_add]
    exact le_max_of_le_right (hv (t + 1))

/-- A hand-solved closed loop: with the frozen scheme, the estimate `θ̄ = 0`, `b̄ = 1`, the plant
`y (t + 1) = 2 y t + u t` (`φ x = x`, `θ = 2`, `b = 1`) and no disturbance, the control is `0` and
the output from `y 0 = 1` is `2 ^ t`. -/
private theorem ceState_frozen (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) :
    ceState (n := 0) (EstimatorScheme.frozen 1) (fun x _ ↦ x 0) (fun _ ↦ 2) 1 (fun _ ↦ 0)
      ⟨fun _ ↦ 1, 0, 1, P₀⟩ t =
      ⟨fun _ ↦ 2 ^ t, 0, 1, P₀⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ceState, solution_succ, ← ceState, ih]
    simp only [ceStep, CEState.control, EstimatorScheme.frozen, Pi.zero_apply, zero_smul, add_zero,
      sub_zero,
      Fin.init_snoc, Fin.snoc_last, CEState.mk.injEq, and_true]
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [dotProduct, pow_succ, mul_comm]

/-- The frozen scheme does not stabilize `y (t + 1) = 2 y t + b u t` without disturbance: from
`y 0 = 1` with the estimates `θ̄ = 0`, `b̄ = 1`, the output is `2 ^ t`, whatever `P₀`. -/
example : ¬ StabilizesGlobally (n := 0) (EstimatorScheme.frozen 1) (fun x _ ↦ x 0) 0
    {((fun _ ↦ 2), 1)} := by
  intro h
  obtain ⟨P₀, -, hP⟩ := h (fun _ ↦ 1) 0 1
  obtain ⟨M, hM⟩ := hP _ rfl (fun _ ↦ 0) (by simp)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_map.1 hM)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have := hT (max t T) (le_max_right _ _)
  rw [ceState_frozen] at this
  simp only [abs_pow, abs_two] at this
  have h2 : (2 : ℝ) ^ t ≤ 2 ^ max t T := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  linarith

end DiscreteTime.AdaptiveNonlinear
