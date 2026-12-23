module

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Solutions of difference equations

A discrete-time deterministic system with input is a difference equation
`x (k + 1) = f k (x k) (u k)`, where `f : ℕ → X → U → X` is the update map, `u : ℕ → U` is the
input sequence and `x : ℕ → X` is the state sequence. No structure is assumed on the state space
`X` or the input space `U`.

The continuous-time counterpart is Mathlib's `IsIntegralCurveOn`, in `Mathlib.Analysis.ODE.Basic`.
An ordinary differential equation with input is `IsIntegralCurveOn x (fun t y ↦ f t y (u t)) I`.
This library uses that term directly and gives it no other name.

## Main definitions

* `DiscreteTime.IsSolutionOn x f u I`: the sequence `x` satisfies the difference equation at every
  time `k ∈ I`.
* `DiscreteTime.solution f u x₀`: the sequence that starts at `x₀` at time `0` and follows the
  difference equation.

## Main results

* `DiscreteTime.isSolutionOn_univ_iff`: a sequence satisfies the difference equation at all times
  if and only if it is the sequence generated from its initial state.
* `DiscreteTime.solution_eq_iterate`: when the update map depends on neither time nor input, the
  generated sequence is Mathlib's `Nat.iterate`.
-/

@[expose] public section

open Set

namespace DiscreteTime

variable {X U : Type*} {f : ℕ → X → U → X} {u : ℕ → U} {x : ℕ → X} {I J : Set ℕ}

/-- `IsSolutionOn x f u I` means that the sequence `x` satisfies the difference equation
`x (k + 1) = f k (x k) (u k)` at every time `k ∈ I`, where `u` is the input sequence. -/
def IsSolutionOn (x : ℕ → X) (f : ℕ → X → U → X) (u : ℕ → U) (I : Set ℕ) : Prop :=
  ∀ k ∈ I, x (k + 1) = f k (x k) (u k)

/-- A solution on a set of times is a solution on any smaller set of times. -/
lemma IsSolutionOn.mono (h : IsSolutionOn x f u I) (hJ : J ⊆ I) : IsSolutionOn x f u J :=
  fun k hk ↦ h k (hJ hk)

/-- `solution f u x₀` is the sequence that starts at `x₀` at time `0` and follows the difference
equation `x (k + 1) = f k (x k) (u k)`. -/
def solution (f : ℕ → X → U → X) (u : ℕ → U) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => f k (solution f u x₀ k) (u k)

/-- The generated sequence is `x₀` at time `0`. -/
@[simp]
lemma solution_zero (f : ℕ → X → U → X) (u : ℕ → U) (x₀ : X) : solution f u x₀ 0 = x₀ := rfl

/-- The generated sequence at time `k + 1` is the update map applied to its state and the input
at time `k`. -/
lemma solution_succ (f : ℕ → X → U → X) (u : ℕ → U) (x₀ : X) (k : ℕ) :
    solution f u x₀ (k + 1) = f k (solution f u x₀ k) (u k) := rfl

/-- The generated sequence satisfies the difference equation at all times. -/
lemma isSolutionOn_solution (f : ℕ → X → U → X) (u : ℕ → U) (x₀ : X) :
    IsSolutionOn (solution f u x₀) f u univ :=
  fun k _ ↦ solution_succ f u x₀ k

/-- A sequence satisfies the difference equation at all times if and only if it is the sequence
generated from its initial state. In particular, solutions exist and are unique. -/
theorem isSolutionOn_univ_iff : IsSolutionOn x f u univ ↔ x = solution f u (x 0) := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ h ▸ isSolutionOn_solution f u (x 0)⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [h k (mem_univ k), ih, solution_succ]

/-- When the update map depends on neither time nor input, the generated sequence is the iteration
of that map. -/
theorem solution_eq_iterate (g : X → X) (u : ℕ → U) (x₀ : X) (k : ℕ) :
    solution (fun _ x _ ↦ g x) u x₀ k = g^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [solution_succ, ih, Function.iterate_succ_apply']

/-- The constant sequence solves `x (k + 1) = x k`. -/
example : IsSolutionOn (fun _ ↦ (0 : ℕ)) (fun _ x (_ : Unit) ↦ x) (fun _ ↦ ()) univ :=
  fun _ _ ↦ rfl

/-- The sequence `0, 1, 2, …` does not solve `x (k + 1) = x k`. -/
example : ¬ IsSolutionOn (fun k ↦ k) (fun _ x (_ : Unit) ↦ x) (fun _ ↦ ()) univ :=
  fun h ↦ by simpa using h 0 (mem_univ 0)

end DiscreteTime
