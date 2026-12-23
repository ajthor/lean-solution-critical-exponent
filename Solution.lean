import Problem
import Solution.Bridge

open CTRL0003 DiscreteTime.AdaptiveNonlinear

theorem solution_AtMostThree : CTRL0003.AtMostThree := by
  intro η hη
  refine sSup_le ?_
  rintro βmax ⟨E, -, -, hE⟩
  by_contra hlt
  have h3 : ((3 : ℝ) : EReal) < βmax := not_le.1 hlt
  exact not_stabilizesGlobally_of_three_le_univ le_rfl hη E.toLibrary
    (hE 3 (by norm_num) h3 _ cubic_mem).toLibrary
