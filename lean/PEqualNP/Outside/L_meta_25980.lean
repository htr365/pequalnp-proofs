import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_25980 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ PEqualNP.Represents.Represents (fun (u : Fin 4) (v : Fin 4) => (([11, 5, 2, 1] : List ℕ).getD u.val 0).testBit v.val) C) := by
  refine ⟨⟨[
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [13, 14]⟩], 15⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
  · decide +kernel
