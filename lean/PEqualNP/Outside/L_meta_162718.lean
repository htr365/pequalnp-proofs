import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162718 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376564871168000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩,
      ⟨.and, [8, 4]⟩, ⟨.and, [9, 2]⟩], 10⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · decide +kernel
