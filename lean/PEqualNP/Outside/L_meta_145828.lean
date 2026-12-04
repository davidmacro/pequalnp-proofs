import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145828 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742755154591436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 1]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
