import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148864 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530182238908320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
