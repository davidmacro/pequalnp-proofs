import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147003 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17352921135843726677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 13]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
