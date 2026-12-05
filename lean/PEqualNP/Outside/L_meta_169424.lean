import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169424 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149038206188712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
