import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171383 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (872380415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
