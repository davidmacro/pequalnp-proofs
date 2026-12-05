import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148906 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973571558709972991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 1]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
