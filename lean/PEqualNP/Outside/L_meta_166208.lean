import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166208 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978930268491218943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
