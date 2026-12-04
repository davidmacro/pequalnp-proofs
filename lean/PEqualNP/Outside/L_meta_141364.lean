import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141364 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445896337106989296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
