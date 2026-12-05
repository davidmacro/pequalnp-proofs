import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148866 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4210752240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
