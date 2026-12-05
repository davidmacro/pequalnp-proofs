import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148846 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940370588602793983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [12, 6]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
