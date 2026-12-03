import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_133154 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12663848612888577285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
