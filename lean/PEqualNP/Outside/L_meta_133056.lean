import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_133056 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527678583178309391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
