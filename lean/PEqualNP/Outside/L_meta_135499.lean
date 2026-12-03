import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135499 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927622796178112277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
