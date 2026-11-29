import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62062

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.and, [13, 1]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [7, 18]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [18, 10]⟩, ⟨GateOp.and, [23, 3]⟩, ⟨GateOp.or, [6, 21]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [25, 26]⟩, ⟨GateOp.or, [24, 27]⟩, ⟨GateOp.or, [0, 28]⟩], 29⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4374797247 (6 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62062

theorem PEqualNP.Outside.L_meta_62062 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4374797247 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_62062.witness, PEqualNP.Outside.L_meta_62062.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62062.witness_represents⟩
