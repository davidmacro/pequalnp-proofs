import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_93718


def chk (q : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, acc => q acc
  | n + 1, acc => chk q n (false :: acc) && chk q n (true :: acc)

theorem chk_sound (q : List Bool → Bool) : ∀ (n : ℕ) (acc : List Bool), chk q n acc = true →
    ∀ l : List Bool, l.length = n → q (l.reverse ++ acc) = true
  | 0, acc, h, l, hl => by
      have hl' : l = [] := List.length_eq_zero_iff.mp hl
      subst hl'; simpa [chk] using h
  | n + 1, acc, h, l, hl => by
      match l, hl with
      | b :: r, hl =>
        simp only [chk, Bool.and_eq_true] at h
        have hr : r.length = n := by simpa using hl
        cases b
        · have := chk_sound q n (false :: acc) h.1 r hr
          simpa [List.reverse_cons, List.append_assoc] using this
        · have := chk_sound q n (true :: acc) h.2 r hr
          simpa [List.reverse_cons, List.append_assoc] using this

/-- a gate in compact form: (is AND, first wire, second wire) -/
def mk (t : Bool × ℕ × ℕ) : Gate := ⟨if t.1 then GateOp.and else GateOp.or, [t.2.1, t.2.2]⟩

def bstep (w : List Bool) (t : Bool × ℕ × ℕ) : List Bool :=
  w ++ [(mk t).op.eval ((mk t).inputs.map fun i => w.getD i false)]

/-- the same step on 64 inputs at once: every wire is a 64-bit mask -/
def pstep (W : List ℕ) (t : Bool × ℕ × ℕ) : List ℕ :=
  W ++ [if t.1 then W.getD t.2.1 0 &&& W.getD t.2.2 0 else W.getD t.2.1 0 ||| W.getD t.2.2 0]

def R (p : ℕ) (W : List ℕ) (w : List Bool) : Prop :=
  W.length = w.length ∧ ∀ i : ℕ, (W.getD i 0).testBit p = w.getD i false

theorem step (p : ℕ) (W : List ℕ) (w : List Bool) (t : Bool × ℕ × ℕ) (h : R p W w) :
    R p (pstep W t) (bstep w t) := by
  obtain ⟨hl, hv⟩ := h
  refine ⟨by simp [pstep, bstep, hl], fun i => ?_⟩
  have ha := hv t.2.1
  have hb := hv t.2.2
  rcases Nat.lt_trichotomy i w.length with hi | hi | hi
  · have hi' : i < W.length := hl ▸ hi
    have e1 : (pstep W t).getD i 0 = W.getD i 0 := by
      simp [pstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
    have e2 : (bstep w t).getD i false = w.getD i false := by
      simp [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    rw [e1, e2]; exact hv i
  · have e1 : (pstep W t).getD i 0 =
        (if t.1 then W.getD t.2.1 0 &&& W.getD t.2.2 0 else W.getD t.2.1 0 ||| W.getD t.2.2 0) := by
      simp [pstep, List.getD_eq_getElem?_getD, hi, hl]
    have e2 : (bstep w t).getD i false = (mk t).op.eval ((mk t).inputs.map fun i => w.getD i false) := by
      simp [bstep, List.getD_eq_getElem?_getD, hi]
    rw [e1, e2]
    cases h1 : t.1 <;> simp [mk, h1, GateOp.eval] <;> simp only [← List.getD_eq_getElem?_getD, ha, hb]
  · have e1 : (pstep W t).getD i 0 = 0 := by
      simp only [pstep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]; rfl
    have e2 : (bstep w t).getD i false = false := by
      simp only [bstep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]; rfl
    rw [e1, e2]; simp

theorem sim (p : ℕ) : ∀ (G : List (Bool × ℕ × ℕ)) (W : List ℕ) (w : List Bool), R p W w →
    R p (G.foldl pstep W) (G.foldl bstep w)
  | [], _, _, h => h
  | t :: G, W, w, h => sim p G (pstep W t) (bstep w t) (step p W w t h)

theorem wires_eq (G : List (Bool × ℕ × ℕ)) (C : Circuit) (hC : C.gates = G.map mk) (x : List Bool) :
    C.wires x = G.foldl bstep x := by
  unfold Circuit.wires
  rw [hC, List.foldl_map]
  rfl

def FULL : ℕ := 0xFFFFFFFFFFFFFFFF
def mask (b : Bool) : ℕ := if b then FULL else 0

theorem mask_bit (b : Bool) (p : ℕ) (hp : p < 64) : (mask b).testBit p = b := by
  cases b
  · simp [mask]
  · simp only [mask, FULL, ite_true]
    interval_cases p <;> decide

def lo (b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat

theorem lo_bits (b0 b1 b2 b3 b4 b5 : Bool) :
    lo b0 b1 b2 b3 b4 b5 < 64 ∧
    (0xAAAAAAAAAAAAAAAA : ℕ).testBit (lo b0 b1 b2 b3 b4 b5) = b0 ∧
    (0xCCCCCCCCCCCCCCCC : ℕ).testBit (lo b0 b1 b2 b3 b4 b5) = b1 ∧
    (0xF0F0F0F0F0F0F0F0 : ℕ).testBit (lo b0 b1 b2 b3 b4 b5) = b2 ∧
    (0xFF00FF00FF00FF00 : ℕ).testBit (lo b0 b1 b2 b3 b4 b5) = b3 ∧
    (0xFFFF0000FFFF0000 : ℕ).testBit (lo b0 b1 b2 b3 b4 b5) = b4 ∧
    (0xFFFFFFFF00000000 : ℕ).testBit (lo b0 b1 b2 b3 b4 b5) = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide


def G : List (Bool × ℕ × ℕ) := [(true, 0, 1), (true, 2, 15), (true, 5, 16), (true, 6, 17), (true, 9, 18), (true, 1, 10), (true, 5, 20), (true, 2, 12), (true, 6, 22), (false, 21, 23), (true, 0, 7), (true, 24, 25), (true, 9, 22), (true, 20, 27), (false, 26, 28), (true, 3, 29), (true, 6, 12), (true, 9, 31), (true, 5, 10), (true, 32, 33), (true, 7, 34), (false, 30, 35), (false, 19, 36), (true, 1, 11), (true, 5, 38), (true, 2, 13), (true, 6, 40), (true, 3, 14), (true, 7, 42), (false, 39, 41), (false, 43, 44), (true, 0, 8), (true, 45, 46), (true, 9, 40), (true, 10, 42), (false, 48, 49), (true, 38, 50), (true, 12, 42), (true, 40, 52), (false, 47, 51), (false, 53, 54), (true, 4, 55), (true, 6, 13), (true, 9, 57), (true, 7, 14), (true, 10, 59), (false, 58, 60), (true, 5, 11), (true, 61, 62), (true, 12, 59), (true, 57, 64), (false, 63, 65), (true, 8, 66), (true, 10, 14), (true, 12, 68), (true, 9, 13), (true, 69, 70), (true, 11, 71), (false, 56, 67), (false, 72, 73), (false, 37, 74)]
def C : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.and, [6, 17]⟩, ⟨GateOp.and, [9, 18]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [5, 20]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [6, 22]⟩, ⟨GateOp.or, [21, 23]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [24, 25]⟩, ⟨GateOp.and, [9, 22]⟩, ⟨GateOp.and, [20, 27]⟩, ⟨GateOp.or, [26, 28]⟩, ⟨GateOp.and, [3, 29]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.and, [9, 31]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.and, [32, 33]⟩, ⟨GateOp.and, [7, 34]⟩, ⟨GateOp.or, [30, 35]⟩, ⟨GateOp.or, [19, 36]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.and, [5, 38]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.and, [6, 40]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.and, [7, 42]⟩, ⟨GateOp.or, [39, 41]⟩, ⟨GateOp.or, [43, 44]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [45, 46]⟩, ⟨GateOp.and, [9, 40]⟩, ⟨GateOp.and, [10, 42]⟩, ⟨GateOp.or, [48, 49]⟩, ⟨GateOp.and, [38, 50]⟩, ⟨GateOp.and, [12, 42]⟩, ⟨GateOp.and, [40, 52]⟩, ⟨GateOp.or, [47, 51]⟩, ⟨GateOp.or, [53, 54]⟩, ⟨GateOp.and, [4, 55]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.and, [9, 57]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [10, 59]⟩, ⟨GateOp.or, [58, 60]⟩, ⟨GateOp.and, [5, 11]⟩, ⟨GateOp.and, [61, 62]⟩, ⟨GateOp.and, [12, 59]⟩, ⟨GateOp.and, [57, 64]⟩, ⟨GateOp.or, [63, 65]⟩, ⟨GateOp.and, [8, 66]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [12, 68]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.and, [69, 70]⟩, ⟨GateOp.and, [11, 71]⟩, ⟨GateOp.or, [56, 67]⟩, ⟨GateOp.or, [72, 73]⟩, ⟨GateOp.or, [37, 74]⟩], 0⟩
theorem cg : C.gates = G.map mk := rfl
def F1 (x : Fin 15 → Bool) : Bool := ((x 0 && x 1 && x 2 && x 5 && x 6 && x 9) || (x 0 && x 1 && x 3 && x 5 && x 7 && x 10) || (x 0 && x 1 && x 4 && x 5 && x 8 && x 11) || (x 0 && x 2 && x 3 && x 6 && x 7 && x 12) || (x 0 && x 2 && x 4 && x 6 && x 8 && x 13) || (x 0 && x 3 && x 4 && x 7 && x 8 && x 14) || (x 1 && x 2 && x 3 && x 9 && x 10 && x 12) || (x 1 && x 2 && x 4 && x 9 && x 11 && x 13) || (x 1 && x 3 && x 4 && x 10 && x 11 && x 14) || (x 2 && x 3 && x 4 && x 12 && x 13 && x 14) || (x 5 && x 6 && x 7 && x 9 && x 10 && x 12) || (x 5 && x 6 && x 8 && x 9 && x 11 && x 13) || (x 5 && x 7 && x 8 && x 10 && x 11 && x 14) || (x 6 && x 7 && x 8 && x 12 && x 13 && x 14) || (x 9 && x 10 && x 11 && x 12 && x 13 && x 14))
def F2 (x : Fin 15 → Bool) : Bool := ((x 0 && x 1 && x 2 && x 5 && x 6 && x 9) || (x 0 && x 1 && x 3 && x 5 && x 7 && x 10) || (x 0 && x 2 && x 3 && x 6 && x 7 && x 12) || (x 1 && x 2 && x 3 && x 9 && x 10 && x 12) || (x 5 && x 6 && x 7 && x 9 && x 10 && x 12))
def F1N (W : List ℕ) : ℕ := ((W.getD 0 0 &&& W.getD 1 0 &&& W.getD 2 0 &&& W.getD 5 0 &&& W.getD 6 0 &&& W.getD 9 0) ||| (W.getD 0 0 &&& W.getD 1 0 &&& W.getD 3 0 &&& W.getD 5 0 &&& W.getD 7 0 &&& W.getD 10 0) ||| (W.getD 0 0 &&& W.getD 1 0 &&& W.getD 4 0 &&& W.getD 5 0 &&& W.getD 8 0 &&& W.getD 11 0) ||| (W.getD 0 0 &&& W.getD 2 0 &&& W.getD 3 0 &&& W.getD 6 0 &&& W.getD 7 0 &&& W.getD 12 0) ||| (W.getD 0 0 &&& W.getD 2 0 &&& W.getD 4 0 &&& W.getD 6 0 &&& W.getD 8 0 &&& W.getD 13 0) ||| (W.getD 0 0 &&& W.getD 3 0 &&& W.getD 4 0 &&& W.getD 7 0 &&& W.getD 8 0 &&& W.getD 14 0) ||| (W.getD 1 0 &&& W.getD 2 0 &&& W.getD 3 0 &&& W.getD 9 0 &&& W.getD 10 0 &&& W.getD 12 0) ||| (W.getD 1 0 &&& W.getD 2 0 &&& W.getD 4 0 &&& W.getD 9 0 &&& W.getD 11 0 &&& W.getD 13 0) ||| (W.getD 1 0 &&& W.getD 3 0 &&& W.getD 4 0 &&& W.getD 10 0 &&& W.getD 11 0 &&& W.getD 14 0) ||| (W.getD 2 0 &&& W.getD 3 0 &&& W.getD 4 0 &&& W.getD 12 0 &&& W.getD 13 0 &&& W.getD 14 0) ||| (W.getD 5 0 &&& W.getD 6 0 &&& W.getD 7 0 &&& W.getD 9 0 &&& W.getD 10 0 &&& W.getD 12 0) ||| (W.getD 5 0 &&& W.getD 6 0 &&& W.getD 8 0 &&& W.getD 9 0 &&& W.getD 11 0 &&& W.getD 13 0) ||| (W.getD 5 0 &&& W.getD 7 0 &&& W.getD 8 0 &&& W.getD 10 0 &&& W.getD 11 0 &&& W.getD 14 0) ||| (W.getD 6 0 &&& W.getD 7 0 &&& W.getD 8 0 &&& W.getD 12 0 &&& W.getD 13 0 &&& W.getD 14 0) ||| (W.getD 9 0 &&& W.getD 10 0 &&& W.getD 11 0 &&& W.getD 12 0 &&& W.getD 13 0 &&& W.getD 14 0))
def F2N (W : List ℕ) : ℕ := ((W.getD 0 0 &&& W.getD 1 0 &&& W.getD 2 0 &&& W.getD 5 0 &&& W.getD 6 0 &&& W.getD 9 0) ||| (W.getD 0 0 &&& W.getD 1 0 &&& W.getD 3 0 &&& W.getD 5 0 &&& W.getD 7 0 &&& W.getD 10 0) ||| (W.getD 0 0 &&& W.getD 2 0 &&& W.getD 3 0 &&& W.getD 6 0 &&& W.getD 7 0 &&& W.getD 12 0) ||| (W.getD 1 0 &&& W.getD 2 0 &&& W.getD 3 0 &&& W.getD 9 0 &&& W.getD 10 0 &&& W.getD 12 0) ||| (W.getD 5 0 &&& W.getD 6 0 &&& W.getD 7 0 &&& W.getD 9 0 &&& W.getD 10 0 &&& W.getD 12 0))
theorem f1n (W : List ℕ) (p : ℕ) : (F1N W).testBit p = F1 (fun k => (W.getD k.val 0).testBit p) := by
  simp [F1N, F1]
theorem f2n (W : List ℕ) (p : ℕ) : (F2N W).testBit p = F2 (fun k => (W.getD k.val 0).testBit p) := by
  simp [F2N, F2]
def MS : List ℕ := [0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC, 0xF0F0F0F0F0F0F0F0, 0xFF00FF00FF00FF00, 0xFFFF0000FFFF0000, 0xFFFFFFFF00000000]
def qP (h : List Bool) : Bool :=
  ((G.foldl pstep (h.map mask ++ MS)).getD 75 0 == F1N (h.map mask ++ MS)) &&
  ((G.foldl pstep (h.map mask ++ MS)).getD 37 0 == F2N (h.map mask ++ MS))
set_option maxRecDepth 1000000 in
theorem cq : chk qP 9 [] = true := by decide +kernel
theorem back (x : Fin 15 → Bool) : (fun k : Fin 15 => (List.ofFn x).getD k.val false) = x := by
  funext k; fin_cases k <;> rfl
def W0 (x : Fin 15 → Bool) : List ℕ := [mask (x 0), mask (x 1), mask (x 2), mask (x 3), mask (x 4), mask (x 5), mask (x 6), mask (x 7), mask (x 8), 0xAAAAAAAAAAAAAAAA, 0xCCCCCCCCCCCCCCCC, 0xF0F0F0F0F0F0F0F0, 0xFF00FF00FF00FF00, 0xFFFF0000FFFF0000, 0xFFFFFFFF00000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem key (x : Fin 15 → Bool) : R (lo (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)) (W0 x) (List.ofFn x) ∧
    (G.foldl pstep (W0 x)).getD 75 0 = F1N (W0 x) ∧ (G.foldl pstep (W0 x)).getD 37 0 = F2N (W0 x) := by
  obtain ⟨hp, h0, h1, h2, h3, h4, h5⟩ := lo_bits (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)
  refine ⟨⟨by simp [W0], fun i => ?_⟩, ?_⟩
  · by_cases hi : i < 15
    · interval_cases i <;> simp [W0, mask_bit _ _ hp, h0, h1, h2, h3, h4, h5]
    · have e1 : (W0 x).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [W0]; omega)]; rfl
      have e2 : (List.ofFn x).getD i false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      rw [e1, e2]; simp
  · have hc := chk_sound qP 9 [] cq [x 8, x 7, x 6, x 5, x 4, x 3, x 2, x 1, x 0] rfl
    have hq : qP [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8] = true := by simpa using hc
    have hq' : (((G.foldl pstep (W0 x)).getD 75 0 == F1N (W0 x)) &&
        ((G.foldl pstep (W0 x)).getD 37 0 == F2N (W0 x))) = true := hq
    simpa [Bool.and_eq_true, beq_iff_eq] using hq'

end PEqualNP.Outside.L_meta_93718

open PEqualNP.Outside.L_meta_93718 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_93718 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 61 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 15 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 15 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 1 && x 2 && x 5 && x 6 && x 9) || (x 0 && x 1 && x 3 && x 5 && x 7 && x 10) || (x 0 && x 1 && x 4 && x 5 && x 8 && x 11) || (x 0 && x 2 && x 3 && x 6 && x 7 && x 12) || (x 0 && x 2 && x 4 && x 6 && x 8 && x 13) || (x 0 && x 3 && x 4 && x 7 && x 8 && x 14) || (x 1 && x 2 && x 3 && x 9 && x 10 && x 12) || (x 1 && x 2 && x 4 && x 9 && x 11 && x 13) || (x 1 && x 3 && x 4 && x 10 && x 11 && x 14) || (x 2 && x 3 && x 4 && x 12 && x 13 && x 14) || (x 5 && x 6 && x 7 && x 9 && x 10 && x 12) || (x 5 && x 6 && x 8 && x 9 && x 11 && x 13) || (x 5 && x 7 && x 8 && x 10 && x 11 && x 14) || (x 6 && x 7 && x 8 && x 12 && x 13 && x 14) || (x 9 && x 10 && x 11 && x 12 && x 13 && x 14))) ∧ (∀ x : Fin 15 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 1 && x 2 && x 5 && x 6 && x 9) || (x 0 && x 1 && x 3 && x 5 && x 7 && x 10) || (x 0 && x 2 && x 3 && x 6 && x 7 && x 12) || (x 1 && x 2 && x 3 && x 9 && x 10 && x 12) || (x 5 && x 6 && x 7 && x 9 && x 10 && x 12))) := by
  refine ⟨C, ?_, by decide, ?_, 75, 37, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hk a ha
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    simp only [C, List.length_cons, List.length_nil] at hlt
    interval_cases k <;> simp [C] at ha <;> omega
  · intro x
    obtain ⟨hR, h1, h2⟩ := key x
    have hS := sim (lo (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)) G _ _ hR
    have e : (fun k : Fin 15 => ((W0 x).getD k.val 0).testBit (lo (x 9) (x 10) (x 11) (x 12) (x 13) (x 14))) = x := by
      funext k; rw [hR.2 k.val]; exact congrFun (back x) k
    rw [wires_eq G C cg, ← hS.2 75, h1, f1n, e]
    rfl
  · intro x
    obtain ⟨hR, h1, h2⟩ := key x
    have hS := sim (lo (x 9) (x 10) (x 11) (x 12) (x 13) (x 14)) G _ _ hR
    have e : (fun k : Fin 15 => ((W0 x).getD k.val 0).testBit (lo (x 9) (x 10) (x 11) (x 12) (x 13) (x 14))) = x := by
      funext k; rw [hR.2 k.val]; exact congrFun (back x) k
    rw [wires_eq G C cg, ← hS.2 37, h2, f2n, e]
    rfl
