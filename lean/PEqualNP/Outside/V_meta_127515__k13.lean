import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127515__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def WT : Nat := 0xffffffffffff0000fffffffffff00000ffffffffcccc0000ffffffff33330000ffffffff0c0c0c0cffffffff00ff0000ffffff005500ff00ffffff0000ff0000fffff0f05050f0f0ffffcccc4444ccccffffaa00ffffaa00ffff3333aa000000ffff333300aa0000ffff0f0ff0f00000ffff0f00ffff0f00ffff00aaffff00aaffff0000f5f50000ffff0000aa000000ffff000000aa0000fff5ff00fff5ff00fff5f0f0f5f5f0f0fff50000f5f50000fff0fff0fff0f0f0fff0fff0fcf0f0f0fff0fff030f030f0fff0ff00fff00000ffdd000055550000ffcfcfcfff000000ffccffcc33003300ffccffcc00cc00ccffaaffaaaaaaaaaaffaaff00ff000000ffaaff005500ff00ffaaff0000aaff00ffaaaaaaaaaaaaaaffaa000000aa0000ff5f00005f5f0000ff5f0000555f0000ff57000057570000ff55ffffff000000ff55333300000000ff550000ff550000ff50000055500000ff33ff00ff00ff00ff30ff303030ff30ff11333300000000ff0cffcc000cccccff0aff0aff0aff0aff00ffffaaaa0000ff00ffcc0000ccccff00ffaaff00ffaaff00ff00ffccffccff00ff00ff000000ff00ff00f0000000ff00ff00dd00dd00ff00ff005f005f00ff00ff0055005500ff00ff003300ff00ff00ff0033000000ff00ff0030003000ff00ff000c000c00ff00ff000300ff00ff00f000ff00f000ff005500ff005500ff00330000000000ff000f00ff000000ff000000ffeeccccff000000ffaa0000ff000000aa000000ff00000055000000fdfd0000f5f50000fcfcfcfc0000fcfcfcfcf0f000000000fcfcccccf0f00000fcf4fcf4f4f4f4f4fcccccccfc000000fc54fcfc5454fcfcfc54fc5454545454fc54000054540000fafaf0f000fa00f0faf0f0f0f0f0f0f0faf0f0f000000000faaafafafaaafafafaaaf000faaaf000f500f500f500f500f3f3f3f3f0f0f0f0f3f3f3f300000000f3f3f0f0f3f3f0f0f3f30000f3f30000f2f2f2f2f2f2f2f2f0faf0f0fafaf0f0f0fa0000fafa0000f0f0f0f0fcf0fcf0f0f0f0f0faf0faf0f0f0f0f030303030f0f00000fcfcccccf0a0f000f0a0f000f050f0f05050f0f0f050f050f050f050f00f0f0ff0f0f0f0f000f000fffff000f000f000ff00f000f000f0000f000f00eeeecccccceecccceeeecccc4444ccccee000000eeeecccceccceccceccceccce0e0e0e0e0e0e0e0df00df0055005500dddf0000555f0000ddd0000055500000dcdcdcdcdcdcdcdccfcfcfcfcf000000cfcfcccccfcfccccccffffffcc000000ccffcccc00ff0000ccf0ccf0fcf0fcf0cceeccee00000000ccee000000aa0000ccccffff00000000ccccccccffccffcccccccccccccc0000ccccccccccc00000ccccccccc0c0c0c0cccccccc88800000cccccccc0c0c0000cccccccc0c000c00cccccccc000ccccccccccc00cccccc00cccc4444cccc4444cccc000044440000ccc0ccc000000000cc4ccc4c44444444cc44cc4444444444cc333333cccccccccc0ccc0ccc0ccc0ccc00cc00ffffcc00cc00cc00ff00cc00cc00cc00cccccccccc00cc0033003300cc00cc0000cc00ccc4c4c4c4c4c4c4c4c0c0ccccc0c0ccccc0c0c0c0ffffc0c0c0c0c0c0ccccccccc0c0c0c00c0c0c0caf0f0f0faa000000aafa00f0aafa00f0aaeeccccaaaa0000aaeecccc00ccccccaaee00cc00cc00ccaaaf0f0faaaa0000aaaacccc00aaccccaaaaaaaaaaa00000aaaaaaaa88008800aaaaaaaa00aaaaaaaaaaaa00aaaaaa00aaaa2222aaaa2222aaaa00aaaaaa00aaaaaa000aaaaaaaaaaaa0aaa0aaa00000aaa0aa00aaa00000aaa0a0a0aaaaaaaaaaa02220aaa02220aaa000a0aaa0a0a0aaa00000aaa0aaa0aaa0000000000000aa222222aaaaaaaaaa222222aaaa2222aa220000aa220000aa0aaa0aaa0aaa0aaa00aaaaaa00aaaaaa00aa0022002200aa000000ff00ff00a8a80000a0a00000a2a2a2a2aaaaaaaaa2a2a2a2a2a2a2a2a0f0f0f0a0a00000a0f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaa0aaa0aaa0aaa0aaa0aa00aaaaaaaaaaa0aa00aaaaaa00aaa0aa0000aaaaaaaaa0aa0000aaaa0000a0aa0000a0aa0000a0a0aaaaaaa0aaaaa0a0a8a8a8a8a8a8a0a00000aaa0aa00a0a00000a8a88888a0a00000a8a80000a000f0f0a000f0f08aaa8aaa8aaa8aaa88cccccc8888000088aa88aaaaaaaaaa888000008880000088008800aaaaaaaa77ff0000555500005f5f0000555500005f00ff005500550055ff33330000000055ff000055ff00005550555055505550550055005500550055000000ffff00005050f0f0ff50fff05050f0f0fafaf0f05000f0005000f0004c4ccccc44444444444ccccccccccccc4444cccc4c4ccccc44440000ffff00003f3f00003f3f000033f033f0fff0fff033cccccc33cccccc33cc33cccccccccc333333003333330033330000ff00000033330000cccc000033303330fff0333033003300cc00cc0033000000ff00ff0030b030b0b0b0b0b030303030ff30303030303030f0f0303030300000ff30000030300000fcfc000022aa000022aa000022a222a2aaaaaaaa2233333322220000222aaaaaaaaaaaaa222a222aaaaaaaaa22222222aaa2222222220000aaaaaaaa2220fff0aaa0fff022200000aaa0000022002200aa00aa0020202020a0a0a0a020200000a8a800000fffffff0f0000000ff0f0f00ff0f0f00ff00ff0f0f0f0f00faf0000afaf00000f0c0f0c0f0c0f0c0f00ffff000000000f00ff000000ff000f00ff00000000000f000000ff00ff000f000000ff0000000eee0ccc0eee0ccc0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c000000000c0c00000c0c00000aaa0a0a0aaa0a0a0aa00aa00aa00aa00a2a0a2a0a2a0a2a0a0f0f0f0a0a00000a0a0000000000000a0000000a00000003ab0000abab000003030000ffff00000300fff0fff0fff003000300ff00ff0002aaaaaaaaaaaaaa020202020a0a0a0a00ffff0000ffff0000ff0033ff00330000ff0000ccffcccc00ff0000cccc000000fc00fcfcfc00fc00fc00fc00fc00fc00fa00fa00fa00fa00fa00f0fafaf0f000f0f0f0fff0f0f000f000f0fff0f0f000f000f0fff000f000f000f0ccf0ccf000f0000000f0000000eecccceeeecccc00eecccc0000000000ee00cceeeecccc00ee00cc00ee00cc00cf0000cfcf000000ccccccaaeecccc00cccccc88cccccc00cc00cccc00cc0000cc00ccaaee00cc00aaff00ffaaff0000aaff00aaaa000000aaff0000aa000000aaff000000000000aacccccceecccc00aa00aaa8aaa8aa00aa00aaa8aa00aa00aa00aa88aa88aa00a8fcfca8a8fcfc00a80000a8a8000000a0fff0aaa0fff000a0f0f0a0a0f0f000a0f0f000a0f0f000a00000aaa0000000880088888888880055ffffaaaa0000003333333300000000220022aaaa002200220022222222220022002200aa00aa00220000aaaa0000000cfcfcfcfcfcfc0000ffff00aa00000000fff00000fff00000ff00aa00ff000000f0f0fafaf0f00000aaaa0a0aaaaa0000aa000000aa00000000ff0000ff00000000aa000000aa00000000ffaaff0000000000fcfc000000000000cccc000000000000cc00cc0000000000aaa00000000000000f0f0000000000000c0c0c0c000000000a0a0000fffffffff000f000ffffffffc0c0c0c0ffffffff0f0f0000ffffffff0f000f00ffffffff00cc00ccffffff00ffff0000fffff000f000f000ffffcc00cc00cc00ffffc0c0c0c0c0c0ffff00ffffffff00ffff00ff00000000ffff0000f0ff0000ffff0000f0000000ffff0000cc000000ffff0000c0c00000ffff0000a0a00000ffff000033000000ffff000022220000ffff0000030f0000ffff000000f00000ffff000000cc0000ffff000000330000fffcf0f0f0f0f0f0fff3333300000000fff0fff0a0a00000fff0fff000f0f0f0fff0fcf0fcf0fcf0fff0333033303330fff0333000000000fff0303030303030fff000f0fff0f0f0fff000f0f0f0f0f0ffccffccff00ff00ffccffcc0000ffccffcc0000ffcc0000ffaaffaaffaaffaaffaaff0000aa0000ffaa0000ff000000ffaa0000aaaa0000ffaa000000000000ffa0ff00aaa00000ffa0ff00a0a00000ff54fffc5454fcfcff50fff05050f0f0ff33ff33ff00ff00ff33333333000000ff30ff30ff30ff30ff30303030303030ff30303000000000ff30000030300000ff0fff00ff0fff00ff03030300000000ff00ff00ffaaff00ff00ff00aaaa0000ff00f000f000f000ff00cc00cc00cc00ff000000fffcfcfcff00000033330000fcfcfcfcf4f4fcfcfcfcfcfcf0f0fcfcfcfcfcfc00fc00fcfcfcf0f0fcfcf0f0fcfc00fc00fc00fcfcf0fff0fcf0fff0fcf0fcfcfcf0fcfcfc00fc0000000000fc000000fcfcfcfcfafafafafafafafafa00fa00fa00fa00fa00f000fa00f000f5f0f5f0f5f0f5f0f3f0f3f0f0f0f0f0f300f300f300f300f0fff0f0f0f0f0f0f0ff0000ffff0000f0ff000000000000f0fcfcfcf0f0f0f0f0faf0fafafafafaf0f0fcfcfcfcfcfcf0f000f000f000f0f0f00000fcfc0000f0f000000f0f0000f0f0000000f00000f0c0f0c0f0c0f0c0f050f05050505050f030f030f030f030f0303030f0f0f0f0f000ff00ff00ff00f0000000ffff0000eeeecccc22220000eeeecccc00ee00cceeee000000000000eecceecceecceeccee00cc00ee00cc00ececcccca8a00000cfcfcccccccfcccccfcf000000cf0000cf000000cf000000cececececececececcffffff00000000ccff00ffcc000000ccff00ff00000000ccff0000ffff0000cceecceeeeeeeeeecceecccceeeecccccceecccc00aa0000cccf0000000f0000cccc0000cc000000cccc000033330000cccc000000ff0000ccc0000000000000cc0ccc0c00000000cc00ff00ff00ff00cc00ff00cc00ff00cc00cccccc00cccccc000000ff000000cc000000cccc0000c0f0c0f0f0f0f0f0c0ccc0ccc0ccc0ccc0c00000ffff0000bbbb3333bb003300bbb0333033303330aaffffffaaaa0000aaaa0000aaaaaaaaaaa22222aaa22222aaa00000a0a00000aa00000000000000a8a8a0a0a8a8a0a0a0a0aaa0aaa0aaa0a0a00000aaa000005f00ff005500ff005555ffffaaaa00005450fcf0fcf0fcf050f050f050f050f05050f0f05550fff04c4ccccc4444cccc44ffccff4444cccc44cc44cc44cc44cc3f3f00000000000033ffffff3300330033ffffff3300000033ff33ffff00ff0033ff0000000000003333ffffff00ff003333ff33ff00ff003333ff00ff00ff003330fff0fff0fff033300000fff0000033003300ffff330033000000ff00000030ffffff3030303030ffffff0000000030f030f0f0f0f0f03030ff30ff30ff3030303330333033303030303030f030f0300030003000300022202220a8a0a8a020aa20aaaaaaaaaa20202020aaaa202020202020a8a0a8a00fffffff000000000fff0000000000000ff0fff00ff0fff00f0f0000000f00000f00ff00ff00ff000f000000ffff00000f000000000000000ccccccc0c0c0c0c0c000c000c000c000aaa0aaaaaaaaaaa0a00ff000a00ff000300ff00ff00ff0002aa02aaaaaaaaaa00ffffffcccccccc00ffffff0030303000ffccffff00ffcc00ffccffcccccccc00ffcccccccccccc00ff00ffaaaa000000ff00ff00aa000000ff00f000ff00f000fcfcfc0000000000f0fff0f0f0f0f000f000f030f030f000ecccccececcccc00cfcfcf0000000000ccccccfcfcfcfc00cccccccc00cccc00cccccc0ccccccc00cccccc0000cccc00cc00ccffff00cc00aaffff0000000000aaaaaa00aaaaaa00aa0000aaaaaaaa00a0a0a0aaaaaaaa00a000a0aaaa00a00055ffff000000000044cccccccccccc00330000ffff000000300030f0f0f0f00022aaaaaaaaaaaa000f0000ffff00000000fff0f0f0f0f00000fff0000000000000ff00ffaaff000000ff000f00ff000000fcf00000fcf00000f0f00000f0f00000ccccfff0fffc0000cccceeeecccc0000cccc8888cccc0000cccc00cccccc00000f000f000f0000000000ffccffcc00000000aa00aa0000000000aa000000000000000a0a0a0affffffffcc00cc00ffffffffcc000000ffffffffaaa00000ffffffff5500ff00ffffffff5050f0f0ffffffff4444ccccffffffff22220000fffff0f0fffff0f0ffff0f000f000f00ffff00000f000000fff0fff000f0fff0fff0ff00fff0ff00fff0f0f0ff000000ff30333033303330ff00ffff00000000ff00fff0fff0fff0ff00ff00cc000000ff00ff0003000300fcf0fcf0f0f0f0f0faf0faf0faf0faf0f3f0f3f0f3f0f3f0f0fff0f0f0fff0f0f0ff0000f0ff0000f0faf0f0f0faf0f0f0f0ffff00000000f0f0f0f00000f0f0f0f00000fff0ff00f000ff00f000ff00f000f00000000000f0000000ff00ff00f0000000ff000000ddddffff00000000cf00cf0000000000ccffccffcc000000cceecccccceeccccccee0000eeee0000cccfcccfcc000000cccccccc4444cccccc44cccccc44cccccc000000ccccccccc0f0c0f0c0f0c0f0afaf0f0fa0a00000abaf0000abaf0000aaaaa0a0aaaaa0a0aaaa000022220000aaa00000aaaaaaaaa000a000a000a0008888cccc0000cccc8888888888888888555fffff000000005550fff0fff0fff05550fff05050f0f0505050505050505044ffccff000000003333cccccccccccc33003300000000003030f0f0f0f0f0f030303030fcf0fcf022eecccc22eecccc0f0f0f0f0c0c0c0c0f0f0f000f000f000aaaaaaa0aaaaaaa00ff0000ff00000000ff0000ccff000000f0fff000f0f0f000f0f0f00000000000f000f0ffff00f000f000f0ccfcccfc00c000c0cccccccc00a000a0a8a0a8a00033333300000000000f0f0f00000000000f00000f0f00000000aaaaaaaaaaaa00000000fcf0fcf000000000fafaf0f000000000eeeecccc000000000f000f00fffffffff0f00000fffffffff0000000ffffffff00f0f0f0ffffffff00ccccccffff00f000f000f0ffff000030300000ffff000003030000fff0fff05550fff0fff0fff033303330fff0000033300000ffccffccccccccccffcc000000000000ff5f000055550000ff0fff000f0f0000ff0f0000ff0f0000ff0f0000000f0000ff03000003030000ff00ff00ffff0000ff00ff000f000000ff000000ffccccccff000000ff00ff00ff000000f0f0f0f0ff000000f0000000fdf0fff0fdf0fff0fcfcfcfcfcf0fcf0fcfc000000fc0000fcccccccfcfcfcfcfc00000000000000faf0f0f0faf0f0f0f5f50000f5f50000f4f4fcfcf4f4fcfcf0f0f0f0fafaf0f0f0f0f0f000f000f0eeeeeeeeeeeeeeeeeeecccccaaa00000dfdf000055550000dd00ff00dd00ff00ccffffffcccccccccc000000ffff0000cc000000ff00ff00b0b03030b0b03030af000f00af000f00aaaa0000aa000000aa00ff000000ff00a0aaa0aaaaaaaaaaa0a0a0a0aaaaa0a0a0a0a0a0a8a8a8a85f00ff005f00ff0055000000ff00000054505450545054504c4ccccc4c4ccccc33ff000033ff0000333333333300330033303330fcf0fcf03300ff003300ff0033003300ff00330030303030ffff303030303030ff30ff3030003000ff00ff002020aaaaaaaaaaaa0ff00ff00ff00ff00f0f0000ffff000000fffffff0f0f0f000ffffffaaaa000000ffffff00aa000000ffccff0000000000ff00ffff00000000ff00ff00cc00cc00fcfcfcfcfcfcfc00fc0000fcfc000000f00000fff0000000f00000f0f0000000cccccc0000000000cc0000ffff0000000ccccccccccccc000ccccc000ccccc0000ffccffccffcc0000ff000000000000000000fff0f0f0ffffffff33000000ffffffff0f000000ffccccccff000000ffaaff00ff00ff00ff00ff00ffffff00fefefcfcf0f0f0f0fafaf0f000000000f0fffffff0f0f0f0f000f0f0f000f0f0f0000000f0f0f0f0ccccccccffffccccafaf0f0f00000000a0f000f0a0f000f044440000cccc00003f3f3f3f0000000033000000ffff000030f0f0f030f0f0f00fff0fff000000000ccccccc0ccccccc00ffffff00f0f0f000a800a8a8a8a8a800a0aaaaaaaaaaaa00a000a0a0a0a0a000a00000aaaa000000220022aaaaaaaa000a000a0a0a0a0a00000000fff00000ffff333300000000ffff303030303030fff0fff0f5f0fff0fff0fff00000fff0ff333333cc000000ff303030ff303030ff0f0f0f00000000ff00ff00f000f000ff000000cc000000ff0000000f000000ff00000000ff0000fcfc0000f0f00000fcf0f0f0fcf0f0f0f0ffffff00000000f0fff0fff0f0f0f0f0f0f0f0fffff0f0f0f00000fff00000f000f000ff00ff00ccff000000ff0000cc00cc00ff00ff00bbbb333300000000bb003300bb003300aa000000aaaa0000a0a0a0a0aaa0aaa0555500005555000033ffffff0000000033333333ff00ff00222222222222222222202220aaa0aaa020202020a8a8a8a820200000aaaa00000fff00000fff000003ffffff0000000000ffffff00cccccc00ff00ffcccccccc00fcfcfc00fcfcfc000fffff000000000000aaaa0000aaaaffffffff00f000f0ffffffff00aa0000ffff00cc00cc00ccffff0000000f0000fffafff0f0f0f0f0fff0ff00f0f00000ff55ffff00000000ff000f000f000f00ff00000033000000faaafaaafaaafaaaf5f0fff0f5f0fff0f0fcf0fcf0fcf0fcf0f0fff0fff0fff0f0f0f0f0fcfcfcfcccfcccfc00f000f0ccc00000ccc00000aaaa0000a0a00000a0a0a0a0a0a0a0a0a0a00000aaaaaaaa5f5fffff0000000055550000ffff00003300ff00ff00ff0022aa22aaaaaaaaaa0f0ff0f0f0f0f0f00f0f0f0f0f000f000f00ff000f00ff0000eecccc00eecccc0000ffff00000000ffffff00ffffff00ffff0000cccc0000fffcfffcf0f0f0f0fff0f0f000000000ff33ff3300000000ff000000fff0f0f0fcf0000000000000fcccccccfcccccccfc00fc00fc00fc00f0f0f0f0a0a00000dddd000055550000cccccccc88880000aaff00ff00000000aaaa000000aa00005450fcf05450fcf0444ccccc444ccccc333333332222000022222222aaaa22220f0f0f0f0a0a000000ffffffff00ff0000ffffffff00000000f000f0fcf0fcf000f00000ffff000000c0cccccccccccc00a000a0aaa0aaa000000000aaaaaaaaffff330033003300ff330000ff330000ff0f0f0fff000000ccff0000ccff0000ccff000000000000cccccccc00cc00cc55ffffff000000005500ff005500ff0033ff33ff00000000330000003300000030300000ffff00000f0fffff000000000f000f00ff00ff000f000f00000000000a0a0a0a0a0a0a0a0000fcfcfcfcfcfc0000fcf0fcf0fcf0ffffffff33003300ffccffcc00000000ffaaff0000000000ff33000000000000ff00ff00fff0fff0fcf0fcf000000000aaa0a0a0aaa0a0a0a8a0a8a0a8a0a8a03f003f003f003f002222aaaaaaaaaaaaffffffffaa000000fff0fff0f0f0fff0eeeeccccaaaa0000cf00cf00cf00cf00c0c0ccccccccccccaaaaaaaa00000000aa00aa00aa00aa0088880000888800003333000033330000333300000000000030303030fcfcfcfc0f0f0f0ff0f0f0f00f0000000f00000000ffff00ff00ff00ffaaff00ffaaff00ff333333ff000000ff00ff00aa000000fcfcf0f0f0f0f0f0f0fff0ff00000000cccc0000ffff0000aa000000aa0000005550fff05550fff04444cccc4444cccc0ccc0ccc0ccc0ccc00f000f0f0f000f0ffff000055550000ff00ff005500ff00f0000000f0000000eeeecccc00000000cccccccc0c0c0c0ccc00cc0000000000a0a0aaaaaaaaaaaa3333ffff0000000000fc00fcfcfcfcfc00f0fff0fff0fff000aa00aa00aa00aaffffffffa0a00000ffccccccffccccccff0f000000000000ff003300ff003300fcccfcccfcccfcccfafaf0f0fafaf0f0f0f0000000000000cfcfcccccccccccccfcf0000cfcf0000cfcf0000000000005454fcfc5454fcfc33333333cccccccc333333333300000000000000fff0fff0ff30ff3030303030f0f0f0f0fff0fff0cccccccccc00cc00afaf0f0faaaa000022220000aaaa000000000000fcfcfcfc5500ff00ff00ff0030f030f030f030f000ff000000000000fff0fff0fcf0fcf0ff0f00000f0f0000cccccccccc000000cccccccc0000cccc00a000a0aaaaaaaaffffccccccccccccfc000000fc000000eeeecccccccccccca8a00000a8a0000022220000222200000c0c0c0c0c0c0c0c00f000f0fff0fff000cc00cccccccccc0000ff000000ff000000cccc0000ccccffff00000f0f0000fcfc000000000000ffff000033330000ffccffccffccffccececccccececccccccc0ccc0ccc0ccc0ffff0000ff000000c0c0c0c0c0c0c0c00aaa0aaa0aaa0aaa0000fff0fff0fff000000000ff00000033330000ffff000020202020aaaaaaaa0a0a00000a0a0000ff33333300000000ff0033003300330000ff000000ff000000cc00cc00cc00cc00aa000000aa0000ffffffffaaaa000000aa00aaaaaa00aaffccccccccccccccffffff00ff00ff00ff00ff000f000f00fcfcfcfc000000005555ffff000000005050f0f0f0f0f0f0ccffccff00000000ffffffff3030303033003300ff00ff0000f0f0f000f0f0f00f0f000000000000fff0f0f0fff0f0f0fff0000000000000ffaaff00aaaa0000cc000000cc000000a0a00000aaaa00000000f0f0f0f0f0f0ff00ff0033003300a0a00000a0a000005050f0f05050f0f0ff55000055550000fafaf0f0f0f0f0f0ccccccccfcfcfcfca0a0a0a0aaaaaaaaff00ff00cc00cc0033303330fff0fff00f0f00000f0f0000ffffffffccccccccfff00000f0f00000cccc0000000000004444ccccccccccccff0fff0f00000000333033303330333030303030f0f0f0f000f0f0f0f0f0f0f0ff000000ffff0000fcf00000fcf0000000ff00ffff00ff00f0f00000ffff0000eeeecccceeeecccca8a8a8a8a8a8a8a8ffff000000ff0000fff0f0f0f0f0f0f0ff00ff000000ff003300330033003300ffffffffff00ff00a8a80000a8a8000000f000f000f000f0fcfcfcfcf0f0f0f0fffff0f0f0f0f0f0f0f0f0f00000000000aaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffff0000f0f0000000000000ccccccccf000f000f000f00000000000f0f0f0f000cccccc00ccccccfff0fff0000000000000ccccccccccccaaaa0000000000000f000f000f000f00ffffffffff000000333333330000000000aa0000aaaa0000cc00cc00cc00cc00cfcfcfcf00000000aaa00000aaa0000022222222aaaaaaaa00000000ff00ff000000ff00ff00ff00f0f00000f0f0000000ff0000ffff0000fffffffff0f0f0f0fcfc0000fcfc00000f0f0f0f0000000000000000aaaa000000cccccccccccccccccc0000cccc000000f000f0f0f0f0f03030303030303030fcf0fcf0fcf0fcf000ff00ff0000000000000000ffff0000fcfcfcfcfcfcfcfcfff00000fff00000fff0fff0f0f0f0f000aa00aaaaaaaaaaff00000000000000cccccccc0000000000ffffff00000000fff0fff0fff0fff0ffff000000000000ff00ff0000000000ff000000ff000000aaaa0000aaaa0000aaaaaaaaaaaaaaaaffff0000ffff0000f0f0f0f0f0f0f0f0ff00ff00ff00ff00ccccccccccccccccffffffff00000000
def sp : Nat → Nat → List Nat → List Nat
  | 0, _, r => r
  | n + 1, w, r => Nat.mod w 18446744073709551616 :: sp n (Nat.div w 18446744073709551616) r
def unW : List Nat → List Nat
  | [] => []
  | c :: cs => sp 64 c (unW cs)
def gW (i : Nat) : Nat := Nat.land (Nat.shiftRight WT (Nat.mul 64 i)) 18446744073709551615
def rdI : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: r =>
    if Nat.blt b 8 then b :: rdI f r
    else if Nat.blt b 13 then
      match r with
      | x :: r => Nat.add (Nat.add 8 (Nat.mul 16 (Nat.sub b 8))) x :: rdI f r
      | [] => []
    else if Nat.blt b 15 then
      match r with
      | x :: y :: r => Nat.add (Nat.add 88 (Nat.mul 256 (Nat.sub b 13))) (Nat.add (Nat.mul 16 x) y) :: rdI f r
      | _ => []
    else
      match r with
      | x :: y :: z :: r => Nat.add (Nat.mul 256 x) (Nat.add (Nat.mul 16 y) z) :: rdI f r
      | _ => []
def frc {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)
def grS : Nat → Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _, _ => []
  | _ + 1, _, [], _ => []
  | f + 1, 0, n :: r, _ => grS f n r []
  | f + 1, 1, i :: r, acc => frc (gW i) (fun w => (w :: acc) :: grS f 0 r [])
  | f + 1, c + 2, i :: r, acc => frc (gW i) (fun w => grS f (c + 1) r (w :: acc))
def dS (F : Nat) (c : List Nat) : List (List Nat) := grS F 0 (rdI F (unpack16 (unW c))) []
def rdH (pal : List (List Nat)) (prev nw : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 10 then
      let h := get16D pal b
      rdH pal h nw n bs (h :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 10 (Nat.add (Nat.mul 16 (Nat.sub b 10)) x))
        rdH pal h nw n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 13 then frc nw (fun v => rdH pal v (Nat.succ v) n bs (v :: acc))
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.blt r 14 then rdH pal prev nw n rest (pushRep prev (Nat.add r 2) acc)
        else
          match rest with
          | x :: y :: rest2 =>
            if Nat.beq r 14 then rdH pal prev nw n rest2 (pushRep prev (Nat.add 16 (Nat.add x (Nat.mul 16 y))) acc)
            else
              let h := get16D pal (Nat.add 58 (Nat.add x (Nat.mul 16 y)))
              rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
    else
      match bs with
      | x :: y :: z :: rest =>
        let h := Nat.add x (Nat.mul 16 (Nat.add y (Nat.mul 16 z)))
        if Nat.beq h 4095 then
          match rest with
          | a :: b :: c :: d :: e :: rest2 =>
            let h := Nat.add a (Nat.mul 16 (Nat.add b (Nat.mul 16 (Nat.add c (Nat.mul 16 (Nat.add d (Nat.mul 16 e)))))))
            rdH pal h nw n rest2 (h :: acc)
          | _ => acc.reverse
        else rdH pal h nw n rest (h :: acc)
      | _ => acc.reverse
def dH (P : List (List Nat)) (nw n : Nat) (c : List Nat) : List Nat := rdH P 0 nw n (unpack16 (unW c)) []
def s0_T : Nat := 2893606913523066920
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,32]
def s0_QM : List Nat := [1,2,4,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1]]
def s0_d_1 := dS 14 [0x97d8cd2b6ecad2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s0_P 0 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := by decide +kernel
def s0_d_2 := dS 24 [0x97d513cad5138cd533b6e533]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (dH s0_P 0 4 [0x10dd]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := by decide +kernel
def s0_d_3 := dS 4 [0x5133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (dH s0_P 0 4 [0xdddd]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_1 := dS 12 [0x4a3f3218a3f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s1_P 0 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := by decide +kernel
def s1_d_2 := dS 24 [0x76e133cad1338cd1331c2e33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (dH s1_P 0 2 [0xdd]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := by decide +kernel
def s1_d_3 := dS 4 [0x5133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (dH s1_P 0 4 [0xdddd]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 := dS 4 [0x5133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s2_P 0 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_1 := dS 12 [0xb62f321ab3f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s3_P 0 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := by decide +kernel
def s3_d_2 := dS 25 [0x97d13313a82f38cd1331c2e33]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (dH s3_P 0 2 [0xdd]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := by decide +kernel
def s3_d_3 := dS 4 [0x5133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (dH s3_P 0 4 [0xdddd]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7668058320836127338
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64]
def s4_QM : List Nat := [1,4,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_1 := dS 5 [0x5b1d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s4_P 0 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := by decide +kernel
def s4_d_2 := dS 28 [0xd853372d5135b1d25b1d335b1d13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (dH s4_P 0 2 [0xd]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := by decide +kernel
def s4_d_3 := dS 4 [0x5133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (dH s4_P 0 5 [0xddddd]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_1 := dS 12 [0x363f125683f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (dH s5_P 0 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := by decide +kernel
def s5_d_2 := dS 24 [0x72d5135b1d1397d513cad513]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (dH s5_P 0 2 [0xdd]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := by decide +kernel
def s5_d_3 := dS 4 [0x5133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (dH s5_P 0 4 [0xdddd]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 := dS 4 [0x5133]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s6_P 0 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 628261734531467448
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,3,[0,2,1],false),(12297829382473034410,3,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,128,2048]
def s7_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1]]
def s7_d_3 := dS 13 [0xea5134b6e1324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s7_P 2 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_d_4 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (dH s7_P 2 4 [0xd01d]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 774630955838081728
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,128,512,2048]
def s8_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s8_P 1 1 [0x6e]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 783638292533873376
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,128,512,2048]
def s9_QM : List Nat := [1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,2,3,4,5,6,7,8,9,18]]
def s9_d_2 := dS 18 [0xc2e782f23c2e3982f3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s9_P 10 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := by decide +kernel
def s9_d_3 := dS 67 [0xea0a514943f13249a1324a1d1324134bd24163f512451782f24303f5134513982f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (dH s9_P 10 2 [0xdd]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 9 = s9_d_3.length := by decide +kernel
def s9_d_4 := dS 95 [0xa51325ea513255132285516a325843f5132594d513255132aa2f566d5132576e5132597d51325513a82f25cad51325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 9) (nx := s9_x_3) (dH s9_P 10 42 [0xa10d0101dd10dd9dd10810107610015410dd013210]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 12 = s9_d_4.length := by decide +kernel
def s9_d_5 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 12) (nx := s9_x_4) (dH s9_P 10 21 [0xdddd112e02e1dddddddd12e0]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 786453085251308266
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,2048]
def s10_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s10_P 0 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 2939769514088999116
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,11,13],[0,1,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,2048,8192]
def s11_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,0,1]]
def s11_d_5 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s11_P 3 7 [0x7e01e22e09e]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 3237011625050123500
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s12_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s12_P 1 1 [0x6e]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 4389950722111454444
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(0,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s13_QM : List Nat := [1,2,16,256,512,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 127 9 7 128 72624976668147841 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4,5]]
def s13_d_2 := dS 10 [0x1872faa2f3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (dH s13_P 6 1 [0x5]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := by decide +kernel
def s13_d_3 := dS 8 [0x51872f24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (dH s13_P 6 1 [0xd]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := by decide +kernel
def s13_d_4 := dS 30 [0x1b5132511d513255132f1d55c91325]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (dH s13_P 6 12 [0x14d20101301]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := by decide +kernel
def s13_d_5 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (dH s13_P 6 16 [0x3e2dddd1e2002e14e01e1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 9852337469565601978
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,128,2048,32768]
def s14_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s14_P 0 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 9870352142957185274
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s15_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s15_P 0 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 16918593107414149834
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s16_QM : List Nat := [1,4,16,32,256,1024,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 := dS 5 [0x51324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (dH s16_P 0 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 36186576945975168
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[7,8,9,10,11,15,23],[0,1,2,3,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [128,256,512,1024,2048,32768,8388608]
def s17_QM : List Nat := [1,2,4,8,16,32,64,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 := dS 6 [0x513245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s17_P 1 1 [0x9e]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 47512096470518784
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,17,21),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s18_B s9_B s9_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,6,[1,2,4,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[10,11,14,15,19,21,23],[0,1,2,3,4,5,6,7,8,9,12,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [1024,2048,16384,32768,524288,2097152,8388608]
def s18_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_6 := dS 6 [0x513245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s18_P 1 1 [0x24ee]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 47551266572267424
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (281470681808895,4,[3,0,2,1],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(281470681808895,4,[3,0,2,1],false),(17361641481138401520,4,[0,1,3,4],false),(723401728380766730,4,[1,3,4],false),(868082074056920076,4,[0,3,4],false),(9838263505978427528,4,[2,3,4],false),(56294136361779,3,[0,3,2],false),(2459565876494606882,3,[2,3,4],false),(13889313184910721216,3,[0,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(0,[(2,2,3)]),(3,[(2,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,7,8,9,10,11,13,14,15,19,21,23],[0,1,2,3,4,6,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,128,256,512,1024,2048,8192,16384,32768,524288,2097152,8388608]
def s19_QM : List Nat := [1,2,4,8,16,64,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 11 11 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[3,1,5,4,6,2,8,0,9,11,16,51,7,12,20,10],[13,14,15,17,18,21,22,23,26,30,31,36,37,42,46,47],[53,54]]
def s19_d_4 := dS 59 [0x903f5132542d0ce513542d07e132507e13725ebd42d94d135cee588e245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s19_P 11 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 6 = s19_d_4.length := by decide +kernel
def s19_d_5 := dS 448 [0x863f51324642d21d51326513241ad6573f51324642d51321ad6b33f53241ad65393f3241ad6773f513246513721ad642d51324651220d454be132454be51324642d3c513265108e32465132b92f460ce5132465135d3f24642d513249e65137249e607e1324551324504f6f53f13245cd2f513246ebd42d51326ebd5137265134d3f24651321e3f46ebd5293f324642d65132608d5132465132e5d4642d94d5134694d51341ad6ebd94d132466d2f51324651324404f642d66d5134666d51341ad68d2f51324651324904f65188e24566d5188e246cee66d5324694d66d13246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 6) (nx := s19_x_4) (dH s19_P 11 62 [0x420a2488482d4113348a01d87a0046add663a8004100e243a0d2142005420965ad2022]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 45 = s19_d_5.length := by decide +kernel
def s19_d_6 := dS 101 [0x21d51324642d513246513241ad651372463c5132465132449e60a51324651322846ebd513246651324694d51324666d513246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 45) (nx := s19_x_5) (dH s19_P 11 246 [0x17b1e16b10552e4d0011d1a13b2b880beadaaad1a1105507227d000a1a4b0e1d15b50533d2727d2a2a4a0dca9a0e1d11d111b1010d151e474420e4fa11d1d0101d1001e1d1d4e63e0d55ddd0e11e052e371e62e0d51e0550e015d100e57662e3d052e01d510e01e56e33e0dd0e01ba0e0d4ad0a1e077d1e20e4d0e13e0d1d11e02e21ddd1e0900221dd13e02e29dd09001dd13e0d0d077d3e2d]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 12 = s19_d_6.length := by decide +kernel
def s19_d_7 := dS 6 [0x513245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 12) (nx := s19_x_6) (dH s19_P 11 35 [0xddddd0d0d0d3372727270e300d0d0d0d1e01e2]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 774877246442760896
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s20_B s12_B s12_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,5,[1,3,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[6,7,9,11,13,14,15,22,23,25,27],[0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,128,512,2048,8192,16384,32768,4194304,8388608,33554432,134217728]
def s20_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 := dS 6 [0x513245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (dH s20_P 1 1 [0x6e]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 783903137397275584
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s21_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_12 : SliceProp true s21_R s21_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false),(12297829382473034410,6,[1,3,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(6148914691236517205,5,[2,1,3,4],false),(2459565876494606882,4,[3,2,4],false),(3472328296227680304,4,[0,3,4],false),(3689292520605548544,4,[0,2,3],false),(9838263505978427528,4,[2,3,4],false),(11574427654092267680,4,[1,3,4],false),(14757170082422194176,4,[0,2,3],false),(93823560602965,3,[2,3,1],false),(5787213827046133840,3,[1,3,4],false),(14699973487531969536,3,[0,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_12
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(2,[(3,0,2)]),(1,[(1,1,3)]),(2,[(0,2,3),(1,0,4)]),(0,[(0,1,2),(2,0,4)]),(2,[(0,2,3),(2,0,4)]),(5,[(2,0,1)]),(2,[(2,2,3),(3,2,3)]),(1,[(1,0,3),(0,1,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[6,7,8,9,11,12,13,14,15,21,22,23,25,27],[0,1,2,3,4,5,10,16,17,18,19,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,128,256,512,2048,4096,8192,16384,32768,2097152,4194304,8388608,33554432,134217728]
def s21_QM : List Nat := [1,2,4,8,16,32,1024,65536,131072,262144,524288,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 31 31 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[8,7,5,9,10,3,12,2,6,17,4,19,1,0,11,21],[18,20,27,26,15,16,28,24,22,33,14,25,34,71,72,75],[35,40,52,58,74,81,89,112,13,32,41,48,49,50,51,54],[57,59,60,69,70,73,82,84,88,92,93,94,95,23,29,30],[31,36,37,38,39,44,46,55,56,61,62,63,64,65,66,67],[68,76,77,78,79,80,85,86,90,91,96,97,102]]
def s21_d_4 := dS 81 [0x413f11e1245e5e55d3245e5e344d245a1d11e1245eaa1d55d245a1d344d245a1d37e1245a13f53245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s21_P 31 1 [0xca]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 8 = s21_d_4.length := by decide +kernel
def s21_d_5 := dS 700 [0x513f16fd324616fd31c3f246516fd37264a40d5324640d53274d4653274d20d465693274d540d0a512460a53274d46ea4ad5134642d9a1324656a3274d46516a309e4611e5124511e516a2464ad516a34640d516a24656a3a9d246e5e16a3246353f16a324655d4cd5324655d515d3246ea55d56a24656a344d2464cd5344d246515d344d246a1d16a22846eaa1d13246eaa1d16a246a1d9de13246a1d55d3245a1d55d6a3246a1d344d245a1d6a344d246a1d1344d246a1d55d53246a1d5344d2464cd134bd246115d34bd246ea16a4bd24655d6a34bd2466a34bd44d24655dd6e53246d6e5344d24659a3f6a3246a1d16a324640d46d513264ad46d51326a1d1b13246537e16a246313f1a72f3246a1d132f1d465083f132465130c3f2462fd513246513b3f3246ac513726443f51324656b372556b6a32467e2f513246453f5132460fe516a2465172f6a3246ace51303e2651303e2004f6ace513246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 8) (nx := s21_x_4) (dH s21_P 31 124 [0xe43341e3432241620d266b0044224108fe07fe009a100d0a32b22fa18d1dca2b0fbfa0a2b0ecadfa0a9a18a0a109a10afa9a10afa22419ad0fb00d112112113211b1b3441e64405fe33d14108a8a02241040]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 67 = s21_d_5.length := by decide +kernel
def s21_d_6 := dS 808 [0x516fd324621d516fd324721d51368e24721d51372640d51324640d51372475137220d474a53724653274d45537274d465108e32465132b92f4652a3f3245516937264ad5132464ad51693247513209e4651693209e4721d0a5132470a513724751358e246ea5137247ea51693247ea0a512465132f3e46ea5132f3e47df2f513246516a3246ea963f513247513288551328846513722847db532459a1324521d516a3247516a37247516a693247516a228464cd5132464cd516a32475115d32465115d6a3247ea513246ea516a246ea516a32479de516a324755d56a32465344d24556a344d246516a344d247a1d13245a1d16a3246a1d516a324716a34bd246d6e516a324746d51372646d516932646d516a32471b516a3247537e1324651a72f3246516a32f1d47403f51324651399d2466513726ea65132476516a324708d5132465132e5d46ac51324656b324594d516a32475132ae3f46511b3f3246ea66d51324766d516a3247a43f5132460fe5132465172f324551303e2551303e246513fb3f24651324e3f465b62f32458cd516a3247]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 67) (nx := s21_x_5) (dH s21_P 31 1003 [0x6440e691e62e406001e900661e21ab10a0a58b2e020e6046a64de203ee00e46a6a440e6ace26e4341a38265a41e35e00bee14d64de203ee0834ea7abb047a7a0e92d8345accd41a1a0e923401e6d0d2e20e63b09490e400e7a90e1a2112e49418febc48c3447a41a44912421414454401e49dd317fe4b2d47cd0e0661e1a0e02e63e05b69c9b2e01e26ac002116fe121c2abd025b22d88d0e2d0a15fe14fe10fe0a6c0a0dfe221ab2de3266d03ee12662d33d2e266113fe12fe0ffe10efe15c212211fe148a8a448a8a40ac08b48a8a42c9a0cfecaca009ade509cd048a8a400ddddd9addd9a0e0dd005009b00d1b1bd00508b0d10ad0a1d10add5006b02dd33d446e61e8330e4d42e83388336e20e4342141818121d11c2e2332d3e31e29e133661e31e22e34e25e15d4e1221d1003e33e05e11e35e03e62e13e030e45a3e45a5a44660e40e5a0c0e40afe30e426435056d581507b5d5209fe2e4330e4d007b21121e50360eda0e6460e4a66d2e62e5dada1e5da03fed440e055e04a66d0e4a11883e4a1e3d2e34a66d02ee14e57e10a15002e61eba44d040e62124e5a555a64a4a3341e00e64a4a201e4a0e52e4a20e600a1506b2e022baa4aa2e40eaa0d0042114e40d0e43341e00e4a1121e05e34a66d0bee1d4d404ee200ee040b0b0e4d66401ee25e043349e2055001e51e01e263349e23e01e35e00dee12150a0a10a1,0x902fe44661e900e90e6210a0a5d40d044ea02fe44094430e42e3d0e61e41efebb4c1a443e1a6a6a4421124001e401fe00fe340341a0e42fc40e8440e844d24e48802ee31ffe2e3cb661dfede1330e40e60e80e344dd6e41e01e97e23e03e1a9e23e01e37e00dee131e404660e404430e4d4388333e4eccc3c1e7a0e4300881124001e43061e6a0060e6a0e600e6a61cfe0e60a0a60665643447a44049d22d4991e7a0e47a0e98e24e420e66ad64990e1a04fe660e0dc03e61e1a41a1a990e62421414e420e63]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 85 = s21_d_6.length := by decide +kernel
def s21_d_7 := dS 158 [0x21d51324651372463c513246516932460a513246ea51324651322846516a324646d5132461b5132465132f1d46d851324651398246651324694d51324666d51324697d513246cad5132468cd513246]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 85) (nx := s21_x_6) (dH s21_P 31 767 [0xdd060dcb6881e38854060456db4e7d5e722fe720fe01fedc1bfe04dd0d5b48c0e70e3838333ad88dd338838381e74c75a45a45a5a545a5a545a45a483342e706ee200ee0700d0e0d3e03a2e2d19e01e7d701e70e000fe01afe0e0ddcb4dd5b40e37c0e70e32322800883322332202e704043e05400540332d7a7ad1e0fcbe203ee0d0e030e0ec7e28e061a1ad01a1add1e04b3b61a1a20e62e201a1a3c0660c2e0662dd1e1ad60e0d4b3b221616225d1e05600771e0dd0066a6d0bc9e019fe3e2d4e23a4e25e02a4e0dce0d99d099d004b3bd00dd1e9dd0e0ddd9b9926c25c2e21d3ad22dd1d220902c00bfe07b3e0dd5d2ad005d006fe021e3d2e3d3266d309ee15e81188110e80e2be15e3266d2e3a4e11e3aae19e30e2d10e2be19e3222e302e1d1266d7e35e3a0dee11e35e24e33e202ee19e32211221122ae1be3d0e0d01ee2117e209ee11e7d2e70d0d2e30a10a1000a0e52e2a4e52e2a1e51e1d0e5d0e5d50e00e53a3a1e5d14e54baba44ba04066d10a10a2e6000a2e2a5e55e2ad0e530e50e0d50e00e50a0a0e13e54aaaa44aa040d0d10a10a10a10a1000a2a5e52e2a4e51e2ad0e530e50e0d50e00e53a3a1e5d14e540b0b404ee2004e53e08e2dd1e0771e0d0e0d3e03a2e2d14e04ebeb45e010a10a10a10a1e00a3e01e5ae0550055005500553e00e13e55e3266d00ee14e53e19e30a0a110a0a110e0a0e26e1,0x2e7db2e721fe66bb1e32e68381e7ea664ea4ea483387db1e7]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 19 = s21_d_7.length := by decide +kernel
def s21_d_8 := dS 6 [0x513245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 19) (nx := s21_x_7) (dH s21_P 31 40 [0xd77dd77dddddd773ad3ad3ad3ad3a2a77d2ad2ad2ad2ad3ad2a3a]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 788403644649240816
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s22_B s13_B s13_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,11,12,13,14,15,20,21,22,23,25,27],[0,1,2,3,8,9,10,16,17,18,19,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,128,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,134217728]
def s22_QM : List Nat := [1,2,4,8,256,512,1024,65536,131072,262144,524288,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 := dS 6 [0x513245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (dH s22_P 1 1 [0x26ee]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 9838318971186100986
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(17361641481138401520,4,[4,3,1,0],true),(18374966859414961920,4,[0,1,2,4],false),(17294086455919964160,3,[4,1,0],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,15,19,23,27,31],[0,2,8,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,32768,524288,8388608,134217728,2147483648]
def s23_QM : List Nat := [1,4,256,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[3,0,1,2]]
def s23_d_4 := dS 16 [0x5ae5124576e51245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (dH s23_P 4 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := by decide +kernel
def s23_d_5 := dS 6 [0x513245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (dH s23_P 4 10 [0x10d1e0113d2]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def stop_T : Nat := 67497711693201408
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,20,21),(1,25,27),(2,17,21),(3,19,27),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[1,2,4,5,3],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,5,3],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,2,5,4,3],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,7,[0,1,2,5,4],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,6,[4,0,2,5,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,6,[1,0,4,5,3],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446744069414584320,6,[3,4,2,0,1],true) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (723401728380766730,6,[1,5,4,3],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (9838263505978427528,6,[2,5,4,3],false) := mkSlice (w := 3) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12249977906276641280,6,[1,2,4,5],false) := mkSlice (w := 9) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (2459565876494606882,5,[4,2,5,3],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3689292520605548544,5,[0,2,5,3],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (17294086455919964160,5,[1,0,4,5],false) := mkSlice (w := 12) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (6148914689804861440,4,[3,4,2,1],true) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (17361376567555522560,4,[0,1,5,3],false) := mkSlice (w := 20) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (17361641477096079360,4,[1,0,4,3],false) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (578721382704613384,4,[5,3,4],false) := mkSlice (w := 3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (720586935663331840,4,[1,4,5],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (723390690314813440,4,[1,5,3],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (864704322795998208,4,[0,5,4],false) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (868068828377776128,4,[0,5,3],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (9259542123273814144,4,[4,5,3],false) := mkSlice (w := 7) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (9838113388281462784,4,[2,3,5],false) := mkSlice (w := 19) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (11529390970613309440,4,[1,4,5],false) := mkSlice (w := 13) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (13835269164735971328,4,[0,5,4],false) := mkSlice (w := 14) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (9570295239278626,3,[4,5,2],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (14355223815585792,3,[0,5,2],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2459528347070365696,3,[2,5,3],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (11574427651397386240,3,[1,4,3],false) := mkSlice (w := 37) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (13889101254044418048,3,[0,5,3],false) := mkSlice (w := 22) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[1,2,4,5,3],false),(18446462603027742720,8,[0,1,2,5,3],false),(14757395258967641292,7,[0,2,5,4,3],false),(18374966859414961920,7,[0,1,2,5,4],false),(3689348814741910323,6,[4,0,2,5,3],false),(17361641481138401520,6,[1,0,4,5,3],false),(18446744069414584320,6,[3,4,2,0,1],true),(723401728380766730,6,[1,5,4,3],false),(9838263505978427528,6,[2,5,4,3],false),(12249977906276641280,6,[1,2,4,5],false),(2459565876494606882,5,[4,2,5,3],false),(3689292520605548544,5,[0,2,5,3],false),(17294086455919964160,5,[1,0,4,5],false),(6148914689804861440,4,[3,4,2,1],true),(17361376567555522560,4,[0,1,5,3],false),(17361641477096079360,4,[1,0,4,3],false),(578721382704613384,4,[5,3,4],false),(720586935663331840,4,[1,4,5],false),(723390690314813440,4,[1,5,3],false),(864704322795998208,4,[0,5,4],false),(868068828377776128,4,[0,5,3],false),(9259542123273814144,4,[4,5,3],false),(9838113388281462784,4,[2,3,5],false),(11529390970613309440,4,[1,4,5],false),(13835269164735971328,4,[0,5,4],false),(9570295239278626,3,[4,5,2],false),(14355223815585792,3,[0,5,2],false),(2459528347070365696,3,[2,5,3],false),(11574427651397386240,3,[1,4,3],false),(13889101254044418048,3,[0,5,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(0,[(2,0,1)]),(0,[(0,0,4)]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(3,1,4)]),(1,[(1,2,4)]),(1,[(3,2,4)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(0,[(0,2,4)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(0,[(3,3,4)]),(1,[(1,3,4)]),(1,[(3,3,4)]),(1,[(2,3,4)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(19,[(0,0,2)]),(24,[(0,0,2)]),(1,[(0,0,4)]),(1,[(2,0,4)]),(1,[(0,0,3)]),(1,[(2,0,3)]),(3,[(0,3,4)]),(3,[(3,3,4)]),(0,[(2,0,1),(0,2,3)]),(6,[(2,2,4)]),(0,[(0,3,4),(0,0,4)]),(1,[(2,3,4),(0,1,4)]),(0,[(0,2,3),(0,0,4)]),(0,[(0,0,4),(2,2,3)]),(0,[(0,2,3),(2,0,4)]),(0,[(2,0,4),(2,2,3)]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(2,3,4)]),(4,[(2,3,4)]),(0,[(3,0,2),(0,3,4)]),(0,[(3,0,2),(3,3,4)]),(0,[(0,0,3),(1,1,5)]),(0,[(0,0,3),(2,4,5)]),(0,[(2,2,4),(0,0,3)]),(0,[(1,3,4),(0,0,3)]),(0,[(0,0,3),(2,3,4)]),(0,[(0,2,3),(0,0,3)]),(0,[(0,0,3),(2,2,3)]),(0,[(1,0,3),(0,3,4)]),(0,[(2,2,4),(2,0,3)]),(0,[(2,3,4),(2,0,3)]),(0,[(0,2,3),(2,0,3)]),(0,[(0,3,4),(3,0,3)]),(0,[(3,0,3),(3,3,4)]),(0,[(0,3,4),(3,1,4)]),(1,[(0,3,4),(1,2,4)]),(0,[(1,1,4),(0,2,3)]),(6,[(3,0,2)]),(0,[(3,1,4),(0,2,4)]),(1,[(2,3,4),(3,2,4)]),(0,[(0,2,3),(3,1,4)]),(0,[(0,2,3),(1,1,3)]),(1,[(3,2,3),(2,0,5)]),(0,[(3,1,3),(2,2,5)]),(0,[(0,2,3),(3,1,3)]),(0,[(0,2,4),(1,3,5)]),(3,[(1,3,4)]),(0,[(0,2,4),(2,3,5)]),(3,[(2,3,4)]),(0,[(0,2,4),(0,3,4)]),(1,[(0,3,4),(2,0,5)]),(0,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(1,1,5)]),(1,[(0,3,4),(1,2,5)]),(0,[(0,3,4),(3,3,4)]),(0,[(0,3,4),(0,2,5)]),(0,[(0,3,4),(2,2,5)]),(1,[(0,3,4),(1,3,4)]),(0,[(0,2,3),(0,3,4)]),(0,[(0,3,4),(2,2,3)]),(0,[(0,2,3),(1,3,4)]),(0,[(3,3,4),(2,2,5)]),(1,[(3,3,4),(2,3,4)]),(0,[(0,2,3),(3,3,4)]),(0,[(0,2,3),(2,3,4)]),(0,[(2,3,4),(2,2,3)]),(0,[(0,2,3),(0,0,5)]),(0,[(0,2,3),(2,0,5)]),(0,[(0,2,3),(1,1,5)]),(0,[(0,2,3),(3,1,5)]),(0,[(0,2,3),(0,4,5)]),(0,[(0,2,3),(1,4,5)]),(0,[(0,2,3),(2,4,5)]),(0,[(0,2,3),(3,4,5)]),(0,[(0,2,3),(2,2,3)]),(0,[(2,2,3),(2,0,5)]),(0,[(2,2,3),(1,4,5)]),(0,[(2,2,3),(2,4,5)]),(0,[(2,3,4),(3,0,2)]),(9,[(2,2,3)]),(3,[(0,0,4),(0,3,4)]),(11,[(2,2,3)]),(11,[(0,0,1)]),(20,[(2,0,1)]),(3,[(0,0,4),(1,3,5)]),(1,[(2,3,4),(0,0,4)]),(0,[(2,2,4),(0,2,3)]),(0,[(2,2,3),(0,2,4)]),(1,[(2,0,3),(2,0,4)]),(1,[(2,0,4),(0,3,4)]),(1,[(2,0,3),(0,0,3)]),(0,[(0,2,3),(1,0,5)]),(1,[(0,0,3),(2,1,5)]),(18,[(2,0,1)]),(1,[(0,0,3),(1,2,5)]),(0,[(0,2,3),(2,1,5)]),(1,[(2,3,4),(0,0,3)]),(9,[(0,2,3)]),(1,[(2,0,3),(2,3,4)]),(22,[(1,0,1)]),(22,[(1,0,2)]),(0,[(0,2,4),(3,3,5)]),(3,[(2,3,4),(0,0,4)]),(0,[(0,3,4),(1,2,5)]),(24,[(2,0,1)]),(19,[(2,0,1)]),(9,[(0,0,2)]),(0,[(2,3,4),(0,0,4),(0,0,3)]),(0,[(3,0,3),(0,0,4),(0,3,4)]),(0,[(2,3,4),(0,0,3),(2,4,6)]),(8,[(3,1,3)]),(8,[(0,1,3)]),(9,[(3,2,3)]),(1,[(2,3,4),(1,2,4)]),(0,[(0,2,3),(3,1,3),(2,2,6)]),(9,[(2,0,2)]),(0,[(0,2,4),(0,3,4),(1,1,6)]),(0,[(0,2,3),(0,3,4),(1,1,6)]),(0,[(0,2,3),(0,3,4),(2,2,6)]),(9,[(1,2,3)]),(0,[(0,2,3),(3,1,5),(2,0,6)]),(0,[(0,2,3),(0,4,5),(2,0,6)]),(3,[(0,3,4),(2,1,5)]),(0,[(0,2,3),(0,4,5),(1,1,6)]),(0,[(0,2,3),(0,4,5),(2,3,6)]),(1,[(1,3,4),(2,3,4)]),(1,[(2,3,4),(2,0,4)]),(1,[(1,3,4),(2,0,3)]),(0,[(2,2,3),(0,2,4),(2,3,6)]),(3,[(2,3,4),(0,0,4),(3,3,6)]),(9,[(1,0,2)]),(3,[(0,0,4),(0,3,4),(2,1,6)]),(10,[(0,0,1)]),(3,[(2,3,4),(3,3,4)]),(1,[(0,3,4),(1,2,4),(0,0,6)]),(8,[(1,0,3),(0,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[21,23,27,29,31,32,33,34,35,38,39,42,43,46,47,48,49,50,51,53,54,55],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,25,26,28,30,36,37,40,41,44,45,52,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2097152,8388608,134217728,536870912,2147483648,4294967296,8589934592,17179869184,34359738368,274877906944,549755813888,4398046511104,8796093022208,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,18014398509481984,36028797018963968]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432,67108864,268435456,1073741824,68719476736,137438953472,1099511627776,2199023255552,17592186044416,35184372088832,4503599627370496,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 188 188 4398046511103 22 42 4398046511104 (ofL [4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[20,26,19,22,24,11,21,18,9,13,8,17,53,6,15,23],[25,10,7,16,29,28,157,27,58,45,52,49,1,132,3,42],[105,48,122,156,135,59,47,149,36,133,41,37,102,131,152,104],[94,164,134,73,151,50,89,100,87,74,99,61,108,113,163,44],[153,124,129,145,33,43,103,95,39,97,126,51,32,35,46,86],[91,120,30,62,31,101,168,174,34,114,183,118,0,38,176,106],[109,57,98,121,40,107,136,119,56,127,146,173,77,88,96,110],[76,191,84,90,184,577,54,80,123,125,150,154,155,165,181,198],[240,257,263,790,12,78,92,111,175,243,245,253,264,266,489,621],[711,793,794,795,807,1164,1427,79,116,167,188,192,217,229,244,260],[272,446,487,507,597,653,700,710,732,816,871,891,1004,55,64,65],[69,190,196,200,202,203,215,218,220,228,239,241,242,249,250,251],[256,265,330,397,425,439,444,445,449,462,464,466,471,472,477,505],[514,529,530,541,575,605,609,619,625,637,650,688,698,731,733,782],[792,817,844,848,872,887,888,915,939,1005,1006,1013,1103,1172,1177,1183],[1236,1237,14,66,67,68,82,128,162,169,170,172,185,186,197,221],[223,224,237,238,248,262,273,274,279,282,283,329,349,383,409,411],[413,442,443,448,451,452,465,467,468,473,478,491,498,509,520,538],[539,540,545,578,581,583,589,595,603,611,620,622,633,635,636,643],[647,649,651,666,667,678,693,702,708,725]]
def stop_d_3 := dS 43 [0x4cfab2d04d8a931d044cfa704cbe628041938e1d284]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (dH stop_P 188 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 5 = stop_d_3.length := by decide +kernel
def stop_d_4 := dS 1033 [0xaadb697055697e8e058de81e5c4058de81e2405f62f9bc8205f62f39b20530ed8a9205a9120b2f05d8531d8805681a3d8805d89a31d40598d1a3d40568b9c8084561db9c808453cdfa12805fa123e28054afab2d2805b2e9828805fa48b2d28054c5b2d39054cfa392054c5397057cd4c39205994c392054c5b74055de4c24056cd4c24055ce613059be8b6305098b6305619dd7805e8d61780509ec320561c9d78057eda8d320591d386135b3dc0e613509e862805a4d61780561e3e7805d9103d280538633e2805a4d613b0509bb62805d90932805a4d3861353867c280567c5828056183e2805f0e612805677e3705637e8e05a91331d0509a930805a91587805c0ea9130563ccd5d056320a2f05386113d05635c41d056308fdd0577d39d120539d19b0805d8631d28052ad8a920577dd862056b9c821856b9c8084561582860d5abe6320561d3e280590e61280553d38612854c6987054c639205b2e9824051373a2f054afa30805fa3241d0538fa12805fa15828054afa72805fa48728054cfa2405d0e6178054e2f3813253896e61350980d62053880d43d6150968c2056cfe370538fb80d625fb68c54d05193880d1251938a2d32501d0967805fae629bd051938bc1285bc1764e056175b2f056173a84d561582884d5cbe63205386e1d28056e1d5828051938e1d32519e1d72805386163e053ad63cc0516e630805,0x577e69705]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 5) (nx := stop_x_3) (dH stop_P 188 20 [0xe37fe61feac61fed77fe77fe0ed77fe77fe7d60fe0bdf60fed60fed]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 111 = stop_d_4.length := by decide +kernel
def stop_d_5_0 := dS 1533 [0x61320661323c2fc6d66132804f0661323edc6d661354d0c6d6ac6121c06ac617780661372a2f061938ac1326ac13725d06ac13218c6d63863fd132638613279e638642e13060951d6320651d6173a063851d61280651d6158280605e3861326386138fd26bc617780661374a2f0609bc63206627e17206bc6173a0638bc612806bc615828061938bc132619bc172806bc1264e406bc13725d0679aad61326aad6137086aad613582679613284d661370884d661358284d6612281884d66125b2f4066123a484d6610828484d661728084d638e1e6130638b1e63206796e1d32066e1d370806386e1d32066e1d3582066e1d22818066e1d08284066e1d7280519e1d3720619e1d228406dee6137066dfef83206386fcd132638613269e66ecd13ab06386ecd130666e613218666e61370638652e12063861f2e2064a82d63080682d63241d06193882d1326194a82d3206386192e3066163e218066163e7052a9f2f6320666b331d20661aa3f3206cf2f6132063ad613080661326e3f063ad6fc320616e637206f4e38613266131d3f206386105d326bf2f6132062a605d3206619fd2180661272f9fd2067a3ad6320666b37cc0666b35bd2066472f372066f8372f32066f805d9fd2066fc6b308066fc05d320616e6320566bc82180666bc808406605dc82406192a6b3206193816b326193ad13206196bc82406192ae6b3206,0x386a2d32066a2d358206381a6a2d32622e6a2d320643d6a2d3706d1e6a2d320619381a13261980d1720619a2d3720638659d1376659d137f9638659d132638613289e6382fd6120638613bd706613bd70f9638613bd20601d61331d06fe2f61320601d0963080601d6158780601d135800d0601d100d78406613080f3f06613589a2f066f8462f320661d93f320661327bd3ed66132be3f0661354d7bd06dd2f61321866132704f0661323edcbd661354d0cbd6fae63247d066129bd18066126a2f9bd066179bd0561747d9bd0638613747d60f2f61370661372f3f0661374f3f06613747df963f2f61370618d61323c2f618d61323ed618d61354d06b43f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 188 136 [0x7bfe20fe37bfe330ccf7bfedd1130e17afeda1d1a1da1a0e1309fe0c9f10d62a1e1331144fe3c7712a1667c4fe45fe79fe0c2f78fe0c1f79fe61fed337fe0c7fd2aba78fe78fe4c4c45fec4fe78feddd4c4c2a0c2f61fe0c1fd30c1f60c1fdd001e2a37fe71e2ad37fed160feda77fe1d10112e2adada20fe20fe12a3312a009fe09fe770bdf20fed20fe60fe2a2ad62a1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 := dS 1501 [0x27818690d6177806196177806190be38132638e0e6132619e0e613261909632067f2f61320619380a61361938613286613764e0661da235d0619acd6132661c8235d0619b890d1376193890d132661325d88066121ed18066171ed05196f2f63206196171ed066121ed35d0661392f235d0661323e3f186e0e61321866123b18f0d6b8613c5d186613abc5d066127818f0d66137892f062ce613706617780f0d6d0e613080638613c5d06e0e61320679f8d61206f8d617080638f8d61206f8d6158206796189d2066189d70806386189d2066189d582067919d6320619d63708063819d6320619d6358206b8669d32186669d3ab206b8669d370638669d32061a617780638dcd1a1326381abfe13266e73f13206380a1a6136381a61328696e613706acd1a613261fe6124062fe13720643d613ab063843d613063843d1a6136381a613bfd680d61708063880d6120680d61582063880d1a612680d22e6120680dc6e6120680d43d6170680dd1e61206618c7080638618c206618c582066f8488c20660c18c206381a618c2622e618c206c6e618c20643d618c706fb63ab206b8fb6370638fb63206fb6328806fb63728066cfe3240638fb1a6326fb6328a2f06fb637bfd06fb80d6720642dfb68c206fb68c7206fbbcd8c24061fdfb80d62061fdfb68c206fb80d6f820632dfb68c206fb6f88c2061fd80d612066a2d370806,0xd913392066112db5d2063cd61320661a0d28a0691d619820687d612280661982abd066198088806b4d6128406386198280661985828064a6987280653d61728066122874e066139082806a919821806a91980840629da998240687d64832066489828a06648982184966489828806648987280664839228064c6982406a94898240679e3d13206e3d1218ca06e3d1324b061323a2f406e3d137080638e3d13206e3d1358206e3d128a05e3d1218049679fa13206fa137080638fa13206fa13582064afa32054afa37206fa12281806fa10828406fa172805fa4837206fa4822840638e6d6130690d6123b18690d61]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 205 129 [0x1d0e1f7dfed62fe0d8fd10109fe09fe0e7c7fe7cfe7c6fedd0d6fdc5feddada02a7efe7dfe8c62fe8c32ad2a2ad8c1e30d8f02a62fe62fedd0e07cfe2a2ad0e2aacac7cfe8c3dd70d4f1179fe2a2a0c7f2a2a12a2a45fe0d5f12a1d12adada45fedada2adada17712ad0d3fd3310d1f2a0ccfd70d1f0cef0ccf7d77d0e630cffd0cef1dd2a3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 := dS 1481 [0x3741d06aee6132061b63241d066483278d064a632067d661308bbd0663237dc2d066127b2f1806612f9d1806617f9d05e96fc30806632fdd053833d6120677d61c8206b861c8180661c80818063861c820661c82bb2f06619bc80806619b17d20661b9dc8206e96c821806e96c80840639d1c82180639d1c80840615e39d1240639d19b20592d1c82180692d1c80840692d117d240677d6132066139b0806613b9d206cde6132062a632f92f06d86331d2062ad862ca066132c92f066137a3d06fde6132066132e92f066132d92f0661308edd062ad862049691dd8612062ad8622806612282ed06d8612abd06d86108880638d8612806d861582806d8a9121806d8a9108406d86c821806d86c8084067961b932661b9218ca62a6b93218661b9324b6d91b9324661b93708661b935826bbe6132062a6b9320661b928a0661b92184966c9b9321866c9b9308466b9c824065cd1372065cd1b93218679613260d661370860d66ce61320661358260d66122884e06612281860d6610828460d661728060d661d62f3206d9104d32066104d08280661f3d2ca062a6f3d32065cd1f3d3206386196d306ede613206613f82f2066132d3e06137c3f2406613b82f20690e6132060cd61308066132a92f064a639808066398241d0653d386132653d4a63206613592f20638613a0d26fbe613206618dda0d2066112dda20661343e206,0x4a635c054a630802c663241d02c66372fdd066062f132064c61370661362f32061b2e32406d3d637206d3d6162f320650d613ab063850d61306b8611dd30638cb612063861da20663d13ab206b863d137063863d1320663d132880663d1372806b81a6d321861a6d3ab2061a6d32c1d061a6d32180b6b81a6d3706381a6d32068b6f81306d9f8562f3206d9187e3206eeeecf83206a9f813080629da9f83206d9e9f832069cd6f83206ecf84832064c6f83206a9f8483206d9c4d13206b8662e13066ee613206ec0c132063ee613206a90c13206b88ad6130611d63278d0661a7e37061b6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 228 94 [0x11c9fe11e3fbc8fe1dc7fe0e360def3dafbfb0e3620fe0320fe1c8fe2ad000e8f0ecf1fb110ebf2ad0ebf2a2ad60eda2a0e8f20fe0eaf20fe2e10e9f1d163fedd0e7f0e6fdada70e7f0e6fddda1ed66a6a30e3f6a6a0e2fdada2adada7efe7ffe0dbf0e1f2ad0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 := dS 1469 [0x80661321b2f0661354d3a06dc61210d0661210d3b0691d6130806a4d6130806096308280661308e3e06e861088806e861582806610803d2806610888780661081c2806615878280662d6178406d913088806d9e8128406130800d88066173a780638615fd280638617fd28063861373a6613719e0661373af966f2d372806a4d6135806bb6158280661583b280609635828066358d0d2806d9135828063861358286a4d6137060963728063806d612806617280dfd6617280c4e62de617056a9d728055a6173a065a386128065a615828066123a22d0661082822d0661b0d28180661add280567c228180667c082840667c728056123a8a066108288a066173a049638612804966158280496dad6172806db6218ca0638db6370681ddb63706db6370f96db6358706db628a05db62180496db6704956d1d308180675d1218ca063875d1370681d75d1370675d1370f9675d135870675d128a0575d1218049675d1704952aa91320600ea9130806a913580806e8a9108406a91087840613085a2f40632da9130806a91323ed06a91354d055ee6132062a6321a2f06e96331d20661308d5d066fc32d5d06d995d13206613a3e2806613754e067a632d5d06613244e06613cc88066135bd2806e9637cc06e9635bd206615c13d180661bdd13d0561213d1806613492f20661713d051cd6137062cd6130806386135c067ce613206,0x73d1218ca0673d1324b0673d13708063873d1320673d13582065a61778065a0963206613c9d08066127822d0638613b0d06386f4d32067967c320667c3708063867c320667c3582068be6328a0661383e206f0e61320609632049673d128a0561ba21c0661ba77806096ba320616d61720638b7d613066136dd2186380a6120d06613a5d93e06a8d632eb06612eb8a0661264dca06a8d63264d067ed13264d0691d6135806dc61582806616bd281806615828ca0661322b2f0661331d2806b3d61354d064ae61320661393e3a063c6173a06616973a066121c3a0661210d7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 239 190 [0x3cda152fe12a120fe17ffed12a85fe84fe7ffe383fe1cafe048feda76048fe6ad3d10eaf50fed00e1103f165fe64fe51fe1102f1d747fed014ffedd8d10da0fcf0fff0fef7dd51fe44fed0fcf44fed33da0f6f001a1a001e1a185fecafe83fe84fe001e1a84fe84fedd002e1add4c4c002ad002a3c33d0e04c4c72a3da72ada33c3c2e70e9fd3b7c4ffed87d87c3fec3fedc3fe2a2a20fe20fe02a046fe81fedd180fe10e010110e2aacac1180fe10e010110e2aacacfb2ad11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 := dS 1480 [0x61203d7806d9e8121806d9e81203d06d913203d06d912781806d9121c7806d91321c06130800dc1d068b1300d4062f2f13200d06093200d051200d7818061200d1c7806127a2f00d780613200d1c06e86108fa2f06b5e617780686e61778068fe6177806e86177806d9177805d91377806d961778061f2f130800d0661700d7806d913700d0638e8d61326e838612063861278063813200d0638dce63206386333e20638c73f1320650e682e32063861772f2063861182f20638f73f1320638213f6120638263f6120638e23f6320638253f6320638617780638d8d613263849d61326b0e6137f96b0e613706617780f963861308f96c3d6370806c3d63708f9638c3d63206b86f2d3706386f2d32066131bd5806bb6123b0609b8632060963200b609ea6320609632280609bb620509bb6320609623b05096323b06d9093205d90963206d8d613206c3d6358206bb3861206386123b0609b863706093863206096320f9601d096320638632d0d06d9381325d93813206d9386132640d617780661374b2f060940d63206386132ddd6386132b4e6ffd3861326386132e9d6386130820d60963220d0638ced632063863a9d2064a6320efd638613241d6e7d63241d06386132a4e661962f37069ee61320638eed6120638617dd20609296320679ec132062aec13206ec137080638ec13206ec13582063feec137067973d13206,0x614d358206ec86d321806ec14d321806dc6123b06dc096320609632ca06614d218ca0609624d32066ad612180661331dc0d066123b2f18063ce6132064ee61320656e632180679e8d613064ce6132060963ab206dcd61354d066e62f324b06fee1324b0649d61354d066b73f1320661331d00b632e61354d0632d8b613068b6139dd068b6134c2f0600e8b613066139dd08068b6135806e8d613080609630800b6e86108c1d06e88b6140609e86205e8612ea2f0609e863206aae612780686e6121c06610878c1d068b617840661587800b6ebe612780609627805096327806e86121c06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 265 90 [0x20fe31120fe0e10fbfbdd10bf110cf853fe1d1165fe165fe11dd1017afe1100147fe47fe81dada1a112a4e186fe12a112a113e20fe10fef0fef1151fe1346fe146fe120fe20fe144fe1144fe7c20fe46fe46fe1187feda2ad62a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 := dS 1582 [0x39206133929c06aa13392064a533908065339241d06ed2f5128806a9198210d0629da9982880687d5128806a919808880651d3e28406aedb4d128406b4d510888066819808880668b4d12840690e512840653d3851284662d5139080680e5139280668139082806d03f51392063cd513928065123e3928064a5b2d392806fa139082806fa112d22806fa1b2d280591d5139206595139280680e5128406385139280651395828064a53972806b4d9a10840698d198084066848339206538c3f39206fa48312d206fa483b2d206548fad39206a9489828806548b2d392806fa48392280654839728064c59874064c5392054c539240626e4c524067cd4c9824064c5483920626d5fad240626d5482880626d4c5240626d9a482406fa4839da2066cd26dda2406523f4833920699489827d406ea99483920699489824dbd69948982880699483922806994c9824067cd48982406132de3f4064a5b3084065b3241d406595b12840662d5b108406aed10828406385b1284065b158284064a5b7284065b32cfd4065b48fad24065b487284064c5b24054c5b482406ea6cd4824066cd4822840679bde63206794fe13206796ca3f3206f5d6131806bb38612186386123b186093863218609bb62180609623b180638632d0d18662d0d3b1806d938132186d9bb121806d9123b1806d909321806d932d0d18060930d6320679614d3206,0x92d139b080692d13b9d20629d92d39b20692d4839b206d8531d2840630ed8528806512880b2f06d8a91210d06d8512b88062ad8528806d8a9108880668d810888065108a3d880662d51a3d406681a3d28406d89a12b4062ad89a240698dd81084069a108a3d40668c93a3d40677dd85240668d8c808406e0d1b932461b9329c46aa1b932465c9b932b4668c9b9308465b9c8218465b9c8084561dc9b93084661db9c82406d7d1a2e32061329c460d6595128460d66810828460d6515828460d6595104d2806be2f132406f03f132406abe532406135c3f39206de2f1339206b03f1339206fa1343e206fa28d339206ae2f13392069cefa13206fa112db5d206fa13b2d08063cdfa13206fa1323e2064afa3b2d206e0d13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 271 142 [0xdad121f0eaf11ff123f121f122fdd0e9fd120f120f11efd111ef0e9fd11efd0e8f11df4a11df0e7f0eba0e6fd0eba11cf1a11cfd63fe7ffe2a7efed0fe8ccffe3afe3afe119f02a7efe0dbf0e3f20e2f0e1f0d0fecffe0119fcffecffedd0e0cefe2a2ad0e2aacac07dfe62fe0d8f5a5a3cefe8c3d116fcefed115fac114f7cfe114fc7feccfe4a4a2d6d6113f2d6c6fe0d6f66fed66fecdfe610ff4c3cdfed10ff7efe0dbf7dfe62fe0d8fccfe7cfe4a4a2d60d6f6d10ff6d0e187fe6a6a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 := dS 1587 [0x66e2f13088806680932840668103d2840668e81088806681088878066862d17840613089c88069e2f130840659139c2806e819c284065171c3a0638533e28406a4d513b406095953280609bb528406aabb128406aa09328406a4d3851346aa3813284659512822d065957c28406687c08284063857c2840657c58284065951288a065173a8a065183e28406f0e512840668104e2840662d518bd40638516973a65169719e06516973af965f2d6972806a4d51697060956972806aa16972806577e37406aadb37406537e8e406db578a0538db56970681ddb569706db56970f96db5695870645d9a12b4069a1331d406099a308406599a1784069a1587840698de810840698d108784061308ee3f4069a132e3f406c0e9a134069a133d3f406a913244e06a913cc880653ccd5d4065320a2f406385113d406535c41d406d23f1328806a9ead483206a9f52f132061b2e32880681e55c40581e5240515a3f328806823f1328806991308880616a3f32406179d7b3206179d328806923f132406d6d13288065308fdd40665ec8d1084061c8087a2f0565ec8d12406c8d519b08066819bc8080692d19bc8080692d19b17d20692d1b9dc820639d92d19b20629d92d9bc820677d519b20668e9c80840692d489bc82065de26ec824061fe51240677dc1e1240617e1c82180617e1c808406c8df6d10840665e1c80840668139b0806,0xe0d45d12840691d516970691d61370691d616920691d3851346b3dc0e51346b23f1328806dca91210d06a91210d3b0630ea913206a91326b2f06a6ea913210d6a91325d8806a913210d99e6a913c5d8806a9793f328806243fa932880629da9ead320645d512b8806e0d132b880609d132880651331d8806a9132b8806e6e13088806273f130888065135e3f88069fe13088806fbda9130806a9130810d0620ea9130806a9ead130806a6ea91308886a913088899e613085a2f8806d960e1284060953088806aa13088806e8a9108880609e8528406aae8128406595103d280670e51887806a9108887806595188780659511c28065158887806a4d517840651e3e7840670e517840698d62d1784067ad1308880613089e3f88]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 293 102 [0xcbfecbfe105f123f50fec3fe121f50fec3fe8747fe64fe765fe47fe4ffe04ffe103f102f51fe47fe86fe0fff51fe0fef51fe0fcf44fe85fe84fe83fecafe00128f129f12af0f7f129f3c128f0f6f5a5ad004d33d711ff50fe64fe4ffe782fec3fe81fe46fe80fec9fe66118f22e16d22e16dc8fe2e5a1baba110bbf5a5a0ebf2aaada6da0dad8c6a5a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 := dS 576 [0xe0d121cb6d06e0d1321c06f5d613406bbf5d51406f5d513b40609f5d53406095953c0d06f5d53d0d406aaf5d13406aa38134c0d6aa14d3240609d4d32406dc586d7b2066ad586d24066add4d12406803f5134065ce5134069be8b53406098b53406e8ccd108406519dd78406595178c1d06d5e5178406e8d517840668e88b1406688b1784068b139c406e8f63f108406b5e5171c0668171c7806510b3f24065d83f324065f2d32eb463e2fd8d53246d8dc3d532465f2d32ddd462be3813246e807d1084063807d1308460907d3240653241d4efd617b329c060957b3206096c3240651c9d784067c329c4066816977806681378bd0688d380a6136380a676d136d2da8d32406b8d13214e06a8db8d532069eda8d32406516970ed0661370ed06]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 111) (nx := stop_x_4) (dH stop_P 299 18 [0x87fe10ef10df10cf710bf53fe744fe77c20fe87fe87fe52fe0e48fe1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7)))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 1106 = stop_d_5.length := by decide +kernel
def stop_d_6_0 := dS 1583 [0x32eb2f0661321884d6613082484d761372084d7612284084d7e1e61321807e1e613706b1e6321806b1e6372066e1d3218066e1d30824076e1d372066e1d22840619e1d32406613218a04f0765d613ab207dee613240765d6132c1d076dfe132407b865d6137073865d613207b865d6f8320765d6f83200b76fcd13218076fcd1372076fcdf83206043f6fcd1320761372069e76ecd1321807b86ecd134076ecd1370666e6132407652e121806652e1720661f2e2180661f2e72067982d613207613218cb2f0782d613708073882d61320782d613582074a82d632064a82d63720782d648372071982d13720761c7e3218661c7e372076132cb2f0661321859e661372059e76192e3218076192e37066163e240679616b32073ae6132063ae613218072a66b32062a66b321807616b324b0761372f32407af2f6132407d916b32407616b37080738616b3207616b3582073ad6132063ad61372076fc6b37207f4e61372076105d3218076105d3720761272f05d3207619fd24066105d9fd240761072f3218077a66b3720766b3202d0666b3cc24076472f32406896f86b32076f86b3082076f805d32066c96b3218076c96b3084076c905d324076fc6b320666bc824061916b3218071916b3720719105d3240719c96b324071916b3235d07191ba3f3240756d613ab207b856d6137073856d61320756d6132880756d61372807,0x61372079e7642e1321807642e137067951d6132072a51d61320751d613708073851d61320751d6135820751d61228180751d6123a40751d61082840751d617280651d6f848320751d60c132076132304f067961334d207ad2f613218076134d218ca0761334d24b076134c3f2407203f6132407d91334d240761334d708073861334d20761334d5820705e61372076138fd218076138fd7207618fd8c2407613882f218076134d28a0679bc613207613218eb2f07bc6127840761324a2f407bc6137080738bc613207bc61358207bc617220d0729bc617207627e1240629627e12407bc612281807bc6123a407bc610828407bc617280619bc13720719bc1228407bc1325d2407aad6132186aad61308247aad613720761]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 188 820 [0xcd86fe9772e947fe86fe99dd817c5a5a000e5a000e63e4c00d51fe9000fcf3e4c0fef51fe83fe0981d7c1d0cafe6ddddd4c4c0e10d0e11a112e1a1e31e11e31e01a1d14e74e0b00d82fe081fe003e92e364fe082fe46fe06931addd1e080fe0e1a2e2ac9fe4e30d0e1ad00d06e2ac8fe73e6993d7d2e3933110e8f2a2a1a1a5a0ecf5ffe5ffe111a1a5a0ebf0e5ffefb1a5a08d0eaf0e9f0e7f7c7ffe0e3f0e1fbfb001d11e5d358112a131e54e30e5812a1d10e6f95ffe5ffe8dd0e163fe12e31e2a3e7dd081e1551e057e71a1d10e03e17e71e177113e75a1d0e15e2a3e7dada002a0e2f0eda18c7fe0def7c0eda7a7a13b7a7a2adc6fe33da0e2a0edad2eda78fedada0e10d4f53110c9fdd3c10995eda11001104eda003e9817c10da0e10c5fed12a2e17efe0e2a114e30d5a0e1d01e2a15e6dadadb150e30e11e300cffd0e061fe0e3d2eda2dfe61fe31db50db79fe06a0e13c0e2a7cfe1045fe30d3f0d1f37fed0d0f5d17a7a2ad000ccf4e2a77fe2e3d0d0f3e00d5f1e3000d5f0e0d02ad2ad1dbdbd0e00cef0cff0e32ad18d105a0c4fe3300cdf0e0dba330d5a5a3e60d00c7f4c4c11d7bfe7afe0c9f57afe990092edadd990ddada92edad00645fe2a2a2e0d0e0c4fe3e350c3f345fe00c2f0e0bc4fe0c1f912ad0d00e5d1eda0d2ad2e2ad1e60bdfda1e611bad3dd3ba733dbadbaabab133fb331331eac3301eac,0x815a1d1d10e0b11e03e3772e09fe5a77ccfe7766fed0e766fe30e7cdfe1a766fe1a75addd0031e2a770e5a2e7110e5a1e02e70011991e2a3e4c96a0e10e5a10ff10efdadad1dbdb1a9d15a5a995a2e4c102f0fff150fe0e5a0010df6160610cf11d47fe0fef1d18164fe52fecbfe0f7f7c0f6f4ffe7cba48fed386fe51fe13b66182fe0e7112a71a353fe990d0091e7909979748fe0770fcf681fe87fe84fe685fe48fe83fe5a46fe1addd0e01e0b105f1e70e1a1e0bcafe1a1a10e080fe00e7d105fbac9fe103f5ad3c8fedd63]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 := dS 1614 [0xd1321807659d13706659d137207743f659d1320761372089e72fd61218062fd617206613bd21806613bd705613bd72062a01d613207613218104f0701d61358080701de8610840701d61087840701d130800d407613089a2f40761462f3240701d6f813080701d6f848320701d60c132071901df81320701d13c5d40661327bd18661327bd184732d61327bd076f81327bd07613218cbd66132184cbd732d61320cbd76f81320cbd761348e2180761348e08407657e321806657e308406697e3218061997e324068ae6132068ae61321807613247d180761326a2f47d076129bd40661247d9bd407613747d06386137e5d0781d6137e5d076137e5d0f97613587e5d0719132e5d18071913247d40719132e5d35d07191323f3f407613218204f076183f132407b885d6f8130718d613218618d6132184742d18d61320732d18d61320718d6f813207613218c6d66132184c6d742d61320c6d732d61320c6d76f81320c6d7613c3f240661313e2180761313e084076132c3f240779ac613207ac61218ca07613218b04f07ac61324b07643f6132407ac61278407d9ac13240761322a2f407ac6137080738ac613207ac61358207ac6128a06ac6172049719ac132180719ac13720719ac13235d07ac1325d240719543f132407ac85d1321807ac85d1308407d9eac132407ac13240c6d763fd132180763fd137207193fd132407,0x1a13720f0d72fe13240622e1a613207c6e1a613207b843d61340743d613706d1e61320643d1a61370743d9ad613207d1e1a6132071a61328a2f071a6137bfd0780d6108240780d61720680d1a61720780d1a6f8120780d9ad6120680d43d612407618c082407618c720664818c24076f818c2061a618c72071a6f818c2079ad618c20643d618c2407b8fb632407fb63720629fb632407fb63228407fb1a637207fb9ad63206fb632bfd407fb80d62406fb68c2406fb638c24071fdfb1a63207fb1a6f83207fb9ad613207fb80d612407fb618c24071fd1a6132076a2d30824076a2d372061a6a2d372079ad6a2d320643d6a2d324076a2d8c2406191a137207191af8132071980d1240619a2d32406613218d04f073808d61370708d61370f973808d613207659]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 278 702 [0x4f9775a1addd3e088fe4e7d170f1a16ff1a15cf088fe5a156f0153fabab61e7d16ffd153f00d0d16ef716cf1a6975addd773e2a1e716bf716af00976daad2a2a3e7d166f5aba5a015af2a0154f6ba61e9dbadba66d7ba164fd1d1d1e1161f1e31e1931dd39d1d1d2fe115ef15cf15af00e90e6a1e51dd9909fed91e09fe158f99ddd9155f157fdd33156f154f1331e109fed0153fdd6badba133152f0150f06932addd5e0d1fe2e3d14df2a14cf0b0b2a1d1fe1e3d14cf1e3d0d991e2a90e4cdba88fed1fe00eab997dabab0e70e93d2e3911148f1b143f1b1b3181147f142f146f145f144f141f0e10e3dd1e188773e31d10e3c3381dbdbd33e13e71a1d4e15e71e177113e7d1d15e75e305ee75a15a1d0e19e2a5e710d1d097c13dfd13cf8139f13af176a1d13bf6a183d7d6a1dd90137f138f0e30e1d103101d331993e6a0e70e9099db1e9001dd0d010119d1e903d0dd33100e199111e51e30e96e18811003b3b003e90e3993c3c2e390e30e11e30e712ef330e712dfdba337d1e5a12cf75a1e67d012bf73312af126f129f127f77dd73e3d0b2f3dd3dd3da08dfd75ada33c3cba3ba77baba70993fbfb111e300d7c7cddd0017c7c1199111e9cefe903317c7cd331d0dd33101993e6a9813633dd0fe06acffe11d1d119f116f115f114f7cdada13b0e977900e93e2a753fe5a3d3c118fd3c7cefe1a31addada0e7d811e7,0x17bfba730e933d2e32e913c172f168f114ef33171f167f10e3badd0e10e30e5a1e3ae06fed170f166f114df80e116ffba114cfdbdb311a5a15ef2abad11a5ad2fe2a176f017]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 := dS 1583 [0x27840719b86137071961370807193861326193861320719386137271961372f971961358207194a613207190a61370719613288071961372807196d1d32407613264e4071961da2407196f84832071960c1320719613268d074f2f6132407196fc132071961c824071990d13218619b890d132471990d13720719bd2f613207192ae61320761325d21807613725d0661325d284076121ed40619613725d0719613ec3f207196121ed40761325d235d07196130d3f207196137992f07613e2e21807613e2e235d07196f867e3207196193f132071961392f2407667e13235d0723d613218f0d779613218f0d7613218c0df0d761358218f0d77961320f0d71ce6131806613c5d1806613fc3fc5d06613c5d21807b8613218f0d7b8613c5d407613892f2407613ab20f0d761308218f0d72ce61324076127840f0d76137c5d06b861370f0d76137080f0d7d0e613206d0e61372073861320f0d76135820f0d7f8d6121806f8d61082407f8d6172066189d218066189d0824076189d720619d632180619d6308240719d637206669d321806b8669d32407669d372061a613ab2071a61278407b81a6137071a61370807381a61326381a613207381a6137271a61372f974a1a6132070a1a6137071a613288071a613728071a6d1d3240796e61324071a61da24071a6f84832071a613268d076d73f1324071a6fc132071a61c82407,0x61312d20661399d21807613b2d206619828a066198218049761a0d24049761982281807b3d619824076198288066198082840761987280653d61228407613922806a919824066483982180764839872076483392066489824049764898228407e3d132180689e3d132407e3d13082407e3d137206e3d1240496fa1321806fa13082407fa137206fa1228406fa4832406bee613218076132185c2f07386b1d132070fd613218076132fb2f06e6d61321807e6d61370623d90d61321877990d613218790d613218c0d790d6135821877990d613207b890d613218790d613ab20790d61308218790d61278407b890d61370790d613708073890d61320790d6135820761372ce3f071979613207192a61320719613ab2071961]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 380 895 [0xec7fe37fe3d344fe1124fe14bfdd1a8f14bf3195f44fe0b4f0e140feba0e140fed3c3cc6fe312a2a11dd15a5a1adbdb1a7f8d33105f1adfdbdb5a5a0db18dbdbd6665fed0e3db118dbdbd312a1012a0bdfd15a1030e98afedd317bf10edb60fe10e30e101a6f984e11a5f15a3e13c3c11118f103fddb0191d1e5ad113e61a3f840fed3c3cd1a2f0e17d940fe311990331a1f0e17d940fed0b3fd7dda3933b1194f190f18cf13b16e33edb11d6fe91e12e90e788196f11e73e133112e7d6fe119119340fed6fe188f3d819cf119af7c7c12cfe2cfe8d1b5a5a0b0b187f33b7d5fe9d4fe96a0e5a0116d685fe5a1198f6188196f13e73e133111e77c5a5a0b0b186fdd197f1193f18ffd18bf17cd773e324fe24fe8e340fe7cd192f18ef18af185f833b1d191f89fe189f1dada33d191f1e35e7193f3191f93675addd3e35e700d89fe003e318ff089fe085fe931addd1e05e300d189f5e318bf0189f06932addd1e05e311188f911771e33e733d186fd1d1d11e71e13e71124fe17af3c3c1a1a5a165f2a184fba7716ba1a1a5a164f2a0e3d0e318176f16ef1152f180fd3fe1178f177f1173f169f15ff14ff40fe14bfd33d130e24fe14bf179f7c175f16df163f151f0e31e1094f1102a1331dd05a12a2a1aba1a1a6162f0d3317ef1a1a5a161f0ba0616d3c3c00dadaba77103016bf3310ba1a1a5a10ba00d02a1012abad610,0x110d1e31155a1d0e12e0b2a2a1e14e301e4f2e2adefe1e01c6f3e4c05ddfe1c5fd0d94fed593fe67fed015a1e0f0e091fe3e61eacd94fedffe1d92fe8dfedd001dbf2e5a100dcfe5a5ad4e2a8cfe1eac5add105ad4e5a0090fe1e61eacaad5ad2e2a8ffe5e6d6dddfe09311dcfe50d8fe311090fe00e5005533dd07ddd1ddd7fe700d1c7f01c5f0d3e3d01c9f01c7f063d5addd0e00e5a7e31e0d0eaad5a5a3e4c00d8efe067fe995e3dafe08efe8dfe06935addd1e08cfe0e0b2a2ad8fe00dd6e30d0e5ad00d01e2ad7fe5e6acac990d0d03e8c0e90e3551b9f7c500113e61d10e0b11e01e3933917dda3931391e39393378bfe939d1b6f168afe0e3d0e31a8f24fe0e31eda1e3110edb61fe10e30b4f0b4f6a1b5fbffe8afed4fed19af1aff1aef44fe44fe119fcbf]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 := dS 1515 [0x81807386c913207e96c9321807e96c9308407f7d61321807672e1320661320c2f06b86fc13066fc130806e96fc3206acd61320633d612180633d61720661c821806b861c840661c80840661c8720615e61c824076117dc82407619bc8206e96c8240639d1c8240692d1c8240692d61c82407613c821807613c80840761317d24076139b20692d13240679d8613207d861218ca072ad8632062ad8632180761f3d32180761322ed066132182ed07d861324b0741e6132407d9d81324076132a3d407d86137080738d8613207d8613582076132edd0661372edd07d86128a06d8612180497d8612281807b3dd8612407d86128806d8610828407d86172806d8a912406d86c9321807d86c9308407d86c8240661b93218661b93218078961b9324761b930824761b93720761f3db9320761b92404976c9b9324075cd1324065cd1b932407613284e0661321860d6613082460d761372060d7612284060d7896104d32076104d3082076104d2280661f3d32066196d3218076196d370661c62f32063872d613207796139820787d61320687d6132180761312d218076198218ca076139824b07613192f2407b4d6132407d9139824076139870807386139820761398582070cd6132060cd61372074a63982064a6398720753d6137207613274e06613a0d21807613a0d720761312da0d20761a0dda240789613392076133908207,0x613278d0661321878d07381b6137071b61370f974a1b63706381b6132074a1b632061b6483218071b64837066170d321866170d3218076170d37066170d372076138d70d32076132db2f0661321867d661372067d76138d320664848d320611d63218c2d07613237d18076132bbd06613218bbd0711d6130818076132d9d1807613237dd9d0761329b2f06613237d066130868d066132bd218076132bd0840710e61320610e61321807613224e18072a632f1d062a632f1d180761328b2f06613257d1807612f9d406fd2f132406613224e06613757d06386137f1d076137f1d0f977ee613218076132186c2f07b86c91318076c913]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 487 947 [0xd6d0aaaad110eaa53e6235f6da3e6560d2ad2a2a3e611e60eacaad5ad5a5ad0e6d0eaada6e60edaaad5ad0e5ad2e2a8c5e6dada8c66da8c6610d22ff5e5fe39230f1219f9022ff15adaad0e5a001eaa55e6dada501e90e5a1e0b3e8c2e9218fe4fe51d22bf217fe3fe0224f0222f33210f00d1edad550050d216f1fcfe3fe001fcf09300110e8fe1e3005215f9200f1200f0214f91fff113c0d229f12a213f207f1d1225f21ef1faf7c97fed99fe7a7a98fe205f13b1d97fed1ad0e04e2a3e70e0aa2e2a20ff2e2a1e4c0d20efd99fed5e7fe203fdd01a21ff1e2a3e6d99fe1e6fe96fe1fefdd002e1a201f0e12eac7d1ad3e2a3e65e5fe20df219f20cf0d1ad5e5a20bf0e01edad98fe0d0e020efd0020df2e7209f33020ef0e0210f93d213f98fe0020cfddd81d10020af30e0d69fe33dd77dd0d3993d0e39d369fe7700110204f1e300d205f0203f33207f205f96fe0981dd1d201fdddd06d01fef060e1d31ad7e1a00110dd1e3d0e30e10d112a2a112e1a1e31a0e1d2e13e311cdfdbfed101e2f01d5f000e30e11e300551ccf11e8f1cbf901e8f1dffd0e79168fed9001f3f15a1f1f1c9fdafe1eff1ecfe0fe1c8f1c2fde1fe5d194fe7a7a1c7f8efe5ad00e5a1e3de1fe6e3002ad1eef1e0b4e2ad9fe1e3d50e00e5330e11dcf02a1bff5ad1dbfd181d0e01101daf993e30055ad18d110054fed0dd006500e1dffe06d3,0x1e5024cf00d0e01e3001b011b1b01d0cb1e0d11e0331e11bd024bf1e2a33d11e311039d00e1002e10e31e01e13e300111e00b1f0b1f007e31e11b1b1001e5993e31e13e9811b110d003e7a1102e1331249f1249f503b3b24af111e7a1d3e51e9111e7a1e10e5d0e7a86e100e11e300d109300e11e09fe2e100e3b1e30e0ebfe1930d1e5a246f02e6a993e6a08e10e302e11e0d105e1331fb0101101e1fbfb3bfe10240f1243f9afe0e1523afeafe0239f0e50e11e7a1e90e2a0e51e92a3efb2a110efb2a2a0e1eafebe145fe2ad01e50e0d50e31e11abf17df1e11eda3e13e71a1d4e15e7003bfe240f11d23bf23af0e5e5fe51eda238f234f50c3ffbd2e2a0efb3e5afb2a10e5a1d5a1e123df11239f0e1219f16a6a11237f233f10c2f5a1d0e12e2a2e51e2a112e5a12a5a236fd110105a23cf023bf01232f5a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 := dS 1515 [0x407e963cc24076130bd21807553f132406f6e613720779613202c7a0e61318066135c1806613bdd5c06615c13d4066135c2180761213d4066130820ad071cd613240761375c0661370802c72cd6132062cd6137207613bdd20638613202c761358202c74a63202c64a637202c76483218c2d07b864813218764813ab207648132c1d07648132180b79cd6132407b864813707386481320729648132187ec481324076481328a0764813218497648132880764813728074c6132407a948132407648320ad0664835c40664837202c7d3d63240650d61321807b850d61340750d613706611dd3206cb6121806cb61720661da2180661da7206618ddda206563f61da2407613da218076138dd20663d1321806b863d13240763d1372062963d13240763d1322840763d61372071a6d321806b81a6d324071a6d32400b71a6d37206dcd6f81320789b86f8130749d6f81320732e6f8132076f8130800b76f8127806d9f813206d96f813207ecf813206ec6f813207dad6f813207b3d6f8132076f81323a076f813082807a9f813206a96f81320789e96f83207e96f8308207b86f84832076f8483200b7296f84832076f8483204976f848322807b8c4d61320789c4d613207c4d613200b7c4d61308207662e13206b860c1320760c13200b72960c1320760c132049760c13228078ad61320671e648320661862f32066138d321807,0x6d1d3218066d1d30840675d132180675d1370575d12404962ada913206a91321806a913218407a9130840632da91320629da91324073de613218076132187c2f0738616a3207ded6132180761321c2f0679e96132072ae9632062ae96321807e961324b07d9e9132407e96137080738e9613207e961358207e96fc372076132d5d0661372d5d0789695d13207695d130820760dd13218076a52f132067ab861321877a613ab2077ab86137077a38613207613a3e2067a2961321877a613288077a61372807613254e4077ae9637207b8613202d0729613202d0761322802d07e963202d06613cc218076137cc066135bd206613cc28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 594 896 [0xfe550e10e7a17afedd19dd30e92e2a1e8c0e92eda13b1555e31edb1e10286f995e32a127ff2e1285f0e0b2a2a0e19ffe16e30d0e2a0e1d01e2a15e6acac1e10284f0d0e5a0e1282f01e2a15e6acac0e10693281fd008827ff4e1d0e2a0e19ffe16e3d280f12af4fe2ad001e324fe24fe5e30e02a124fe24fe2e02a2a1e16e37cd153b1d7a7a1100d0e2ad00e3244f05d51e30e1d103fb269f001273f8111a5af1fe268f0e11a5a9267f0266f25cfd00fb1a5a55fe265f0e0272f7c270f26fff0fe264f0e177eefe76afe76331defe0e0697ddfe77191fe11069dfe70dcfe278f1a1a5a326af7d25af1cffd00339259f8ffe7edfe769d1102e50e3991e103e10e90e311275f53990d33d0100cb9efedd0e1002e55a5a1e3d1003e7a1e1551e057e71a1d10e03e17e71e1054fe3eda5a1d0e13e2a3eda01eaf5aaaaa54fe111e03eda612e00e5a002eaa3e4c1e13eda55fed1d1d1e126af113eda771dd3dada94eda11269f266f111e799551e351e7d265f8fbd1131dd831d1d14e711335e11e72a2a1088fbfbeffe10101088d11610eaa163e10e69bfe1258f3e1d1d13c10106eefeaa6afe2a2a77d0e67710e67610e6010106610101125ff2ad6259f0eaaedfe2a2a1eaad0e61e710e625cf06eafed3fbfb0d01d30d10dadad257f05256f0510aad30e1d0e1553e3252f81001d86d30601ddadad6d0e1003eda02e1335e13e30,0x3bfbfe111e51eda1d86e18811333b3b729ff7d3e3dddd0e729ef3e70dee31e7d0eaad77d72a3e4c99aaaa977c0eaababa77993b3bdedfee7fe93fe1e979988dddd297f25ffe6fe92fe99899d2ad66d7d2a4eaa6625ef1d6f61a1a6016fe001e2a1e7a51d100d1e09fed50515f2fe19bfe28ff12a2aeafe011291f0e51e7a02a290f27af552ad2e028cf0e0290f3e2a2e32e0df2fe0060e1d3112a0e1553e301f5fe1bfb281f127ef1b1e128ef1e7af8feaaa0fe1a1a6336bfe8f7fed02a0f8fed0d288ff6fe275ffbf5fe0931df7fe0dada95f6fe12e3101180e12a2a288f3e10eda17bfe1b1e1f7fef6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 := dS 1513 [0x61370623d0a61318070a613581807613282f218070ae6132180761321839e07ece61321807b80a61318070a613ab060a613081807380a61306380a6137070a61370f970a613580640d0a617060a61720d06380a6132072ad613a5d207613a5d21807613a5d706613a5d7407fce613240761322c2f06613229e06613229e407a7d61321807a7d613706b53f132406ea61218ca07613264d1807613294e0661321894e07ea6128a06ea6121804976132eb1807613264deb07612eb404977ed1324067ed132eb4076132ab2f06613264d0691d61320691d61321807613210d180761358281807dc6122818076122818ca072a61322807b3d32d6132076132abd066132abd4072ad61323a0761323a1807bae61324079ae61323a07613210d407613210d3a0761373a4073c6123a407616923a4076123a7840732d61323a07fbd6132064ed61328807613210d06613210d8807613082818076130888066135808280762d61308407e861082840761087828407d9130828407130800d2840761373a06386132806386137280781d613728076137280f97613582806613587280706d61728066115d728064a613728076fc13728075a6122818075a6123a4075a6108284075a61728066122822d0661b0d2840667c228406612288a06612281804976123a4049761082840497617280496dad61228407db6321806db63705db6240496,0x5a613582075a617220d07613c9d2066137c9d2075a296172072916d61240761308222d072961222d06613b0d1806613addb0d06613b0d218076137b0d06613add20661327d18066f4d3218066f4d3720667c32180667c308240767c372067ae61320661373e28a0779613204972a61320497613cdd218076130828a076137cdd066137080497bed613206bed613720761373e2063861320497613582049740d61720497296128a0673d1240496dad61372077961ba320761ba218ca0761ba324b0761ba278407d91ba3240761ba3708073861ba320761ba35820761372f8e0761ba28a0661ba72049716d612406b7d61321807b7d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 679 897 [0xa331993e6a2f5f02f5f0509300e3b1e01e7112f6f2e2a1e4c1e0930e0d2f3f77d77993c3cabab0e7972f3f7700e3b1e01e700110d005d0e00e7d0e73b2e1f223f1e3f0efa2f2f3b3b1eda2f2f0aa2e3f6bd43fe2f1f2eff02e3fd07d6bd2aef2a5f01222f329dfd1dd00d1e91e1220f1e1f3313b02eaf03b6b3b13b3bd1aaaa2e6f02e9f2e8f1d0d1d1d2d3f1d0d3baa02eaababa3bec0aaaa11dd1e7aaa063bd3b0fbfe988a4fe2daf1121ff1e0f882d6f2d4f7cd6efe2d8f1dfafe56fe82d7fd9d0d1f9fefffe7ddddd01299fd56fed19d8298f71882d0f2cef002afdfe2b2f2a2afdfe6bd2a1e3cdfe87fe7c7c2bdf2b1f7c16fe7c7c21efe0fe1aefd3fe7c7cccfe52fe3b6dfe00ddd6dfe2c3f2adf2a4f8002a2acf2a3fd3b1180d7c2a00d2abf2a2f7c6dfe3bd6cfea1fe11dd3b3bdd99fe94fe3b3bddb66fe48fedd102a2aafd02a1f3c3cd1002e2ad0e02e0b10e0dd1a112e1ad1e0b7701dcf30e02a0e02a36cfe07aa2b9f2b7ffdfe2bbf16cfea2fe2a2b6f1addd0e01e0b0e71a1a2a0e1a2b8f12e0fcfe00e71ad0e1ad002b8f010e01e0b771a1a0d1e1ad02e0b3e1a0d0e1ad00d00e1a6e62b4f0e2a2b3f0eaa0e2a2a9f1e62a0f676606ba1fe2a8f29ffd1a2b2fd1aa1fe002a2a6b1e2ad1e2a1dd1e02a7f2e2a2aff29ef2a72a2ad4c4c66003b3b02a8f0d7e3dddd0e02a7f3e00dee31e0d0eaad00d02a3e4c,0x6cfed613b303f1305f77112a1ad24fe24fe9e01e70e01a72fcf970e1a2fe0d973e0b91e71e102b9f001e71a130af2e12b8f1a1a3e11e71e12b9f088d0e13e1a3e11e71a11b2e12b8f1a1a3e11e7003b3b1e01e71e13e01e71a1d17e01e700d305f02b7f3e3307f0305f2b6f06931addd1e0fcfe0e1a2a5e32a0e102e11edaaaaa06d03b10e01224f00116b6b0e12b3f069782e16b2a2a3e1331a2e2a11b1b2eda801b0e11e2a1150e10e7a2b1fdda1fed6112a04e2a300f761e7daaaa992a2a1e4c2aff711e5a10d2fefd182fbf7c13bd6001e2a1e4c2fcf2a990d00661d11a11e01e31116fe10110d6b5093116fe188101aff180f7c7c0e12f9f0e1b16fe011a016fe6e13b3b002a2a2c0f1a1ad1005e2a17c0d110b1f0b1f3e0b1e300e91e12e61e91e1a1e7a6b931a1a0e6b2e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 := dS 1497 [0x50e3861320738dcd6132070be38613207386bfe13207386137086386137080781db861370781d386132681d3861320749d6137207b861370f97613708f966137080f973861320f97c3d637206c3d63720f976f2d372066f2d3720f97796135806bb6158206bb61358207615823b066135823b07096320509635820663582d0d06d91358206d961358207b86135870738613582638613582076135820f97bb61720661723b06096372066372d0d06d9137206d961372073806d6132076136dd7207613720dfd740d6137080740d3861320740d6135820761372ddd07613720b4e7ffd613720761372e9d0761370820d0738613220d0761358220d07386115d32074de6137207613720c4e7ced63720663a9d720638e7d61320761a62f37207613720efd74ab8613064a6130806613241d064ab86137074a386132074a61320f974ae7d632066137241d07613720a4e738613274d07b86fc13707386fc132076fc1320f97acd6137207613720a9e7eed617206617dd72067929613207dc2961218072961218ca072a296132072961324b07d9291324072961370807382961320729613582076137258d07612dd321807ec1321806ec13082407ec1372063feec132407eeeec132407ec613720729ec132180773d13218068973d13240773d1308240773d1372062973d13218075a796132075a612784075a613708075a38613207,0xe861278407d91321806d91329c06d912b3f32407d9139b3f2407d91562f32407d9130821807d9e812406d9e8132407d91278406d913278407d9e8612407d96127840713200d18061308200d1807130800d400b71358200d061200d7840613200d7840761358200d0761200d78407d913200d4076135dd706e86170806e8613708076177805617087806613778066137087807d91370806d9613708071370800d0661370800d07e861720661727806137200d068938613268938613207386130826386130820738615fd320745e38613207386137fd207a5e3861320738647e1320755e38613207386182e3207]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 782 1011 [0xe4efe13b12cafd33df6d1d159fe30df301f2fdf1dd1da1b1fda31fe1333fda1da113fda10bfde5335f1e12c9f1d1dd1d1133cf133bf0e31fe0e1332f152e12c8f1e1313a7fe6ffe1e156fe11d1e18b8b3c32ffd3c3c1a2a336f2a3c3c26fe26fe0e16dfe1e1a7fe132ff1e24fe1ffe338f337f335f332f6ffe7c1dd1334fba1a1d4e15e72a12a2ad12a5e10e5ad1d1d1e1fefe132cf326f10edad7a4e12a0e1d13e01e33c1dd3e13c2e13c13cd13c3c10edb12c3f11801b8111b02c2f01d1d32bf32af43fe43fe2a2ad7ecec81d113c3812a1d329f13b3b010328f11005afe2a1a8ddd7c2f9f7c03b10d3b616fe325f324f11811b8111b12c1f1a1d16e72e0b1a1d6e12bff1a1a111e3fb131ef11811b18111b110323ffb1e2afb12e2a1efb02a02a1e1f4fe1100e11f1f110e2f6e155f3fe1e5f3fe1ecfe551f0f330e1f5fb0e01fbfb0322f320f1b012a00101cb0d1e2a33321f11e31101d01124ffd50101d1e1fb1a2ad131df31cffbfb2a001d0e18001b8111b0551a1d4e15e72a1d0e12e2a1e52e12e5a12a58fe314f70313f1057fe39312f770e2aa6fe311f317f310fd649fe30ff8077d49fed6afe1e9a6fe749fe7672cfe2addd773e2a315f0e5ad5a5a76260f66767710e5a0e3d30ff997d1e3d3311f330ff763c32addd0e70e2a5e39913b1308f13ba5fe30bf112a16d2a130cf1307f2bdf30af7c309f306f302f,0xdaafe0d5e13e94e19cfe262f0e137afabfe31d1e1d11fffe6a6afffed0e1d1d1170fe3e16a6a1d366f6a365f6a1e3111e30e197370fd8d113cf135ef12cd2e1d2e1d1d1166d1e113bf1e1d612cda13cf316363f113bf13c362f16a311a1a2a2a1a1a4e2a331a2a1a9e176b6baafe1daafe2a1ec2aa5fe2a2d3f352f134df1d2a2a12a12a10e2a2e11b6f1b5f198f184fd2a2ad5a5a1cfe112a2a12a2aaafebe170fe1365f1363f18802a2aa5fe2a2fef0e132ef2a13e2a33d0fe2a2a10df1d1366f3c4e1d1d2e1362fd1362f32cfe2cfe362f0e1d6e108df17d1d1a1360f4e15e72a12a11e2a35ff12a7e12a2a0e1cfe2cfe13335ef15e311a9fe1d113b0e17c1e17c1a7fe132ff0e17c24fe24fe17cdd6ffed0e12d2f16fe7cdd328f7cd2d1f32bf1b7c0e17cfbfb35af1d322f1b7cdd7cd183f40fe17c31b4f7c324fe40fe7c7c089fdddd182f32e15afe1e17c1e1a8fe1a8fe1bd1b1b34ef11a9fe1d1133afd110e3c102a348f11d1a8fe0e134af0e1da8fed34bf11ffe1ffed349f347f02ad349f339f1e05e32a0dd1348f1347f1e12cdf3e11edad11d01ffe7e1d338f0e1340f3e171712cbf1345f12cbf345f33ff713b12caf337f1345f0e133ef3e1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 := dS 1597 [0x4d32180630d614d32180730dec1321807dc79613207dc61358207dc30d61218076136bd18066136bd21807613c8e1806613792f21807796132ca07613582ca0730d61218ca07796124d32076124d3582076124d218ca070de613218077936d61320736d613582076d52f132180761331d2062a23d6132072a6132c0d072a30d6132072a6132ca072a36d632180761331d21807613f72f21807613692f21807796132c2d07613582c2d0723d60c1320760c132c0d0730d60c1320760c132ca0760c3218c2d078ad6132180736e612180661b5d21806613b5d2180779b86130679b861318072ab861320761358ab2077be613ab2076952f13ab2076135dd2180732ddcd613207b86134b061de61324b0761b72f324b0761d2e324b0761393d218074fe13240689fee13240761393d24b0742d49d61320732d49d6132071ae6132c1d076262f132c1d072a613200b75ad6132180791e6321806683d32180632d32e613207796130818076130818c0d0761308c1d068b6134068b613084075ad61308407683d308406613580800b7796130806096308206613084b0661393d08407e86121806e8610821807e86108400b7e86158206e86108203d07e86135820761308203d076127818066121c780686e612784078fe6127840761082781807610821c7807610878400b7615827806613278180761321c066130821c076135827807,0x99489822840799cb9824065b132b24075be2d32406795b1324075b1324b4075b28d32406595b132407aed132406aed130824075b13708407385b1324075b135824074a5b324064a5b3724075b1228184075b108284065b17284065b4832184075b4830824075b48372407ea5b4824065b4822840650d5b4832407cb5b4824065b48da24066cd48324065efe132180738e6d513407613482f218077961e72f3207796131bd2077949d6132077923d61318076131bd21807f5e613218076135818c0d073861358218779613581807bb6121806bb6158218076123b1806615823b180761323b180709632180609635821807632d0d180663582d0d1807d91358218077930d61320730d6135820761672f321807686d32180630d686d32180761]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 893 769 [0xaff76b113a6f2e2f1e11b8f19ef661d03b3f3b1f3aef4efe3b3a6f1120fe120fe1aefe3a5f3a4f3a2f0eda1b1f31fe31fe1e51d20fedd3adf31fe03e11e31d50d3acf31ddddd313aaf58fe6ad61013a9f49fe6a3e1003eda0e03a8fc1fe00dd03a3f3e303a3f53a7f37dd313b2f1fdd713b0073a1f1e10e02f0f001e70e12f0f0e03b3b1e01e716b6b1012eff0d600d17fe13b3bd7aad1139df531551e1adfe1b1e12edf292f1e1551e122cf1140f13317dfe139ef1013a0f1057fe30122bf01139cf1d1b0031fe31fe05390e10d0155d538110d86106afe37710d03102e1550e03e71e101e6f3eda0011fbfb3bd1fb00efbd11ffe1a2ad2a3c3c2a11b1a1a2a0b6f0b6f1d0b6f0b6ffbfb10e3b1d9db32e92a2a3e6396f3d9103c10dd1cb811a2a0101d003b3b5e31199111e51e9d0b6f10188389f382f119374f99deffe88ddd38cf388f381f9373fd0e96e18811dd7c380f138af83bae1d1344f1e12dff1387f1385f37ef137df113ef1133cf133bf371f1da4e194e193e15e70e137af76bdd1360f0e1d3e171716efe6b6bd0e1379f7a3fe71fe6efed713baa0e1a3fe071feacfe711d2e6f1e18bfed5fe0e62e7faa2e6f115e2a383f0e6d36af66369f6160e10abfe370f2d9f137cf11376f36ffdd380f11d12d8f35ff10d2e1d1e113df0e161603baa3b0e2a2fff12a2a4e611cf60e12d9f37cf6375f36df3b012d8fd6,0xdd1dd3bcf1eca3eab4a049304a4a4e8cdbfe040e90e20e8c3c8f395a5a99d93c6fca5a5a0443cafdafe33c5f1c2f07a3c4f047a08efe932d1e200d9fe33d0e7a3c3f041bff023c4f67fe1e2d3c4f2d2eba8dfe22d5a22dd220e03c0f22d0e08cfe00e5a94a04933c0f047add8fe1e03bdf9a2e2d1e4a2d1e0d2d0e6d7fe223bcf62241e022e8c0e9a1e42e22e8cdd32e8c3301b9fd1dbd346f1ddbdb113b8f346f3b053910b1fd11ffe3b7f3b6f3b5f3b2f3b0f0e24fe1ffe1ffe3e15e71d3b4f03]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 := dS 1624 [0x6d3f2079ce513392075112d39b5d207513b2d3908073cd5133920751323e392074a53b2d3920789fa1339207fa133908207fa1312d206fa13b2d206513392b2075e2d33920679513392075139218ca075133924b0751343e2407595133920780e513240768133924075133970807385133920751339582074a53392064a533972075112db5d24078ce1324063cd513240751a0d28a40791d5198240787d5122840751982abd4075198210d8807a919828806519828818075198088806519808884075951982840762d519808407b4d5128406b4d51082840768198082840738519828407519858284074a59872840753d517284075122874e40751a8e2840651390828065112d392280751b2d392806fa13922806513922818075139082840751397280651c8084069a1982184079a1980840687d54832407b4d548324076848398240753982cfd40754833908207548312d392075483b2d39207133f548339207fa483392065483392180754833972075489827d4065489828a407548982184497ea548392065489824dbd6548fad982407548982880654898288407548987284075483922806548392284074c59824064c5489824079a4898240650d548339207ea26d548240726d54822840726d50d5324076cd26d4832407cb5483920654839da20626d5da240699483392065a9948982407994898240497ea9948982407,0x595132460d768132460d66813082460d7513708460d76ce5132407513582460d75122884e4075122818460d7510828460d6517284060d751d62f32407595104d32078f2f513240768104d324075104d0828407d7d51f3d320751f3d24ca072a5f3d3240721e13240621e1f3d3240768196d3406385196d34077de132406ede5132407503f5132407e0d13982407513f82f24075112d24ca075132d3e407aedb4d132407139829c407136c3f240668b4d132407513b82f240790e5132407aa139824070cd513084075132a92f4074a5398084075398241d40753d3851324753d4a532407513592f2407ee2f1324066813a0d240738513a0d247fbe51324078ce13a0d2407518dda0d24075112dda240751343e39207528d33920680e513392076813392066813390820751339]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 976 704 [0xdf3f3f06d300d40df03f2f0d03e6f5e32addd1e03f1f0e0b2a2a3e5f00d9fed6e34a04d304a4a0e50055dbfe040991e8f3eff3368feb0fe39d68fe6a9044408fdafeaffe1c2f5072fe045d38efe2d2200d9fe33d0e53ebf041bff1e6f111e5f1e4f3f0f1e3f0403f1e2f11e1fd0405faad2a402f2e2a3e3f5e6d62d93fe1e23fff0e4a225ad3fef1e5a1e0f92fe3eff3c8fb0fe3faf3c7f13e9f4eba1dff22db0fe0e5add23eaf3fdf5a13c6fd3f8f1d3e9f3c6f3fbfaffee0fe3c5f72fed94fe3c4f3ebf1dcf3c3fd1dbf1011daf221e1210e4a0e122110e2d22db1fe3e4ad5a5a3f3fd22b1fe3f2f22dd000e23e2f22d2eaa3f1facac2ad0e0d1e2ad2a003e1f3e61eacd272fe067fed72fed5adffe8dfedd002e23e0f22d2eaa8cfeacac1e211e4a1e10e5a93fe1e2d0e4a225a92fed0e5a01d5f44a93e8f9b1a9103c2f4a04d3043e6f3e2f055d3e5f33d3f0d0d03e1f008c8c03d5f0e33d3f0e30093e0f045d8fe2e001fe1e03d2f9adefeddfe1e03d1f9a2e23e4f2e001fe1e03d0f9ad03d9f3c1f4a4a2e23d8f6d223cff6691fe8ffe3e0f3dffdcfe3c0f4a4a2e2d003def23daf2e6d3cef62d3ddf690fed7fe4a4a2d1e4add1e2661cff223bff2e6d6dd3d7f3bef3cdf613ccf4a4a2e23d6f68ffe223ccf62243bdf01fedddd13bcf3d4f7a31e21e0551e42e23afe3afed1e56d3d1f3cef31e3afed33d69ad3bdfd,0x41ef91a1ad941df1a9b4207f206f041cf00205f9204f41cf203f1e2d41cf2cc0e1a96fe22d1ad201f0200f41bf01fff1fffd1fef069fe00e3fe601fcf1e3abab69fe31e11faf1195fe4a779140bf6a91f8f00401f11f7f93400fca3140afd6ad0e6a3fdf15a5a01f5f3fcf1f4f00e6a91409f6a9241f3f0e1e2fe93408f1f1f3caf407f418f1f0f3c9f3fbf1eff21eefd1edf0eca1e11ecf0e1fe0e101eaf54fe414f4a4a21eba413f3f9f3412f0eca3e8fd412f3f8fca5a5a4a04d3411f040410f044408f40ff3f6f40ef05b1fe055040dfd33f4f0440cf0d006d040ff04]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 := dS 1626 [0x7233f513240741e51308407d81329c4075132c92f40768132a3d4075137a3d407fde5132407433f5132407513a3f32407aad81324075132e92f4075132d92f40751308edd4072ad85240497d8512b2840791dd85124072ad852284075122842ed07d8512abd4074edd85128807d851210d8807d8a9128806a8d85128807d8512881807d851088806d851088840759d8512840762dd8510840768d8108284075108a3d2840738d85128407d8515828407d85d1d08406a8d89a12407d89a1218407d89a108406d85c932b40751e5c93240768d8c93084075c9308a3d407d85c8218407d85c80840651b932b2477951b9324751b92184ca72a5b9321847a851b93218751b9324b475951b93247681b93246681b93082478951b930847681b93240751b937084781d51b9324751b9358247bbe513240751328f3f407d7d51321807d7d51372075cdd7d132407d7d51b9321872a5b93240721e1b93240731e51b9308477de1b93240751b928a40751b92184497a85c9b932475c9b93218475c9b9308465c9b93084075b9c8240661d1321840761d1308240761d13724071a2e3240661d1a2e3240761d17a3f32407a861d1b9324761d1b93218478961d1b9324761d1b93082473c61d1b9240761dd7d13240761d1f3d3240761d31e13240761d1b7e3240761d1b924049761dc9b9324071b9a2e32407c9e61d1b92407795132460d7,0x681c824063851c8240751c82bb2f40751c8a8e4066ae51c80806519bc80806519b17d20651b9d9bc820792d19bc8206519bc821807519bc808407519b17d240751b9dc82407e95c8218407e95c808406b8548c8406548c8084065489bc820626e5c824065d1dc80840651c8235d40751c8bd3f406bcd1c808406651c821807651c80840788d61c82407676d1c824071a51c82407c1e1c8218407c1e1c80840617e1c82406f6d1c8218407f6d1c808406f6d117d2406f6d48c8240677d5132407c8d513084076813c8084075139b0806513b9d9b20792d139b2065139b218075139b08407513b9d240754839b206f6d13218407f6d1308406f6d4832406e0dd813240751327e3f4076de1324066de51e132407cde51324072a532f92f407d85331d24072ad8524ca0721e132184]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 1056 670 [0x1224a3e10eba111e4a22110e252e6d551e4a552e2551e20e7ad1e211e4a1e10e5a1aaf01e4a11e4a1e14e5a11eba110e6a5a5a666a6a261aaf112a100babad210d2444f1e26a2e4a443f0e6a5a5aaad2ad2e2a7a5e6dada234f221e4ad0e4a220e5a233fd0e5a0e24a4a0e20e4a222eba232f661e4a4e22e8c1e7a42bf231f1e499440f142af90e422410e4a22d5a5a43ff0443ef2adaad0e2a0b0b1eaa43cf3e60b6d622915a5a230f9122ff0e4a1e2441e3afed5590e4220e4a25a5a990e5a0e91e22e8c1e7a429f913c1337722ef01dfe1dfe43bf22cf1dfe22bf9428f41ff1db1122af0e9b431f42cf21229f228f11427f91db11227f11226f2225f224f437f1430f4a223f01436f222f42ff1de8fe1220f437f0d0438f0daad1a435f3e2a3e6d22d0e7fe00e1ad434f1e1a433f221a21ffe6fe41ef41bfcc432f42efd141df431f42efd2d142dfd21ef99fe41cf21e10e1a1122d2d2e7fe0e1ae6fed1e1ad224a426f4a042af425f42cf22dd2e5fe424f2e5a219fd0e5a423f4a2e20426fd218f217f216f215f0214f9b1a1a2e9bd214f9b1e1a9b9b425f9b0e1a2213f0098fed97fe229301199220af69fe420f3209f0210f30e70e1a01fe20ff20ef4ad424f20df42240e22e4423f1e21a20cfd0e1a422f1a414a4ad22d4a28e620bf22421f69768820af0e9763209f77422f37420f339a9a69fe37687d1add2e7e4fe,0x5a10eca11a1e10e5a19afe22123ef3e211e4a1e10e5a2111e4a110e5a1120e1224a4ad2114a4a1e2d1e5ab2fe0e24a4a1e20eaa0e4a220eba44ef44af44df2ad6d2aaaaad2a2a0eaa448f3e6235f6d66d6d2234f15a23df5a233f20baba23cf232f23bf23af1e2ccbaba239fd1eba0e2fbfb4e2fb1ebafbfb22fbfb11221e4a1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 := dS 1621 [0x7295f848692075f8483288074c5f8324079af8483240759c4d51320768c4d132407b8562e1340751b8ecf3f4066ee513240750c17b32076c0c13240750c13288073ee51324079a0c132407b88ad513407b8d6d13240729d6d132407d6d132284076fe483240611d532478d07a8513278d0751a7e374071b53741d407aee513240751a7e324071b53241d40754832478d0799cb1b2406a85170d3218768170d324668170d32407fed51321807fed5170d32187a85138d70d32752d570d324077ad170d3240768132467d64a5324067d7a85e2d48d32075148d320f97a85138d3207fed5138d3207a854848d32079948378e2407a85132bbd07513084bbd076811d17840640e51321807a85132b68d07a8513237d0740e513237d0753237d4c2d07a85130868d0768132bd084072e2f1324065127b2f18407cae13218407eae51321807512f9d184076ed132184071329f3f4066eddae124066ed12f9d406cae132406517f9d4065c94fd32b40751f93f0840668c917840668135c406e95c932b40768e9c9308407cb5c908406572e13218076572e13207e43f5132407e95fc308407532fdd406517dd08406a833d51218076833d12406512bf3f4063833d51240733d51240f9751c82b40677d51c8240725e51c82407b851c81840751c80818407c8d5108406c8d51c808407510813d406681c8084061c8085f3f406c8d512406,0x85e54832407f1e48324069913ab240799132c1d407e89912406991278406b89913740738991324079917b324079913b0d406991327d406991328a40729991692407c7d9913240799132eb407991323a40799132880699132884079913082840799137284077cd132406b8179d32407179d32400b729179d32407179d3240497179d32284079913dc3f2407999cd13240799481327d4079948132eb4799481324dbd7991fad3240799481328807994c1324077cd48132407994835c40606e99483240799d3d32406b89950d1340799cb1b924072999cb1240799cb1240497991a0dda24075a991da2407991bada240751e82f084068b5f8134075f813088807595f81328079af8130840759e95f8320768e9f8324079cd5f8324075f8487b32076cf848324075f848328a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 1106 399 [0xe44e8cf1fe91eab1e155fef0fe459f771e11eab9770e9a1ca45bf66dd458f9dfe7a9d9a191ca326af9966d931d1771dd7a319133d2f9a9b733d0f9a13cffca663cdf10e63ccfca661132e133551e719b1620e12211e4a1e10e5aeffe2425ff02425ff9bfe9bfe25cf0eefe7eefe004a4a259f2425af04a4a259f258f258f257f1e4a1e04a4a3eaa256f006afe746afe33224edfe456f6254f1e1a924edfe96252f771d37a7a90e44e8c1dfe250f24ff24ef01ecfe1dfe024cf0e14eab3e10090e124bf1dfe2e09a24af3e10101249ffb11248f0e9ebfe0e9115eab5e13e5a246f4c4c4a4a1e212211222e1229b19b6e10eca0e14a4a9b9b449f25e10e1a111e2033904a4aeafe455f2d3e0244f331e41441e10e5a01a1a3e1243f0011e4a11e4a1e10eba44af42bfe9fe445f110fb3bfe240f22cc2e1226ad21451f26a6a442f5a441f0e20e1210e4a0e122115a11450f11449f142af0e10e6a441f11d15a5a0e6a1e5a12eba220ecc1e15a5ad]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 := dS 1624 [0x2d076c13202d40751328802d07513244e4079a13202d407513cc8806513cc88407c5e513284075135bd28407ef2f513cc4079a13cc406e9537cc407c5ee9532407e9535bd240751d72f321807f1e13218407515c13d1840751bdd13d40651213d18407513492f24075951320ad07603f5132407681320ad4071329c402c7681cd13240751713d4061cd51374072cd51308407385135c4077ce51324074a535c4064a5308402c753241d402c75372fdd4075062f132407b8513cfd407bad4813240775e54832eb47d2d48132eb47d2d481324075ead483288072ee513288075f52f1328807a9481328807548130888074c513084074c513740751362f324077cd4c1324079a481308407dbe5485c4065485c13d406548213d406532cfd402c7d3d5372407d3d5162f32407933fd3d532407d3d5883f32407733fd3d53240771d53218c2d0771d513ab20771d5132c1d07a33f5132407b871d5137073871d51320771d6c13240771d51328a0771d5132880771d5137280771d9a1324072ee513240771d513235d0750d513ab40750d8ee5134073850d513407a8511dd3207b8511dd34076511dd3207b80ee51340750dd3d53240768cb1240638cb512407cb5485c406cbd3d5240661dcb4812407cb6c4812407651da2180725e51da24071a51da2407681da24063851da240751dab0d406548da5c406d3d5da24067a54832eb47,0xdb53587407db528a406db521840497db5740496db569705db5240d4e65d1d32b4065d1d30818407e85d1d084065d1d087840668d1d308406e63f1324069a132b4069ae2d1324079a13fd3f4069aa93f32406373f1324062a9a1324072ad9a13084079a130818407599a130840700e9a13084079a130848c2f079a135808407e89a1084069a1087840652d9a13084079ae4d130840798d130840632d9a13084079a13243ed079a1354d406073f13240651572f321807e0de91324075ee51324072a5321a2f407e95331d2407e91329c4076852de932407aae913240751308d5d4075fc32d5d4072a595d321807595d1324b0759595d132076895d132407653f1324067ad2d132eb477aa91328807513244e8807513a3e28407513754e4077a532d5d407513ab202d07517b320]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 1118 477 [0xbb475f042aafd33d0e4a2eaa479f00e5a2a9f3e4c02a8f1e0daaaa3e5a2a7f4c4cdddd5e00dee3007e4c26e1fbfe24e11e420e124e184e188991eaa22d4a430fbaba99ba4a2496221eaa991eaa1e91eaa42ff29dfd2249989471f3c3c929cfea2498897c470f24d2fafedb980e1af9fe746ff0e1a1e422dd0e25a5a299f46ef5a2422490e8dd42ef3e9fd988297f46afd2498246af296fdd3eaa295f75ffe991e60294f01dfe1dfe292f1dfe0291f0e4290f0028ff28ff0eca1e8c0e9469faa468f1a1a6d28ef226bfe28cf466f467f02e9f8fe91e4a2babadbaa0fe9f7fe11e92baba9288fdf6fed0e921286f22465f0e10e0102e1285facac0e21284ffbfbf5fe0e9db1822465f12e2102e1282f00e5afb281f04280f0d27ff0127effbfb1e21e19ffe33464f0e1fbf4fe455f1df3fe27af0f2fe97aa33775a334a4a462f645cf04461fd6d3e3faad1a645cfd4a2445bf844a923dff278f1e0277f933dbfca664a249802e11e2110e20e11e0d22e122110e20e11e2d22e1221e1275f274f041f1fe9955fef0fe3399669dfe01026af6930e9273f272f09efe335e1a11270f06e11e4001e26671e677101126ff3e12e22e155]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 := dS 1666 [0xe5130840798d62d1308407e851088806e8510888407e8595128407e8515828407e862d5108407510803d2840751088878065108887840751081c28407595178284075158782840762d517840662d51087840752d5130888075e4d13088807e33f513084077ad13082840768130888066813088840768591328407681358284076862d130840768e812840668e8108284076810878284076852d132840768e4d132840713089c284075ed68108284078ed68108284075173a7840738515fd2840738517fd284073851373a47513719e40751373a4f975f2d372840759513582807a4d51358407bb51582840751583b28407095358284075358d0d28407aa13582840738513582847a4d51374070953728407aa137284073806d51284075172840dfd75172840c4e72de5174065a9d7284065a5951284075a68108284075a5173a4075a3851284075a5158284075123a22d40751082822d40751b0d281840751add2840657c2281840757c082840657c7284065123a8a4075108288a40759512840497681082840497517288a065173a4049738512840497515828404973c5173a40762d3c5108407683c10828407510804e2840751b3e28406516973a40762d51690840751088bd28407681690828407516973a063851697280781d51697280751697280f9751695872807db52184ca0738db53740781ddb537407db53740f97,0x51210d7840751321b2f40751354d3a407673f1323a407c23f1323a407e6e13288065493f13288075993f328806a73f1328806dc51210d880751210d883b0730e513288075132886b2f079fe1328806fbda9132064eda91328807a913210d06a913210d880720ea913206a9ead13206a6ea913288071d2fa91328807a913288099e7d63fa9132880729da91328807053fa913288075132b88065e2d1328807dc5128818075128818ca072a51328807e6e132406dc51210d40751210d3b407a8a91328807a9132881807a913210d40791d51308407fbd5130888075130810d880770e5130888075130888af3f0720e5130888075ead13088807a91308880651308881807a91308884075951328180735e59512840760e595128407d95913284075951308880751358088807a4d5130840709530828407aa13082840751308e3e4077]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 1148 619 [0xf3b3bd8aa3b3b1a62e1f04bafd8244b9f4acf84a1f08d4b8fecd24d8244b7fdd88c3fefafe4b0f4abfdd435f402fdd884a1fd22984a9f074b3f4adf56fedb4fe4aaf82d6f7c4a8f244b2f2fafe4b1f84a7f2e0f19db3fe4aff2dff472f4a0f1d4aef194a6f12def94a5f94a4f46ff8221e01ad49ef1a1e4001aa4fef9fe7fffe4adf0d06efed7046ff4d0a3feb5fe71e2d4a8f25a5ad49df5a4aaf4a8f4a5f5a2daf299f4a9f02d9fdd1471f4a5f0dd012d8f470f5a2d7fdd5ad249cf5a46ef242244a3f89dca198849ef49df434f3fefdd8849bf2d6f91ab4fe7c1ad56fe49cf81e1ad0e1a498ffffe1a1ad146ff7dd1a146ef1adddd11a5a5ad2d3fd2d2f2d1f483f2d0f0482f12cff481f2cef1480f02cdfc2feb3fe56fe490f495f2ccf493f02cbf492f7d02cafdd2c9f491f02c8f48ffdd56fec2fe490f6dfe48ffd47ff2c5f00147effefe47af1d47df47bf3c2c3f002c2f2c1f1e12c0f02e1a1e2001e1a2bff00e1a48ef48df45a5bfefdfe12bdf48bf486f6cfe487f48af2bbfd4a2fe2b9f1e2001e1a2b8f00e1a248af2b7f1e2d48af2cc0e1a2b6f22d1a22dd22001e1afcfe00e1a488f2b4f489f22b3fd21a4488f4400479f443e5ad22b2f2b1fdda1fe2e9f2485fd7442e00e144111a2e8f484fd01a22483f481f003e21a1ad478f20477fd20d0d476fd04475fd0d702aef478f2adf04477f2acfea476f2abfd0,0x2e6f12e5f212e4f117c4bef1eaa4a04d64a4a1eaa1e4a1eaa4cef404cdf43af4ccf4c0f0040ec4cbf2a4bbf1e67c4bafaaaa3baa7c0eaababa3b4bff8aaaa3b4b9f3b3bddd461f438f405f4caf4c8f66aa1a62a4b8f66daa295f2a4eaa662a4b7f6462f0eaa461f2a2a1eaa4c4f0e6d4b6f7c7cdbd87c7cd8d4b5f60b0bdba1a6d6d404f61a1a661a622d4a437fbaba4bffdba4a04d60436f29dfd224662e3f12e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 := dS 1649 [0x8e30840768169278407681328bd407516977806516970878075137088bd07681693708073851693708781d38516932751693708f975f2d69372070956937207aa16937207516972e9d07516970820d07682916924072951697080751697258d0768c7d132407bad13082407c43fbad132407343fbad132407bad1e7e32407e53f13240651358439e07063f132184070a513ab1807590a513180751b0d784066813b0d40688d380a51347380a76d51347380a651307380a5120d407513a5d93e407afe13a5d2407513382f2180712e13218407c53f1324065136dd218476136dd24071be1324061be95e1324079ed13218407b8d513218077edb8d132407a8d532eb4079ed132eb407512eb8a407f23f132eb407d2d1321840713214e406d2d13214e407d2df83f132407d2db8d132407d2d13264d407d2d3c12eb407d2d12eb40497d2d75e132407d2de52f132407132eb14e407c9ed2d12eb407b8d513264d0751264d4ca07a8d53264d4079ed1324069ed13264d40751370ed407516920ed40761320ed407ff2f5132b40745d512b28407e0d132b28407833f513240709d1322840791d513740791d3c51240791d5169240791d613240791d51358407dc515828407516bd281840751210d4ca075158284ca0751322b2f40751331d28407b3d51354d4074ae5132407afe1323a40751393e3a407473f1323a4075121c3a407,0x5a6812784075a517784075a09532407513c9d084075a51258d40716d517b240716d6c1240659513222d075127822d4076813222d40729517b222d072951c72f2407296c1222d40738513b0d40751b0d20d4065f4d27840668f4d32406385f4d324077957c324075957c32407687c32406687c308240757c37084073857c3240757c35824078be5328a407143f5328a4075951328a07681328a4071329c4049768e812404975137088a07bed613240751383e2407f0e5132407095324049740d51728a07e0d1ba3240751ba21c4071ba329c407681ba27840751ba778407095ba32407aa1ba3240751ba728a0716d517240716d51c72f240716d51da3f240716d5283f124076801e13240738b7d51340768e83c124076813204e407683c1ba2407681338e240751b3edf3f406753f132406516993d08407511]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 1232 307 [0x15a19ba5fe14e1f1430df11dfe1418f0d30cf696948ef992130bf0e930af221e0443e11a1a1e1309f308f0448df391a1ad95bfe1a9b3044307f48bf306f48af04418f0305f93304f9489f0e92aaaa2a2a0487f110303f486f302f0301f412fff2fef2fdf44a2fcf2fbf11485f442e00e144991a1a1eaa94dff4def12200eaa0e40e5a244dff1a24defdd87c480f4a47ef1dfe47dfdb00220e7aa887aa7aa11499e14ddf4dcfdd2f9f2f8f0e91102faf2faf01e70e92f3f4daf34d9f002f7f4dbf7a0e72f6f0e9a1e975a4daf0e7d9a2f3f30e75a3d2e74d9f02f3f002f5f6d02f4f4d8f7a00e7dab2f3f304d7f14d6f0d13b3bd14a94c3f1474fb7fe74c2fd194a0e1a914c1f37a7a94d1fb6fe4d3f0e0d4d2f00dd0e3bd2f2f02f1f42f0f222eff02eef4c0f143bf2edf473fd2ecf02ebf0112eaf11497f2e7f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 := dS 1586 [0x97d8d5132407c3d535824075938513265938513207bb38512407bb51240f97385123b40709b853740709385324070953240f9738532d0d407532d0d40f97aab8137407aa3813246aa38132407aa1324f9640d5177840751374b2f40740d5f2d324070940d532407aa40d13240740d51240dfd7385132ddd475132ddd4f972be13724073851324b4e751692e9d4076132e9d407003f51308407e8510820d40768130820d40707d1321840707d1308406ffd38513247385132e9d47385130820d47103f51324070953220d407aa13220d40707d137084073807d13240707d13582407423f5132407323f51240638ced532407ced53240f973853a9d240753a9d240f974a53240efd738513241d47513241d4f97e7d53241d4073851324a4e751962f37407511a3f324079ee5132407d33f53240653274d40a9e738eed512407eed51240f9738517dd2407e0d291324072909d132407291329c40768e829124070929532407aa291324075130858d4075132d3f58d4075169258d407613258d40779517b3207dc517b21807517b218ca072a517b3207517b324b076817b32407517b37080738517b3207517b358207d53f132406ec17b321807ec17b37207ec1d7e324076c132b24076ce2d132407796c1324072a6c1324076c1324b407596c132407e86c10824076c13708407386c1324076c135824076c17b3218075a1329c407,0x5137081c075951377807e851778407681778406681377840738e8d513247683813246e8385124073851278407683813240738dce532407385333e240745e515fd240738173f132407a5e517fd240755e547e3240750e582e324073851772f24073851182f240738c63f132407385177840738d8d513247681324f96ea5f2d32407b0e51374f97b0e51374075177840f9738513084f97c3d53708407c3d537084f9738c3d532407b85f2d37407385f2d324075131bd58407bb5123b40709b853240709532400b709ea532407095322840709595320609bb5240609bb53240709523b406095323b407aabb12406aabb132407aa123b406aa1323b407aa0932406aa32d0d406d8d513246d8d51324f97c3d535824f97b8513584f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 1250 350 [0x2aaaa22366f00aafe211d5e170fe16a114dff366f361f17c11a7fe16a360f35ff16ffe35df496f35cf4eff7cd4eef35afd359f358f7c352f351f0e90e1d9134ff34ef4134df1a8feaaaa34bf34af349f1348f1347f9346f0345f19e1dfe1b3fe1133cf6a0e1340f16a6a493f493f33ff0e133ef16a33df1492f11492f1e1491f1133cf16a1e1d114ebf1d91933af0104339f933466f1c2fe11a7fe6a16ffe338f001337f336f335f1334f466f1332f01193c148ff11a7fe16a6ffe0e90e132ef202132df4eaf9132cf110c2fe32bf4e9f0d9d93c32af13b149204e8f89944d445a5a995a329f328f07c5afe4e7f7791dfe326f7a4e6fdbdb94e7faaaa87d7c474d43b960100325f001324f001323f466f4e5f322f01321fd466f320f31ff131ef0e00e131df001131cf2211e74e4f11e759fe4e3f14e2f7a7748058fe57fe99d774a6fe317f2d49fe112eaa743c3c743358fe57fe93c3c75a5aaaaaa6fe8317f74d449fe76991db14e0f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 := dS 1635 [0x78c1d4078b51784068b510878407583d087840659512781807595121c7807595178400b794d595178407d951278407515878400b7ebe51278407095278406aa12784065951321c070953278407aa13278407e85121c40751203d78407223f512406bce127840652d8b5134078b5e4d134078ee51308407c33f532406e87ad124067ad12784065be1329c4078e2f1329c4071329cff3f407685be13240768123f132407d91972f324075ed1329c40768132ef3f40768138b3f2407d913082f24078ed1329c40768132fe3f4076813cd3f40668533f124066819c3f24066813dd3f406681e93f3240768187e320668187e32407d91662f3240768132c3e407681308c1d407688b13406688b1308407685ad13084076883d3084066859132180768bb1240668123b4066809324066832d0d406681393d08407a868e81240768e8121840768e812eb40768e81203d40768e81b0d40668e8108400b76813203d407a86812784076812781840768123a7840768121c784076810878400b7681321c40768e81278407681762f320668852f12406681682f240668dde1240668198e240613089c400b7591329c06e8129c406e81329c407129c784061329c78407d968e812407d968127840768136b3f084075ed68e8124078ed6812784076821d17840651d82f08406e85108fa2f4075171c7806b5e51778407517081c7807595177806,0xaa13ab2407b63f13ab24075e62f324b407953f1324b407513dd321807ccd13218407513dd324b07ccd1324b40751331d400b732d8b5134078b5139dd4077d2f8b5134078b51344c2f07d5e8b5134078b5783f134075f2f8b51340700e8b5134078b51348c2f075139dd08407ade583d08406583d53e084065153e08406795951318075951318c0d07d959132180735ed9132407d960e132407d9591329c075951308c1d07598b513407d5e513084078b51358407e8d51308407095308400b7513dd308407ccd1308406e8512c3e407e85108c1d407e88b51406e88b5108407e8583d08406e8595121807d9e851240709e852406aae812406e8512ea2f407d2de81082407e85951203d0709e8532407aae8132407e85193d08407e812e1240659513203d07aae51278407512c3e784075108]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 1265 372 [0x13c8397f4e9fbfbadfe391f2498ddd2390f9841a1a938ff2438ef249889924f9f138df21e10e1a113e211e4a1e10e5a1e211e4a1e10e5a0e1375f4b3facfe0e14f8f9894f7f244fbf238cf984f6f38bf21d38af19444faf445a5a9880389f1a388f224f5f1a422e11e4037af11387f16a6a4aff14aef110386f15a5a0379f4adf4aff385f14aef10d111a1a4adf0acfe384f1214f8f4f7f382f5a381fd4f7f24f4f5a20e125e1abfe4a9f1376fd1d0e6ad1380f037ff2e137ef10e6a3e14a9f0375f37df037cf100171fe3e1249821e1caca1e191db916a1916a11db92e11a1a1e15a5a0eca1e136a6a9cfe116a9cfe119cfe194f3f94f5f4f4f884e188991a1a2e14a0f1133cf16a11837af77b5fe379f1a1a11d11b5feacfeabfe4f0f376fd11375f1a8e11a1a1e1d10e6ab4fe6a6a16a6a498f498f116a1e12e6a815a3e11e211e4a1e10e5a2036cfd4497f114f1f1e40e5ad36bf4424a4a4f0f5a2e121e170fe6a1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 := dS 1259 [0x9f5d5134075fe13218407f5d513406f5d51358407f5e51358407f5d5131840738513584c0d75951358c0d0759385132187a8bb5121807bb51584c0d07bb385121847bb59512180751583b4c0d07385123b1847595123b1807a80953218070953584c0d07093853218470959532180709bb521840709523b18407a8532d0d18075358d0d4c0d0738532d0d184759532d0d180752d0d3b18407aa13584c0d07aa381321847aa591321807aabb1218407aa123b18407aa093218407aa32d0d184070930d532407aa30d132407586d7b32180779514d32407514d3582407514d7b32180779d4d132407d4d13582407d4d17b321807d4d86d3218407d4d14d3218407dc511bd2407dc5123b407dc09532407dcaa132407dc30d517b207dc30d586d2407dc30dd4d1240730d6ad512407a85136bd1807a8513c8e1807095324ca07aa1324ca07514d2184ca075124d23b40709524d32407aa124d324076ad5124066ad5124ca076ad51218407aa36d1324072ad4d1324072a5328e3f40751331d4c0d07853f132184075123b2f184073ce5132407aa1324c2d074ee5132407d4d0c13240756e53240656e5321840723d8ad513407a836e5121807651b5d2180725e51b5d24071a51b5d240723dd6d132407d6d1324c0d0730dd6d132407d6d1324ca07b861e513407b809d13240779e8d5134074ce513240779513ab18070953ab2407,0x512b21cb6d075132b21c0745d512b6d407e0d45d12406e0d45d132407e0d12b6d406e0d132b6d407a8e0d45d12407a8e0d12b6d407e0d128e32407e0d134dd240702e132b240761e513afd40709d132afd40702ee2d13240709d134dd2407e0d14fd3240779513dd320779bde532407795fe1324077]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 1106) (nx := stop_x_5) (dH stop_P 1279 190 [0x50df6450cf04a4a1b7fe11b7fe11d4e1d0e743c3c7433773baf3bbf3baf9dbd50af509f508f506f505fdb3b8fc2fe504fc2fe507f1c2fe3b0f0d13b7f003affd3b6f113aef1d507f3b5f1d13adf3b4f3b3f0d3b2f003acf3b1f504fd1d13b0f993aff3aef3adf3acfaefe4e3f502f6a001503f77501f03a8f3aaf041dfe03a9fd303a7f58fe74d449fedbdb993a8fab43a7f9a9a13a6f143a5f11dfe1db501fd009fe500fab74fffd0d7003a4f03a3f3a2f003a1f57fe3a0f939ff39ef139df746afe330039cf0667710137739bf39affbfb399f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_8 stop_l_6_9) (LevelN_append stop_l_6_10 stop_l_6_11)) (LevelN_append (LevelN_append stop_l_6_12 stop_l_6_13) (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16)))))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 2511 = stop_d_6.length := by decide +kernel
def stop_d_7_0 := dS 1601 [0x701d13240f0d761327bd407613240cbd761348e2407657e32406697e324066132e5d18075d2f6132407613247d4076137e5d0619132e5d40785d61321807b885d61340785d613084072985d6132400885d6f81320718d6132407d9e6132407613240c6d77fe613240761313e240785d61313e24008ac6132180789ac61324008ac6130824008ac6137207ac6124049719ac132407ac85d13240763fd13240761324079e7642e13240751d6132180751d613082400851d613720751d2961240751d6122840751d648132400851d6f813207ec2f6132407113f6132407013f613240761334d218078961334d2400861334d082400861334d720705e61324076138fd2407613882f24076134d240497bc61321807bc6130824008bc613720729bc612407bc6122840719bc132407bc85d132407aad613240761324084d7e1e6132407b1e6324066e1d3240665d61321807b865d6132400865d6132400b0865d613720765d6f832066fcd13240761324069e76ecd132407652e1240661f2e240682d6132180782d613082400882d613720782d648324071982d13240761c7e3240761324059e76192e32407616b32180789616b324008616b30824008616b37207f4e61324076105d3240761072f324077a66b324076f86b32066c96b324071916b3240756d61321807b856d6132400856d61372072956d6132400856d6132284008,0x19613e2e2400819667e1324008613218f0d66132180f0d71ce613406613c5d406613c5d2407b8613240f0d0861308240f0d08613720f0d7f8d6124066189d240619d632406669d32406b81a613240081a61308240081a6137207291a613240080a1a613240081a61322840081a64813240081a6f81320711d1a613240081a6c9132400872d1a613240081a13240f0d79ad1a61320743d613240743d1a613240081a6132bfd400880d61240680d1a612407618c24066138c24071a618c24071a6138c24008fb632406fb1a632407fb1a613240086a2d324061a6a2d32407191a13240708d6132180708d61370608d6137207659d13240761324089e72fd612406613bd240601d6132180701d6130840701d648132400801d6f8132071901d13240]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 188 3409 [0x3d1d15e72e32e500ee74e365fe07ee35d5d52e3d0e351e708fe08fed2e518811e70e5be34e5bc959989915d1e75e57e70e5dd0e1d3e1d9918117e72e17e71e0d01a11a11e0d9e02e516ee71e5d55a15a11e5dce7be508ee700d50fe99003e94e346fe0e9c8fe0e921fe21fe00c9fed000ebf3b3b1e02e30f7f050fe06936a1810da02addd2e082fe00dd0e081fe6e380fe00ecf00eaf2a2a880e2a7a100e82e02e3990d02e592eda330e97a0eda0e00cff1eda993d993392e33c3c73e3951e9559900d900d4e07a7a998819e093e352e94e0d1edad9089910d2e02eda00ceda0d2a0e1d02a2a9912e07a113e0d1e2a02eeda00dc5fe0990d8f0dd00bcbc003b00d3f1e099dd1e07bfe01e345fe0e345fe6e3180cefd0d000e9c6fe0c5fe0618811d010cdf7afe50d32addd2e062fe07cfe0e0881e2add00882e00d2f003e2a79fed2e0c4fe8e3992a2a0d007e3bcbc92e018811e05e30d2a2a0d6e0bcbcd18811e0d0d0091e00ccf0e00c9f00993e378fe2e378fe4e30d2a12e2a9912e0884e2ade3990d990094e3d1e5d500d3eda2ad2ad9e0d00ee079fe0aee30d2ad0e2ad3e2a50e2ad02e2ad1e2a0c3f5e3d3d3d3308fe333c0e793e3d73e3d3d0e391e1993e3002e30e930e933553355353505301e337fe082f99d55335d1d1e160fe32e54e3002e35350e3880e10e3880e105a5a01e3069dada3350dd0dada906366506,0xe7672e2a2e72e00e74e0995a5a993e2a5e7d77e2a2e91e2a1e70dfe0dfe2e5a17fe66566000e60dfe2e91e13e62e91a1a5e2a0e900d139f399137f3d3bc33b3b134f997d773e37e7d0d33113bf0139f811d3106d35addd0e3138f3136f0e3880e5a1a1a317ae2a7e7993d66335e7bcbc92e318811e76e3d3d3e318816993e717fed7700ee3d5a10e5a992e1be2abe7daaaa991e5a17fe660e97e2a2e700d12cf900127f1e03e91e791e700120f0e911cf0e929fe29fe0011dfd00118f3b3b0e0116f0e0114f01e712ef012cf125f0d99311ffd0fe5a1810d11113f1addd0012af0e0124f0e1ad3e0123f1e73e1a1e70011ef0cffe0cefe1a1a880e1a0e5a0e81e0115f0e0cdfe01e7990d0091e7900e963e73e0b91e7d0d0d1ad0e1ad00d01a2e01e0b122f3e74e0b119f664e1accfe00e7997d977dabab3392e73c3c1e766fe31e79d90e798c0e90dfe3e91a1a94e0b991a1a2e790b0b77e1a889900d909d0d1e099e766998815e00dfe3e94e0d90e0d9089919d0d93e091e0d5e07e70d1a0e1d04e0b1e71a9911e01e5a0e07e0b1e71e0d01a9911e0d07ee70fee0d01a99d1e0d9e0d0002ee3d04ee31e199551e355e71e3cbfe995bc0e5d0e547fe3b3b551fe0e785fe73e353fe52fefb1b886fe1a1a5ad55338d50d0548fed8852a1a1a5ad1d11e75332e11e55e71e3105f5102f50fff11881e150e10e50fcf0e784fe73e,0xdd373fece715ee3d3d3308fe2e30e3c774e3d3d1133991e12e33b3b3158f9178f0e9173f0e93ffe3ffe998d990e7916df05002e9089f179f0e1a0e92e5afb1e90e80e980e92e11e6a0e13157f2e981e130e116cf11e91a9316d1d13134e1330b0b1e3174f116ff10e76605111e355112e32a2a99d9d11d00fedd9900fe1e900998899887766050054e92e11e3c156f0e903fe1e10661e10e9110909989899d9d98993930e91d0ffe699009099595dd3e9baba2cfe2cfe155f0e92e10e902fe1e10011d611511000e102fe997d5ad0e5a99d6e70eaa9e2a3e7862e73991a1a1100d160f990d0e3d2fe0e3d2fe1e3158f02e3154f990bc0d0150f3b3b004e3d33156f01d0162f0160f0d157fd31810d01addd0e015ef3e015cf1e34e1a2e3153f0151f014ff1a1a881a1a1105a004e31e0d90990d002e91e7900129f90993e2a3d3d991e3152f330e3c73e3dd156f692eabd3d1ad1a1a991e3dd1a1a1e70e32e1a5a5a0d0d009ae018811e00e92e3152f4e3d2e34e0bc909989910d3e0de30d1a0e1d05e0b9917e09e300d88fe977d1fed144f336e70e970e97799779973b3b90e7000e914cf088fe147f06931a8116765addd005a0e7146f5a774e2a6e75a75a0e7880e5a0e70e85e2a00991e2a0e73e2a1e71e98a8a2e91e7d6d0e5ad77d72e2a31e61e70e678a0e75e5a1e0145f33144f06939a055675600e2ad0e0d2a2a008,0x90fd1e92dfe0e9d090f919d1d09fe99dd1e9090fd0e3090fdddd3353d2e008ff02a99d1e0dae002ee31b4f02ee3993d33993e3d39d2a2a90099d6995391b4f1e908efd08efd33baba3c3cd72e9d30e92e10fe1e13e33b2e71aff993bc0e3d0e3991aaf0e71a8f75e3d1d15e7de388be71aef5e383e31a7f79e38181d12e74e13e80e12e71adf31abf0e14e88afe0e71a6f79e3d1133d3d3e308fe08fed1e307fe07fe8991e704ee3bc91e3998990e13d1e7be30e3c0e71e0d01a11a11e0dce014ee71e3d35a15a12e3d3dce7be308ee733993b3bdd5fe3e90e08af3b0e9198f0e9194f0e98b8b9903fed990e79190f018ef59918cf03e98808dfddd08dfd6fe9980e93d0e91bfe1bfe8d8818ff89fe12e919cf3d5fe75a936a5058d52ad3d3d2a2a3319af0e32a2a1e3195f2a191f4e2a52a2a1e30e52a1e30e11e93c3c08cfd1e908bf90e70e918bf30e908af912e902fe2e988330e90e3d31992cfe2cfe3e31e9390e7991e399d9d0e900998b8b95e80e5a990dd09951e989902fe2e9880909903fe903fe99d9d0e80e90e8998869900e2a995dd3e9887d8d0e5a991a6e7668e0b5e71e5d51e8d4e85a991a0e52e1a03ee51e94e835a5a1a1e51e0d06e8ae002ee3d05ee399188f3dd33bcbc2e3b1e74e3d3fe0e3d3fe2e30e3b3991e85e3bcbc92e31e81e76e3d4e3bcbcd1e8184f32e81e7dd774e317ef2e317ef8e3d3dd,0x31dd33205f1e796fe1e71fff1e31fcf7e368fe332cfe0e32cfe2e73e3d35a99d1e3dce314ee71e0d01a99d1e0dae014ee31e0d02a99d1e0dae018ee3d3d9911e3dae7be303ee74e3094f95fe3c1e3f1a1a5a1cdf2ad39313381f8f38b7d934dfe1838811dbf1d5f18dfedddddd8b33e2fe1f0f33d54fe38bfe68fe4e31e2f11e0f0e81dcf11e1f1e0fe0e894fe11daf0dffe5adefe5adcfe01ccf51c9f08cfe0d8fe527fe8bfeba061cbf092e7dba0610b0b11a13dd3d39bad669061caf01ecf321fe7d935dfe0ddfe53e3d321fe354fe0e31b6f5e312a2a10093fe691fe690fe0551c2f1e30e567fe3e31b6f3c05a50d395d53d7d75fe02a5052a2a5ba065005050e9bcbc330e91e3d3e3d1e9baba2cfe2cfe771e91e30e91e31dff3c3c992fe7991cffba991c8f8efe99d7fe33e9de0fed67fe4e10fe107fed0e1d12e6a993881100e1d1e10662e19331dd991d6f8ffe11b9f3d83dd3c1991a5a1c7f2a3c1e0093f01a99d1e0dce071b5f12ee7997d7d993e7d79d1a1a91c6fd9fe90e0991b5f9917fe17fe71e30fe17fe17fe5a99d1e30fed30fe699135f1eaa2e2a99d1e30fedaa5e2a0e90e17fe775a5a976697669717fe5a5a5e72e5a992e7ce2a8e79930fed30fed1e917fe0e9d30fe9d5a5a90e71c5f1bff991b8f61e9ba7799dbfe61e52dfe2dfed9911e5d5d992e09fe109fed10e90e2dfe339311e09fe05ee5990,0x399d099d3d7d993d990327fe4e3ddddbe715ee327fe27fe327fe33219f33b33218f3216f215f9997fede4fe207f1e7204f3e7201f1e31fef8e31e9331e90e73e3d2e710ee305ee81e3d3214f9911e3dae709ee3d4febe73d214f9912e320ef1189912e38117e7ae3d4fe10e30e14e71b8d8d20df5a0b0be3fe9dd32cfe2cfe18d8120cfd3e4fe206f203f7d200f1993327fe83833d31ddd3d338]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 := dS 1519 [0x1a6d32406b86f813207896f8132076f813200b76f81308207296f8132076f813204970a6f8132076f81322807e96f832066f8483206c4d61320660c1320671e6132061b613218071b6137061b61372071b648324076170d3240761324067d76148d320611d6132180711d613084076132d9d4076132409c2f7613268d066132bd2407a63f61324076132f1d1807f9e6132407613257d4076132ba2f066137f1d066c91321807b86c9134076c913084076c9137207e96c932407f7d6132407613240b9e76fc1320633d61240661c82406613c82407033f6132407d86132180789d861324008d86130824008d86137207d861240497d861228407d86c93240761b93240761324060d76104d32066196d3240772d6132180772d6137207613982180789613982400861398082400861398720753d6132407613a0d24076133920661399d2407619824049761982284076483982407e3d132406fa1324066b1d13218076b1d1372070fd6132407613240cc2f7e6d613240790d613218690d61321807b890d6132400890d613082400890d6137207663f6132407196132180719b861324008196130824008196137207192961324008190a61324008196132284008196481324008196f8132071911d61324008196c913240081972d613240081990d13240719613235d0761325d24071961325d24008196132992f4008613e2e2407,0x6130828407613728065a612284076122840497db6324066d1d3240675d132406a9132406a96132407616a321807616a37207ded6132407613240dc2f7e96132180789e961324008e96130824008e96137207695d1320660dd1324077a613218077ab8613240087a61372077a29613240087a61322840087ae9632407613202d06613cc24076130bd2407f6e613240761320ad0661321802c7a0e6134066135c4066135c2407613082402c086137202c76481321807b86481324008648132400b0864813720729648132400864813240490864813228400864832402c750d6132407cb61240661da2406613da240763d13240663d6132407]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 548 3729 [0xe51e39cfe1e3550e31e0d05ad5ad1e0d1e0d9e01bee31e0d05a99d1e0d9e0d3e0d13ee31e1551e051e09bfe990d0d0eefe3b3b1e06e71a1d12e08e2a02a025af11883e11e06e70d7e2a6e7ae2a1e74e0daaaa9905ee2a3e70d1a0e1d04e2a0e1a991be01e7dddd5e7ae3233f02ee32b02ee3254f99252fdecfe1e73e3233f9332e9331e92e3993b3b1e74e3d250f232f1b899d3933993d24ff3ecfe7d93180e9883dddd1e71e3231f4e32efe310e380e310e3d3e74e30e93e14e98118e77e3d3bfed238f233f0e910fe10fe1e9d3fed2fe9945fe3e322ef3b3b909224f05000e940feebfe232f9d33c3c5efe99210f246f33bfe7d99335fe99213fddddddd339afe23df33d235f231f338bfe33c3c33c3c0e08bf15cf123f81fec4fe3322df122af0e8225f18b1229f0e8226f105a5a050052efe8bfe99334fe677d934cfe15a5a1a1a13dd3d39122f33fed66922cf5a5a0239f3238f7d9934bfe9933d3d3235f2e31b6f19af3abab3e308fe1e312a2a1066055222f1e30e5e8fe3e31b6fd393b9fe1889d53d7d0c3f9374fe185052a2a50eab03cf56600533d93d93d3393e3993e391e6f1e9d229fde8fe0e910fe10fe1e917df15bf990c2f3e3227fdbdb979223f721ff330e91d9911d118331100e18b2e1d1010d166e10e3c90e102fe193c3c115af121fd3d7d993d9983dd0e3cdb1997d5a5a5e71e5a78eaa3e70dfe62e7,0xe590e30e14e97a7a6e2a55eda00da2fe02b6f0d0fcfedd1e02aff06e32acf2abf002a1f900f9fed00dd00299f3b3b004e32aaf929df1d00661d06cfe0a2fe2b2f062aefd32a9f2a0f29cf11810d01addd0e00e2a2b1f0e1a2a04e2a6e32a8f029ff0298f1a1a880e1a297f100dd0e04e31e0d0eaad7e2a771e6fbfe2e2a1e4c0dd0e6d01a1ad00d03e2a55663e1ad67729effafe03e1a2eac0d1ad0e1a2a2a6e0bd2a2a1e32a5f5e2a0e300dd0dd0d00fbfe7e0f9fe0d18812e0d3e0d09e3dd2e34e0d90e0d9089919d0d4e0dde31ad1ad4e0d3e0d2e0297f1cee30d1a0e1d03e1a9912e0d110e03e1ade31e1052e03e700995050503b3b52e03355a1d12e02e53e03e7005050e0884e12e033500da0fe099f5fe0dd009ffed003b3bf4fe0f2fe0d0277f0e026ff4e02e326af1e3265f3e3127ff269f9d0d001065028cf0a0fe127ef811d01274f06d3268f264f5addd0e0285f0282f0e0881e5add00f3fe1000e5a273f0e0b1e2af1fe00dd5e02e3267f1e3effe3e3995a5a0d0e0272f00995e3d092e018812e096e30d5a5a0d4e09ffe0d188100278f3e05d00de35ad5ad1e0d2e0f3fe5e09efe7e055fe18ee30d5a10e5a9912e0d07e5a51e2a17e05e31e0d0eaad2e5a551e6d7e2af0fe3e4c66266f0700770dd0e6d05a5ad00d00e5ad0e0d0e0554e2a9dfe9e6d60eac262facac770d0d90e0d00110d0e0d0e00e505000,0x90e10d6e00e90e0999e32a12a19e0d1e0556e0d16ee3003b2fcf110e5d53b0e51e32fbf9952f8fd55dd550e052f6f0e593351d86e18811992f7f4e12f5f11995d4e52f8f5d5e860605e51e839394e5d95990e80e90e8998869905e51e9881e5d51e8d4e82a02a00e52e1a02ee5dada237f3e1fe7e802a2a01e30d8d0e2a991a6e0669e0b1e1a669601e98833993e1a32e93e8776603e50e0992eef0dd002ebfd2e3b1e0dd2e00e3b6e3991e1005e3d11004e11e05e30d4e02ebf3e12eaf3e13e0d109e11e3d12e31e0d06e8ae017ee31e0d0d1d155ce016ee3002e5f2e4f112e2f1e53b3b02aff52e0f995d0e5d0e5002d9f0552d7f2ccf1e51e357bfe3935fbd2afb0e2afbfb0e2aa4fe1efb2d6f2a2a1e8fb2a9916e2a1d82e12e1f4e12aef11990e16efe1e101e1fffe2cbf11e80e17afe9981d0e10e2a1e10e53e2a52a52e00e10e52d8f0e2a2d4f2e2a1e352a32a2a50d2ad2a2a50e2aa3fe02e2a2d0f2a2a0e3557e2a0e35d1e2a5e7ad52a0e0be2a93394e5d95991e2a02a2a0e95e2a1e50e2a2e51e950e9d2a12ad12a02a2e0bdce5d2e507e5dada235f354fe32a2a102a2a00e579fe2e53551e0d01a11a11e0dce014ee71e5d5d5a15ad11e5d56d6d1e5d51e5adce52adf1e5dada234fda1e8f66dada5a5a1dda66dd0e50c7f550d5ad0e5a99d2e0d03e5a061e05e0b50e03e52adf5e636366d690660501e90e2a0,0x2a2a6e0d03e2a062e01e2abe6366906601e5d5d9911e5d5d992eab1abd101ee51e97a7adada9da1da9da91e5993d331e90e393139395e37a0eda88106603e51e3d3d1d11e3d05ee788e355ae32e59e7337f3e2a326f2a2a321f31cf2a2aa4fe2afb1b1b2a179f52fe2a8817e2a0e52a0e02a2ad332ad0e1328f1320f3e10cef882a0e1066051100115511000e1d330e11e2a334f1e2a001e2a50e2a325f02a02a2a52a531ff59fe2a2acbcb32a2ad48fe2a8811d2a2a1e132bf1010d1605afe4e131ef0e16efe1101e151e1d6fe11d1d313110cdf8801e6324f058fe2a2a0eaa02e71e2a8eaadd60e366004e2a000e2a2e050e6323f4e050eaa57fe2a2a000e766d4c4c1e72a12e2a100e12e70b0b10b118eaa0b3316d6d2ad0e05e2a322f2e052eaaa6fe2e05aaaa2a2a1e036366d6d601e72ad2adde0a3fe03ee35502ee3d1d1d0d010d0001ee549feae50eda239f31ecf319cf310145f302e533e5dddd5e00cee31e5d04ee3d1d1d0d010d05e54e0dae5dada238f321fe3d5fe310144f305e52e21fe2a12a19e0d0cee3d2e0501ee31e1030cf003b2e03e330af309f00304f900302fd00dd0051e04e3d1d19e030bf00d8e002ee3308f6e02b2b4e08e38181d14e0112e0d12e05e3307f0303f02e50e2b2e04e30d00d1102e100550e9a550e399301f2e10e050e300dd01100d0d6e0302f0d58851e001ee34e0d90e0d9089,0x1383f381f3e50e12eda50d2f0071fe11880e137af0e1d0e102a2a0e5375f335d9337ff0e0dd0dada937ef0d665379f1a1a6990d0e7a4e337df1e5acfe5003334ff02e52b5d9911e537af5d9901e510d0d02ee51e930e50eda93109300e50d1f335d9955d1180012e5d2e1d1060d5e50e7a91193110d0f0d2a2a5e01e2a00eaa2e2a57e636366d60e909fe09fe993d30e598e37a0eda881066055eda1e02b02a9936df1e070fe00ee0352f16ee34e5373f03b00372f036ffd365f3e00e9ae31e0d2e010ee305ee81e0d02a9911e0d9e0d3e0351f13ee30d2a9912e036bf02a2a5512e070fe117e0d1e2a105ee31d8136afd0365f06935581e2ad0e2add0d00d01dd9e0a9fe0e0ddae300361f35ef1135af357f0991e5d530cf5526ff3e02b0e534ef3b3b534af055348f344f1e51e3955342f5933cf535d35cf326ffb1b31cf34df1a1a2a341f33bfd55050050dd05325fdcb59fe1a2a933afd1d1e1355f55a9fe030bf2e12e5f1fe00a8fe11881e150e10e5349f055347f2a1e51e382fe55340f533df339f535d324f058fe0633ff752e0d30dd99323ff0fe0057fe06970dd322f059dfe0a6fed665063d33ef71e5d001e9d010d00d0502e50e30e90e35dd0e1d113e7a012a2ad114e50661e1993311e0d01a11a11e0d9e02e516ee71e5d52a12a11e5d5006280f1e5d51e2a00ee5dada23afda1edf66dada2a2a1da66d1e50d,0xecd90e8dec0e8ecec3bffecd8d3b7f3affecec110d0d0ec32bf883a8f812b2f274f1e83a1f89dd147f125f1e8d8dddddd0e02a3b6f03aef2a081c8d2a02ad00383f0355faefe802e82a2ad0d2b1f00273f07723df71f0f3a6f837e80146f77124f770060fe0d1ad0e1ad00d01a2e01e0b2e71a1a66d02e1ad3e1ad00e70066d0eaad665c1e6d5e2ad2a2adaa4e2a3aaf2e6d663a5f67661e0d06e8d081e0d9e016ee31e5d51e8d4e86061e02e1a02ee5dada23cfda1eff4e806601e51e3d36e8d381e7d9e71bee3d799dd1e8d4e86991e73e0b99353f6d7732afaa1e8a1fe66270f661e94e87667d662e9887329facac1e94e82e7662e90e85e75000e91e103b3b039bf990d0d01c5e06e781d1e1880e1a2a2a02a01c2e17e06e70d7e2a4e7ae2a1e74e0d909905ee2a3e700d392f90e0dd1e02e2f04e32e50e2b0038cf3b3b1e04e3328f38ef1d09935df394f0392f065afe2e1f50d338df11858802addd1e0381f1e03e2aa3fed004e30e100e2a0e038bf100dd2e04e32ad2ad06ee0552e038bf10ee30d2a14e2a8852e0d04e2a7e30038af911385f992e53e92e037cf3b3b505abfe552e9d388fd0380f1b9936cfd1d1e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 := dS 1515 [0x32180789b861340761324b068961324b078961d2e32400861393d24078961393d2400849d61324076132c1d0661321800b75ad613240791e632406683d3240632e6132407613082180761308400b761358082078961308407e8612406e861082407e86130824008612784066108278407613278407613082784008d9132406d913082407d96132407d9613082400813200d4061308200d40761308200d4008b8613706896137207613708066137082073861320638613720781d6137207613720f976135820661358720706d613720740d61372076137220d076115d37207e7d61372074a6132064a61372076137274d076fc1372072961321807892961324008296130824008296137207612dd32407ec132406ec613240729ec13240729ec6132400873d1324062973d1324075a613218075a61308240085a61372075a29612407613222d06613b0d406613b0d240761327d4066f4d3240667c3240661328a0661328a04976132180497613cdd24076130824049086137204972961240497dad613240761ba3218078961ba32400861ba3082400861ba3720761ba240497b7d61324070a61321807b80a6134070a613084070a6137060a6137207613a5d2407e4e6132407613240ac2f7a7d6132407a53f6132407ea61321807ea612404976132eb407613240dbd76132f3e066132281807b3d613240761323a40761328806,0xcb548982407548da98240799483982407a85b1324075b13218407895b1324075b130824075b1372407ea5b124065b12284065b4832406a85483f1324008a85b1d13218008bee513218400851321845c2f00868b1d132407385b1d13240085b1d13240f9085b1dc9308407a80fd513240080fd51321840085efe1324075132fb2f407a8e6d51324008e6d5132184008e6d51308407e6d513740723d61321807796132067961321807613218c0d07613582180730d61321807dc61321807613218ca076124d32180736d613218072a6132062a61321807613218c2d0760c1321807b861321807613ab2066135dd2407dcd61324078961]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 973 4117 [0xb00e5b040ff3b3b5e08e7d02a416f0414f0d181880d71addd1e0411f0e02a2a40ef1a1a881a1a110d7e08e71e0d90990dd901e2a1e03e70d1a0e1d02e0b0e1a12a2abe01e700407f405fd1401fd13b03b0111e73fcf99b1fedddd003b3b5005933916fed2a2a0e5a1a1a2e2a9911d16fe4e2a1d80e1401f0e10111e6a0e1992e101180e199dd1dd12a02a01d0d2a00102e10e0779afe7e2fe8839fe39fe2e70013fbf1a11a3f4f112e1c882a2a0e00e0b1e718181d0e12e87e18810e1a11a4e14e0b331dd1e1add1a11d0001ee0b1e1a931e94e11e1ad110e06e2a2e91109099d9d991e1a01a1a0e98e1a01e0b53e0b1e9661d11d1e10e1a4e15c3e6d910e3111e93e0b90e72e0b2e9666e1a50b0b0e01e9003b3b0affe0d3b4e03e772fe9903e6fd00dd0e3b3e02e71e0d2a00d5e2a771e5a3eaf2e2a1e4c0d4e03e6f0d5e8003eaf4e0d9e02e7dd4e74e0d90995e8de05e71e0d06e810ee007ee7003b993daf3bdd3b3b3cefd3b3b3ccf3b3b3bffd0e3b3b9f3b1fdd3b1c0e3b0da6fe3acf3b03b3b3a9f3b5fcfe277f1e73a7f3b33b3b3a3f3b9d1fe127f9988998866d32df2b4f276f1e8dd90e099192e806605002e9dd88d00d03cefdd1e83c4fd2e863b8f3b0f6dd13b8f05cd60d32cf0505883939148f126fdaadaadd1e83cbf4e860600eaa3e0b384f0356f05aaaa5aa1e82b3f00275f07723ef71f1f9e82e7000bdf,0xa99d1e6cd6c6c992e72e2a99359f1e6c6ffeaa5e2a1e90e6d2a2a97667d660e97d732ff1e90e72a2a92e7662e90e618811e75000e9aad2a2a92eaa1e69971eaa8e2a0e799660e762e3d32ad2ad1e3d1e741df9e719ee37d2a2a74eaa6e72e2a41df3e60dfe7600d43ff91e03b9f1e05e90c0c0437f435f00432f3b1e0431f0e042ff03e7441f043ff3b7f0d97439f1182a142ef1addd0043bf2e03b6f0e1ad3e03e72a2a434f1a1a880e1a433f100dd1e0430f0e042df03e7990d00773e0b91e766438f7e7410fd2e02b01a99d1e0433f0d9e03b5f03ee009ee71e0d01a9911e0d9e03b4fde006ee70d1a9912e0d01a1a9912e0d03e1a3b4f11e0ce0b7e71e0d06e80eee004ee71e0d01a9911e0d0eee004ee71e0d02a99d1e0d9e03b3f0014ee30e00e0c2a99427f2adaaaa422fd41ef699412f02eaab0fe03b2f0e2a99358f05aaaa5aa1e2a2b7f0027af001e90e677972a2a915ff77133f0e7009002e0c3e2a41ef660e98e2a5e94e03b99428fd420f95b0e90affe3b1f09959357fd57fe2b6ff2fe7e91d10e2a426f12a2a001100e1422f17e2a5c8e2a0e5a112a2a11d99425f1a0420f3aff06970081e2ad0e2add2ad2a2ad2a1dd001e2a411f0e2a3aef2a2ad8e2a32a2a41cf1e715ef2a1e9daaaa991e2a993e8a4e2ad76997d9773adf732ef4c4c91e792e72e90e618810e717fe17fe995590e01e900d414f09900d5,0xa1102a2a2e1d330e1849cf82ecbd1dd11bb4fe1bd1487f1cbcb2a02a0402f3c0fdd050dd5310f2e8f466f45ff3838e9fe1f4f1b1f181f0ffe0ffe3b13b11b489f488f7bd1452f43ff420f414f401f13b3bff3b11dddd1392f1365f3e1dd51d151a2fe1a0fe1ecfe3bfee4fe8b13b3b18b8bdd2e8b160f88fe139f12cf150fec5fe1d1dd11d0e11b17b2e13bef147bf474f11d10d12a5e1d11d1e1180fdbdb8b11d1d81312a1d2e13bdf2a2a14e2a1e7d1d11e04e2a1a3311addd0e041ff400f0e1a116e03e7d0d02b1a1a881a1aebeb3e02e72ad2ad2ad04eebdd1e043ef0e2a3fff3e2a18e2a0e1a2a2a82a871e5a12bf1a1d2e13bcf1a1a0e10d0d01c0e15e0d00d006e72a1d12e00e1465f16e3d0d02e51e04e3d2a12ad12a02a2e0b0e5364f5530df7e5f6fe0dada240f31f3f32a2a102a2a0364fe1e5d2e52b2bce50e355d1d1d1e13bbf102a11363f30ff1e1d13e5286f0e32a314ffe5d5d52b0e14e02a2a0e5833501012a111e00e1d10e55e011e06e18e3d1d1d1e13baf102a0391f2e51e1d5d52e0d055d2a1e50e32a3117dfe32a3500d452f9090dd385f35afd58fe1e7990e00e5b450f3b3bb1fe995005b2fe9449f3448f3444f99447fd01a454f0452f06d718088144ef446f2addd0043bf6e2a71e5a12af02a2a80e2a3f4f2a2a12ad4e2a44df44af2a2a445f32a2a1d2a12e2a882e19e2a6632a2a11e6cd6c2,0x2fe4c0f992c481f2ca7fe1e902fe02fe13c3c1164f913cf919c7fe2e98b8b9133106605000e14b7f2c48bfdd9114c0f16a992e3d6e32e42fe2cfe12cfe13e34b2f06ee705ee31d110e42fe11d0e14b6f111a0f12cfe1130e1d1102fe4c0f1e13c5f1717d1d7e184b5f813d97d1a0f11d11b4a0f49cf48af2a1a2a1a2a1a2a0b0b388f2a35cf2a46bf468f2aa4fe461f1e2a250febfe20df95fe1e81a2a2a1a53fe2a2a37fefa88cb2e8d2e802e830e80e14b1f4b0f3e182e12e8fa11fa112e7b02a2a2e149df3310e84a2f4a1f149bf49affafa110efa454f441f425f416f3f4f1dddddd1147df476f1394f136af101100e146af116efe16cfe128cf124ff246f20cf1f8f31ddd3d1881bfe1bfe162f14cf13bf12ef10f7fc6fe188110e80e14aff4aef111efa0e1fafa0e18811d10d12a9e18811482f1481fd131881bdd41fedd453f440f421f415f404f3fef41fe3c3f41fe39cfadfe387f366f35bfa5fe41fe41fe2e3f2bbf296ff8fe25ef24efeafe244f209f1f7f1f6f1b0f41fe41fe00fe161f14bf13af12df87fe0f6f0def77fefa489f488f1b1b41fe41fe1b1bdddd5ddd5dd3d3d41fe1b1dd1b5fe49ef1b4fe489f488f11b1b403f3c2f480f47cf475f473f311f2e9f46ef467f462f460f243f1f5f1b2f183f00fe41fe00fe00fe111e1b80e1bcbb4fe02a2a050058338d1dd3e13c1f2e1182f06fe06fecb1fa11f,0x935ff2a5d2a5d5e2a1e97e81a2a2a910cf2a2a997b7b97bcbcb3b3b0e90e3b4f8f9904f7f90994f6f95935efd59fe5e9aad84eff0e1a661a1a3e61a1a992eaa8e0b3361e0d06e8ae014ee31e5d51e84eef4e82a991a0e52e1a03ee51e94e81a2a2a91e51e988d335f992e1a2e93e8776605000e9113b993b4ecfd1d10e3b4efa99405f3ccfb1fe4e8f4e7f04e1f4ddf4d9f0112fcf2e4f0505252f97fe88993b6fe4cff94c8f4c7f32e9d826fe99d8d8826fe4edfd84e6f4dbf88d8126fe334f998994c6f11d3b3b0e14aff4aef1d1100e13caf14e5f14e3f4daf14d6f6e1d1e11a3f115bfe148bf4c5f14c2f0e10e2bfe0e92e11e6a1188d1e100e1d10e91e0d01a11a11e04b4fce016ee71d11d0e14bef111a1100e1d9e11a1a1a2f114cef14caf7171d113c8f5c5cb7fe4bdf0d13c8f1b7fe04cdf7d11861e6bd6b6442f63d2f1e6bdaa2a12a3e6b4bcf6b4b3f12e2a1611e6b333f15e2a251f248f20ff1faf0e6d66d12a2a116611d1d11d0e14bbf0e13c7f2a2a2e6bd110b7fe8e15a5a1a1f114ccf14c9f4c4f14c1f1aad80082e6bd1eaa4bafaa3e2a442f6418f1eaa3e2a9e63669165f66130f1d4b9f18aad013c7f1d14cbf4c3f1e2cd2c3c992e2c482f1455f99417f1e2c13c3c1395f9911e2c332f2e1fdfe16bfe11e98bd2c13c3c1d9d919d11d1990e14b8f113c3c2e2c5bfe2e13c6f1d1dd1d6e16a6a9942fe4,0xf3bddd458f41af529f5bd0526f03f2f3e0f050551df513f6dfe291f0e793977169f140f00dd00d05b5b05b0d3b3b5e06e700dd51cf4e33e5d3b3b1e04e350bf14f9f1457f0429f0103dff0398f5e52f1f552c5f1e5dada24af32dfe31a5f31014df300e563fe33fa2e5dae50e35500d1d1d0d0397f5d3e52f0ffefe50e324af2dfe2dfe57ffefa51e0d3b3b505d0e59335099fa2e53b00ddd2e0362f1e0512f0300f0e07e300d1d1d0d01e5d3e0d3b3b5d055dd1e50e3238f0e21fe342f591e21fe1b1b90e3bdd0e3b407f3b38af361fd31cf3b2e5f254f215f8899fa3bfafa3b0efa1e3b03b507f0500593391e81e1bfad3e82a1a2a1a406f0e80e2a1a2a0b0b389f2a360f2e2a5d2a5d1e2aedfe249f98fe69fe7e81a2a2a1a10ef2a2a61feaad884bffaa2a2a001a1eaa2e2aae0b0e1a661a1a69988d338f99883e0b1e93e8776605000e91193b991e13e9cbcb9fa909501f05004e91ffe337f8992e8505f1ffe0e92a2afb0e94f1f897b7b90e7bd3b994eaf11e7bfa1456f99419fd11d13b3b1396f991151152e12c0f1290f11e903fe03fe10e03fe13b3b1167f913ff9190e3f10e94e11e90e7b4eaf11502f14fef1e12e9d0116aad2a4e9f0e2a81a1a1eaa1e2a90eaa119e636366d60e9d9daa4e9f0111e9d49dfd336f9903fe03fe12e906fe06fe9133106605590e01e9cbcb90ecb1e84f2f4e82a991a2a1a2a3e0b9,0x1eba0e9d009290e22e4d290e03e9290e2561f22d0055ff992255bf2e23e4558f3e25a264f0e5add2e5a2d20e0d99d223e055af2e23e4557f0e0dd4e0effe5e31e09e2556fae9a2e00bee5a04a4adbe2d2e2d5e2555f06ee6262fce6099d299d200d0e4a1e022d0d2e21e8cd227ad04d405e0a9cfe7e0ad1e0a0050260f0550f55025ff4e9b991e13e1a2e11e6a54ffdc25ef0440e0549900e27e40e22e4883e10509bfe550f3e0d1e0be43e73e3a3e49e025cf3e714422421eefe242420e1226e1992e12e21e6ad0e15e025af01a1a449e01b1b54af0e3b40df3b520f516f259f21ef88fafa3bfafa0e3b03bd0500590e3ffe50df3b13b4ecf145af443f42af41bf13b3b1399f1374f2e156fe1295f16afe24bfe5fe07fe13b3b116af14ef142f132f183fe0e8f10e7b3b7b7bfab3fe1d1d150e151d31dbdb0e150cf4f4fd3b3bb3fe545f153af532f52bf528f524f1518f1258f99fe6a24bf07fe07fe7b7bcbcb3b3bfa545f040afd0500593397b7b1ecb7b3b7b3b4f3f1e3b547f3bd3b3b003b3b551ff515f257fe7fe33b3b988113bb3fe545f1d3b1b1bd3b3b7bd539f531f52af527f40cf3e2f408fdd0ddd0523f1517f10dd5dd05256fe6fe6a3bfe0e8bb6fed91e8b00dd530f0529f051ef514f6e7d3b3b408f0c529fd5d0d0d5b2fe9d2e29fe00dd459f0d1e03e1f1e03e7fa00e0c0dd00d3b4e02e7000c0c1e03b40a,0x1fe0e0d00e23e02e251e0553f0e9a56af52e9a4a4a00e20e50e9a1e4ad50e44a4a553e4d45000e544552f42e7a90e0ad50a11dd55dd550e0a5d9a2e50a0a551f0a2e7a009900e4a2e09d222e4ad096e3091e0992d255ff2e055cf0559f3e0265f3e322992]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 := dS 1670 [0x6463f1324065483582f2407cce51308407513982b24008513cc3f24075e2d398240779513982400887d513240787d513218400851312d218400851982184ca0085139824b4008513192f2407528d3982407595139824008b4d5132407b4d5130824008681398240768139808240085139870840083851398240085139858240080cd51324070cd5137240084a539824074a539872400853d513724008513274e407513a8e2407513a0d2184008513a0d0824008513a0d724008e03f513240751312da0d24008c03f5132407513c82fa0d2400851a0dda2407895133920751339082074d2f5133920751312d39207513b2d39207fa1339206a851339207513392180789513392400851339082400851339720751312d2407a851399d2400851399d218400851399d08407513c82f2407513b2d24075a51a0d2407519827d4065f4d982406519828a407519821840490851da240651a0d2404973c51a0d24075169a0d24075198240d4e753dea512407ea51392065198240dbd75198228184008b3d51982407519828806519828840751980828407519872840753d51228407513922806513922840751c824069a1982406548398218400854839808240085483987240085483392065483392407548399d24075a548982407548982404973c54898240754869982407ea5489824075489822840750d5483982400826d54832407,0xd8513240f908d851358240085132edd40751372edd4008d85128a407d851218404908a8d8512284008d851228184008b3dd8512407d85128806d851288407d8510828407d851728407d85d1d2406d89a12406a8d85c9324008d85c932184008d85c9308407d85c82406a851b93247a851b932400851b932184751b9321840088951b932478951b932400851b930824751b93082400851b937240083c51b92407d7d5132407d7d51b932400851f3db932400831e513240731e51b932400851b7eb932400851b92404975c9b93240761d13240661d1b932407513284e407513218460d75138d3f2407513082460d7513724060d08512284060d7895104d3240085104d308240085104d22840751f3d32407a85196d3240085196d321840085196d3084075196d3740751b7e3240751c62f324076872d1324073872d513240085137d3f40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 1395 2443 [0xe4a1e22eaa4a4a5e4c1e2cccc000e22e02cccc5e9a1e29e0582f00ee9a2e007ee5a1e00e27e4a0e0581f4a2e9a1e05a8fd2259ff596fd05277f592f55cf223e4a0e6276f1e2d4a4a3e2552ebaaa4a4ad1e25a7f06ee257ff03ee6dce604a4ad4a4a0e25a6fae257efae6275f1eac270faa0e61e4add0e2d59ff2d1e4a59af595f0e25cfe22dd2e4a3e25a274f22591f5a5ad0e5a55bf5a5a22dd220059df0e0594f3eaa10057df22d2e0273f02e5a55af5a5a4e24a4a2d1e22eba272f1e2d0e4ad21e4a3e65e2d21e04a4ad7e2d2e257cf10ee6d2e604a4ad2e2d2e2d00e24a4a4e20057bfae69efe02e6262facac1e51e2d03ee21e502ee62e5ce6aa4a4ad1e2d06ee2578f03ee6270fce6587fd0583f04026ff559f58cf1d444a042d3558f586f0e1257df045d0f1fe557f24a4ad04a4ad022d2e4a582f057cf25e0577f225d005572f05571f409e0ad3e0a56ff1e0a04a4ad200d1e4a112e057bf0e06e52e0a55fe1e39cfe33552199115e250e21e10e22e11e6a2e001fe1e056efbaba2e0d1e2440e9a0e4ad4ad7e40e00e401fe2e6f0fe4456df62e051e0566004e4000e61e20e4a5e20e53e355cc0e0d03e2576f1e0556f9a9a56cf0e9ad4a003e2d9a9a1e4add0e4a2d001e4add22555e2d2d0e2575f69dfe22d1e6555f6656bf6d1574f2554f110401fe01fe55dd1e0d0e5570f40e50e7a0e0a55111e51e0a551f0ad,0xe322288f220e02d5d8f0e05b3f01e2442e21e0f6fe1e355ef1e3d50e0500e55b2f0e1259ef04286f55df02d959df04d0285f1219d105e3a21212e059cf3a3a3e0284f3e32990e12e27e159bf2e22e46e10e5ad12e5a4a3e045f5fe213e244d32d4a121d4a125282f4a4a4e04a1222e4a5e34a0e05d0f04281f24e12e24e11e4a6e6a11e404d323e4ad0e4a00d1e4004e6280f3e6224a4a21eba5c3f0e24ad004a0e22e4d24a0e03eba24a1e24a4a25c7f0d05c5f2259af2e23e458cf3e20e5add3e5a5c2f004a4a00e4a1e0d224a02e4a5bef04a6e304a1e0d225c5f4a4a0599f1e04d0e058bf3e05c1f3e32d00e2d4a4ad001e2598f4e23e458af0e05b3fd4e05c0f3e32ad2ad1e0d2e0d5e0597f7e0588f13ee3004a4a00e4a1e0d224a04a6e0d04a6e3002d25b4f09004a4a6e0d0e0596f0587f7e3265f335a27ff89d004ad001045025b6fd005b4f211d01595f05a5a27efd5a5a264f2dd4a4ad0e09e2594f2e25e4586f0e0dd7e3effe334a0e04a4a12210e05d5e09ffe3e351212211021215f4fe0e2992e12e21e45cfe0e212e20e11e6a0e24e12e21e45e1d12e5a20e1d992e15e23e42e14e0f3fe3e33e23e042e053eba1e009ee2585fde9a2e0ce9a1e05e210ee9a2e0ce9a1e4a4e45aef4e4584f5e027af3e4c05583ff2fe2dee9c0e4ad4e24e6278f221e0223e04004eba1e21e00e24a4a2e054a07e33e00e2552,0x99225f9f1e24e41a2a0f99dd0e1a21dd9919d5f8f0429ff0e4ad4ad6e4a0e2d4a22d008e629ef2229df04d001d05f3f04411d0129cfd30e2d1e04a4a3e25e6fafe02e60e0d12212e0d00d4e0f9fe0e3dd2e301212212121210299f21e11e4992e13e24e1d3e6ad12e21e4118e04e1298f1e31124e10e20e45e10e1ad12e1a211e2d990e14e07e1297f3e3ca12eca991e13e5a2e11e6a296f0550051e005ee22e3a00ee9a2e0ae9a1e55e40fee62e5ae60e0447e2442e51e7a0e21e4a1e11eba2e10e25cfe22e6a15bffbb11d014a04d36a569f4a4a7e04a4a2214a4a2e050e4a9e31e4a5bef00114a4a0e03e4a500552e0568f02e7a15bdf295f6a567fd001044a1e05acf0590f1e0294f7e30e4a12211e05e34a293f00e4a04a005e6f5292f055bcf0d291f17fe15bbf0115baf40290f03fe566f224e4a005baf1e20e4a6e25a28ff3e5a3e4a5cef50e20e4a5e2502e522565f1eba15b9f5a5f3c564f1005b8f4776bfe0e2440e25a3f0e258ff225a28ef3e5ad005b8f4e45e22e5a563f9d25a2f245e1f5a5a4a4a1a1a562f5a995d5f5a2c2c5a5a5ccf5b7f3eca5a5a3eca58ef3e9bd6bfed5a6a5a5a563f5a95aca15cbf811d5a15a1fca5a5a6a562f015b6f005ddf12445dbf28cf8561f5d9f5d4f1b5b5f5a0ff8fe00fe560fd005d3f044515b4f0d0159ff0450a0fed36a55ff2d0e244225e0f7fe1e3d995d3f4e28e05,0xaadaad1e2646fae2be1ad0bee60d0d01fe01fe0e2645f9e24e1a2b3f1e7a1feaa6e601fe0e2dd0e2d63ff2d2263ef221a2b2f2263bf1a1ad0e1a5f9f4a25f3f1e2d20e1a22dd22001e1a2b1f01e1a5f8f000e12eac1e51e2d2e2de62e50bee67d7d1e2dae2be1aa1fe0bee64a61afd4400d0452636f2aff619f0e244224e4635f221a2aefd0e1a618f617f1e2d1e204a4ad1e2d0aee5a2adf8e6616f03ee22e001fe061af3e760ff33630fd628f001fe003e3630f0e01fe9340e0630fd627f1e0d0621f6e061bf0d0e0619f1e02acf3e360ef3d061bf04624f3e0620f02abf615f341e242e1a2aaf1a1a60df1ad628f262bf3e21a1a62bf01fe01fe91a1a2629fd627f262bf42e20e461ef6e20e4618f1e20e1a2a9f1a1add2e1a60cf1ad440413e2617fd3614f8ddd2623f0211dd1002a8f613f300441e03e43e360bf0e60e00e42e70d0d6e05f2f12211e06e32a4f3dd05f2f060af33440e72a3f5f2f1e040d02a7f609f3d320e10e24e10e26e6ad211608f1e1a11e244607f1ad30e01fed01fed440e05e44e6fbfe606f6dd22dd221e45e25e4d1e20e0a2a5f0a0a605f0a399d1a99d1a33d9e8a03ee0add332a4f9d1a1a91e8a1e0adddd8a8a606f7d0e8ad33dd1a1ad2e8ad70e0ad8a4e0ad2a3fd1e8a5e3a21212e05fbf5e02a2f3e31e099d5fcf0e05faf1e02a1f1e399110e24e13e21e46e13e1a290e25fef22d5fcf,0x445d99063ff0450a2fed3627f5fcf1ea10d0626f99d2e2d2e044be23e1a2b9f5e300e202b8f1e01fe2e41eaa2e4002b7f1e761cf6e40d02b6f61bf648f563df4a01fe01fed24a4a647fd2263ffd05fcfe63cf5faf0d2201fe01fe0e1a2b4f3e2d01fe01fe1e23e6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 := dS 1711 [0x34e407513085c40768c9130840768c9132407385c913240085c913240f908a8e95c9324008e95c932184008e95c9308407b85c94834075c948308407cb5c92406a8f7d51324008f7d513218400888df7d51324008f7d76d51324008f7dbcd132407f7d651324008572e132407f43f5132407513cc2407517b3f240651320c2f407973f5132407bcd13240b9e750d51324075198e24067ad132406a1e5130840788da1e51324008a1e76d51324008b85fc134075fc1308407e95fc32407acd5132407517dd2406a833d51240733d512184078933d51240733d5108240733d517240733d5c9108407a851c8240751c8218407b851c84068951c8240751c80840651c808240751c87240715e51c824075117dc824076ae51c8206519bc8206519bc82407e95c82406548c824065d1dc8240688d51c8240776d51c82407bcd1c82406651c82407c1e1c82406f6d1c82406513c82184008513c80840751317d24075139b2065139b24075483c82407f6d1324065c91c808407d85132b2400851e5132407a851e51324008a8d851321800879d851324008d8512184ca0082ad85324072ad853218400851f3d32184008513242ed0751321842ed008d851324b400841e51324078941e5132400859d85132400889d851308400868d813240768d81308240085132a3d407513082a3d4008d8513708400838d85132400881dd851324008,0x513237d18400851324bbd075132184bbd008a811d51308400811d5130818400811de8510840711d5108784076811d1308407513086f3f407a85132d9d40085132d9d18400840e513240740e5132d9d4008513237dd9d400851329b2f407a8513268d07513237d4075130868d4075132bd21840085132bd084075132ca2f407a85132ca2f4008a85132f1d1800810e513240710e5132184008513224e1840082a532f1d4072a532f1d18400851328b2f407a8513257d4008513257d184008eae5132407dae51257d407512f9d40651257df9d4076ed1324066ed13257d407513224e407513757d407385137f1d40085137f1d40f9085c9132b407a85c9132b4008a85c913afd4008a85c94fd324008a85b83f1324008a85c9132180087ee513218400851321846c2f008a8b85c9134008b85c913184008a85c9130840085c91308184008e85c91084075c91087840752d5c93084075c9308]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 1623 2105 [0xeba67df2eba0067cf1e5a5e64a4a1e51e5ad2e1ce61e502ee65de65d5ad5a5a0e652e6d6d60eda7e5a2eda4a4ad7e5a0e5222edaaa4a4ad1e2d03ee21e7a02ee6dde6aa4a4ad1e2d6e2d00ee2d08ee62cef9e6066ef2d266cf40405636f2ccf366af221e4a671f66df2d3e4a11242422e4a8822635f3e25a2cbfd0e5a669f3e5a21e4a0066cf1e22e4a0e27e62caf3e61e2d2aa4a4ad2e4ae25e466bf0aee6d6e604a4ad2d1e2aa99d4e4001e53e23e45ce62c9f03e62c8faa63e4ad50e21e4a0e57e251e24e522668f24e7aaa99d1e2d3e402ee2d06ee62c8fce61e21220e14e24a4a6e120e124e1221e6a650f0463afd3634f3a1bb10d001fe01fe0e0639fbe71221101fe01fe1e06e3d3d1e7901fe00630f9056fe633f602f044501d00660f06dfe632f5f1f00651f0e064ef002c5f1e3620f1e0d1e7ad0e50e050dfefe631f5f0f0e05f1f0624f005f0f002c3fd35e021214e064df7e32c2f330e02c1f40502c0f62ff3a5f7f110265df2443e1a2bff3e1a5f7f00d9e21e1a2265df0644f62ef601f5f6f11bb477fdfe05f5f1062bf9441d1a9b9b6eca62df62af1a1a600f91a1a5f4f111a5edf1a1a884ecadfdfe9b1a1a96a9642f1a9b638f62cf5fff1811a65af1a1a1e25f5f00d2659f2e2440e2be41a1a2bdf5e1a23a3a0e4641f24637fd1a02446cfe629f5fef1d1652f640f2bbf5ecfdc044626fd0628f90441d0,0x5225525baba1e2fb990e20e42efba4fefb09ef99110efb220e122116aaf1e1991e13a3a1e16a8f42e16efe12e6a2d0099220e00e40e5a3fe01e7a0e0d5055113e7a2daf57a3e5022004405e7a1e51e4d03ee404ee7a2e5ce60e06a7f2e06a7f12211e05e706a7f2e0d21213e02d9f7e722e128e15e1a1120e12ce10e1ad18e1ad10e22e1d1dae12d8fbe70e24e122e103e13e6a225cfe22556e4a0e54a4a0e54ad14a0e23e4a0e50e23eba04a1e54a4a69ff69ef2121568ef2d268bf68af2e5636f0e52d7f5680f6d667cf67bf678ffb4a4adde2688f2e2be5a2d6f8e5a5cfe03ee24e4a0e10e22e15cfe22e4a511224e6a14a4ad0e21e12e4a693f11692f68df2ddd21689f24a4a687f6e1635f0e2684f21eba681f5a11fffe67ff1d6ad6a6a67af0e5a677f5a1e6a0e24a4a2e124e14e2d13e216e20e12e5ad14e5a22e1d4a4a2e16e23e52e21e5a2d4f54e5a0e23e4a0e20e4a2e62d3f1e2d004ad24a0e21e4a554a6e60e25e4a691f68cf1e4a0068bf1e21e4a4e254a662d2f22676f3e61e2d7e21e508ee66e53e29e51e2d2e2d4e2aa4a4ad1e2552e2686f12ee6d2e654a4ad2d2e2d2551e2aaaa4a4ad3e20eaa500ee62d1f55e62cefaa604a4ad1e2d2e205ee62d0f8e6503ee21e5d24a4ad2e11e4a1e5d52e27e5d8e7a2e56e7a675f4e7a1e51e2d03ee21e5de62e5ce6aeba67ef5a4e6d004ad14a6e5a0e7a0e200e,0xbee62edfae60e42e10005ee16b7f12e6399d5e86991eab2e1a03ee0ad6a332ecf92e6a6691e0a3ae10e6d11ad16ae10e304e11e04100e14e02ebf0e3d12e308e13e0d16e02eaf00e6a1fb2e9f05011052e8f20e16b0f2e163af1990e13a3a1e16a2f4a2e11e6a4a4a216b4f994a1fb2994ad259956a7f4a02e7f56adf552e6ffbfb4afb2991fbfb269ff2e5f4a4afb129912069ef2e4f0e23e1cccc2e103e12e6a2e2d0e20e1224143e14a4a2e169bf40e143e16b2f3e6a2ae184e28820e12ce12990e126e169bf2e23e46e10e6a6b1f6a6a30e6a80e1d19b6aff2e1638f11992e1d1e169af672f2e11e6a810eca14eca994e16a6f0eca697f5a3e13e6a16a4f696f2e3f2255220200529906a3f4a4ad220e5268af2e2f0e24490e26aaf092e2689f220a0f2e1fd0a0f9910e282e2fbfb3e21efb992efb688f20efb0e209ff09ff1efb9910e20a0e21e41122e16aef21e1991e13a3a1e1687f4a113a3a1e13e6a1e51e2dbe23e7a3e50fee2552e0f6adf2e5caca7a92e7a111e7a57a3e5088006606e7a6acf0933993325d1e23e57e23e52dff5d3930e97a91e23e7ad009be299550e24e14e26e53e7a6e3a01ee404ee7a2e5ce67e3a8e24e52def5939394eba94eba009be23e5ba8baba0ba00eba12eba3e5ba6e7a990deefc1e55e40fee62e5ae61e5ca992e19b99ca0e52eca03ee7a2e5ae7a0e2446e122e11e299caca12,0x6c4f56c6f556c2f52fff1e56c9f0e50eea6c8f1eea40401e53edb2fef5db2d2fdf6c1ffb99122fcf2d25e10e2cccc2e12e1a20e122e16c7f1e6a4a4a10e43e6a80e1d10e9b992e16c0f1e11e6a881120e11e45e11e6a06c4f56c6f3e522fbf5d4e56c3f1ebb04401e51e3c56c3f06c3f1e522faf7e3a1eea40403e52f9f52edb0e56c4fbb6c1f1e06c4f1e5d0ebb00553c3cd1e5d1eea40401e5d1e52f8f52edbd1990e22e12248e12f7f10e8114242242f6f220e4a221e4a223e41a1a2f5fd2e80e08e11e04109e1d12e304a9332e02f4f2e36e10e06e6a2f3f006bcf00d1002f2fd304e11e02f1f04e6a012f0f03e3a3e17e02eff3e304a9336bcf3e06bbf102eef6baf30d115e03e11e06e32ecf31009ee16b8f13e1a0e43e04a4adde46b5f1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 := dS 1707 [0x82840089af813240789e95f8324008e95f830824008b85f8483240085f84832400b08295f8483240085f848324049085f8486932075f84832284008b8c4d5132400889c4d51324008c4d5132400b08c4d5130824008562e132407513ad3f2407513b8e406513b8e2407b850c132400850c132400b082950c132400850c13240490850c1322840088ad513240751b5d2406d6d13240671e5483240751862f32407513bc3f24075483092f24076fe1324061b5e2d32407a81b5e2d3240081ee5132407a81ee51324008a81b5132180085138d321840085132478d07513218478d0081b528d3240752d1b532407681b132407381b513740081b513740f9084a1b537407381b513240081b513240f9084a1b532407a81b5483240081b5483218400821d1b54834071b54837407cb1b52406cb1b54824071b548da2407991b4832407548327f3f407a85170d3247a85170d3240085170d3218475170d32184008895170d3247895170d3240085170d3082475170d3082400821d5170d34075170d374075170d3724008fed5132407fed5170d3240085138d70d32400850d5170d3240085e4d170d3240085132db2f407513218467d7513082467d7513724067d08a85148d32075148d372075138d3240754848d32407548378e240711d5132b407a811d5132b40086be5132407a86be51324008a811d51321800811d532184c2d008,0x5481bada24008cb51da24077aea5483240085483cc240754830bd2407a8991324079913218407b899132407899913240799132400b7991308240721d9913240799137240729991324075a991324079913240497991ba324073c9913240799169324070a99132407ea9913240799132284079916a32407179d3240663d991324070e2f99132407723f99132407a03f99132407623f99132407b8994813240089948132400b0829994813240085a99481324008994813240490899481ba324008ea994813240089948132284008994832402c79950d13240799132da2f40799cb1240699cb132407991da24069913da24076846d132407633f5132407a23f1324065139d3f24075c52f130840751e82f240689b85f81340085f81308400b08595f8132075f8127840768f81324075f817b32076cf81324075f81328a07295f8169207b3d5f813240085f81323a40085f813288075f813]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 1738 1971 [0xe40e4a2e02e49e31e4a0a0a0e44a4a0e03e42e51e06e3f02e7a1e009ee4d12ee3003e24e1990e10e01e6a096cff099be012211e05e3006cdf006d9f96cdf6e1f06cdf06d6f0314f1e06e1f2e021214e06dbf1e0d0e03e3313f330e0d312f112e00e19912e21e6a116d3f0e14e22e1ca13eca6d8f6d7f116d1f92e13eca2e11e6a311f1b011b1b01310fd0cb221e030ff333e0d10e00e1a5fe00111bd0e01d9906cefcb3e030df0e36d0f02e233d12e00e1096cbf099030cf3a0d1e04e1003e12e22e1002e130bf00e6a3e0111e01e22e02e1a3e01aee20e09e16daf12e9a01fe01fe2e12e9a10e0113e22e14a4a12e41e6a111ecad9a0e1992e16caf1e11e7a0a0a3e10e48e11e7a2e06d4f2e06d9f11003e306d9f06cdf006d9f0011006d5fbe030af1e3d6d6f2e0309f7e10e22e6a1223e12e20e15e25e16a6ad1e6a122411e26d3f0d37e05e32202e200115e20e1bcb007e3308f331120e1251bcb5307f0d4e06ccf52251e05e3d06ccf0e0d6ccf0e0306f1250e252244dd35e3a25251e03a3a3e0305f3e31e09911003a3a1e0304f1e30e22e11e21e42e1d1e6a251b990e10d0303f0e06cdf06cbf1e1006cdf1e0d2e3211d4e08e28e6ad1e0d52257e0302f3e3d0e10092e10e06e5301f1e355000e4a0e20e4a7e240e040e01e6d626e1991e14a4a1e6a6c5f299bb5e54ebb04401e51e3c6c4f556c4f6c9f05300f6c2f2,0xe16702f6d1e51e9b03ee7a2e5ae7a3990a1e52e9bd6d1e51e9b9e55e7aca3e199ca16eca1e16a11920e10e24e10e26e6a1e5ca992e16991eab2eca03ee0a2e5dadacaca19a6691e599110e24e14e26e13e6a21e1441e1992e12e2700f22e11e6a1e51e2d22e5de21e502ee62e5ce6337f0efb6fffd0e1334f16fdf6fbf16f1f2e1002e1001e1332f6a12eaa14eaa4a4a12e46e1333f12e6caca6faf2e16f0f994e11a5a5a2e1332f12e6a0e06f8f2eaa6ecf4e43eaa6ffeaa60e46f7f2eaa996ebf3e45eaa6ffeaa2e6402e46f6f3eaa994e43e01e606f5f1e22eaa2e25eaa2432df0101001244104a4a132cf26fef0e06f4f4eaa4a4a6eafbe2444eaa32afaa2e6dd220e12432bf6fcf2d0e26f2f4eaa996e8f6e2444eaa32afaa2e6328f996f9fd0046aaf505afed3fb3a326f10d019325f6f5f0324fd110d30d01e4a323fd3e20e50e00e5223e00a1e09a9a550d2d1014a4a322f3d321f6eff20550320f6edf0531ff1d00aa31efd3121220d0e15221de031df3e399110e3a2e12e4a0403a6e13e7a5e3ace0d002e3a12ee30e3a2e11e3abe041003a3a01ee36e7f22431cf6e6f8100201d2459fe980458fe6e5f6d2e0d300457fe960d01d22104a6fe3d6e4f6d4e1317f17a0224e10446e6a1e55e40fee62e5ae61e5d992e1d992eab1abd103ee7a2e5ae7a2e04e149fe00e7a990e10e01e7a115e012219e0315f3e33e01,0x11d338eca0a7a7a391e1994e19a666e6a0e199dcaca0e92eca0a1eca5caca1e9717f91990e1ca5e171bf1d19ad166e10e6a86a6a80e6aca112eca2e199ca14eca2e17a7a9d2e1d992e1caca171af19a66e1340f12e6a91e6721f716f33ff999a9ad338e9b0a0a661e9a92eca0eab992eabd0ecad2eca59a9a0e0a3e90eab66d3e9b0e96e9b1e9715f96990eab61eab1eca6eab99a9a0a0e6abab2e9b2eab99652e9b4eab7a7a6cacad1eab0ecad99abab1ecabeab97a9ca0e1caca1e1ca991e11e9b6e6a9a9b9bcaca4eab9b9ad991eab6eca97a7a9699d65566ddcacadcad0eca664eca0a1e651e6714f33ef7a67a66d696ca2e9b993e16eab1e6a1e5d1d2e1dabd2eab1abd11e7a50dee7a991e6a1e97a0eda1e7a97a17a97a90e52e90e6acaca19a6693e50e97a7a914e96a334eca0e7a0a0a2e6a90e12e6a1e94e19a664e6a999b9b0e7a964e9d337e9b1e90eca1e9aabab1eca0e7a1e91eab2eca2e7a0e0a1e9fb707fcaca9b810a10a0a10a1dca9b8705f6610a10a0a10a7a56ef9a702f61d10a69956df9a704f6610a9a701f660a9a9a56cf9a9b6dd10a19ad11d0a156bfd661ca67ad61e50a0ad0a1d0ad0a532e7a5533d2e10a994e19a664e13e7a3992e1ca0e14eca1e55e13e7a1e5ca1ca19e56daf2e5d9a704f1eab2eca0e556af3e7a2e5ae7ad9ad1eab7eca56af0e9a0a991eab2eca0e55eab5e7a1e59b19b2,0x4a4a01e4701f65e01e2551e01e44e06e61e02e20e57e9ad9441d99110a0a111e4a0e46e13e7a0a0a551199552e44e544d42e7a55992e591caca19a6690e52e9391e599ca1ca169a69a3e5342f597a0a3391eca727f1eca718f341f99]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 := dS 1707 [0x3ab24008548132c1d40085481321840b089cd51324079cd5481324008e85481240754812784076848132407510a3f32407b854813740083854813240085132cfd407a829548132408295481321840854817b3240086c4813240754813b0d4075481327d4075481328a400854813218449082954816924008c7d5481324008513ac3f2407548132eb47548132eb40085481324dbd751fad324075481fad3240085481323a4008548132880754813288400854813082840085481372840084c51324074c54813240089a48132407548320ad40754835c40654835c2407548372402c0806e54832407d3d532406d3d5483240771d51321807b871d5132400871d5132400b0871d51372072971d5132400871d513240490871d513228400888d71d5132400871d76d5132400894d71d5132400897d71d5132400863d5132407a850d5132400850d5132184008b850d51340750d5130840721d50d51340750d5137407511dd324070ee5132407b850d54813400850d54832402c08a8cb512407cb5121840789cb512407cb51082407cb5172407cb5482402c7cb50d512407cb5481b92400829cb548124008cb54812404908a851da240751da2184078951da240751da08240751da72407518ddda2407513da21840085138dd24075a51da240751bada24075169da24075481a0dda24008548da2402c750d51da24075a5481da24008,0x7a51328840087a51372840087a9a132407513254e4077ae953724008b8513202d400829513202d400851322802d4008e953202d40776d513202d40086513202d07f6e513240794d513202d400897d513202d4008513cc218400821d513cc4075137cc407c5e51324075135bd24070a513cc407513cc28407e953cc240776d513cc24008bcd13cc24076513cc2400894d513cc40766d513cc407ce2f5132407763f51324075130bd218400851d72f3240751690bd2407f1e1324067af1e132407795132402c08a0e513184075135c18407513bdd5c407dbe515c406515c13d4065135c218400851213d4065130820ad40081cd51324071cd5130824008595132402c0868132402c76813082402c0851375c407513708402c082cd51324072cd513724008513bdd2407385132402c08513582402c084a532402c74a5372402c0854832184c2d008a8b8548132408b8548132184085481]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 1839 2134 [0xa34ffae0ad00dd22d04401e0a02e573df225739f05572ff42e5708f51e0a4e511441e0a1e155d1190e592e5342f9574df273ef8341fd001100d01122d89d1d1e1748f7e10e50011340f6a147733ffd32e0d0e09a9a90dd07a7ad122d47733ef39d3e392e390e6a112397114991e6a1e92e393139395e30e6a22104403e50741f01202212134ef002cb00a1f34df22740f73ef0e20e911d0e2d22be1882e12e41e6a1102eaa0e123e1d11e21e1a8fe16a0115e51e4d1d1e12204e14403e134bf1d3119d0e10992e10446e6a24707f0a1f921e1d2110001fe01fe056e001fe12211e05e7001fe1e001fe01fe21210e53e00e534afbe724e12e28e15e1a201fe01fe0e126e16aef5e10e1ad1ae1a442e22e1d01fe01fe0e10e07e1349fde7111e0d22d051e020e7a0e50e9a4421e120e13e57a7a0e24e1226e6a5e210e0d7a706f74705f6612e0d7a10e0704f0e6551e4a2e54a1222e4a0e52eba04a1e54a4a21210045d0f3e5348f5d6d6d42e123e11e4a6e6a24a4a0e122e11e4a0e21e46e10e5ad12e5a42e1d4a4a2e14e46e1347f12e5a4a4a0e45d1faaaa0e4aaaa4a4a5d0f3e49e5346f52e61e04040344f4a4a441e04e40e01e400ee5343f02e65e23e042e0d220e41e4a5006e61e042e02e44e03e6220e044aaaa4a4a03e49e51e64a4a0e0703f61e544d1e4d450e00e7a1e540e142e10e44e10e46e6a0e0702f614144,0x47e10e6728f12e62e9b993e158efca6e173cf1a11733f5a3e10e6a86a6a30e6a213e21e15e25e13119fb74df1b73ef769f2435cf727f80e074cf1b742fdc73bf732f35bf726f00fe1010010992e1d3e10411757f0e11e52e158df113e6a0035af006f8f0106ecf040e07a7a359f725f6490e46f7f3e474bf776ebf1e48a8a737f2e4996359f0e60a0a2e64e2992e15e05e2731f03e10e9a724f12e9a091e01e2585f5e04e22e499000e9a723f711f2e9a6f6f10584f74af3e04358f722f6583f00357f6f5f0aa721f1e9a0aa720f712e0d3225e01e2aa0e02202ee51e9a0e042e0dce20e472ef00d2e9a710f9a4072ef013e04d371ff7091e01e2581f6e24499009970ff9a044226e03e21e46e03e9a0e4580f1004470ef9a113e2471ef62760f04a0e2d1e257ff1e2daaaad4e22e44a4a6d0e671df70df2e626f4f0157ef749f006eaf746faaaa1066356f3353f71cf6d4014a75ff22475bf71bf802057df748f075ef224355f71af72d2d2440e24a226f3f1e257af0e6354f5e6d00746f4e45e20e4a2e6719f6d579f244a70cf60016670bf2d290e26f2f1e2578f1e2747f776e8f4e22e4996353f0e6719f70bf2e63e9112e06e5352f1e3554e3a2e10e3a1e022d0d2e25e173af01730f405e0a351f7e0a70af1e0a0e3a2e155115e2d0e28e15e6a0e1756f5da9fe992e040066709f66003e40e9a5e3a200d0e3a1e02e25e,0xacfe1e912e21eba204fe04febaba118002e12eba06004fe5e14e7a1e6a911939911931122e97a7a1e96a6a20eba2e6a0e90e12e6a0e9112e7a441e6a0e97a7a9111eca1e96a0092e6a4403e6a9111e94e10444e6a077ef2e04abfe377df0d3e41e08e46e52e6376faa6220e00e4990e01eaa6e51e6aa99d09ee472cf04ee6376fae60e41e8c992e8c5e472cf42e9ea1374f5001091e0999e0373f06edb091e09921212e077cf3a3a3e0372f3e322e1770f990e13e077bf2e23e41e176ef14e0371f3e31e09e275afae9a3e00aee204a4adbe269bf2e2d5e2759f06ee6370fce621212551077af36ff04a4adbe269bf2e2773f8e2758f06ee636efce621778f0777f0010436df776f3922772f223a3a0e04fe36cf991e2d00777f4e3a1e25e04fe924774f04fe20e3a1dbb1100d390e199d81eca6b1f5eca0e911e9d981dca9b322e1770f990e18e0d4e21e176ef14e036bf3e3d771f1aaaa76df36af2d7e0369f331551bce05e30aafe0e020e11b550e16e03e42e14e070fe3e3dcd366f105ea1d0450365f93111e0d0e2d1e01e3364f336a9f05d0e50e1363fd01751f0e0362f3fb0fb2361f00221750f1b744f2010124360f72bf80174ffcb74efcbcb02435ff72af80235ef0e3a226f9f0e2befebefe35df991e2d0074ef5e24e3a1ebefe249712fbefe00e3a1e11e00e2ae10e9a729f1ce9a1e40e14a4a0e12e42e10e20e,0x6384f3978af004a789faaaa1786f224020383f78ff2784fd049922990e60e9788f779782f295e23e42e92e4a00789f2d1e20e4a23e4a0e20e4a66382f3e6381f0d781f77ff5756ffbfb380fd0779f00237ffd2e0d30d211d2784f400137ef3d0e91e577ff1e037df1e312e09ba4e36a6a30e51e934eda93109300e32e97e30e596e30e6a221044055eda96a11297114120200137cf20e10e22e121e12e29922e199222e5221e4781f6e171fe10e6a0e1785f780f1e10024e14402e13391b003e1784f104077ff0e54e137af12e6a21e11e40e10e4a2e11e22e6a1e4add0e2dd2d0e4a20e1221e4a550e2baba379f22d1eba922d00dd3e4a04fe]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 := dS 1696 [0x72840085a512281840085a5123a4075a5108284075a517284075122822d40751b0d2840657c228406512288a4075122818404908512784065123a404975108284049751728404973c5123a4073c5108284075122840bc2f7516923a407516908284075169728065122840d4e7a8db532407db53218407db5374065adb52406db52404963cdb52406db5692406a85d1d324075d1d32184075d1d3084065d1d13084072ad9a132407a89a1324079a13240314f79a132184079a130840632d9a132407a851fa3f324008a8516a32180083de513218400851321847c2f0086816a3240738516a324008516a3240f908a8ded51324008ded513218400851572f3240751321c2f407e95132b2400879e9513240082ae95324072ae9532184008e951324b400859e95132400852de953240752de953082400868e913240768e9130824008e9513708400838e951324008e95135824008e95fc37240085132d5d40751372d5d4008595d132180789595d1324008595d130824008a850dd132400850dd13218400850dd13084075a52f1324077ab85132184087a513ab240087ae85124077a512784077a68132407703f51324077ab8513740087a3851324008513a3e24077a295132184087a517b3240087a6c1324077a295169240087ac7d51324008514b3f324077a5132eb477a5132eb400885e51324077a85e513240087a51328807,0x5132ab2f407513264d40751320ed4075132b284075e2d13228400891d513240791d5132184008513210d1840085135828184008dc5122818400851228184ca0082a5132284008b3d32d513240085132abd4072ad51323a400851323a184008bae51324079ae51323a4008513210d3a40085123a7840732d51323a40085093f1323a4008fbd513288074ed513288075132880214f7513210d880720e513288075ead1328807a91328806a8513288075132881807fbd51324074ed5132884008513210d407513210d884008a9132884075130828184008513088806513088840759513284075951308284008513580828400862d51308407e85108284075108782840752d513082840085e4d13082840086813082840751373a407385132840738513728400881d513728400851372840f908513582840751358728400806d517284075115d7284074a51372840085fc13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 1937 2458 [0x8fed728fe9941e727221eaad1eaa61e9d990e7990e799ea7b0f1eea42422d26e8f63cf592fdbdb3a3f3a2f2edbd99d0e2dddd2e4a2424d2d4229975bf27a6f26fcf2d2d63bf22591f225e83a1f88d9e82d7eaa3a0f76d990e7d275e2442eaad672e60039ef07a2f0039df2e5a991e11e1a4e11e6a16fe39cf044004990010039bf7a2f3e0d3e0be43e73e3a9e43e039af3e7046b0f50d31bb1bbbb0399f0551d0e0398f07a7a1e0d04e3d5000e35397f798f10050396f797f176af1106fbf796f107a7a395f05503e51e2551e20e04fe52479cf7a0e19091eca6faf1eca11795f118ecad395f996a86a8ca9b6affdca1818804fe04fe0eaa6aaf394f01179afadfe5005500450392fd7a7a0502044391f0799f76bf19952e2d2be078ef5e0799f2e21e0390f5e30021e0d38ff002e2d0e090e094e338efd076af0012d00441150138dfd3121221212138cf25e1882e12e21e11e6a213e25990e19e038bf3e338af010389f78df1b779f1b1b00e20e14e08e15e9a11440e4a0e121e11e4a8e6a0e9b991e1996e11a5a5a4e6a0e20e11e21e15e22e1339fb388f99772f387f0176ff1b007e1790f1044e1386f12e6a385f03978cf2e0440eba0e978bf7796e42e9099a9a225e06e26e52e9adaa90e043e0d9a9a5e272efcccc72ef99a9acccc2e072df0046e01e29e9a0072df04a4a224a4a0e6d00daaaa4a787f24a5e23e42eba,0x440e27dff20e1a2d22dd222e01e1a3b6f00e1a4000e27e1f12e07def00e71e4a0e2d2e2d1e07e1f024e01e1a3b5f02e1a04a4ad01ee2d9e201ee1a3b4fce1a04a4adbe2d2e2d0e20aee63b3fce60e4a1eaa7ddf2e47dcf447d9faa40eaa4e47c2f3e63b2faa2e606b27d6f7c1f3b1f2fee5c0e4ad0e22e47d8f222e63b0f0e4ad3e42e2d7d6f4cc1e42e5a3aff44d5a0044d1eaa6b1e4d3e41dd221e07c0f443e5a3aefaa0e5a1eaa0e4d000e63d4f4a4a24eba1e4ecec4d44ecec44d0eba22e40d0e45a5a441e07e4ad014a4a000e42e01e41e7441eaa1e27ccfd1e24a4a240e26b4a2e21a3d3f1a1a1e2ecec2d0e4a3e2d4e2ecec22d0e1a1e2d2dddd00de27bff9e20bee1a003eaa6b8e4a24a4aaaaa1e07bef221e1a1eaa004a4a004a4a8e34a0ebb4a4a44a4a1e05e304a1e04a4a001eea07c1f3e04d1e03acfbe31e0dddd221e07c0f4e07bff4e06e3aefe10ee31e01e22e02e1a2e001ee9a3e60e006ee1a002e4daaaa4a4ad9e4dce5a3aaf08ee61e01e4ce306ee62e0de61e06e2d02e2d6e019ee3551e4a4e54ad14a0e23e4a0e52eba04a1e54a4aea7bcf1eea40405e53a9f52edb14a4ad0e21e12e4a1121d2d4224a4a6e163ef22684f225e83a8f88d9e80e2444a4a6e163ef3e2993e15cfe22e15e6a90e7dc7b1f1eaa3a4f79ea0e70edc6eaad970e677971e963dfbaba0e9ea9dbb90e23e4ad224e9770e972e2,0x46f225a7f225e8d8880df9e8ec4a4ad991e2826fecec825f820fec4ecec24481df817f2ecec6fef11645f5a6f2e83cbfec0e83a1fd880cf8ecdbbbb7e9f7dbfecec11ec6fdfbbbb644f5a5fecec1e3c0eea7f9fbbbb0d00d3cdd7f9f81cf815f17aff80bf3c3c820f41a1a3c6fd7f9fdcd81bf814f241d23caf7acf80afdbd822cccc7d4f7cff481af813f812f4643f5a4f83c9f809f2e8dd2211481af11887a7f8dcc0e2dd0e2d00d2d227bbf3e21a3c8f227abf0e1a808f807f2e1a4a4ad0e21e41a1a1e4add1e4ad1e4ddd4d0e2447baf0e45a5a3c7f447aaf1e5a806f5ad217a9f805f1124d212d247a8f804fd890e8dd0e8dd8d7e8f7daf7d3f7cdf11dd1ad1a887b9f81dd642f5a1fd3c6f887a7f8988dd1eaa7fdf7fbf220047e7f7d8f47d5f27ccf7d0f217e7f6bd0e4883c4f3d5f0e843fe43fe1edc7e6f7d7f43fe43fedc16fedcdc640f5a0f1e7c3c3f43fe2e7cea7f2f220e0dd0d1b7f2f7cbf7eef7c6f3c2f200417caf7c5f3c1feadea1120dcbdc407c9f0d7c4f3c0feaeadc7f2fbbdead7e5f7d6fecec110d0d0eaeadd63ff59ffdbdb3bffec0edbd0edb1dbbd7c8f1047c3fd03befd744d0e1001e5a3bdf11e5ad0e2004e6a1e20e0d0e4d2112e2d1e03bcf02e1a02059ef3bbf0e0402020043baf27e5f03b9faa7e2f7e0f2e27e7f0e0baba3b8f447e4f245eba1e2d7e5f2cc0e1a3b7f22d0eba7e3f0e2,0x4d06b83cf4d4d7c7f3e0f17fe083bf0164ef3dff37b2fd221d2243defd22496009d07e3a1eea4010010164cf5abfdbdb3ddf3dcf2edb4a113dbfea0edc85cf224d64a4aaaaaeaea246b3daf0eba3d9f0e4aeaea4a0ebb2e4a1002eba4a113d8feaead224d64a4aaaaa859f243d6f2e4ad0e4a11d220e4800f1e42e63d2f3e6213d1fd4a4a0d224d6111e24d64a0eaadc833f1eaa84bfaa7cea0eaa0edc6eaad7caa2e7c4aaa1e4a64bfbaba84af4a4aea4a83ffbb4a0e23e4ad002eba4a4aaaaa0e4aaa2e28feeb4aeb4a4a41e4a24a221eaad1eaa61ebadbaba0eaa4a4a0eaa4a4aea832f1eea42d04d400d0762f64af5aafdbdb849f848f2edb282ff7eaa847faa6d4a4a0eaaebebaa5e2442eaad6aa2e6282ef0e2764f4eaa4a4a762f6e2444eaa846faa2e6daadaadd1e882df4e861a61a0eaa3e0b792f6761f6daaaadaa1e8649f665a9f66dddd4e81a661ad66d4aaa1e4a648fbaba837f00ea4a2ebbdbb4a0e23e4ad002eba0eaa99aa0e4a2eea82cf1eea42d0d400d06eaf647f5a8f3edb3a3f836f94a2eaa3d0faa7ceaaa22eaa1edc6eaad9aa2e7caababa3cffba9eaeaec04a4aaaaa4a4a0eea11d04d400101dbdb3cef3d7f2edbaaaa4a4a04db3cdfdb835faadaadaa99d0e882bf5e801eeaa3e682cfd282afeaea2407bcf3ccf7b0fd4a4ad0e2decd825f2e4a242481ef2818f4224a4a760f2d2d2811f2810f6,0x5e3a3eea9e03e7f3e70e0d1eea1e0d2e05d4e03e6f0e7dd2e71e4a3ebbeaea4abbd1ebb0e4ad0e4a44a4a004a4a1bad3eba1e4a83ffec4a4a0eec4ad4a4aecec110d2e4a7bdf4a1650f4aecec4a4a7b7fbabad0eba083ef014ad2210437b6fd64a4aea834feaddd64ff5adfdbdb3e5fddbdb0edc1eea0e4a1866f2eea044010011edb4aea866f3e4f09eaea4aaa4a4a839f863f6b3e3fdea43fe82af2865f862f03e2f83df2839f2d03e1f7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 := dS 1723 [0x8e32407895118e32400889516930840085169278407516908278400851328bd4075130828bd400868169324076816930824008516937080738516937200881d516937200851693720f90851693587200851697220d07892951692400829516908240082951697207295124604f07296c169240789c7d51324008c7d513082400851e7e32407c7d51e7e324008bad132406c7dbad132407513ed3f24074ad51308407d13f51324070a5132b40723d0a5131840080a51358184008513282f21840080ae5132184008513218439e008ece5132184008b80a5131840080a513ab4070a51308184008590a513407e80a51084070a510878407680a130840751308b0d407680a1324070a513d8e407380a513407380a513740080a513740f9080a5135840740d0a5174070a51720d407380a513240082ad513a5d24008513a5d2184008513a5d7407fce513240751322c2f407513229e4075593f32406a7d5132184008a7d5137407513382f240712e13240651358e08407f13f513240706d513084075136dd24075ffe130840795e5132407a895e51324008a8ea513218008ea512184ca008513264d1840085132494e07513218494e008ea5128a407ea51218404908a85132eb40085132eb184008b8d5132407b8d5132eb4008513264deb40083c512eb407512eb4049775e5132eb40085e52f132eb4008d2d132406d2d132eb407,0x76d51328a4008651328a079d2f5132407dad5132407dad51328a40087951324049082a5132404908513cdd21840085130828a4008595132404908e85108240490868132404976813082404908513728a075137cdd407513708404908bed5132407bed51372400851373e240738513240490851358240490840d5172404908295128a40751ba32b240087951ba32400851ba24ca0751ba2184ca00851ba324b40085951ba32400851ba27840751ba082784008681ba32407681ba3082400851ba370840083851ba32400851ba358240085132f8e40751372f8e400851ba28a40751ba7240490816d51240601e5132180701e5130824008b7d5132184008b7d51308407b7d5137407b13f5132407e83c510824008683c132407683c13082400851308204e40083c51ba082400851338e0824008c13f5132407513b3e406513b3e24075693f32406586d32406d4d132406516993d240789516993d24008511]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 2168 1704 [0x1d1e1bbbb2211001e123e1cccc2e104e6a1e20e121e11eba114e4899f3e6a81e11a2e1992e1898f1182e11e6a2990e124e15e2d126e10e1ad12e1a80e14eca991e11e5a4e13e6a1120e101e14e1a16fe16fedd16fe16fe404f16feddcdc113e21894f403f0e1b16fe01402f20cb16fe1e103e1401f12e6a011eaea1e1400f774e20e47ebf2244d10e20e13fff15a7e41dc3fef0e16fe2200e4a3fdfd22440d60e4a0023fcf1e40e1bcb7e21a1a3fbf3faf1a2eba3f9f1e4aae22eba7e3a9e47e13f8f12e67e3ade21a1a3f7f3f6f2e1a6e3a00ee205ee7a2e5ae7ab1fe891f020016b890f33e5a3f4f15a23e100116b3e41d0e10023e1beaa2e63f3f16199d5e413ee63f3fae60e22e120e125e10e1a1e122e19e2d912e1a1e22e11eba1e10e3a442e6a4ad110e4a0021e4ce6d1e620e11e4a0e10e41e11e6accccae73ebb11cccc5e02e7d7d779cc1e03f2f876f00889f00876f0503f1fd33e03eea9e03e73f0f7703eff1ecc3e43e0b0fe1e7885f6e40affe0977cccc889f3e04072fe883f30dbbbb8e0877f1ebb5e02e73e9f7d0877f087ff774773e8f877f2e04d03ebf87ef7d81e01e23e087df0e5a0e00e42e70eccd0e07e40e8a3eaf87cf8a0767f0187bf1e9a111e0487af7ad8799d5e84e8a3eca99765f1eab1e85e8add773e9f91e81e8ad9a9a988d77d3e88a8a87cf7d2e8ad1e8a793f766f9ad9add3e8f0e8d8a,0x1a1a119e04a4a1e00e4a0e12e06e6a8bcf1a1a11400e45a8baf14e9b8b9f995a1a8e9b2c2c5a96a97d3fd5a8115a8bbf5a5a21427d2f04d70e4d66011e4004d640e11e46e06e6a5e3ace0dbe009ee70e3a2e11e46e07d1f12e09e47e75e3a0fee007ee71e55e40fee62e5ae61e6c5e40fee62e6cae628b6f223e0991e47eaa1e68b6f01128b5f3e21eaa1e29eaa2e1adaa9898b5f00d1d221eaa8b2faa22aaaa4a4a20e42e27eaa1e68b1f221412aa28b4f61e24eaa2e2aa20e11e6b0e28eaa1e1a8b0f12217cef2aa8b3f0e1a8a6f1a1a110e1a8a3f991a5aceca2c2c1a96a98aff7cdf1ad1811ad1a1a228aef8acf008a5f0e2dd0e28a7f0e2d220e86e2d0e1ad8adf7cbfdc1b1b40d7caf4afa04041b1bd407c9f4a0d7b7c8f04ea04d0d74d2d01eeb1e018e21e5a28a5f0aad1e1a2d005e22e1a2e4d22e4991e41e6aaaa01eaa3e41e8a4494eaa661e7448a2e691a1a0aad712e28a2f8212e24e10e24e11e1aaaaa289ff1a1e6c1a99d1e6c4e8a3eca99768f1eaa1eca5e8a3e6cd1a1a91e8ad9a9a93eaa72eaad1a1a6eaa0e799110e24e14e24126e13e1a20e1224e1992e13e22e6a1e124e10e2444eaad6a6a2e1a21e102e10eba0e10e3a4a4a2e6a40df42189bf116fe89af240cf189df014a4a40bf4140af2102d409f408f88ef891f26b50d3407f4289bf1216fed16fe14e20e16fe406f16fe4e1a89af21405f120,0x9ba2e7330e5a772e61e90e6aaaa991e5a4e60e94e5a2e70e90e5a772e65e74e5a5eaa0e90e5a772e690e72e5a2e93e5a772e65590e03e966774d0ea142af02200401651f429f2e04122006b6b428f8d0f128d4f020017dcf04427f8d3f61d7dbf2001a1a910e28d1f0e5a99199d3e5a0e98e9b1e9d0e91a7dafd5a5a48d0f2aa44992e40048c3f1e47d9f0e48cbf4e42e5a22e1990e15e46b4411443e1426f10e5a1d20e944425f0e40e5a424fd5a1001bde41e5a423f0e4aaaa1b002e11e4113e451442e1422f12e5a7d7f421fd40d7d6f04d0420f96d0e141ff441e91e41e641efaa0e608e401e4abbbb0d641bf0442e00e40e01e43e704a4a041af0e4a110419f1bb4004a4a77417f0e4ad28c6f0e4a11242e22e6418f3e6012e48c7f61a991a8baf1a5a5a8bef118ecad417f91a1a85a5a1ad181881a1a02d184a4a416f8bdfdc415f040440041ea1040d0414fd61e4a1e04a4a1e04a4a9e05e700e2413f3e908c3f42e0443e0412f1e7d8c2f404a411f5e3a200d1e3a1e01e25e8a410fae8ad004ad224ad002eba0e06e4a2e704ad1a1a114a012140ff212120e1222e11eba2e12e21e6ad15e1a40ef0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 := dS 1701 [0x37240efd084ab85134074a51308407513241d4074ab8513740084a38513240084a513240f9084ae7d5324075137241d40085137240a4e0838513274d4008513274d40f908b85fc1374008385fc13240085fc13240f9085fc3274d407acd5137240085137240a9e08eed5172407517dd72407295132b24008295e2d1324008792951324008dc2951218400829512184ca0082a29513240082951324b4008592951324008e82951082400868291324076829130824008295137084008382951324008295135824008513258d4075137258d4008517b32180789517b324008517b30824008517b37207e13f513240751d7e7b324008ec17b3240729517b3218008a8512dd324008512dd32184008512dd30840751d7e32407a86c1324076c13218407896c1324076c130824076c1372407d43f132406ec6c132407296c1321840086c17b324075a79513240085a59513240085a512784075a510827840085a681324075a681308240085a51370840085a38513240085a51358240085a51220d4075a517220d4008513c9d24075137c9d240085a29517240085a29517b240085a296c124072916d51240751308222d40082951222d407513b0d18407513addb0d407513b0d21840085137b0d407513add240751327d184075f4d32184075f4d30824075f4d37240757c321840757c308240757c3724077ae513240751373e28a4008,0x7951358407bb51582407bb51358240085123b406515823b4075135823b400809532406095358240753582d0d40788d513582400876d5135824008651358207aa132406aa13582407aa5132407135821f3f4077fe513240797d5135824008cad5135824008b8513587400838513582473851358240085135824f9751358240f908595137207bb517240751723b4070953724075372d0d407aa13724073806d513240085136dd7240085137240dfd0840d513708400840d385132400881d40d5132400840d513240f90840d513582400840d06d51240751372ddd40085137240b4e085132e9d4075130820d40707d132406ffd51372400851372e9d400851370820d400838513220d400851358220d400807d1372407385115d3240085115d3240f9085115d220d4074de5137240085137240c4e08ced537240753a9d7240738e7d51324008e7d513240f90851a62f372400851]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 2262 1970 [0x6cb2fe6c96977440eba0e9d779494e42e9490e48f4f44d778f2f2e4a8ad8e45a44ef0e5a882e5a4d40e6cd99d4477be45a5a44df6c4e5a1e6c5e5a0fee66cbe6995a5a661e966993e5a4e62e93e5a4e60e98a4449f8f1f6c70e6c3aad0e40e6c773e4be61e0dfe2e6c443f041ea18ddf1eaea07e9f698e8f11bb18dcf41104e28eef01e6442f448e7f110e4a899f222e48e0f226e60e28eff61441494ecad0e98e6f119898f1a1a882e1a8dff0eca8dbfca3e97e8f1ad6185a18daf0d4a441f418ecf18d9f7e6f440f408e2fdc8def8d8f8cdf7e5f04d043ff961ea8cef18d7f3e4a3e00e4000e4a8e1f2e23e60043ef0e142d001b4410cee043df3e71e043cf43bf24d8c2f698e5f8e4f08eaf691e1a3e68e3f4e98e9f4a4a643af1e48e4f2ebad006e4d664e8a21d040017e3f0d439fd70e92e0438f3e7d0d01e2d7091e09921212e07e2f3e0437f3e722e18e2f990e13e07e1f3e28e1f17e0436f3e7212121217e2f0435f22e1d992e1be2d17e0434f3e720e11b440e13e07e1f3e217e0433f3e7091e0993eea9e0432f3e7091e0992121be0431f3e72990e124e15e2d128e10e1ad12e1a22e1d990e105ee0430f3e7091e0992d28d7f2e07e0f5e042ff3e3290e28d9f22d008d7f99227dff2e22e44e04fe42ef0e1add2e1a2d20e0d99d223e07def2e20e47e042df3e344e142cf15a0224e101eaa7e6a10e4aa04d042bf,0xbffb5ffe2fb12e2991e2fbfb90efb02020e1220e176df1e100e15dbf1146af12e6a993e1441e6a2e5eaea10140405576cf4e576cf556dcf555daf55469f54e7afb468f0e01467ffbfb091ef91bf1b01012001466f099191df9cb00465f0e3d02e23391cf0e1917f1101dd010116dffd5464f010991d9463f11462f1001100990e1001fb0e24461fd1915f913f460f221d2001d914f4a45ff01211916f22d2e11e41e30e145ef2001b902111b990e155d45df22e1d1dae145cfbe742e1d4a4a2e16e43e5442e145bf14e5a04d61bb0bbbb28fbf6a04d612e08faf345af908f18f9f6a0220459f907f0e740458f0906f0417fe457f905f1108f8f31e0456f904f121108f7fdb8f6f3c477455f200290ff712e28f5f1a491e5a8a6f9b9b1a1a903f118e9bd455f995a8a8a81e1ad5a181885a5a81a08a5f4454f902f121190cf8f4f8453f901f1b8f3f00fe04400404d0452fd6900f114018f2f6a09902e4d1e40d08ebf44d7e45ad3e5a0e4048a4f451f00d900f4dd46e5bd6ecf0a6f0a6fb2fe8fef989d02001902f0900f044110aa0d5a5a44ef4ddd4eaabe45a5a44df8fdf5a1e12004e10aaaa6e4d6a6a2e5a11e5a8fcfaadaad60e6c770eaa2a2ad7eaa3e644449f0e5b8f1f0a6f1202210240450f20e10e4882e12e41e11e6a41440992e10e44e11e5a6c6c992e6c9d442e4ad442e9791e6c994d48f2f4749a9ad46ebf6c,0xc2e6a96a91e6a942f941f3e17f3f1d1dd1d11d11d2e15bfe16a71ee8b950fbbbb24948f248af943f826fe26fe94df2e17f2f3e1489f16a942f1e6afafa1b94cf1ffe94bf949f947f945f488f941f00fe950f1dd4e1d2e1940f1e6a1dd94af4ad1946f944f487f9babb1dd3e1bb1e16efa0011482f6a122e1d1dae1486fbe70e40e11e4d4a4a12e48e1485f12e5ad2e1d1d3e18aaf17f0f193cf92af0e1484f18e6a24e1d1d0e1de0483f3e3d2e1dd11d94e18a9f17eff193bf929f6e1482f12e6a17eef480f2925f0e12001b9047ff2111b990e17edf93af44147ef02d47df221d447cf04939f936f43fe43fe4a4a400e192bf0400d4990938f9cb04d047bfd7ecec4a0e1d3e13e1a924f10bb441dd4a4a412247afd30eaea14991d9479f0e4a00ea1e42e4ad4a4a7e6d3e61e4a880e4d0e4a0eec0e4d2e4ecec4492ff5a5ad0e5a799d1e4d2e415ee68ae692ef9478f1eaea0011092df4a04a4a18a8f1477f280092cf08a7f44476f8928fdddcddc894f475f00fe927f0440e24eaead104d0474f6a926fd64d4744d99d4477ce40e5a884e5a16fe923f921f473f4a0d01922f920f1e24a4a00d42e241e01e5a0e1472f2111b4a4a2111b990e17ecf04a471f22e1d1d0e19e0470f08e6a22e1d1d0e19e07eaf2e20e41e046ff3e346effb01918f001919f6cef0e12111b9146df2111b990e1091ff046cf22fb2fbfb22fbfb46,0x1ffe6e1b3fe10e6a00e1d94bf3e195df1102e1493f16a6a959f6a6a71e6a7f7f6b6b963f17f7f1963f095cf0492f958f71ea41e6bde407ee62e6bae617f6f949f0e10963f1e195bf1142e1491f16a6a957f6a6a60e6a1ea017f6f1d195af4490f956f61e5d1d2e190ef8edf8ccf8c5f1e51dd16e7a48ff50dee7a947f1d2e17f5f1d1dd1d0e148ef16a6a955f6a6a7a0e6a011945f0e152e17f4f10104140e148df16a6a954f6a6a30e6a2fee8b1e2cdb992e190df998c4f1e2c1dbdb179bf996e1655f15def11e93e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 := dS 1691 [0xa86813240768132184071329c406681329c407d968132407e9e68132407681972f324075ed681324076813082f24078ed6813240768e83f1324071e2f68132407681662f324075e2f68132407a8681308240086813082184008681308400b76859132407681358240789681324078968130840768a7d13240768e81240668e8108240768e813240768e81308240086812784066810827840768132784076813082784008681f7e324076846e1324076852d1324076813234e40768e4d132407130829c407d968130824008e9e6813084075ed681308240088ed68130824008e821d510840721d517840621d5108784076821d1308407513084c04f073be1324063be132d8e40751368e084075b52f130840751d82f24065135dd74075951370807e851708407e851370840085177840651708784075137784075137087840086813708407e851724075172784076813724078938513247893851324008385130824738513082400838515fd32400845e3851324008385137fd24008a5e385132400838547e132400855e3851324008385182e32400850e38513240083851370847385137084008873f513240781db85137400881d3851324781d3851324008513724b075130824f975f2d32406b8513740f9085137084f9751370840f90838513240f908c3d5372407c3d537240f9085f2d3724075f2d37240f9085951358207,0x51393d08407528d130840712e13082407a8e8512407e851218407a8e8510824008e851082184008e85108400b7e859512407e85158240789e851240789e85108407e851082eb4008e85108203d4008e85108b0d407e85951324008e8513582400889e8513084008e8a7d51240751308203d4008a85127840751278184075121c78407a8510827840085108278184008510823a784008510821c784008510878400b7e4e5108784075951278407515827840789512784078951087840751327818400851321c4075ae512784075130821c4008595132784008513582784008e851278407e85108278400851f7e278407bce1308240751762f3082075852f108240751682f082407153f1308240752d51308400b0852de851240752d5127840752d46e5324075e4d1308400b08e85e4d124075e4d12784075e4d3234e407dde510824075198e0824077ad13082407]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 2405 2411 [0xcccc2e105e14bef12e6a226b6b983f1d022983f1932f4bdf2241ec1e6b48eef4800f1e6bdaa971f196bf10e4d44141414eaa2e16e1cfe4bcf6bbe1cfe1d44d3e1983f114a4a11e40e16b8e14bbf16a6a982f11cfe1cfe2e6a88002e40448eef48c6f1eaa8b2f2eaa93ff415eaa4bafaa2e5a1dd446b6b8b1f1d1444b9f981f5a83e1992e11e2c8aff11d1d1931f3e14b8f12e6a22e197efccccae14b4fbe70e414140e13e497df4a4a12e4ae14b3f16e5a82e197ff97cf1196ff93e11a1a1811a5a6e1482f14e6a114b1f16a0e12e6ad114b0feaea1194df4e1dc3e14aff10e6ad2e6a0edc11edc1dc94cf1bdd4aefd00fe0e26fe1b1b7fff16fedcdd4adf979f044acfd492dfdc1bd00fe07fef4abf04977f4aaf0d939f1bdc44a9f976f104a8fd011dcfb4a7f10975f4a6f1d91efdc1b1bdcddd00fe04e18aef0e192cf1e14a2f15e6a96af196af1bd4a1f226fe26fe0dee06fe94a0fea96cf0e18adf11b5fe16a12e6a953fd1149ef994ffea3e19914e7b001ea3e6a3a2e13a4e13a0e1d1e6a6e3a2e11e3a1e51d4a105ee7a2e5ae7a9950f2966f49cf11d0e196af3e18acf11968f0e149bf10e6ad96af99d969f149af1ffe1ffed967f965fb4fe1192d20e0967f9994ef229e0498f9e320dd9951f497f1966f2e1965f993e18abf17faf193df4aae1496f12e6ad11d110495f94df94cf1e17f9f1195ef3e101e15bfe6a1,0x4e15c5c4e10e1a1d1d1a11a2e1ca1ca6e1d1a8d1f1ad111ad1a1a808f3eca0cfe0cfe1a1a995f6a114cef991f6e6a98ef0cfe0cfe11d0e11abe1807f5c5c99df116a6a0e1a90ff1a8d1f1a8bcf111e1a808f4eca895a5ad111a898f9eca994f4cdf1a98ef6a1a5a5a0cfe0cfe1807f199df1185a5a1d1d5a8eff5ad5a11d5a15a198cf0e1982f12e9b19b2e12e9b6c7f116b2f15c5c5a5a993f6a114ccf990f0e5c98df5e6a11d1e1806f5a2e10cfe99df8e16a6a0e5a89985a11d5a981f2e5a8eff5a8c7f5a118b4fde9b992f4cbf5c5c1a1a6a5a5a98df181a1806f1d161a1a5a4e10cfe0cfe4e10e5a1e16d8f6d7f1d112c2c2e1d0ecad5a3e17a6a6a0e1805f79cf2e18996e11a5a5a2e13e6a8998e16b1f4eca8e13e6a0e1804fca4e1d1a11d5a3e10e04fe10e6ad110e6adbdbd111e2c1e2bfe2c2c3e6a803f1d1dd1d4e10e6add6a6a993c9942fe82e10e6a990e180e1d1e6a802fd5a5a991a801f1ad97185a25e11a1a3e10e1a440e21e6bde45e5a2e6bae5a6bbe422e125e198cf13e5a11441e10e5a82e1d10e9b81e1882e188991e3a22e142e1881e11e2c5e85a991a0e2c3eca992e15eca1e83e2c1e81a5a5a91caca0e189e11a5a1183e10e80e25e10e42e10e80e2442e11e2991e12e298bf22e13e6a1e51e2d03ee21e502ee62e5ce60e420eaa22441e26eaa4bffaa8bb4e1986f1984f7e122114b8f6a123e1,0x2990e124e12e21e46e10e6a882e04fed0e10e24e14e21e18e6a1e211411442e16a6a0e42e10e48e6a116d3f22555e19cdf11d1d224980e29e19ccf6a6a70e6a220e41122e1224e10e6a9cbf6a6a60e6a0e20e1d9e120e12ce10e1a999f18e1a1e424a4a0e122e11e4a0e21e46e10e6a998f12e5a1990e1ca5e180ef1d1cad19b6e10e6a86a6a1e04fe2c2c992e2c918811a5a5a91caca2e9191e2c9981815a1a5acaca1ca12c2cb6fe2c96a86a81e2cd0e8b2c4d3f2cdb1db1e12e6a910f8f0f8d2f8c8f1e2c6add6a6adbdb179df1775f1e16e6a65cf15e3f1d0e2bfe93e6a1a5a2e6a2bfe2bfedbdb0e2c4d3f2c5e6a9c4f6a9c0f1e6a991e6a1e94d3f2c91e2c0e02fe19c5f99c1f9199b7f2e90e6a8811a5a5a91caca0e180e11e6a1e1a4e11a5a5a4e6a5a881ad119eca6a6ad0e1a4e6a991e9bd91a4e9d117e9b0e95a81a1a5a11d3e5a2e6ad1a1a0e5a992eca77d92e1a9ca2e9d119d1a1a885eca0e9ca886e1d1a11d5a3e1caca3e6a0e96a6a914e96a119d6a6a884eca2e6a88d6a2c2c6a6add9eca6a6ad3e6a90e1caca0e11e96e11a5a5a2e6a9aaf9a3f399d189b0f2c80e2c9a9f9a2f4cff30e9dd8d88d89a5f99ff88d8199997f9881d0e180bf110e2c84e15a5a1a1e1996f16a6a1e02fe2e2c97ff97cf3e180af1d11ad15a11d11d2e15bfe16a36a6a81e11e94e11a5a5a6e6a82e10e80e180e1d1e6a1e11a,0xd19ecf1181cf411097ef3e1d1102e14e5f16a6ad6a6a71e6a81bf6b6bd22e10e28e15e1a22e14a4a20e104e6a81af10e2d1a9a8f7421d040014e4f9a7f7819f9d3f2cccc0e12ce10e1a9a6f14e1a899f1281cf044774cdf9e7f11bb0e6b081bf1040d04e3fd71eaaa4a01d181128e1d6a6a4e1a9d2f1221d040011819f09d3f4e2f9a4f76b6b1e4a4e6b2e4a12211222eba14a1e6b0e4ad4859f6b6b212121216b6b4e1f6b2ebffe4aaaaa85af2eaa4a4a859f3eaa989faa4e47e64e0faa2e609a3f0ebad149e0f6b20e6b04ddf9a2fbffe4a4a0e29a1f6987f816f149dffaa9d4f20e6b4dcf9a0f60e4ad44d4d229def9dbf2244d440e5a4dbf99ff5a40e141e1baba110e4899f3e6a1d1d1d11986f0e1815f3e1d10e6b2110e6b26b6b7e166114ccfd11d0e1814f97df0e10d3e1d1142e14daf11e6ad6a6a60e6a42e140e121e11e4a8e6a40e14a1e1baba0e10e43e6a200ea42424d9f4aaaaa00ea6e48c9f3eaa3e48e64d8faa2e615ee6b985f129d7faa01e6b816f9d4f44d7f99ef61d984fbb1815f0e6b0e2441a1a4cbfea01814f1242d24d6fd61e2400d24a0e2983f448e21ab7fe7e5ad11211899f6e22e1a1224a99df1a141142e1d47e19d1f22e5a2990e124e13e2d126e10e1a882e1a110e20e12e21e43e17e6a99cf11e04fe2e120e124e18e21e40e10e1a99bf12e1a24a4a0e124e12e21e46e10e6a99af12e5a,0x220e4ad81e4a8b6f9e9f3e45a5a4e9f9abf0e5ad1e5a20e1991e11e4a1e1441e13e6a1990e142e12e4a9e8f11e46e10e6a882e5a00cccc4e0cc12211e05e70cc1e0cccc21213e04e8f9e79aaf74accccd129f2f020014e7f9a9f76b0eccdd2d1e2d220e1a4e6f9a5f0e1a441d4e10028e177114cef]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 := dS 1840 [0x5124d24ca075124d2184ca0080de5132184008a836d5132180087936d5132400836d51358240085d52f13218400851331d2407a82a5132180082a23d513240082a51324c0d0082a30d513240082a51324ca0082a36d5324072a36d53218400851331d2184008513f72f2184008a8513218c2d008513692f21840087951324c2d0085135824c2d008a850c1321800823d50c132400850c1324c0d00830d50c132400850c1324ca00850c324c2d0750c32184c2d0088ad513218400836e5121840751b5d218407513b5d2184008d6d13218407b85e2d132400879b851340779b85131840082ab851324008513ab2180751358ab240087be513ab240085952f13ab240085135dd2184008b85134b4071de51324b400851b72f324b400851d2e324b400851393d2184008513dd32407ccd13240689513dd32400889ccd13240751393d24b4008b8528d134071ae5132c1d40085262f132c1d40082a5132400b085ad513218400891e53218407583d3218407ade583d2406583d53e24065153e2406513082c3e4008795130818400851308184c0d00851308c1d4078b5134068b513084075ad51308407583d308406583d1308407595132180735e595132400860e5951324008d95913240759513082180085951308400b085135808400b087951308407bb51082407510823b407095308240753082d0d407aa13082407513084b407,0xa802e1324075134dd2b2400861e513240751292f240609d132406a861e51324008a8333f512407a851292f2407a809d1324075e2d132afd40085e2d134dd24008a85a83f1324008514fd32b24008a823d513218008513482f21840087951e72f324008795131bd24008a8795132180087923d5134077923d5131840085131bd2184008a8513218c0d008f5e5132184008a851358218008513584c0d0751358184c0d008385135821840859513582180087951358184008bb51218407bb515821840085123b18407515823b18400851323b18400809532184070953582184008532d0d1840753582d0d184008aa13218407aa135821840087930d5132400830d513582400830d517b321800851672f32184008586d321840730d586d32184008514d321840730d514d32184008d4d1321840730dd4d132184008a8dc513218008dc7951324008dc5135824008dc30d512407dc30d5121840085136bd184075136bd2184008513c8e18407513792f21840087951324ca0085135824ca00830d512184ca008a85124d3218008795124d3240085124d35824008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 2554 1802 [0xe9a14faaaa99f8f494e42e91d4200114fefdbd99fbfb1e2fbfb221efb1e913e214fbf0cb211e244faf014f9f0221d2244f8f0120091e0991eea3e04f7f9e3191e51e3a1eea42425e54f6f52edb1e51e2a08fae27e1a3e50aee21e51e2a07f03ee21e57e23e7a2e5ce5a1e51e2a06f03ee21e502ee62e5ce621e3a9f7f9e5f9b6f0abfa05fea14f4feaea1a04feaea4f3f1e91e29fff26fe9fdf26fe22449f6f9e4f11884f2f26fe0e89b5f81e3a2e4a2421e3a2d26fff1e25e84f1fae8dddd2442d22d1e8229fefdd9fcf49f5f9f4f29e3f9e2f4229d0f29cff84f0f89b4f9b3f6e8d9fdf1e41188220e4a225a5a4eff9b2f1e5a22441e20e5a1e3a0e21e12e4a11219f3f29e1f420e3a6e1d22d225e84eef889b1f9e820e10e3a6e11e2993e1d22e15e6a11d1d189af82af113efa2ec0feb6fe9a03f829f166a02f9d7f0828f117a01f9e7f1bb41d0e1827f110e2c3c5bfe4e1d1d1e1996f1d0e3c0e19f2f9e0f9b0fc0fefafa4cffdd9def12d89dddc9dbf2419faf24edf98ea6e14ecf11e6a882e10eea441e6a1120e12ce10e1a9aff18e1a442214a4a0e10e42e10420e49e10e6a9aef12e5a11d0e1962f195ef11553e1823f19f0f19ebf9d9f19d6f0e14ebf11e6a9adf6a6a7a6e6a1120e10e28e12e21e40e10e6a9acf12e04fe1990e1db5e1822f19eff19eaf9d8f19d5f6e1992e2bfe0e6a4e3a2e144e14eaf10e911,0x30f0907f0074a37f0a41f2e0d21212e0864f3e052ff3e721214421864f052ef0a40f2e0d3eeabe052df3e7144006b6b52cfea152bf0440041ea2862f04d052afd60529f00906f0d17fe5b05b528f40d1ea1eaea0d0527fd7aaaadd0e01e41e70aad4a4a526f21525f21440e5524fa2ef0450523fd31ea1eaea0212eaea1522f1a13f111b005e1860f104079ef1e10e52e1661f0e1521f14e7a0520f01a30f0151ff0221a33f251ef905f10d3001660f51df2e040e51e0d1e09fea2cf0551cf1798f10a2bf1d1b02001551bf077ef2e04551af3d01225510d0519fea1518f500550d0450517fd30a29f4a9ba00a2af224516fa25f8101002d24515fa24f804514fa23f66ecf12e0d3004513fa22f600d00e51e24e50e310d751f00512f3d1511f01220a29f2e0d21210e54e0510f7e704a1e54a4a41410045b1f3e550ff5d6d6d1e0404050ef191e599d1d1dabdab3e5342f5921fe21fe33fbd224d8101002dbdb50df1ffedb111ffe1eea0e4afbfb0edbd50cfa1df1eaeafb50bf00efb20d00e1bdeaea5e1b0e289bfea221edb1bb1ffe1ffe24d250afd8221509f21b1b0e24d810e2508f1002507f5e4afbfbdbdb505f1ffe0e912eea11504fa15f01dddb114a4a503f01e4a110502f0a17f024224501f3a16faad49f9f440eaa9903e4beaa2e6500faa6aa99d1e49f8f2e415ee6500fae689a15faa9f9f0aaaa1449945a5a0,0x90e52e90fbfb0221d224d8012e043dd612122104bb11bbbb16b4f50d31bfa2fa10024254ef54df1141dd154cf6ad964f00e11ffe1ffe111ffeea44a74fead54af1a1df12a71f4964f0a17f0ea22a49f405549f3dcbcb2a72f24548f01201ba6df4aa66fa60f9baeaeadca70fdeadbba6ffdeaa6cfa69fa65fa5ff26fe26fea5bfdb10b1fda04f2547f1da6ef1ffea6bfa68fa64fa5ef546fa5af24feeaea1dda05fa6afa67fa63fa5dfa59fc0feeaea53bf1ffea05fea545feaea0a6df2e0d21213e0544f9e71ddd2a62f0543fa58f76b14a1e6b0e4aa48f4838f414141416b6b542f6b2e4efe1ddd40a61fa5cf541fa57f4efe200ea4a48f4a3cf540f1a66f2e5d1dfe11dfe1a54fa47fa3ffa3bf5553ff52e31fe1e51ddd1dfedd53efa56f31fe00a60f2e0d1e021213e053df3e31ddd250d53cfa55f3191e2c99db1db1a53fa46fa3efa3afa36f1a2ff18b8bb6fe2c98b8bdbdb1ddddbdddd53bf353af908f1a51fa4ef6a204d0539fd6900f1ea0eaea11a50fa4df6aa45f44533f0906f0a52fa4ffa4cf0a6f410122538f04a1e54a4a414140403e5537f52ec1fea44f4536f0d00a4bfc1fe04a1e04a4a2d2d1e04a3df5e0535f3e304534f0d0a3df5a4af3791e6c994d4d474ababa35f4a2df6c6cb2fe6c929fe29fe77a43f4533f7d7dd3a41fa40f0532f0d1ea1eaea0865f0dd0531fd71ea42e0d22d1e0d3e7a39fd05,0x6c6c992e6c9a7ff442e4aa7cf442e9bb11bbbb004d66ada21f4e10994e10446e6a1e55e411ee62e5ae61e5a20f992e1911f992eab1ab86bf103ee7a2e5ae7a09741f01a7ef22010001fe01fe056e001fe12211e05e7551e4a2e54a1442e4a0e52eba55992e5919a7df1ab9a7bf]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 := dS 188 [0x45d512b240745d5132b24008512b6d406512b2b6d4075132b2b6d4008e0d132406e0d132b2407a845d512407a845d512b24008a8512b6d407a8512b2b6d4008a8e0d132407a8e0d132b240085128e32b2400802e132406a851ea3f324008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 2511) (nx := stop_x_6) (dH stop_P 2689 230 [0xcccc11200ce10e6aa87f6a6a71e6a86ef6b6ba88f186ef1a88f0a86f714a4a1e6bae44e6b07ee62e6bae61d4a4a114a4a44e6b0a88f8e10e6aa85f6a6a60e6a1d4a4a00e4ad1a84f61e2c3c992e1912f998caf1e2c13c3c17a1f996e1667f15e8f11e93e2c2e6a96a91e6a99113c995e186df1d1dd1d6e1990e3c00cccc4e0cc12211e05e7a83f74acccc26b6b1e4a4e6b2e4a14411442eba0a82f0eba42c2c992e2c913c3c1a81f9a80f919a7af2e9dd3993c01e4abbbb0d71e6c5e40fee62e6cae6140441]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12))))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 1816 = stop_d_7.length := by decide +kernel
def stop_d_8_0 := dS 1553 [0x407a8d851324008d8513218400889d851324008d85130824008d8513724008d8512404973cd8512407d851228407d85c93240751b93240751324060d75104d324075196d32407a872d5132400872d51321840088972d5132400872d513082400872d51372400872de953240772d54832407513db3f2407fc2f5132407513240f04f7713f5132407513bb3f2407613f5132407513582f2407cce5132407a851398240085139821840088951398240085139808240085139872400853d5132407513a0d24075133920651339240751399d24075a5198240751982404973c519824075169982407ea51982407519822840754839824075b132406a85b1d13240085b1d132184008895b1d13240085b1d1308240085b1d137240081b5b1d324075b1dc9324070fd5132407513240cc2f7f33f5132407e6d513240761321806b861324078961324076132400b761308240761372062961324075a613240761324049761ba324070a6132407ea6132407613228407616a32407e961324077a61324076132402c76481324076f8132061b613240711d61324076132f1d4076c9132407d8613240772d61324076139824076b1d13240790d6132407196132407613240f0d71a613240708d613240701d61324076132e5d40785d6132407ac613240751d613240761334d2407bc613240765d613240782d6132407616b3240756d6132407,0x513240114f750c13240771e5132407513092f2407a81b513240081b5132184008891b513240081b513082400821d1b5134071b51374071b5137240081b548324075170d3240751324067d75148d3240751378e2407a811d5132400811d513218400811d513084075132d9d4075132409c2f7513268d4075132bd2407a85132f1d40085132f1d184008f9e5132407513257d4075132ba2f4075137f1d407023f5132407a85c913240085c9132184008b85c913407895c913240085c913084075c91308240085c913724008e95c9324075c94832407f7d51324072d2f5132407513240b9e75e4d132407a1e51324075fc13240733d51240633d5c91240751c82406513c824075c91c82]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1816) (nx := stop_x_7) (dH stop_P 188 6387 [0xe3d0fe6e74e31e2efebcbcd99d1e2efed2efed992e7d7d7399d1e2efed33d3d3d30e7128f9d33bcbc339391e74e311fe11fed2efedd898d52fe9d8ad74ffe9dddd77d5dd33d0ad35911fed91e3d381812e3d3dae705ee31e8de7d0e3d2e32b0e33e80bfe33d2e7d7ce31e73fed73fe1e8d4e82a991e73e0b99d73fe73fe33d34e2a77d9d991e832e81e71e3d0e8d0e80bfe0bfe881e70e8d0e8d51e8d0a1e80bfe881e3d0e3d0e3d0e32b2e30afe0afe8e8d31e804ee70aee3d6e33e87e31e3cfed3cfed899d11e3cfe0bfe0bfed992e7188739913cfe3cfe33d2e131371e9880e30e8330fff0e70e3f71e3d9d9d9d91e82e782fe9dd77511e3590e81e3d30bd0bd1e3d1e0d9e002ee3d8e3d779e3d0e8ad8e3d0e8a81e8aae31e7d72a99d1e7d7d9e7d0e2a99d1e7d01e2a0e7309ee7d0e7d78a2e780e7d3e71e051e71e3d35ad5ad1e3d0e3d0e3d8e380e3d1e7dbe705ee30dee71e0d00b99d1e0d0d9e8ad03ee00e7d8e7d4e74e0d0e8ad0e8a23fe0e0d0e8a83e8ad2e0d0a4e71e3d3d1d11e3dae7556e3d1e32e505ee75e3d0e3d2e32b0e33e0ad0e380e3d2e7d77e31e0d00b99d1e0d00ee0dde3d05ee3d0e0ad0e0a12fe0e0d0e0a85e06e31e0d00bd0bd1e0dce0d0e0ad0e0a2b2e00afe2e080e0ad7e0d6e0ad4e0d0e05e3d08ee31e5d5d9911e5d5d992e010d031e50dee306e355330e50a1e3553355335533554e3,0x52b2e58afe0e5d0e580e5d8a1e5dd3e5dada15cf313df0a0a3311ef3130f6f3030d0f3e5d5d5d530e5ddddd0d0d0d0d353d535351e0d353d5d35389fe51e02b2b3315bf313cf311df310cf350fe3062fe330c3f330e0a0e12fe1e3d381812e3d3d00ee0d4e388e005ee3d0e3d0e3d2e32b2e354e0be31e5d51e8d4e82a02a1e02e0b7e586e5dada15af313bf4e832a2a01e3d0e8d0e8d2e52b2e51e00e8d3e5d80e30e81e3d0e3d0e3d0e32b2e3d38e8d31e810ee03e810ee31e5d5d818d11e5d52a02a1e02e0bdae50e833182f2e5d0e5d2e52b2e5d0e50e3d8a1e5dd3e5dada159f313af0a0a3388132a2a00e50c2f1e3d530e51e3d32ad2ad1e3d1e0d8e0dde0d000aee3d0e3d0e3d2e32b2e3d0e381e8aae31e0d02a12a11e0dbe01e5de00e7158f3139f0a0a332a2a12e73e05500557e05500556e00e30e51e3d32ad2ad1e3d0e3d0e3d0e32b2e3d2e380e3d1e0d8e0d6e0d02ee0ae3d4e3dce31e7d72a12a11e7d07ee01e55e0d0e8ad8e7d0e8a84e00cee72e3dd33d99d1e3dae701ee3157f04ee3bc1e32b2e30a0e3d0e385e7be31e27fed27fed99d1e27fed27fed992e7d7d7399d1e27fed33d3d3d37d1e3128f911fe11fe3311cf9ccfe3986fe0e77ffe770cff30c1f2e3bcbcd27fedd898d53fe97764fe9dd775d1e359bc128f9311fe32b4e30afe5e3dd33d382e3d3d3d99d1e3d3d4e7dce7d4e3d0bee3138f3,0xe2a003e5b2e2adcfe01bff1e5b1b0f04e2a7715ff7140f8a8a772a2a10df0cafe770e6f77000bdf0e05e5bd2a82a82ae2fe2a0c96fe2a52a1e052adddd77d3d74ffe2a1e0d00b99d1e0d0dae01e5f03ee006ee70c00d2e02b2e0dd1e0d84e0d2e0d39e70e05e0cdd3e0cd0c82a1f4f989d2a2a99d1e0cd0c96fe0efe2ad2a001fcf002eb8fe1eff01e4f2a0e0590052a2a9967fe1e0c1aff01e2a184f00173f00e764fe977d2e98a8a772a2a947fe770eaf0e70091e0d00bd0bd1e0d2e0d9e00efe7e0d0e080cee00fee71e1cd1cd818d12e1cd1cd12a02a2e0800e80e01011e1c1aef04e2a7715ef713ff8a8a778812e7001d0bd2ad0bd2a5e1c0e00e852a1e052ad0b1e782fe2a1e0d06e81e0d5e0807ee006ee7d0e0d0e0d2e02b2b2e87e08e71eebdeb88d0e8d85eebdeb3e8d3e8deb1e82a2ad0d2a03eeb813fe3e80e090fe08dfe1eeb1adf0d832e8d852e8183f00172f077d2fe713ef0e8ad832e8d8d2e800f7f7763fe770060fe1e0d081811e0d8e00e800d0e0d8e013fe0bee00dee71e3d32ad2ad1e3dae01cff8e31acf4e3190f0e007ee31e5d2e32b2e3d0e385e0be31e5d5d9911e5d5d992e010d0d03ee51e90a0a3393939300e578fe2e3d2e52b2e5d0e580e500e5d3e5d50e33e52b4e3d4e3d3d382e3d3d2a2a99d1e3d0bee08cfe1cee31e5d5d1d11e5d5d0d2e010d01e5d4e51abf0e51a4f5e5171f0e01e,0xfe98fe206f200fdddd1faf1f0fe1fee0fe1dafdefe1c9fdafedddd8afed1a7f1a0fd4fe194f188f17df17bf16ef169f168f163f14ff14ef0ebc163f0ebc127f120f115f66fe105f85fe81fe0e9fc5fe0d3f7bfe61fe1e1bd1b24ff8e8230f1b882a0b2a0b1e1b95fe0e80e2addfe2a1c2f1e1b1b4f1b1e8193f2e2a167f162f88fe143f4e810ff80b2a2a0b7efe2a2a37fefa88d1b82e1b4e800e8d0e850e830e8d0e830e81e7bd7bd1e89afe11e7b22ff1e7fe991fff1e7b1881dffe9911e7b1b3f2e1187f117af11e90e8188965fe946fe9197afe90e8d7bd6e7bfa9afe10d1f4f9dd0951393159d9393953fe9814fe85ecbd83ecbdcb4e83bfe5e8d2e802a2a990b0ecb2e0bd832e8d852a2a998efe1ecb1b2fcb5e2a32e8d2e94e80b2a2a90dbf2a2a91efadfa889afe1d882efa22effa22df10e85efa228ffad114fed1e6fe97fe204f1fef1efa1f8f1868fe81e2fe1dd0ddddd0193fe11c5f11efa1b1f1119ff88192f131513151186f1179f1166f161fd1fe142f0e8111ff8810ef131dddddd3d52fe1103f84fe80fe0e8f10d2f0c9f1d8d8dddddddd0e2be5fe210f203fe3fe1f7f1f6f81e6f894fedddd92fe91fedbfed9fe1a6f1a5f8195f8191fdddd89fed185f17cf178f16df165f160f148f141f126f125f8cdfe80bfe0e80e0bfe102f83fec9fe0e7f7dfe0d1f79fe77fe1e5bd5b2ad2ad1e5bd5b20ff0096f,0xe3d3e31e22a4fde028efbe0f6fe14ee0a175f3be0a16ff9e3d3d1e2d4e23a0e2d0e21e3d08ee26bfe6e2286f01ee0ace5a174f04ee0a1e09e2d00ee2285fde9a2e07e9a3e69e0d4e2dbe9a002e4db8feb8fe4a4ad02ee4d5e4d09ee4284f09ee6173fce61e39e4d0e3de4f5fe04ee300ee62e05e42b05ee61e3be2d332b2bce2d0e0ce2282f21ee31e06e2d6e0d09e2281fde9a2e07e8a275f7e9ad0e03e200ee9a04a4ad2d6e2dd3e2d2e2d2e2d6e2dd4e2dce2280f0bee6172f3e6d9e6274f4e634a4ad24a4ad233d33a6e0add3e0ad44d0d4a4ad0e0d22d0d22551e01e5d2250ad0a8a8ad05d4005e0a171f7e0a273f7e0ad1e0a3d3d2d2d233d4041e022d0d221e0ad04ee0a16ffae0a0e09efe051e026af992e0266fbbbb1e07e79efe12218e044944d4e739efe2e0d21211e00e53e051e0269f3a3a2e04d1e04d1e0265feaea4e016ef7e720e14e4991e13e22e12e1a4e18e23e44e1a1120e124e12e24e49dfe8e43a3a2e1264f22882e40e20e42e22e10e1ad16e1a22e1d1d0e18e0ae4042e0effe22882e40e00e47e016df7e71e01e22e0be405ee1a3e013ee21e51e2d14ee407ee285e7a2e500ee1a0d0d14ee4ce616cfde8ad60e05e40aee61e02e4d2e3ade431ee616bfae8a1e017ee408ee7440044004e40aee60d0d1e2d2e2d217ee616afbe1a4422440e20e01e409ee60e2b254f250febfee9fedddd228fd99,0xee644ae084e2d17ee28a004e3a0bee9a2e0ae9a1e55e40fee62e52e66e9a4e58e429ef3e4d2e60a2e61e06e25500551e010ee21e50cee9a2e004ee9a1e006ee406ee7a2e02e66e044001e54e400ee61e01e22e04400445e00fee2d0cee9a2e004ee9a1e51e2d01ee21e502ee63e5ae244225e53e46bfebe6334e4a2b0e32aef0e3bbbb2a8f4a4a0e02e4a5e011fe1e327af4e34ad224ad4a4a3e33a0e4a44a4a1e0d34a7e34a1e34a4a2d2fefe33a3a6cfe32b0e32adf2e3dd1e32a9fd33eaea2a7f029ff3e04d0e0296f0e0f8fe9e017bf3e3bc1e3f2fe1e3224e4a7b7b222b4f2acf2e20e4a222e4a3e25a17af81e5a278f3e5ad334a24ad4a4a3e23a4a4a0e22e4d24a0e33eba24a0e26dfe22d33fefe4a4a23a3a2bbf2fafa222b3f2abf2280e2fbfe2e2dd1e22a5f122440e2292f2e25e4a0fe9e25a179f0e5add2e5a81e5a277f1e5a2d20e3d4a4ad220e32bff3a2fe32b0e32aaf2e3883e2dd1e32a4f100443e2291f2e25e4f7fe0e3ddae0178f3e381e3276f1e31e3a22e3a233d41e3a1e022299f0290f220a0a2e3a04ee0a177fde0ad3a0e30e3ad3a0e20e3a000e40e3a0a3a00ee0a34a4ad224a22d233d0e3d4a1e32a9fdd4a1e22a5fd442a3f029df44a4a29cf0e0fafe03e42a3f0029efd440011ee0a176f06ee0a2d2d3d3d322d40422298f028ff22e01e0a288f08ee0ad6e0a33d0e3d32d2d22e3d0e33a0,0xe1add4e1a2faf2f9f222e9f3a222e5f1122e0f22880e22def11e2dd4e22e1a2d20e0dddd220e0443e2307f2e20e40e01e27e0185f5e32f8f02e8f2e02dff22880e2a4fe11e0dd2e04e3002e4daaaa01fe0d10ee4ce6184f9e62f0f05ee41e004ee402ee32f7f6e000ee42e03e400ee60d0d2d6e2dd3e2d2e2d00ee2d22ce1a183f3e8adbe62e7f222e4f6e2be60d0d1e2d4e22e409ee2d227e1a182fce0a2eff08ee20dd0dd2dd2dd200d1e8a2f0f0e8ad9e8add1e02e3fddd1e22defd4e8ad0e8abe0ad0a8a8a05ee0a181fae0add9e0a1e02e3ad2e3ad3a22e3ad2e3ad3a200d04ee8ad221bee0a180fae0a1e02d2d00ee0d1e03a0e0d3e01e2a4fe5e013ee3d3fe06ee30d0d1e2d2e2d02ee23a0e2d0e21e0d21e8a7e211ee0a17ef06ee0a001e4a3e01e4a2e0bbbb50e01eba1e54a1222e4a0e50e03eba0e53e00e504a1e04a4a21212e057e017df02e03cf03a3a53e00e50e00e500eaea52e0335222e4a2e10e4a1e15e43e5a3e12e4a5112e24e5a3e20e424a4a0e124e12e23e414e22e10e5ad12e5a23a3a3e180e22d7f1e20e40e22e44e6a22e1d4a4a0e18e03e58e017cf02e5a04040e22b2b3e0882e20e40e02e44e6a1e05e2de62e06e0a505ee48e000ee61e524a4a2e10e4a1e03e27e508e7a2e502ee7a3a6e52d8f2e50a3e58a7e7a1e05e244e05e226ee9a2e004ee9a1e504ee406ee7a2e52e66e9a4e55e40,0xe142420e53e25e50e20e5d28e53a6e50a3e533af32df4e585e7a2e504ee7a5d5d16ee27a7ad7add7a5518ffd5e24e7ad20e50aee2d20e7a0e26e3a2e11e3a0e52e23a04ee7a2e5ae7a27e5d558a8a1e5d4ce7a1e52e2d2e3a4e20a224e3a10ee28224e3aae27a7a2e2d2e3ad7a5518ef99e21e52122e142420e52e25e56e27e5d558a8a1e5d48e7a2e5ce7ad0e7a0a2e7a1e51e2d03ee203ee57a7ad3d3e55e22e52255225500ee28e50e30e21e5d212d2e140401e53e2d02ee5d0e53a3e50e08a8a1e5d4de7a89fe505ee7a0d0d2d2d200d0502e51e25e8a18cf0cee8a1e51e2d3e21e5ae255227e5226e7a2e5de7a02ee26bfe4e25d5dd2d2dd255d2d2d2d55dd1e2d252d2e51e2301f0e2d66d6dd65518bfd1e5ad0e6d2e604a4ad1e2d4e23a0e2d0e22b2b1e2dd8e42244220e40e501ee2dde280e2301f01ee618af2e60a4e6dce61e51e2d03ee21e502ee255227e51e28a26e7a3e56e2ae7a0e05afe01fe01fe0e030df0304f04e3300f2fff00e3a3e02e2fbbbb007e35afed22314f04401fe1e08e33a03ad0d1e05afe2e0d2d2312f0a5fe3e04d0e030cf0dd3e0303f3e0188f5e32fef2fdf002ebf3a3e02e3fd1e0dd1e02e1feaea004e30e259fe2444e20e1a187f1a1a2fcf2fbf20e3a222e6f115e24e1ad00314f259fe0e26e44e1a3a21d2d1e259fe0e249fe22d00312f2d2440e2308f2e24e4302f5e20e1a186f,0x3a3a38cf3e0553e00ebb7e3adfed0d3e03a03a1ebb1e05e30adfe2e0d03a3a38bf4e0dd1e0384fd0e03eea6e0dd4e00eea0e0d4fe7e31e3a7e841e3a1e02e209ee0a198fde0ad10e00e3a5e8220e40e3ade0a0d0d0e2d11e0384f17e8383f6e8442442e0448ad22dd443e201ee0a3e8be0a197f0e3dd03ee0a3e03a0e0d003ee806ee012ee3196f06ee35e0d4e0d1d10e25504ee00dee3195f02ee31e01e2de009ee62e0be9a4422443e05e405ee60e571feacfe376f36bf55bbbb0304f5365f3a3a2e50034df055347f4a3e50e75fe1e571fed1d0e2d124420e50e2d1e5223a22d0e51e75fe071fe2e5dabfe375f2121424236af3e5eaea0303f5364f3a3a2e52d1e52d1e500a8fe055346f332f3e5194f54e74fe3503ffd03ffd9e2aafe9e23a5e2352f2e2345f1e28e8193fce819fe09ee20e1216e20e3a5e134bf0e2344f23e12e82e119fe111e25111e255113e253e6a1d1d0e21e1424241124d2d42369f21270fe2e122d1d211302f0e29dfe0e23a13a221355f0e1351f1223a10ad211348f22d7f2343fa7fe32bf220e85e19fe192f19fe19fed00ee19fe1221122e124e14e23e4111e80e2516e211223e12e23a3a1e251134af0e2342f23e12e8d16e822e1d1d2e16e21e11e55e25250e22b2b0e55e00e21e5349f0e2341f23e5191f56e80d0d1e2d01ee23a5e2a9fe5e233bf1e25e0a190fbe0a550aee21e5d212d2,0x22511e235df14e24e6ade03cff7e202ee33c0f6e002ee2002ee21e0d1d12202ee03cef3e0d8e07e31a6fce33bff00ee02b2bde0212122e1d1d0e1ae0113e0d16e01a5f7e33bef23b5f23b3f002b2b0e05e52b2b4e24e30d0d2121d0e1d14241e05e22e10e211d2d25d4225e0a1a4f7e0ad4e0a3a0a0a3b1f2e0a52e0a3b0f22d5e0a0dd0dd2dd2ddd200dd42242e05e2dd1e03b2fd358fd1e25d221e42215ee0a1a3f04ee0a1e02e3ad2e3ad3a22e3a35df2e3ad3a200d42e3a22e3a2e02e20e0a3e3a1e0a2e3a0eee0a1a2fae0a0d1e021211e0d00ee03a0e0d3e0220e5ae0d0fee31a1f06ee31e01e22e04422445e0ae22e401ee2d7e0a05ee62e006ee0a0e5aefebb3a6fbb2e53a0f3a3a539af552b2b0e50e04a4a0e50ebafe1e5aefed1d2ebb24421e51ebafe0e53a53ad5d0e50aefe2e5dea3a5f1eea42421e52d55ea2e51a0f52eb9fe39ff3a3a2e5399fd1e5dd1e50e05397f0e5b9fe3351d1d0e21e1424241124d2d422122e12112111e25e819ff88dce83a88398f2e8d2e8396f2219fe5e85d5d0e2dd1e5399fd01ee8424245524422444e25523e5225522552e82e25e819ef04ee81e52e3ad2e3a0e83e3a1e82e3a2e842e3a23e4a553e22e3a52e3a3e55e2de8d6feae80d3e53a0e5d54e8dce842421e52242e53e20bee56e819cf505ee804a4ad1e2d3e42244220e40e0ae22e44e218ee6d5fe06ee80e0adfe0,0x55ce08022e0d0d2e3a0eee02b004e3a1bee31e5d1d2e1d0d2e010d09e52e02e5d0e520e58a8a1e5d4de7a8afe5de7ad0e7a0a2e7a1e0212107ee0d07ee31a8fce3d0e03a8e054e002ee31e07e43a0e0d5e00a0a6e40e0445e0ce4d14ee30a4e3dae30e03def0e03d1fbb4e03c8f3c7f00e3a003b4f002b2b0e051e07e33def12211e0d0d9e33a03ad0d1e03def2e0d0021212e03d0f1e0ea4e01a7f3e33c6f3c5f003b7f3a3e03b2fd1e0dd1e051e04e322e1212e20e13c4f3c3f20e3a2e14e24e84e11e2d11224e6a0e2511358f110e21120e124e12e23e43e1d13e20e10e8d12e83c2f3c1f223b6f3a3e119fe]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 := dS 1640 [0x5132407a8e951324008e9513218400889e951324008e95130824008e9513724008595d13240750dd132407513eb3f24077a51321840087ab8513240087a51308240087a21d513240087a5137240087a29513240087a51ba3240087a3c513240087a51693240087a0a513240087aea513240087a51322840087a516a3240087ae9532407513202d407513cc24077a513cc240087a51320e3f40087a515b3f3240085130bd24077a5130bd2400851320ad407513218402c08a0e5134065135c4065135c2407513082402c0851372402c0806e5132407a85481324008548132184008b85481324008895481324008548132400b0854813082400821d5481324008548137240082954813240085a54813240085481324049085481ba3240083c54813240085481693240080a5481324008ea548132400854813228400854816a32400854832402c771d513240750d513240750d5481324008548132da2f4008cb512406cb54812407cb548132400851da2406513da24075481da240754813da240087a548324079913240699481324078946d5132400846d513082400846d5483240751c93f32407513240014f75c52f132407513cb3f2407b85f81324008895f813240085f8132400b085f8130824008295f813240085f81324049085f816932070a5f813240085f8132284008e95f8324075f84832407c4d51324073d2f5132407,0x30d51324075108e324075583f1324078951693240085169308240085169372072951692407c7d5132407513240d4e74ad5132407913f5132407a80a513240080a5132184008b80a513407890a513240080a513084070a513082400821d0a5134070a51374070a513724008513a5d2407e4e5132407513240ac2f7a7d513240751358e240706d51324075ffe132407a8ea51324008ea5132184008ea51240497ea3c5124075132eb407513240dbd75132f3e4075c83f132407a85132284008513228184008b3d513240751323a4075132880651328840751308284075137284075a5122840751228404973c512284075169228407db5324065d1d324065d1d1324079a132406a8516a324008516a3218400889516a324008516a30824008516a3724008ded5132407513240dc2f74cd513240755d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1816) (nx := stop_x_7) (dH stop_P 1010 6068 [0x50e20e5000e40e50dee0a2e58e0ad59e0a00ce522e5d1e3a2e142e501e3a1e02e20a5e50e0a3e508ee0a2e5ae0a1e51e2d22e5be21e5de255227e51e28a2e2d2e29e0a2e504ee0a1e06e400555e05e204ee01e50aee0a2e004ee0a40df0e21b1b2e23fdf21b1e23f7f3a3a3eff4e2352f2046f1e21e1b1b4f1b4e76fe110e1b7e20e51e2001e276fe332d0e1223fff2e13f6f3a3a4e12442e11b3f12e6a24e104405110011551101101153e6a111ecb1e240cf4e201e250e23fcf20ecb0203e2525b1fe3a3ab0fe7e2cbcb3ebbfe1b2fcbbbfe898911d0e122d11002e1221401f4010d1403fef8e13f4f3a3a1e180e1351f110115110115112442e11b1f11e6ad6a6a34e6a02e4405f0e03fbf2e03a3aaffe3e45e01b0f04e600daaaa0e08e455aaaa2e01e4d66330e64e0daaaa4e4002e42e050e43faf6e03e450eaa3a3a72fe3e48a00442e03e61aff02e61e2d09ee23f9f06ee02e2ae00a3e00aee9a20e14e212e04a4a4e15e01aef02e624240e22e08e22e05e62d2d2e0d022d2e0448e23f8f6e052eaa4a4a3ebf2e03e25aaaa4e2444e01adf0631e6d5e61e02d2d02ee03a8e0a9fe0e0ae31acfde35506ee01e5d1d2e1d0d01e5d010d0007ee53a3e53e7f5e53e4f3e52bae7a1abf505ee7a3e0ddddde00aee31aaf8e32e7a7e0d0e025e002ee34e3a2e10e3a2e0104a03a04ee7a2e56e7a2e32e5d0e520e500e54be7a,0xe10e5452f255441f43e50e7a419f5fcfc0e7a0a3a3a4e1044110a111e523e6a03a3a2e120e12e20e120e50a21e50e2552e22e5358f0e13e50e20e43e54e7a418f7a7a80e7a0d0d2d2d200d0502e53cdf0e2366f25e8ad7fe0eee8a1e521215e5d5e53ccf1e5227e5d50e27e7a2e5ae7a417f0e7a8a2e7ad0b2fe1e02e20e59ffe009c9c43ef2e7ad0d1e02e2552e02e59ffe6e00e21e543ef05e54e7a416f52e9a0a3a3a1e02e22e50a0a0e0442e9a5d5d4d4d455d4446f4fcfe455d2e4542e55e45e9c1b9fae9c04a4ad5e40e00e40a0e41e0d8e4d0e4d0e41e5d5e417ee61b8f08ee61e54142e14440f4d1e51e41e5d5e53cbf5e5f4fe0e47e5d50e40e58a43ef6e7a2e500ee7a415f50e9c2e7a03a3a0a1e52e4d4d1e54e44a4a0e542e50a43e5f4fe1e42e51e40e0d08e58e6414f52e64e3a2e11e3a1e51d4a10a03ee7a2e5ce7a0a5e5d5e5d550a6e7a5d5dddddd55dddddd55ddddd0a50a2e50a50a50a50a50afe0afe0a0ad7a558bfed7ad7ad7ad7ad1e7a1e5d1d2e1dddd1e51dd11e5d5e53caf5e5f3fe550a7e5d0e5d0e5dd1e5dd8e7a2e5ce7a1e0a20e125e13a3a218e20e048f224e11e25112e2048f3310e25115110e21120e124e12e23e4ae10e047fd1047f313113a3a21140ff22880e2511e2515e20e18821e52122e14041e03e201ee51e0a2e56e0a553e0a5e54e0a2e55e0a3e52122e14041e03e27e5d,0xe4d660a0a0e623a3a3e23a1e01e2285f5e05e2446f2440f23a3a000e9a431f41ff2e9a42e0d0e2d2e25220a0a0e2442e9a0e044d3ad5e40e3a1e41e3a1e43a0e43faf1e4284f442e2469f0072fe1e48a8ab2fe2e43a3a4e667fe0e6430f41ef2e60e23a3a0e041e05e23a1e02e25220a6e05e2445f243ff23e40a20a0e23a3a006e9a42ff41df2e9a4002e4551e01e4f5fe5e01e40e00e43e50e642ef52e603a3a425e40a003e50e40e05e622d1e00e2d3a3a002e21e51e23f9f02e2282f22e50a6e05e2444f250e21e5d25e54e9a42df52e9a20e12e24a4a0e12e22e14e20e43e10e642cf12e62244222e13e40a0e251e20e40e25e60443e243df1e01e2281f5e04e23e443df002e9a42bf41cf2e9add00d3a2e02e25000a0a000e51e0dd5e9a23a3ad25522dd22d2d0e2445e24a0e23f8f0a1e253e2280f1e2468f003ebfd2d3e25254e22e44a4a68dfe0a1e6d4e642af41bf2e62e43a3a1e01e20e11e02e25000a6e04e21e41e03e403e14e9a429f12e9a4e3ad7e3ad0ad2e3a200dd5e3a1e02e2d0ad1e0a1e5459f225453f05442f40be0a8cfe7e0a41af1e0a1e5d5d1d11e5d5d0d2e010d000ee57a7ad3d2e533d310d303e53a50e03e520e545bf0e540e508e50a0a1e58bfed0e5d5dd212d1d0e1d142424553e2523e152252e25efcd8feaefc0a3baf811e2d11e5d10e5221e422551e2555efcd2e1d1e12e527ff23e5,0x2ee0a2e000ee9a0e3a443e05e405ee6553a3a49bf3a48df3a03a3a0e53d1f54a4a02e5462fbbbb5458f05544ef4a3e50e5dfe43af51e5dfe1e53a1221244250e3a1e50e05dfe333a03a1e53a3a49af497f21215bfe486f424003a3a4e50ad553d0f55f8fe0046ef552b2b0e53e02b2b1e5461feaea5457f05544df448f3e5dafe55e4bfe439f54bfebc535dd3a1e2490f2e23a0e23fdf22aafe3e246df1b1b3eff460f245af5e22e43a3a0e32fe1c2f2e32fe438f422f2e32fe11d004e25220a0a220e51e20a0a1e232fe3323a0e10e43a3a2e14a4a26e1456f21144cf43e10e6a437f6a6a80e6a24e1244110a0e10e3a23e6a0e122d3ad220e3a4e20a1e250e23a0e23fcf1e2d2d2246cfcbcbb0fe4e22e43a3a4e36fe8efe0e36fe436f421f0e36fe8923a3a0e124e144147af4d12d14223a3a2e170fe0e15110a1e1a0fe22e145ff11880e13e20a11511455f21144bf43e10e6ad6a6a0a3e6a435f6a6a80e6a2112e25520e53cff4e22e545ef115e20e43e50e04bf434f504bf853113a3a254e20e50a0a220e51e2d5220e1332d2e1d3a3a2e1221479f4240e1472f0e53cef1e10a14e5f7fe2246bf552b2b0e545df11880e145bf11e5d11e5454f25544af43e5d9fe55e6a433f6a6a80e6add443a1e4485f23a0e43fbf3e446af00affe1e48a8a450f2e43a3a0e61bff2e6432f420f2e622d004e45440a0a0e43e20a0a1,0xa2e43a3a1e03e26e10e9a4e08e23e425e6a5e3a200d0e3a1e02e25e0a1cff6e0a504ee0a4cdf2e3a4c0f3e3a0e43a3a3e0a470f0a3a3a03a3e51e3a2b1e5d3a3a2e122e54c3f5d3a3a2e042e50010d0d09ee57a7a3a3ad2e58ffe5d332e5ddadad310d301e353a3ad21e3a1d0e1d1221e3a81d11e5d10e543a3a24552d22d1e4224422d23a3a43cf3e152250e25522550e27a7a3a3add7a551cdfd1d22d17a7ad6a7a7ad6a6a4421e7a3a3a550e3a2e12e4a2423a8e53e7a23e50e10e51e244243cf3e7a0e3a2e13a3a556e28e53e7a22e535df0e13e50e24e7a3a3a0e01e4a1e05e28e52e7a4e00e21e51e2444e7a03a3ad7e43a3a0e20e41e0d7e43a5e4dbe443bf0eee61ccf2e60a4e6dae61e3a1e51e43a3a552e48e52e7ad2e62e51e41e23e543bf3e7a03a3e01e3a2b01e23a3a4abf1e022e04a1f0aee0475f0fee31caf06ee3552e03a3a3e53a3a4b2f0ea004b1f04adf2d2b5fe7e00e3a8e31c9f3e303a3ad43a3a2e003ee0a1c8f0cee803a3ad23a3a370f200d43a3a1e022d2d221e0a474f04ee0a1c7fae0a03a3ad221e3a370f0e21e04a5f0e21e3a80e21e04a1f05ee28a0e2d6e2473f10ee0a1c6f08ee0a0e122d81e2370f0e23a0e24a4fd2d22d00b5fe3a3a6e24e40e3a4e22e3dfe1c5f0e3dfedd0e3dfe39551e081e2d0e2d20e0d2d3e2d21d3a3ad2201ee0472f1e2dd8e3dbfe3e31e06e20e3ade0471f,0xdd4e238fe93fe0e38fedd4e38fe114eef1124ebf22880e2511e2887e238fe8822d20e0d3a3ad227e04d1f3e06e2a9fed2e092fe5e351e02200e20e04eaf11e2dd4e24e31e0d02d2d216ee03a00e53e01e24eaf5e001ee31d6f06ee30d0d1e2d14ee280e250e21e0d9e2de0a1d5f04ee0a1e06e422447e07e48e214ee62e004ee0a03a1e53a3a4e9f3a21214e0f3a42423a6e5defe52e053f02e50e04c7feaea5054b8f0e5053f3353ad3a1e24e3f3e23a3a220ebcfeddfe9911d008e20ebcfe0e24d0f1b1b3a2e20e3a2e23abcfe883a4aaf23a23a3a0e124e1440e4ad12d1423a8e10e6ad6a6a0a0e6a23e180e10e3a1e2444e6a2113e25e13a3a258e20e051f222e54c6f115e20e5051f335221e5d21e5d2e1d3a3a2e1221b6fe42424d1f6e50a2e191fe52e6a22e54c5f11880e14c3f11e5d11e52444e6a3ad442e4a4ddf442ebadcfe1ebad008e4d660a0a2e64cff003a6e42eba1e21e4a0e041e06e23a3a3e02e9a4e05e20e422eba4003e44e51e4a22e42e50a0a4e63e01e40e00e41e54e62e01e522d1e00e2d3a3a005e2ae50e9a4e05e24b6f250e21e5d23e51e9a20e12e22e10e20e3a4e19e62e14c2f115e20e14e63e20e42445e243df1e09a9add20e3a2e0227e9a4e04e23e443df4e9a525d2d0e22e4a5522dd0e4a2d220e4a6e24a4a0a1e252e690fe0a1e6d3e64cef004ad4a4a3e254a4a4c1f24a5e23e42eb,0xa222e4daaaa4a4ad2e4d5e4d03ee4d2e4d01ee4518f09ee61e4fce61eeb1e4d4ebeb7e4d42eeb9e4517fde62eeb01ee6d4422ebeb6e402ee61eeb1e2d20eeb7e2d3e2deb5e2d22406ee2516fde23e8a2eeb04ee1a0d0d5e8d84d2d42d0e0d29e81e3f0eee0a5d5d1e8d2e842424553e2522e51e2306f22339f225e81e2fae81e51e2d01ee255227e56e2306f8e255227e5be26bfe9e62e508ee6dddd1e8d2e842424243e24d3f2476f2d2400f1e2305f2228cf225e81e0fae80e050af0bbbb0504f3a3a2e04a3e07e750af12214e0443a44d4e01e7050af2e0d21212e0eaea0503f3a3a2e04d1e04d1e01cae0e0fe7e720e14e40e3a2e11e24e12e84e10e21e41e23e427e6a1120e124e14e24e422443e115fe1e40e20e42e2ae10e8d16e822e1d1d0e12e0882e23e42420e42b2b0e01c1e40e20e401ee094fe7e70d0d11ee4de5a1dcfde8ad40e007ee48e5a1e02e4d2e3a29ee407ee5a1dbfae8a1e017ee40aee74400440006ee48e5a1e004ee28e5de5a2e0be9a55225e57e403ee9a000e3a3e036bf02e352e04edfbbbb1e07e33ad223a6e00e3a1e30e503a1e03a3a2d24f4f1e03a3e0dd3e036af1e01daf5e3554f0f002b2b0e03e52b2b1e04ecfeaea1e04e3220e3a1e23fff1e2055fdffe99114eff118e20e055f0e2d003a23a6e20e3a055f333a496f23a23a0e24f6f22d004f4f3a3a2e22e43a1e23fef22369f0e2,0x9a2e004ee8ebeb3e4a2eeb54efeb0e4aebeb004a4aebeb4a4a0ebb051cf4a04a4a515f4a530df4aebeb11fe1eba510f1eba0eeb4ad4a4a3ebb3a4a4adbb4a0e20e4a40e4a24a4ad222eba04a1eeb4a4aea3a3a55cf2eeb54dfeb1eeadd1eea54afdeaea547febeb2eea536fd0eea530f528febeb42d24d42ea1c0eea00d23ebf51bfea0eaea514fea530cf296febebe1feeb7e33fe50efea0e33fe1e3a882e3a2e840e3a0e4a242e21e3a2d2404f1e230bf22295f225e81eafde8d0e3a00e3a83a6e8220e40e3a53a0e20e3a5e8d4a4ad0e2d4a0d04a54afd7e853bf6e84452ff2526f44a4a523f424520f24452ff22527fd444e24a4a47df2d2403f2254a225d5e25e854fe06ee8dddd1e8546f2e842424243e24d6f247cf2d2d1e230af22294f225e8dae8ebebd0eebdebdaa3ad3aaadd4e8545f00ee8424242eeb22441eeb4e2b7fe247bf22eeb402f0e05aa225aa1e2309f22293f229e81e8feb7e81e0fdbe8ec4a4ad23a6e8dd2e8ddecec536fd8d8452ef2525f4a4a522f4ecec51ff2815fe448ad22d40e24a4a47af2ec2401f2e8513f8512f22d2d308f22292f225e868fe3e850df1e8dbe81eeb1e8d80eeb3e8dddddd0e20e0452df2524f422eeb51efeb2281c2d4224d0e2b6fe2479f1e051af802e822d2d307f22291f226e81e6feb05ee804a4ad1e2d8e2d2e2d9e2519f2201ee1a1e5f8e1a4e6d5e2d9e2d26e8,0x3a48ad2110e8580f0e22d7f23e15fe0e24a4a2e124e10e83e21e48e12e8d14e1a44223e11e20e40e22e46e6a1e1cde25e1a2e1c7e1a4e400ee2d2e21c02ee21e1cdd1dd11e42421e1c21c1cd22d40e2126e11e26e39fe1f7f1c39fe71e6a1e71e6a58df242587f424e1c224e1c88220e03e6a212122e1d4a4a2e1220e83e21e48e11f6f17e1a4240e22e1c2e22e1c2e46e6ad4a4ad7e2d20e4d0e2023ee2ce1a1f5f04ee1a6e3ace40bee61f4fae60e2d0e401e404ee60e402e2d2e3a4e28a224e3a0dee20a4e2dae207ee1a1f3fae1a14a4ad5e4d413ee6e2feae60e2d0e403e4527f8e4d2e60a2e61e1c1e2d4e2d0e23a0e2424ee28e1a2e1c04ee1a1e1c1e4d00ee407ee62e1cae6d0e43a0e420e404ee61e51e2d15ee422445e57e2de62e504ee60e057dfcccc00bb2e01e7576f3a3a1e0bbbb3e05e757df1ebb244cc5e04e73a03ad0d1e057df2e0d1eea0577f3e04d00ea8e01f0f5e7575f3a3a2e056afd1e0dd2eea3e02e7222e4d40cc0d0bee401ee5a1eff9e5a570f05ee41e003ee46e78e5a2e07e47e7571f6e001ee40d0d0e2dd1e056afd01ee81e8a570f0e8ad8e8ad5e8a0e24daf4d9f2482f481f3e05d225d1e29e8a1eef0e8dd05ee81e02e3ad2e3a01ee800ee8a3e22e3a52e3a480f3a1e01e20e8a297f01ee8a1edfae83e03a0e0d003ee820ee08e8a1ecf06ee71e004ee21e503ee255227e56e28a00ee,0x60a2e61e01e42e003ee400447e06e42b09ee010ee71e005ee4556e0de400447e0be42b3e011ee70e25c2f225b5f22110e25b0f3a3a24ce27b7b3e1a1e7b25c2f1e2d2d1e23a21d2d4e21e1a25c2f1e25bbffa0e21efa2d5b4f22110e251ff3e2dd225aff3a3a2445a9f22880e25a8f11e2dd03ee2fafa0e1add6e1a1e2d2dddd0e05b3f6e251ef5e2d02ee28809ee20fee1a1e5b2d2d1e5bd5b0e8a3a8a8a0e42e24ddf2485f1e5b405f01e25e8a2e5b01ee8a2e5b440e2448adaaaa0e244d2e8a3e5b2d2d1e5b6e8a3e24dcf2484f1e01e25e8a2e5bde8a5e5bdd1e25a8faa5e8a5aa1e25aad8ad6e8a0e2be0c22e3ad2e3a1e0c3a6e8a3a3abe8a51df0e22e3a52e3a1e01e20e8af9febe8a2e0cae8a1e1c1e2d22e1c08ee29e1a2e1cce1a3a0e2d25e1c1e8a00ee26e1a1e004ee2ae5de9a2e0de9a55227e56e28a04ee9a1c1c1e4a1c1cbb0e4a1c1c1e4a1e1c00e4a5002eba0e1c4ad14a0e23e4a1222eba44a4a24a4a24a4a44a4a04a1e1c4a4a5a0f59ef1c1c2d2125cfed14242ea0ea001211c1c1faf1c2e4cfe58ef3a3a588f1e1c2d24d42d24d400eaea50051e4cfe16fe4a4adde29e1a95fe8e5a2e26e48e5a15fe22d06ee22e1221e10e20e3a2e15e43e5a2e115fe110e26e44e5a3e20e414a4ad0e2d0e15cfe12e4a1124d22d40e24a4a6e11e25e15fe1f8f15fe15fed9e15fe223a43a24a4a584f0e1582f422,0x1e5b5e40fee62e5bae60e05bae4d2e40a2e4d2e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 := dS 1567 [0x400851308400b75951324075951308240085135808240088951308407895130824008a7d5130824008e8512406e851082407e8513082400851278406510827840751327840751308278400851f7e3082400846e513082400852d513240752d513082400851308234e40085e4d13082400868132406681308240721d513084075132d8e407513240e04f751368e24075b52f132407b8513740789513724008513708407513708240083851324073851372400881d513240781d513724008513240f975137240f9085135824075135872400806d51372400840d513724008513220d4075137220d40085115d3724008e7d5137240084a51324074a5137240085137274d40085fc13724008a8295132400829513218400889295132400829513082400829513724008517b3240729517b324008512dd324075383f1324076c132406296c1324075a51321840085a51308240085a5137240085a29512407513222d407513b0d406513b0d240751327d4065f4d324065f4d13240757c3240651328a40751328a404908513218404908513cdd24075130824049085137240490829512404975893f132407a851ba32400851ba321840088951ba32400851ba3082400851ba372400851ba24049701e5132407b7d5132407813f5132407893c513240083c51308240083c295124073c51ba240751338e24070d2f5132407513240bc2f7,0x5132b2407a85132b24008a85132afd4008a85128e3240085134dd2407a85134dd240085e2d132407a85e2d1324008a8514fd324008a85132180723d51321840087951324077951321840085132184c0d00851358218400830d5132184008dc513218400851324ca075132184ca0085124d3218400836d51321840082a51324072a51321840085132184c2d00850c132184008a8b851324008b85132184008513ab24075135dd24075983f13240789513218400889b851340751324b4078951324b40088951d2e32400851393d24078951393d24008528d13240789528d13240088951b93f3240085132c1d407513218400b085ad513240791e532406583d32406583d132407a8513082400851308218]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1816) (nx := stop_x_7) (dH stop_P 1481 6314 [0x81e4d0e4d20e0cd4d3e4d41d3a3ad22001e45daf2e4524f0e48adde44e5a203f0c2e5a4e3ad2e3a9e40dee696fe6e62e8a07ee41e504ee40e3a4e500ee40e3a7e5be49c9e62e506ee6002e4a0e03a2e04abbbb3e09e73ad224a4a0e3a1e05b4a4a0e02eba03a1e03a3a2d25def03a3a4e0dd005b05d8f002b2b0e05b5b1e02b2b1e05d6feaeaae0200f9e7224e4a20e4a117e21a1a1fff5e1ad003a22e4a0e40e22eba23a0e25e0f22d005def3a3a23a3a25cef4e2dd22445d7f1125d5f22880e23e488ce21a1a1fef0e1add8e1a2d20e0d3a3ad221e05daf007e242e05d4f22880e25d3f11e2dd01ee0e3fe9e74e3adae3a200dd3a8a3a3a4e8a0e4225e3a1e01e20e8a4de8a1fcfae8a1e0d024a4ad0dee00bee73a0e043e01e25d3fde06e704a4ad1e2d2e2d06ee2de1a69fece1a820e40e21e0d02ee26e1a1e004ee21e502ee9a2e0be9a55227e55e203ee9a441e4a14e47b7b1e4a27e44e5a1e7b44a04a4a6e44e5a04a4a04a4a0e424a44fafa221efa4a4a45cef12e4522f0e40dae4fafa0e5add2e5a5cdf3a3a424480e4582f44011e40d6e42e5a1e5b5e4de62e5b6e600e41e5b08ee43a005b5b03ee62e5b1e024a4ad1e046e00e401ee008ee73a07ee73e044a4ad1e047e0d00e419ee014ee71e3a5e42e3a4e409ee62e0cae60e00c4e405ee644ce08022e0d0d2e3a1e02b6e03a3abe0521f000a4e0d02ee00fee7,0x40e2608f0e2605f23e1a2d20e0d3a3ad2200615f4e252df3e2dd9e0210f3e742e060cf22880e260bf11e2dd3e2607f0e2604f23e75e3a200d1e3a1e01e25e8a20ff9e8ad00440e20e40e244d0e8a2e6610f06ee8a5d9fd8a8a03a3e01e3a2b01e23a3ad1e022e060bf0d05ee052cf09ee08e8a20ef06ee703a3ad23a3a599f200d8e8a52bf0e23a3a489f1e01e29e8a20dfae8a03a3ad221e3a599f0e21e0d0e21e3a80e21e0d00ee252bf24e8a0eee2ae1a20cf08ee8a03a3ad5e84e8a3e23a3a488f1e01e20e8a2a2f7e8a20bfae803a3ad23a3ad200d4e8a3e23a3a2e51e20e8a2a1f7e8a20afae8a1e005ee20e3a7e5be22a1f4e20e3a7e56e28a00ee9a2e008ee8a03a3ad23a3ad200d8e8a52af2207ee0a209fae0a03a1e0c1e01e0c1e43a3a5f9f1e0c5f4f0c44daa445effd5ebf43a3a5dbf042e0c442e0caaaa578f0529f0e43a3a487f1e0c406f0e05aa005aa1e430ff002a0f0e63a3ad2e0ce4fe0cd0e7daa66dd1e5a5e60e04e3a1e0c1e3a9e45ebf440e3a5e402ee6207f0c2e6002e0c3a3a3e03a3aea3a3a5faf2d25edf3a5b0e3a04242577f528f03a3a53a486f2d272fea5fe29ff1e05df0c0c206f0c9696913a3ad23a5e45f3f0e41e3a80e400e45eff08ee4527f09ee4ae5a205f06ee5a22144d21e3a1e43a0e45f2f2e2d005edf3a3a440e3a0e4525f0e48ad01ee43e5a204f0e5add2e5a222e0cd40c,0x5b1eba1e5b62ffbbbb0e4a500562bfbaba11fe11fe0eba0e5b3ad224a4a40e4a0e3ad222eba1e03a1e5b3a3a2d263af3a03a00e5b8ad24d424e0f5bfe2d2affe5b5b99fe5b4e34fe00637f5b630f2e5b0e06e5b62efeaea588f3a3a500562af34fe624f2e34fe444e4a5b5f445ae7fe1eba636f118e4629f5a5a882e5ad003a43a4e42eba1e23a0e463cf22d0063af0e3a1e45b4f0e48adae45ae6fe0e5add4e5a22635f11462df44880e43e2887e4628f5a5a880e5a4d20e5bd3a3ad2200615f2e45b3f5bae45a5ae5fe5b4e5a22634f5b40e2b0e480e4587f4462cf11e4dd7e4627f5a5a880e5a1e5bd5b4d4d1e5bd5b5b04042e5b1e41e5b1e00e4daa1e462cfd001e40e04dff048bf1e5b408f07e45aa005aa1e0dfe2e5b00ee0dfe218fd3e0dfe5bd44614f3e41e5b007e45b5b7eaa4e6216faa6001e5b6e403eaa623f660dfe0dfe0e61d1d1e4d04ee4840e20e400e4d12ee46e5a219f04ee5a1e504ee44e500ee455447e55e4de62e504ee66cd6cd4d4d46c6cd48a48a46c6c8a2e44def448af46c6c407f5e40efe0efe8a8ad66c6c218fd1e5a5e6aa4a4ad5e4613f7e45b1f0cee6216fce60e8ad40e6c05ee41e8a03a1e03a3a2d261af3a5e0530f5e098fe3e73a2e00c0c060ff60df0060afea1e0609f0e0606f03e723a0e261cf22d0061af0e3a2e252ef3e2dd7e21a97fe0e1add2e1a44611f112599f22880e24,0x9df1bd3a3a1681f680f128fe28fecbcb4242cb5b8f594f537f4a673f4a664fdd252dd53d6f381f65df655f650f64df5e0ffe229fcb0ffeba9ba91efaea1ea2e11b683f682ffad17bd163af61af5edf5def1efa5cfe1ea536fea1418ad2ddd4d214f4f1b5fe6e121dd510ad2151312f1fefe6a6ad6ad2efa228ffadfa1e6a31ddd6a0ad36ad6a6ad6ad1e6ad2e1dd11dd2e11b1d117b113a0e15b7f1535f1672f667f11d12d145e1d11d2e1227f13e6ad6a6a80e6a42e1d4a4a2e11e4534f44671f11e46e1226f12e5ad4d40e22e0446e6a2d20e0dddd220e05ecf01e2592f1e2d1ce0225f5e7d2d000e21e42b2288220eeb3e22e71eeb443a0e4d44eeb883e4dbe4619f1e43eeb7e40eee63eeb0a4e6d00ee64d4d2eeb8844d200e44eebd4a4ad222e0618f0e45b6feb0e4591f5e4663f19e40e5a224feb5a81e5ad5e5a22e1d1d0e13e0533f3e2d12d2d20e41c22447e2d22d2e0223f7e722e1d1d0e18e00e1654f14e0222f3e3d2d23b3f002e51e24e31e5d212d2e142421e53e20e549ef5e53d2f7e52c1f8e7ae8fe5de7ad0e53a8e52b2b1e54e00e4be7ad2e1d1d2e1221532f4241149df553d5f1e1d13e52c0f55220f54e6ad5d2e52b0e15e0444e6a2122e123e11e00e2d1d0e10e5ae0113e05e264cf12e021ff9e3d2e1d1d2e1221531f42424f3f4e5d11d5d50e23e0d255d43e521ef56e6a5b5b3e4a5b5b3a48df5b,0xe1b265af657f2352f64ff1e26e8230f1bde8fa883e1bcb2e8d2e804e84e16b5f6b4f10e3a3e122184246e122ff14e86a3f112e7bfa11fa116e7b2446e6a1efa0e8d4efa6a9f6a8f3a13a69ff69ef1880efa3a12efa63cf61cf5f2f5e0f1efa5bbffa587f1dddddd1582f1676f66df669f14f6f14a4f2e101100e1659f11351f149fe16dfe16e1bfe22effa0e1bfedbe1bfe1e6a88110e80e11e867ff112b2b2e16b3f6b2f116a2f3a1e11efa7b7b113efa2218811d12d141124ce122df13e8d16e84e1bdddcdd1e1b63bf61bf5eef5dff1e1b596f590fdc53afdc506f4f5f4e2f4a0f48ff1e1b3d4fdcdc36df315fa3fe2c5f55fe8e00fe22cf1bbe00fefa683f682f7e1b1edc1b1b2d4d4d2d5d2d2d5d5e00fe0e1b1dd1dc0e1b6a5f6a4f169df683f682f1dcdc0e1b5baf595f539f679f675f668f665f3d7f382f65ef656f651f64ef1e00fe22bf1b2e00fe115e1b20e1bcbcb69df244252251e00fe6e3a2e11e3a1e7b1bbbb10e3a6e1314f4a4a11e3a3e7b1e6a1eba1e6a0e3a7b3a3afa3a3a20e3a40e3a50e3a20e3ad0e3a30e3ad2e1dd13a3a4e15b9f1538f1674f4a6e122af12e6acb1d11fa11fa112446e6a0e3aaecb3a3a28fe28fe4ecb4e3ad3a1ecb42e3a22e3a1ecb4a28fe28fe505f0a3a22e3ad3a52e3a1ecb3d3f28fe28fe36cf313f4a4af0febe0ffe2ecbae0ffe113ecb86a0f22ecbd1dd128fe0ecb1b6,0x4ebf22511d0e2d2e2d6a6a880e6a1e52122e142420e52e24faf8e53d9fae7a2e5ae7a80e528e535df50e20e5220e4be7a11d0e125e153ef4d12d1424f9f2e1372f11d0e151e10e6a6d3f6a6a7a0e6a83a3a3e180e13a111e2444e6a23a3a4e120e181e2370f0e22e151e16e23e44e1371f3e26f7f1e14e6a6d2f6a6a30e6a11d0e125e153df4d12d141e1511d10e22e145ff110e2d211d43e10e6a6d1f6a6a7a1e6ad6a6a80e6a2cd2cd86e0f805fe82c2c6b6f63ef61ef5f6f5e2f5d1f2c2c5bdf598f88507f4f8f4e5f4a7f492f413f2c2c409f3d8f8836ef58fe6efe2c8ff1fe05fe05fe88dd2c2c237fd0e05feddddddddd1d1d886dff1d886c8f0e16b9f10e8d10e2c1d1dd163df61df5f5f5e1f5d0f115bcf59af1853cf81d1ddddddddd14f7f14a6f3e13a2f8836ff1d1d1d1d157fe156fe105fe05fe88d6a11236fd1e05fed10e86a6ad6ad1e6a1efa0e23efa42421efa44d2dd4422122e12112111e21e82efa88dce83a88fa88d2e86c4f226c3f8e83efa0e25efa01ee842421efa44224422597f0e80e2122e1225122515e21e82efa0e8dd03ee80e200ee7b3e3a1e82e3a2e842e3a22e3a0e7b3e22e3a51e3a2e15e29e82e7bae81e1c1e2d3e422440e24e1cbe44e212ee62e1c04ee61e51e2d01ee27e5de255227e50e26e88a2e2d28e7a2e506ee82e1b3a6a6f3a6a0f684f1e42421e1b2244244224e3f2490f1,0xe3a6e159fe4a4a15e25fe9afe25fe25fe6dff9e25fe0e8d2e3a882e3ad3a3ad2e3a25fe2e3a2e82e1223e18811723f1270ef148e12e86e0f14e82e12446e6a24a4a0e122e11e4a71bf11e46e10e5a6def12e5a222e162df440e25c3e4d5a5a880e5a0d0d2723f20cfe2006b8f24e7f2b3fe1e01e25e8a23ef0eee8a1d1d22722f1d226cbf0e16bff10e2d10101d1dd12123e13a4f22374f0e26fdf1226f9f15e0cfe23df6e0cfe6ddf6dcf9e0cfed25f7f2d112d22540f225c5c706f705f0e22e1a271cf0e26bef22d00d2d63ff25f7f25d2f11259cf0e2540f0e2d12706f705fae21a1a23cf0e1a6dbf6daf6e1a8244d112599f22880e2443e22e1a6bd6bd4620f4558f46b6bd470ef45c6caf46b6b6bdf6b7f2e44e6f4493f46b6b40af5e45e5c23bfae5c1d1d461ff4d411d4470df1d446c9f0e16bcf14d453ff2e4d10e6b1d18a706f0cfe705fdd14142e12e43a3f44373f0e46fcf1446f8f15e5c23afae5c6d9f6d8f4e5c2e6aaa4a4ad0e20e480e400e4d6e46bbf8e4620f0e45e4f0e4d0e45c1f8e414ee6239f08ee623a3a8411d24a0e46baf23a4482e4daaaad0e24a4a461ff45e3f4115c0f4459bf0e453ff3e4dd2704f1ce45a238f4e5a6d7f6d6f6e5a1120e124e13e2d10e42e15d5f220e40cfe2ae10e1a6d5f13e1ad1a1a80e1a1120e124e12e24e46fbf1222e10e6a6d4f6a6a30e6a3c2f3c1f2d11fafa0e1,0x1e070fcbcbebfecb98989aa3a3ad1e273ef4e22e44e20bee6246f00ee1a0e3a442244225e405ee603a3ad5e843a3a2e09e8eafe0cee0a53a3ad1e873df2e843a3a24553e23a3a2e51e2d22d225e8244fae81e51e273cf02ee20e3a7e502ee20e3a7e56e28a2e2d28e7a2e508ee8fafa3a3abb0e3afafabbbb1efa2e4a72af728f0719f716f4a03a6f376f0505fafa0e4dfe6f3f6e5f2e4dfe0efa3a10e3a20e3a1bd3a244212214dfe883a13a1efa3a3aea3a3aeafafa2734fd18d21eaea73bffa737f2efa0eea6efa3a3a424259ef547f588f729f727f0718f715f70cf021213a5f375f0505fafae9fefa5e35fe6f2f6e4f2e35fe4e3ad2e3ad8d1e8736f26fe26fe735fd0e84e4a26fe26fe24726f2712f422e8d8d2e3a226fe240cf26fef26faf1e2be83bfe886e3f9e81efadfabb1bb2efa67ff1640f621f5f8f5e5f1efa59df1bb544fbb14fbf14a8f11efa40bf2e131cf12cbf11e02fe2efaae02fe3efabbbbfa698f4efa3a1214d412d512121515e02fe237f02fed02fe1d11d0e16c0f11bbbb1efa698f2e1543f1725f171ef710f1708f8e10e02fe6e2f12e02fe0efa2112efa3a1100e14421e12e02fe236f02fe0e1d0e1eaea698f11fafa1e16b3f6b2f0e1d1100e1542f1724f171df70ff1707f11d12d145e1d11d2e1240f11e6a6e1f12bfe2bfe1e6ad6a6a80e6a1e3a0e81e12e4a115c2f1722f71cf70df4a10,0x2e1b3e25d225d1e26e8edfe1b05ee8aa4a4ad5e26c1f44224422442244227e48e218ee6252f04ee61e504ee21e501ee255227e5be27e7a2e504ee813a1e7b0e3aea3a3a2121424221217b7b250f7b2e073f3a3a1e7bcbcb3afa3a03a754f05005073f332e3a2e4a1ffe1ffe21e3a21ffe240df1e25e824ff6e83a04ee8758f3e3a0e43a3a74ef2e3a3e8740f83a3a13a3e7b3a3a1e7b0e3adea3a3a72ef11e7b6a3f4e7bfa1641f3a3a5e6f1e7b4d21412d1eaea14fcf3a3a2e121512152e131ff12cef16e03fe24ef7b05ee03fe6e3a6e141123e1ecfe12e03fe3a3a1e7b0e3a0e7b72ef11755f174ff2e10e03fe1222e4a0e22e4a119e21a1a24cf5e1ad003a21e3a1e20e40e22ebaaa3a3ad1e472df4e43a3a0e20e400e4d7e43a5e45c6f3e415ee624bf2e60a4e6dae6444e4a11d1e40e4a5c5f6e45a5a24af81e5ad3e5adaaaa3a72df43a1e23e3a0e42eba1e5d23a3a72cf2e143a3a20e53e20e3a5e53daf5e52ccf1e20e3a8e5fc50e20e5220e47e7a2e506ee7a3a21e3a1e14a4a0e3a6e12442e13e6a22e172cf112443a3a0e10e3a23e6a222e3a2e15e23a3a111e21e13e6a24e11e250e11e3a3e6acb3a3ecb3a3a1ecb4e8741fce843a3a21ecb224422444e23a3a498f1ecb225d225d5e26e8248fcb05ee83a3a2ecb0e3a7b3a7bcbcb3a3aeaea0e3a2eea74af3a3a04242749f3a03a3a748f3a53a497f2d2b0fe,0xdd2e8b04a1e5b4a4a4d4d78ef78df04786f400777f076af5b5b9bfe5b2e29fe0e0637f5bd0e0deaea5a1f0c786fd5d0d0d5d29fed2e29fe0791f2e0d2d2d644f0e0dd3e0562f5e025cf5e72b3a3a2e00c0c0dd00dea4e02e71e0ce0c04ee45e8f1e42e0c0e419ee62e0cce6000e0c4a3e0c2e04a4aea5a3fead4d4d643f5e7f786f5b0c0c4d40782f781f057cf561f05050776f0769f325f2cff3e17feeefe0c4e17fe0785f2e0d2d2d1e0dd05b5b05d8f005b5b0deaeaae025af7e7077ff2e0d2d2d1e0775f774f4e0259f3e30e54f0f000e5deaea1e04e31e575ef174bf2e1642f05fbf2e010560f04fefbe538ff55324fbe7a258f5de7a2b0e528e5d0e520e520e54be7a077af2e5dd1d1d0d04fdf0e5dd3e538ef323f0e5257f54e2dfe2b3a3a2e50e0deaea505d0e52dfe33503a3a2b0771f3e02e50dea00d2d2d6e049cf5e0768f767f03aaf0e03e3256f5e3076df2e5dd1d1d0d01e5dd1e046ef550e0deaea5d055dd3e56afe53e21fed521febc5350e1b0e3a0ebb1b1b4a4a3a49bfbbacfe1b1b993abb0e1b0ebb04a4a050051e075f0e1b3a2ebb0e3a2442d223a075f883afabb3a1b3a1e1b0e3a0eea0e1bdd2eea42425a0fea4e9f49af2d23effeaabfe1b1b254f1b4e5efefaea75df1bea2e1bfafaea2e1b3eea0ea759f050055efe33ea1e1bd1b2e88e1bfad8e842421e1b2259ff0e81e422440e24e8f2b4fe2,0x5b7e43a1e42e5b13ee62e5b2e684e6dae65b5b3e3a1e5b4abbbbd3a3a5b5b3a3a04a4a55b5b11fe1ebad1eba0e5b3ad443a1e03e3a7b9f002eba1e5761f3a3a2e1646f3a3a2e010567f000e3a5e53e2f5e52d4f1e00e3a8e5d0e520e58a8a1e5d48e7a2e500ee7ad55e2ffe551e3a553e1f54a4a0e3a2e5dbbbb5d055d4a3e50e2ffed51e2ffe1e53a13ad103ad1e3a1e50e02ffe333a003e3a2e0bbbbd1e03a1e037df0be33ad223a1e01e53e3a1e32b2b2e3a7b6f7b2f7aef7acf2e4a791f4a785f4a57df4a50af1e3a77ff77af771f76df3defaefeadfe71fe5afe4a4a9efe03ee10fe2e2bbe3a10fe2e3a1b7b6f2e1bd7b1f7b0f2eea42425a6fea2779f276cf1b1b262f1b2e3ffefafaea75df1beafafa0eea0ead050053ffe33ea1e7b760fea1ea734f13e7b645f622f5fcf5e9f1e7b1eaea14fff14b3f6e1326f12d3f16e07fe9cfe7bbe07fe1e7beaea7e7bfa697f12d414d21512121515e07fe17b2f2e7bd75ff743f7b7bddeaea697f7a7f179bf790f788f784f77ef176ff17b7b260f7b2e07fe2b3a3a2e7b0eeafa7a7f05a3fd050051e07fe7b7b0ecb7aef5ecb7bea7bcbdea742feaeacbcb1eea7abf7aafeadeaea042420eaea52778f276bf3e3efe25ffcb2e3efe17acf2efadea697f7a7f1ddea1b1bd73bffad0eea7bd79af78ff787f783f5a5f563f5a1fdd0ddd077df176ef10dd5dd05fafa25effa3e8b,0x1efabb1e3a4efabbbbbefa0e3a647f3a3a5eaf1efa5a7f1bb568fbb1418ad2ddd4d21500f3a3a3e13aff11380f12151215132af12d6f11e08fe2efa6e08feddde08fefafa1e3afafa3a4efa2e4add0dd4a03aef37ff0505fafa0e08fedd2e08fe0efa1e3abb0e3a0ebb7c6f3a7c2f3a13a7b7f108fe6a6a3a1b1b3e3a1e1b3a3a1b1b0e4abbbb04a4a0bbbb5bb37ef1b1b3ebdfe0e1b3afabb3abb3e3a24427baf223abdfe883a001e3a000e3a2e04abbbb3e09e73ad221e3a1e044a4a0e02eba1e5b1e45e5b1e04e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 443 = stop_d_8.length := by decide +kernel
def stop_d_9 := dS 300 [0xa85132407513218407b851324078951324075132400b751308240721d5132407513724072951324075a513240751324049751ba324073c51324075169324070a5132407ea5132407513228407516a32407e951324077a51324075132402c754813240746d51324075f81324071b513240711d51324075132f1d4075c9132407d8513240772d51324075139824075b1d1324076132406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 443) (nx := stop_x_8) (dH stop_P 188 2125 [0xe0a2b0a0ad0e0a4b0e0a8a0e0adbe0a1e2bdddd1e2bd0d01e2bd2bd0d0d0a50ad50a1e2b0e0a50a51e0d0d5d0d50e0ad04b54b0125f58a0cbfe5d08a50e2b6e12fe0d4f2b04ee12fe50d0d2d2dd200dd4241e02e21e0ad2e0a4b7e0a0ecf6e0a0d3fae0ad0e0ad0e0ad0e0a2b0e0a1afe0a0a8a0e0adbe0a5d5d1e4bd2e4b4afe24afe24afe553e250a2e54b0a1e4b2e25e80d2fae8d0e4bd0e4bd0e4b2b3e4b8a0e4bd0e4b1afe7e80d0d0a0ad0e0ad0e0a2b0e0ad6e4bd0e4b4afe4afe24afe2e0d2e0a8a2e27e0a3e4bbe0a0d1f04ee0a5d5dd2d2dd255d42424552e2d0a50ad2e50a0a0e4b0a0acefe0e20ebf2d2d5d2d5d22b52b2d50e0ad8ad265fe2ddd28a20e4b5e1afe0d0f03ee1afe50d0d2d2d200d0e8ad8a8ad5e8ad8a8a9e0ad0a8abe0a0cffce0ad0e0ad0e0ad0e0a2b0e0ad0e0a4b1e8aae0a5d5d2d2d255d4afe8a4afe1e02e2d0a50ad2e51e28a1e0a8a8a5e18fe0cefae18fed2d5d2d5d22b52b2d5d24b24b2d20e0a0e8a5e18fe0d0d2d2d200d0a0ad0e0ad0e0a2b2b1e0add1e0a4b0e0ad4afe4afed8ad005f8ad0e0d22d8ad220a18fe2e0adde0a8a7e0a0cdf2e0a22fe4e0adae0a5d5d2d2d255d4e8a3e2522e5d0e2d004f2e8a002f002fd0e8ad0e8ad0e8a2b0e8ad0e8a4b3e8a18fe7e8a0ccf04ee8a1e2bd2bdddd1e2bd2bdddd1e2bdddddddd1e2bd2bdddddddddddd0e22fedddddddddddd,0xf2b1e20e8a0f6f1e8ad8a0a4e8a2e2b04ee8a1cd1cdd2d2ddd21c1cdd48a48a41c1c8a4b8a0e4b8a2219af2178f21c2157f5e25e13fe7efeae13fed2d4d2d4d22b42b2d40e8a0e4bd20a20a265fe25e13fe0d0d5e4b0e8ad8a8ad2e8a4b2e8a22d4fe2177f1e01e20e8a50fe7e8a0dbfce8ad0e8ad0e8ad0e8a2b1e4b2e8ad0e8a0a8e8aebdebd4b4bd0e4bd0e4b2b2b1e4bdd3e4bd2e4bd0e4b44d8ad48ad4ebebd8a4b13fe3e4b8a22198f2176f2eb2156fd4b0a2e4bd4bd2e2118f2264fe225e87dfe80afe4e8d00ee80d0d2d2d200d7e8a0e4b8a8ad0e8ad0e8ad0e8a2b0e8a13fe1e8a22197f2175f1e01e23e8ad8a0a8e8a62fe04ee8a0d0d2d2d200d4241e02e2196f7e0a155f2e0a12cf0a0a10df9e0a0d8fce0a0afe0a0ad0e0a2b0e0ad0e0a4b0e0a8a0e0adbe0a53a3add3a3add55dd3a3add55dddddd1e0a168f2e50a50a50a50a55e1efe7cfe6e1efe4e0ad52b52b5152f5dd4b54bd129f58ad53fe5dd8a50afe168f55e1efe0a1efe0a2b2e0ad003a3add0a4b2e0ad0ad223a3ad200dd2e0a8a443a3a1e02e24e0a174f0dee0a0d6fae0a5d5dddddd55dddddd55ddddd0a0a168f5d0a0a163f0e5154f5146f0a50a12bf50a10cf54ffe0a50e0ad52b52b5150f5dd4b54bd127f5d8add52fe5dddd8a51efed55e0afe0d5f00ee0afedd4e0afe51e2b2d2d1e2b4241e02e21e0ad0a2b01ee0a2e2bae0ad0e0ad,0xdde05fe1e2b1e4bd4b2b3e4b42421e2b1d6f0e4b0e21a0f2180f1e2bd1fe0e4b3e21e82e2bae8d0e4bd0e4b2b2e4b8a0e4bd0e4bd0e4b0a8e81e2bd4bd4bdd4b3e2bdddddddd4b4b1e2b97fee4fe1faf1f3f1e2b1e2f2b1d5fdefe4b8dfe4b1b0f8ffed8addd8ad1a7f19ff188fd3fe1e2b148f147f4b135f4b12df0addd0ad125fdd0fe10ef0fffc8fe6e0bfe0e1f2b05ee0bfe5bd5bd4d4d45b5bd207f8a8a95fe48a8a1ecf45b5b1e1f8a2e419ef417ef45b5b15af5e45e0efec7fece0efe0e8add1e5b68fe4d44b44b490fe42afe95fe4d40a40a452fe4d0efed6e0efe03a3ad23a3ad200ddae8a8cfe0e23a3a17df1e01e20e8a83fe7e8ac6feae8a2afe8a8ad0e8a2b0e8add1e8ad4b4e8add1e8ad0ace8a0c0c54fe40c0cdd0c3a3ad4b491fe44b4d443a3ad40c0cd95fe0efe4d48a8ae2fe8a8a40c0c8a41caf8ad8fe440a453fe40a4d443a3a17cf40c4159f1e4cffe44cafe44de2afe0def2afe1e5a5e60d0d2d2d200d1e8ad8a8ae1fe6e8a0efe8a8ad0e8a2b0e8ad0e8a4b2e8a22d6fe217bf1e01e23e8ad8a0a8e8ac5fe06ee8a1e2b4d4d1e2bd48a4d8a2e2b8a8a41c9f8ad7fe0e419cf017af1e2b1e4119f000f7f001e23fe2e2bae23fed0d4d0d40e8ad04b44b08ffe40e2bd00a00a0cbfe04e23fe41e2b2d2d1e2bd2bd3e8a1e2b2e8a1b9f8a8ad0e8ad0e8a2b8a8ad0e8a4b2e8a22d5fe2179f1e2b158,0x2e2b55fe2b9bfe3a3a248f1e2b215f3a3a1f7f1e2b1dcf1ccfdbfe1b4f1abf3a3a186f1e2b14df141f13af133f11ffcdfe103f81fe1e11fe2e2bae11fe1e2b55fe2bdd4b3a4bd225f3a8ad54fe3add8a3add0a3a0ad152f3a4e11fe3a2b2b55fe5e2bd2b25cf258fecfeebfe1e2b4bddd4bde8fed214f20afe3fe1f6f1e2b68fed8addd8ad1dbf1cbfdafe1b3f1aaf1a3f89fe185f1e2b0addd0ad150fd14cf140f139f132f11efccfe102f46fe6ebc0e6f2b05eebc1bd1bd257f7e4b22bf4b424241b1b21daf0e4b0e21a2f2184f21b215ef1e4b131f2e25e863fece805fe4b4bd0e4b2b3e4b8a0e4bd0e4bd0e4b0a8e87b3a3add1e4be9fe3bfe4b7b7b22af213f3a3a1f5f1eef7b7b1e4fdffe4b4b1b2f8afe3a3a183f165f7b7bd2fe14bf4b4b130f11df66fe47fe80fe5e14fe7ffeae14fe0e4bdd1e7b225f3a05fee9fe3bfe8ad91fe3add8a3add0a3a0ad129f3a5e14fe4b14fe4b2b2e4bd4bcb3a3ad4e4b246f3e4bd2e4b8a443a3a24cbcb2e2d4b0a2e4bd4bd223a3a182f2cb215cf5e2de80e3fae8fadfad4b4be9fe3bfed4b4b230f4bfafa229f228f0e4bdd1efae8fed14fedd98fe209f69fe1f4f1edffafa1e3f93fe92fe4b67fe4b1b1f90feddd8addddd8ad1a8f1a1f189f181f164ffafa15bf88fe13ff4b4b12ff12ef0addd0ad127fd11cf10ff86fec9fe5e05fe0e2f6e05fed]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 33 = stop_d_9.length := by decide +kernel
def stop_d_10 := dS 7 [0x5132406]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 33) (nx := stop_x_9) (dH stop_P 188 44 [0x2bd2bdddddd2b2bdddddd2b2bdddddddddd2b2bddddddddd5e22fedbe]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 67497711693201408
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [15, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 36) (p2 := 38) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127515__k13

theorem PEqualNP.Outside.V_meta_127515__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67497711693201408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67497711693201408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127515__k13.upper, PEqualNP.Outside.V_meta_127515__k13.lower⟩
