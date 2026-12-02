import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127580__k13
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
def w0 : Nat := 18374966859414961920
def w1 : Nat := 12297829382473034410
def w2 : Nat := 18446462603027742720
def w3 : Nat := 14757395258967641292
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18446744069414584320
def w6 : Nat := 6148820867675914240
def w7 : Nat := 17361376567555522560
def w8 : Nat := 12297641735351828480
def w9 : Nat := 14699973487531969536
def w10 : Nat := 2459565876494606882
def w11 : Nat := 18374966855136706560
def w12 : Nat := 14757395255531667456
def w13 : Nat := 281470681743360
def w14 : Nat := 1085102592318504960
def w15 : Nat := 3674993375305596672
def w16 : Nat := 18374686483949813760
def w17 : Nat := 3472328296227680304
def w18 : Nat := 11574427654092267680
def w19 : Nat := 18226345803733070064
def w20 : Nat := 18422818335611355050
def w21 : Nat := 14699973484109365248
def w22 : Nat := 868082074056920076
def w23 : Nat := 3674993371882992384
def w24 : Nat := 18432388630837264128
def w25 : Nat := 18446686903399861248
def w26 : Nat := 9838263505978427528
def w27 : Nat := 1080880403494997760
def w28 : Nat := 18446742978492890880
def w29 : Nat := 5787213827046133840
def w30 : Nat := 225176545447116
def w31 : Nat := 57421774858276044
def w32 : Nat := 3746770585305219072
def w33 : Nat := 6124988953138320640
def w34 : Nat := 280375465148160
def w35 : Nat := 57421771435671756
def w36 : Nat := 18432388626559008768
def w37 : Nat := 225176545394688
def w38 : Nat := 71777214277877760
def w39 : Nat := 57170309677056
def w40 : Nat := 1084258154755133184
def w41 : Nat := 18446727516610621680
def w42 : Nat := 1081144286285725440
def w43 : Nat := 18420002855699152640
def w44 : Nat := 723578337436019370
def w45 : Nat := 17294086455919964160
def w46 : Nat := 18389322297992282112
def w47 : Nat := 18446686903399809024
def w48 : Nat := 1084258154755919628
def w49 : Nat := 11574251045037015040
def w50 : Nat := 18084954904991541930
def w51 : Nat := 18446742978492825600
def w52 : Nat := 14699973487545339084
def w53 : Nat := 17216923606038006988
def w54 : Nat := 18398611856975790080
def w55 : Nat := 18442520853841248000
def w56 : Nat := 18446742974197923840
def w57 : Nat := 18398892232440938240
def w58 : Nat := 67555025218437360
def w59 : Nat := 71776119077928960
def w60 : Nat := 6872211557990727680
def w61 : Nat := 15987159432502824140
def w62 : Nat := 5787125522518507520
def w63 : Nat := 18446740710497513712
def w64 : Nat := 47851476196393130
def w65 : Nat := 3684563667122271010
def w66 : Nat := 12250071364765024000
def w67 : Nat := 18397204482091909120
def w68 : Nat := 18422537230001766400
def w69 : Nat := 18446686899104907264
def w70 : Nat := 23925373025976320
def w71 : Nat := 11574515958619894000
def w72 : Nat := 187647121205930
def w73 : Nat := 281251638411264
def w74 : Nat := 57421771422302208
def w75 : Nat := 723401728380766730
def w76 : Nat := 14757170958595522764
def w77 : Nat := 18446687779573137408
def w78 : Nat := 1085086035472220160
def w79 : Nat := 5787390436101386480
def w80 : Nat := 11596945995831746800
def w81 : Nat := 16557098926080
def w82 : Nat := 67553994426286080
def w83 : Nat := 1157478087220277296
def w84 : Nat := 3732415143318664140
def w85 : Nat := 12659337080509235200
def w86 : Nat := 14757382064625991872
def w87 : Nat := 14771750698387243008
def w88 : Nat := 15914838024376868060
def w89 : Nat := 17316604797659443280
def w90 : Nat := 18422724877122972330
def w91 : Nat := 18446744073456906480
def w92 : Nat := 1080880455034605324
def w93 : Nat := 17361553176610775200
def w94 : Nat := 18397485201154441040
def w95 : Nat := 18432388630850633676
def w96 : Nat := 18442521884633399280
def w97 : Nat := 3689348813882916864
def w98 : Nat := 6124895494649937920
def w99 : Nat := 14757394382794312704
def w100 : Nat := 17316604454062059520
def w101 : Nat := 18446686903399861452
def w102 : Nat := 224300372118528
def w103 : Nat := 12249977906276641280
def w104 : Nat := 17361641532678009084
def w105 : Nat := 17654379923751630080
def w106 : Nat := 17721664537829048320
def w107 : Nat := 18062524867779689130
def w108 : Nat := 16544214028032
def w109 : Nat := 70369474338488490
def w110 : Nat := 11597033956761989360
def w111 : Nat := 12320347380615129770
def w112 : Nat := 17072245467975044300
def w113 : Nat := 17216961135462248174
def w114 : Nat := 17293822573129236480
def w115 : Nat := 17316340571271331840
def w116 : Nat := 18229723555195321596
def w117 : Nat := 18378908608601456640
def w118 : Nat := 18432388629994982604
def w119 : Nat := 18446463479201071308
def w120 : Nat := 876173328588
def w121 : Nat := 280375465082880
def w122 : Nat := 281251638476748
def w123 : Nat := 3377751462251532
def w124 : Nat := 71776849222369450
def w125 : Nat := 216176080900329216
def w126 : Nat := 1080880454782943232
def w127 : Nat := 3674993371027341312
def w128 : Nat := 13892690936171643084
def w129 : Nat := 18374967731310034944
def w130 : Nat := 18374967735588290508
def w131 : Nat := 18438018078846549952
def w132 : Nat := 18443366322196771056
def w133 : Nat := 18446463693949501440
def w134 : Nat := 18446518892869189632
def w135 : Nat := 18446650250148948650
def w136 : Nat := 3362959392768
def w137 : Nat := 281251638476544
def w138 : Nat := 3472310635322155040
def w139 : Nat := 4919131752989213764
def w140 : Nat := 11596769043179110400
def w141 : Nat := 14699973488387620608
def w142 : Nat := 15986934255957377024
def w143 : Nat := 16204163393918124224
def w144 : Nat := 17361654675277937904
def w145 : Nat := 18085043209519168250
def w146 : Nat := 18374742559042843392
def w147 : Nat := 18374967735588290304
def w148 : Nat := 18384537154654240546
def w149 : Nat := 18446463698244403200
def w150 : Nat := 18446518678120772352
def w151 : Nat := 1095216660480
def w152 : Nat := 264913582878960
def w153 : Nat := 22518341739479120
def w154 : Nat := 220398269723836416
def w155 : Nat := 864704322796784652
def w156 : Nat := 1084258154705587212
def w157 : Nat := 1152640029898506240
def w158 : Nat := 3526372319623704816
def w159 : Nat := 3616990980998308386
def w160 : Nat := 3689349690056245248
def w161 : Nat := 6149008514797120170
def w162 : Nat := 12610271374108307200
def w163 : Nat := 15046755950319947984
def w164 : Nat := 17072280789786094828
def w165 : Nat := 17361654726817542384
def w166 : Nat := 17365019232398536944
def w167 : Nat := 17582039750862237936
def w168 : Nat := 17721934948970067440
def w169 : Nat := 18062436906849446570
def w170 : Nat := 18446686903399874304
def w171 : Nat := 18446687779573189836
def w172 : Nat := 251662080
def w173 : Nat := 56951266358220
def w174 : Nat := 384213343299502080
def w175 : Nat := 3684544975424594466
def w176 : Nat := 3689348595698578176
def w177 : Nat := 6147506951280416000
def w178 : Nat := 6172840429334713770
def w179 : Nat := 6849787018337015040
def w180 : Nat := 8584554829632927522
def w181 : Nat := 11719107999768421026
def w182 : Nat := 12320347724212513530
def w183 : Nat := 13522676909374845696
def w184 : Nat := 13889313184910721216
def w185 : Nat := 15924971278159633664
def w186 : Nat := 15982393049595305420
def w187 : Nat := 17289262675069488332
def w188 : Nat := 17339123139398922400
def w189 : Nat := 17361641545562910960
def w190 : Nat := 17510262536618963712
def w191 : Nat := 17721757996317431040
def w192 : Nat := 18229723554993205488
def w193 : Nat := 18374742559042895616
def w194 : Nat := 18397484857557057280
def w195 : Nat := 18420003542893920160
def w196 : Nat := 18424224980350795520
def w197 : Nat := 18446518678120824576
def w198 : Nat := 18446639212082995360
def w199 : Nat := 18446740710750154992
def w200 : Nat := 4278255360
def w201 : Nat := 13194139536384
def w202 : Nat := 13245679140864
def w203 : Nat := 176609055252640
def w204 : Nat := 225395588726784
def w205 : Nat := 14073894867697698
def w206 : Nat := 48038393173158570
def w207 : Nat := 67818908009165040
def w208 : Nat := 864704322594668544
def w209 : Nat := 1080880455034605312
def w210 : Nat := 1081724841058369536
def w211 : Nat := 1082271285704458240
def w212 : Nat := 1082551661169606400
def w213 : Nat := 1084258154503471104
def w214 : Nat := 1085099281151361024
def w215 : Nat := 1130122031756410880
def w216 : Nat := 2373433219341099248
def w217 : Nat := 3689330050029789730
def w218 : Nat := 3732415145885617356
def w219 : Nat := 3732415146727898880
def w220 : Nat := 5764695485306654720
def w221 : Nat := 6196671613727866880
def w222 : Nat := 6849693559848632320
def w223 : Nat := 8598835140628919040
def w224 : Nat := 11596945652234363040
def w225 : Nat := 12321567108377804800
def w226 : Nat := 12587190073825341102
def w227 : Nat := 12658210811234942890
def w228 : Nat := 14757382013288497344
def w229 : Nat := 14757382064828104896
def w230 : Nat := 14757382064828107980
def w231 : Nat := 14757394379358339072
def w232 : Nat := 14757394382794260480
def w233 : Nat := 14757395474574999552
def w234 : Nat := 14771750701823216844
def w235 : Nat := 17361464872083148880
def w236 : Nat := 17361644844097794288
def w237 : Nat := 17364192047467724970
def w238 : Nat := 17365019232600653052
def w239 : Nat := 17577817562038730736
def w240 : Nat := 18229710361055785212
def w241 : Nat := 18229723503453597936
def w242 : Nat := 18389322301414886400
def w243 : Nat := 18389322302270537472
def w244 : Nat := 18419722480234004480
def w245 : Nat := 18422817605466914560
def w246 : Nat := 18442521884381737200
def w247 : Nat := 18446479095702163200
def w248 : Nat := 18446687775278235648
def w249 : Nat := 18446727568150229244
def w250 : Nat := 18446730827777765616
def w251 : Nat := 251662092
def w252 : Nat := 53811392606448
def w253 : Nat := 56075093029632
def w254 : Nat := 280719062531920
def w255 : Nat := 281251638463692
def w256 : Nat := 4503805786849328
def w257 : Nat := 14355429974016048
def w258 : Nat := 71776806272696480
def w259 : Nat := 71777149870080240
def w260 : Nat := 289360691352306692
def w261 : Nat := 720586935663331840
def w262 : Nat := 868082073854803968
def w263 : Nat := 1085089334007107328
def w264 : Nat := 1085099229359112192
def w265 : Nat := 1085099229611756556
def w266 : Nat := 1085102527893995520
def w267 : Nat := 1085102528146640640
def w268 : Nat := 1085102540778897408
def w269 : Nat := 1130122761900851370
def w270 : Nat := 1229764173535182848
def w271 : Nat := 1229801702959424034
def w272 : Nat := 1369115177760330496
def w273 : Nat := 2450238573325123328
def w274 : Nat := 3396557591275568930
def w275 : Nat := 3675006617562136320
def w276 : Nat := 3689348599134551808
def w277 : Nat := 4539697694678990592
def w278 : Nat := 5497853135693827148
def w279 : Nat := 6868269808804232960
def w280 : Nat := 9838338564826909900
def w281 : Nat := 9982943851654580874
def w282 : Nat := 11577242446809702570
def w283 : Nat := 12295107361049214720
def w284 : Nat := 12297652773417781770
def w285 : Nat := 12297698905661505536
def w286 : Nat := 12297922840961417130
def w287 : Nat := 12297922986990239744
def w288 : Nat := 12321754755499010730
def w289 : Nat := 12731870419501494448
def w290 : Nat := 13402917003337972224
def w291 : Nat := 14757394383653306112
def w292 : Nat := 14757451334060670924
def w293 : Nat := 14762180333572836556
def w294 : Nat := 14988208261797302272
def w295 : Nat := 15914820363471342796
def w296 : Nat := 15924728286089838592
def w297 : Nat := 15963252459116748168
def w298 : Nat := 16204198715729174752
def w299 : Nat := 16927600444109941482
def w300 : Nat := 17216925813651197646
def w301 : Nat := 17294087486712115440
def w302 : Nat := 17361657973812818160
def w303 : Nat := 17365863614631641088
def w304 : Nat := 17506092235042726434
def w305 : Nat := 17506321826814554866
def w306 : Nat := 17678035916428738560
def w307 : Nat := 17678299799219466240
def w308 : Nat := 18062249259728240640
def w309 : Nat := 18062513142518968320
def w310 : Nat := 18062525211377072890
def w311 : Nat := 18082228416801733360
def w312 : Nat := 18226345803934399728
def w313 : Nat := 18226345803935186172
def w314 : Nat := 18374967735336628416
def w315 : Nat := 18377781652132396810
def w316 : Nat := 18377782339327164330
def w317 : Nat := 18384256633160204288
def w318 : Nat := 18384294162584445474
def w319 : Nat := 18419899089289257120
def w320 : Nat := 18420003886491303920
def w321 : Nat := 18424132252006853290
def w322 : Nat := 18442521880339415040
def w323 : Nat := 18445899429735890892
def w324 : Nat := 18446463474906169344
def w325 : Nat := 18446463479201071104
def w326 : Nat := 18446475797167276032
def w327 : Nat := 18446518678120759296
def w328 : Nat := 18446518897164091392
def w329 : Nat := 18446727580782489840
def w330 : Nat := 18446743193241255936
def w331 : Nat := 18446743197536157696
def w332 : Nat := 18446743854666153984
def w333 : Nat := 18446744009032397040
def w334 : Nat := 18446744009285038320
def w335 : Nat := 876173380812
def w336 : Nat := 879609302220
def w337 : Nat := 16492674416640
def w338 : Nat := 56075093081856
def w339 : Nat := 56079371271936
def w340 : Nat := 224300372066304
def w341 : Nat := 224300372118732
def w342 : Nat := 224300372131584
def w343 : Nat := 224303808040140
def w344 : Nat := 224304650321664
def w345 : Nat := 225395588779212
def w346 : Nat := 268276542271728
def w347 : Nat := 280594508414976
def w348 : Nat := 280594508480256
def w349 : Nat := 22519028934246640
def w350 : Nat := 26740122793738240
def w351 : Nat := 45300909867069680
def w352 : Nat := 47850746051952640
def w353 : Nat := 49258120935833600
def w354 : Nat := 62205969867538432
def w355 : Nat := 67554681621053600
def w356 : Nat := 71776995251257548
def w357 : Nat := 71776999529499852
def w358 : Nat := 71833289370894336
def w359 : Nat := 72001514649944064
def w360 : Nat := 217020570003308544
def w361 : Nat := 578721382704613384
def w362 : Nat := 768438411859724970
def w363 : Nat := 790956410001820330
def w364 : Nat := 791132331862305450
def w365 : Nat := 864704322795998208
def w366 : Nat := 868068879917383692
def w367 : Nat := 868085372591804172
def w368 : Nat := 1080880403243335680
def w369 : Nat := 1080880407521591040
def w370 : Nat := 1081092385900859136
def w371 : Nat := 1082287778378878720
def w372 : Nat := 1085086086759186432
def w373 : Nat := 1085086087011827724
def w374 : Nat := 1085086099644088320
def w375 : Nat := 1085086099896729600
def w376 : Nat := 1085099229611753472
def w377 : Nat := 1085102528146636800
def w378 : Nat := 1085102541031538688
def w379 : Nat := 1107604033614315520
def w380 : Nat := 1130138524430831360
def w381 : Nat := 1157442765409226768
def w382 : Nat := 2314885530818453536
def w383 : Nat := 2373397004176850944
def w384 : Nat := 2373432325987901472
def w385 : Nat := 2373661917759729904
def w386 : Nat := 2482084218234086002
def w387 : Nat := 2521734316937904128
def w388 : Nat := 2521771846362145314
def w389 : Nat := 3038287259199220266
def w390 : Nat := 3386758597617659648
def w391 : Nat := 3612504973555937826
def w392 : Nat := 3617008641903833650
def w393 : Nat := 3674994466244001792
def w394 : Nat := 3689327842416599072
def w395 : Nat := 3689348594839584768
def w396 : Nat := 3689348595698565120
def w397 : Nat := 3689573114254983168
def w398 : Nat := 3689573114255048448
def w399 : Nat := 3746714292041220300
def w400 : Nat := 5832250510525092080
def w401 : Nat := 6076574518398440532
def w402 : Nat := 6125175870115086080
def w403 : Nat := 6148834061815450624
def w404 : Nat := 6149045168047980544
def w405 : Nat := 6149045168048032972
def w406 : Nat := 6149045168048045824
def w407 : Nat := 6149085832798400764
def w408 : Nat := 6292939354454429440
def w409 : Nat := 6510703859954526890
def w410 : Nat := 6845575888801652480
def w411 : Nat := 6845751810662137600
def w412 : Nat := 6868093886943747840
def w413 : Nat := 6872388167045980320
def w414 : Nat := 8598835140058480640
def w415 : Nat := 9982380893111093896
def w416 : Nat := 10127624197330734220
def w417 : Nat := 10344204881128980360
def w418 : Nat := 11551909312352788560
def w419 : Nat := 11596770073971261680
def w420 : Nat := 12153149036796881064
def w421 : Nat := 12273996737791000320
def w422 : Nat := 12297654929491364864
def w423 : Nat := 12297906648934707440
def w424 : Nat := 12297906700474315004
def w425 : Nat := 12297917687000660730
def w426 : Nat := 12297923206033571840
def w427 : Nat := 12317625359191310080
def w428 : Nat := 12320159733493923840
def w429 : Nat := 12538212680541974016
def w430 : Nat := 12826447454807306752
def w431 : Nat := 12898506148373639936
def w432 : Nat := 13455272147882261178
def w433 : Nat := 13522676909089619968
def w434 : Nat := 14468034567615334600
def w435 : Nat := 14754017507706719424
def w436 : Nat := 14757170955159601152
def w437 : Nat := 14757170958595522560
def w438 : Nat := 14757170958595574988
def w439 : Nat := 14757227033688552396
def w440 : Nat := 14757382013288497356
def w441 : Nat := 14757382064828104908
def w442 : Nat := 14757394382794312908
def w443 : Nat := 14757451330624684032
def w444 : Nat := 14757451330624749312
def w445 : Nat := 14771749603187294208
def w446 : Nat := 14973571339666640844
def w447 : Nat := 14973624116224786380
def w448 : Nat := 15046526358548119552
def w449 : Nat := 15602958991285082248
def w450 : Nat := 16073065598850891776
def w451 : Nat := 17005851681654631424
def w452 : Nat := 17294087276527091712
def w453 : Nat := 17316428875798958160
def w454 : Nat := 17316605484854210800
def w455 : Nat := 17352633251089412096
def w456 : Nat := 17361641477096079360
def w457 : Nat := 17361654675277934832
def w458 : Nat := 17364378964444490410
def w459 : Nat := 17438203843052630528
def w460 : Nat := 17651002172490708212
def w461 : Nat := 17676628541544857600
def w462 : Nat := 17723071912712929280
def w463 : Nat := 17724480017741250730
def w464 : Nat := 17798497310884296448
def w465 : Nat := 18014673391583296000
def w466 : Nat := 18230567928384712944
def w467 : Nat := 18298368282336484608
def w468 : Nat := 18374910780043689984
def w469 : Nat := 18374910784321880064
def w470 : Nat := 18374910784321932288
def w471 : Nat := 18374910784338644172
def w472 : Nat := 18374967074180038656
def w473 : Nat := 18377688880838781610
def w474 : Nat := 18397292786619535440
def w475 : Nat := 18397485888349208560
def w476 : Nat := 18401706982208700160
def w477 : Nat := 18423944604885647360
def w478 : Nat := 18437172829282500352
def w479 : Nat := 18441395830107471820
def w480 : Nat := 18442240478376099840
def w481 : Nat := 18442508690493862896
def w482 : Nat := 18442518585846853872
def w483 : Nat := 18442521935921344752
def w484 : Nat := 18443912766842859760
def w485 : Nat := 18446462603027808000
def w486 : Nat := 18446463479201123532
def w487 : Nat := 18446465901562629888
def w488 : Nat := 18446475797167279116
def w489 : Nat := 18446479091407257600
def w490 : Nat := 18446479108587061248
def w491 : Nat := 18446519769042518016
def w492 : Nat := 18446519773337419776
def w493 : Nat := 18446550907555369040
def w494 : Nat := 18446687998616469504
def w495 : Nat := 18446726829415854160
def w496 : Nat := 18446727581035131120
def w497 : Nat := 18446730815145508848
def w498 : Nat := 18446740710750158076
def w499 : Nat := 18446740762289762544
def w500 : Nat := 18446744009285042160
def w501 : Nat := 18446744073709486080

def s0_T : Nat := 434041037028460038
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8,16,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w145,w116],[w75,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w3,w4,w145],[w75,w3,w4],[w1,w4,w116],[w22,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 4 [4112]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1736164148113840152
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s1_d_2 : List (List Nat) := [[w26,w113,w4],[w1,w3,w305],[w1,w3,w163],[w1,w3,w460],[w1,w289,w3],[w1,w164,w4],[w278,w1,w4],[w1,w434,w4],[w392,w1,w4],[w75,w29,w3],[w3,w299,w4],[w389,w3,w4],[w420,w3,w4],[w401,w3,w4],[w22,w17,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 15 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w26,w1,w3,w4],[w1,w3,w113,w4],[w10,w1,w3,w4],[w139,w1,w3,w4],[w18,w1,w3,w4],[w1,w3,w4,w145],[w75,w1,w3,w4],[w29,w1,w3,w4],[w1,w184,w3,w4],[w1,w3,w4,w116],[w22,w1,w3,w4],[w17,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 15) (nx := s1_x_2) (decHints s1_P 17 [12734510242861429262,28423090]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (decHints s1_P 12 [204618808509216]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w1,w289],[w299,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w113,w4],[w139,w1,w4],[w1,w184,w4],[w17,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w3,w298],[w88,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w3,w113,w4],[w10,w3,w4],[w18,w3,w4],[w29,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 13744632839234567870
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,128]
def s6_QM : List Nat := [1,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w29,w113],[w139,w145]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w1,w113,w4],[w139,w1,w4],[w1,w3,w145],[w29,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 4 [272]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 7318461065330714
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16]
def s7_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 8191 3 13 8192 67117057 549755813887 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [142]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 48414434739880108
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 119347211219239336
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32,128,256]
def s9_QM : List Nat := [1,2,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [3326]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 477951803420444322
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false),(1085102592571150095,4,[3,0,1],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[3,1,2],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(2,[(2,0,2)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(2,0,1)]),(2,[(2,1,2)]),(0,[(3,1,2)]),(2,[(2,0,2),(2,1,2)]),(0,[(1,1,2)]),(1,[(0,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,5,7,9,10],[0,2,3,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,32,128,512,1024]
def s10_QM : List Nat := [1,4,8,16,64,256,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 16 16 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,2,3,10,11,16,17,13,7,25,6,8,18,19,21],[22,23,26,12,20,28,29,30,31,5,9,24,27,35,4,14],[15,32,33,34,36]]
def s10_d_2 : List (List Nat) := [[w22,w226,w105],[w22,w181,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [8]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w261,w22,w1,w0],[w75,w22,w1,w315],[w75,w22,w1,w105],[w22,w1,w105,w0],[w22,w1,w3,w105],[w22,w1,w105],[w75,w22,w226,w0],[w75,w22,w181,w0],[w1,w311,w116,w0],[w22,w27,w103,w1],[w22,w1,w168,w0],[w22,w1,w4,w464],[w22,w1,w429,w4],[w260,w181,w4,w0],[w22,w27,w1,w190],[w22,w282,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 12 [78642066915396]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 16 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w1,w3,w4,w465,w0],[w261,w1,w3,w4,w0],[w75,w1,w3,w4,w315],[w75,w1,w3,w4,w105],[w1,w3,w4,w105,w0],[w1,w3,w4,w105],[w75,w22,w1,w0],[w75,w27,w1,w3,w0],[w1,w3,w4,w311,w0],[w22,w103,w1,w4,w0],[w27,w103,w1,w3,w4],[w1,w3,w4,w168,w0],[w22,w33,w1,w4,w0],[w361,w22,w1,w4,w0],[w22,w1,w226,w4,w0],[w260,w22,w1,w4,w0],[w22,w181,w1,w4,w0],[w365,w22,w1,w4,w0],[w22,w1,w4,w190,w0],[w22,w27,w1,w0],[w282,w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 16) (nx := s10_x_3) (decHints s10_P 72 [1029419480216192576,12948613501606474907,11575940756170782132,1178566920560424059,14179215140774262187,11533075205121159429,3509]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 21 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w1,w3,w4,w145,w0],[w75,w1,w3,w4,w0],[w103,w1,w3,w4,w0],[w33,w1,w3,w4,w0],[w22,w1,w4,w0],[w27,w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 21) (nx := s10_x_4) (decHints s10_P 131 [1377732066225816320,219287745803204144,13593928964907703,1955242860404736153,1959596010560822033,13905727181548560826,12847291653457850417,10112124882181274811,3183493760613200352,12817289280585581367,565975942440886]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 6 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 6) (nx := s10_x_5) (decHints s10_P 18 [12817591032409972782,20134768153]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 1777260121788389546
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[0,1,3],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(2,0,1)]),(0,[(3,1,2)]),(1,[(1,0,1)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,11,12],[0,2,4,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,2048,4096]
def s11_QM : List Nat := [1,4,16,64,256,512,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,2,0,3,11,8,13,4,5,6,7,12,14,9,24,15],[19,16,17,18,25,10,20,21,22,23,26,27,28]]
def s11_d_1 : List (List Nat) := [[w1,w430]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w23,w1,w294],[w272,w1,w45],[w22,w1,w290]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [4]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 3 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w10,w1,w3,w459],[w23,w1,w163,w0],[w1,w3,w294,w0],[w390,w1,w3,w0],[w1,w451,w4,w0],[w272,w1,w4,w0],[w1,w164,w45,w0],[w18,w1,w431,w4],[w1,w290,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 3) (nx := s11_x_2) (decHints s11_P 7 [27123561539]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 9 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w10,w1,w113,w4,w0],[w1,w3,w298,w4,w0],[w381,w1,w3,w4,w0],[w382,w1,w3,w4,w0],[w10,w1,w3,w305,w0],[w10,w1,w3,w163,w0],[w1,w3,w163,w4,w0],[w1,w3,w163,w0],[w10,w17,w1,w4,w0],[w18,w1,w164,w4,w0],[w1,w3,w164,w4,w0],[w1,w164,w4,w0],[w278,w18,w1,w4,w0],[w29,w18,w1,w3,w0],[w17,w18,w1,w3,w0],[w1,w3,w88,w4,w0],[w1,w432,w3,w4,w0],[w281,w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 9) (nx := s11_x_3) (decHints s11_P 32 [1276219988087479856,361848398303415041,45941981520]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 18 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w1,w3,w113,w4,w0],[w10,w1,w3,w4,w0],[w18,w1,w3,w4,w0],[w29,w1,w3,w4,w0],[w17,w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 18) (nx := s11_x_4) (decHints s11_P 107 [6994291432808645632,16234098985781850663,1009941160853485232,13672008933664784475,12745629125556833969,12713573847549975315,1054212716079753747,2462077019221967281,12876319169384394795,18]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 5 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 5) (nx := s11_x_5) (decHints s11_P 16 [72587674898139968,647755]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 9851774511022115000
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,3,[0,2,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,32,128,2048,32768]
def s12_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9870352142957185274
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s13_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 10004899234850573016
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,5,[3,0,2],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,5,[3,0,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,16,64,128,512,2048,32768]
def s14_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [2558]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 10085965265112697848
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,3,1],false),(18374966859414961920,3,[2,1,0],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,256,512,2048,32768]
def s15_QM : List Nat := [1,2,4,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 8 8 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,2,3,1,8,9,4,5,6,7,10,11,12]]
def s15_d_2 : List (List Nat) := [[w26,w4,w190],[w26,w312,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 2 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w1,w3,w4,w190],[w1,w3,w312,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (decHints s15_P 2 [84]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w1,w3,w4,w116,w0],[w22,w1,w3,w4,w0],[w1,w9,w3,w4,w0],[w23,w1,w3,w4,w0],[w27,w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 13 [440016588514054]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 5 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 5) (nx := s15_x_4) (decHints s15_P 16 [1203070321240703806,6930]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 12154274953883855020
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 12172289627275438316
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s17_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12303458967907904190
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,7,9,11,13,15],[0,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,128,512,2048,8192,32768]
def s18_QM : List Nat := [1,64,256,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [142]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 12304021926451391168
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [64,128,512,2048,8192,32768]
def s19_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 12387902749430950890
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,6,7,8,9,11,13,15],[0,2,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64,128,256,512,2048,8192,32768]
def s20_QM : List Nat := [1,4,16,1024,4096,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [3582]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 12608582498477846266
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,15],[0,2,8,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,32768]
def s21_QM : List Nat := [1,4,256,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [142]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 16918030148870662856
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s22_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 (ofL [72340172838076673,0]) (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w1,w3,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 7505859078433418
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,5,13),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,7,[0,1,4,2],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (67555025218437360,5,[0,1,4],false) := mkSlice (w := 4) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (12297829382473034410,4,[4,2,3,1],true) := mkSlice (w := 1) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (2459565876494606882,3,[4,2,3],true) := mkSlice (w := 1) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,7,[0,1,4,2],false),(3689348814741910323,7,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(67555025218437360,5,[0,1,4],false),(3472328296227680304,5,[0,3,4],false),(12297829382473034410,4,[4,2,3,1],true),(71776119077928960,4,[0,1,2],false),(3689292520605548544,4,[0,2,3],false),(2459565876494606882,3,[4,2,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(0,0,3)]),(2,[(0,0,3)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(1,[(3,0,3)]),(2,[(3,0,3)]),(5,[(0,0,2)]),(4,[(0,0,2)]),(5,[(3,0,2)]),(4,[(3,0,2)]),(0,[(0,0,2),(1,1,4)]),(0,[(0,0,2),(3,0,2)]),(0,[(1,0,2),(3,1,3)]),(5,[(1,0,2)]),(4,[(1,0,2)]),(2,[(2,0,3),(3,0,3)]),(5,[(2,0,2)]),(0,[(3,1,3),(2,0,2)]),(4,[(2,0,2)]),(4,[(0,0,2),(1,1,3)]),(5,[(0,0,2),(1,1,3)]),(7,[(3,1,2)]),(4,[(1,0,2),(3,1,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,7,9,11,13,15,17,19,20],[0,2,4,5,6,8,10,12,14,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,128,512,2048,8192,32768,131072,524288,1048576]
def s23_QM : List Nat := [1,4,16,32,64,256,1024,4096,16384,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 35 35 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[5,3,8,4,7,6,11,18,17,19,10,22,15,21,12,1],[31,33,0,35,37,14,26,13,36,45,28,40,30,39,42,9],[20,51,69,2,41,43,48,52,59,60,64,38,66,24,32,53],[54,71,73,76,77,78,79,80,83,16,25,27,29,46,55,56],[58,61,62,63,65,70,72,81,86,44,47,57,68,75,82,85],[101,23,49,67,74,84,87,90,93,50,88,89,92,99,100,104],[109,110,115,122,123,126,127,91,96,97,103,105,106,107,108,111],[112,113,116,117,120,121,124,125,128,129,130,131,132,133,136,141],[34,94,95,98,102,114,118,119,134,135,137,138,139,140,142,143]]
def s23_d_3 : List (List Nat) := [[w44,w83,w0,w2],[w44,w17,w43,w2],[w83,w1,w43,w2],[w256,w1,w43,w2],[w79,w1,w131,w2],[w83,w1,w131,w2],[w256,w1,w131,w2],[w205,w1,w96,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 8 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w18,w1,w187,w0,w2],[w83,w18,w1,w0,w2],[w17,w18,w1,w43,w2],[w413,w1,w3,w4,w0],[w17,w60,w49,w1,w0],[w44,w112,w4,w0,w2],[w44,w79,w3,w0,w2],[w44,w3,w4,w43,w2],[w44,w17,w49,w0,w2],[w1,w112,w4,w43,w2],[w83,w49,w1,w0,w2],[w79,w1,w3,w43,w2],[w17,w49,w1,w43,w2],[w17,w1,w43,w2],[w1,w4,w43,w479,w2],[w349,w1,w3,w43,w2],[w138,w18,w1,w0,w2],[w258,w17,w18,w1,w2],[w17,w60,w8,w1,w0],[w72,w17,w60,w1,w0],[w124,w17,w18,w1,w2],[w44,w53,w4,w0,w2],[w1,w53,w4,w43,w2],[w79,w1,w143,w0,w2],[w161,w1,w53,w4,w0],[w271,w8,w1,w4,w0],[w8,w1,w53,w93,w0],[w124,w8,w1,w53,w4],[w8,w1,w4,w131,w2],[w83,w8,w1,w7,w0],[w1,w53,w4,w131,w2],[w83,w1,w143,w0,w2],[w1,w143,w4,w131,w2],[w1,w4,w131,w2],[w83,w1,w7,w0,w2],[w53,w4,w50,w0,w2],[w44,w17,w8,w0,w2],[w17,w8,w1,w43,w2],[w17,w71,w8,w1,w0],[w271,w161,w1,w4,w0],[w17,w161,w1,w4,w0],[w138,w8,w1,w4,w0],[w17,w8,w1,w93,w0],[w124,w17,w8,w1,w4],[w138,w8,w1,w93,w0],[w17,w8,w7,w50,w0],[w44,w17,w8,w7,w0],[w72,w17,w71,w1,w0],[w44,w17,w6,w0,w2],[w17,w1,w7,w43,w2],[w109,w17,w1,w7,w2],[w44,w17,w62,w0,w2],[w112,w4,w50,w0,w2],[w3,w4,w50,w43,w2],[w409,w3,w4,w0,w2],[w205,w1,w4,w0,w2],[w58,w159,w1,w0,w2],[w205,w109,w1,w4,w2],[w355,w109,w1,w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 8) (nx := s23_x_3) (decHints s23_P 36 [71416294095237135,15976998900778709147,12883031278627434707,15616435966634410693,364867598771]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 59 = s23_d_4.length := by decide +kernel
def s23_d_5 : List (List Nat) := [[w18,w1,w85,w3,w0,w2],[w18,w1,w112,w4,w0,w2],[w79,w18,w1,w3,w0,w2],[w18,w1,w3,w4,w43,w2],[w49,w1,w3,w4,w0,w198],[w60,w49,w1,w3,w4,w0],[w17,w49,w18,w1,w0,w2],[w44,w49,w3,w4,w0,w2],[w49,w1,w112,w4,w0,w2],[w1,w112,w4,w0,w2],[w79,w49,w1,w3,w0,w2],[w49,w1,w3,w4,w43,w2],[w1,w3,w4,w43,w2],[w17,w49,w1,w0,w2],[w17,w18,w1,w0,w2,w198],[w394,w18,w1,w4,w0,w2],[w18,w1,w3,w7,w0,w198],[w18,w1,w3,w93,w0,w2],[w258,w18,w1,w3,w4,w2],[w18,w1,w3,w235,w0,w2],[w203,w60,w1,w3,w4,w0],[w203,w17,w18,w1,w0,w2],[w17,w60,w18,w1,w0,w2],[w60,w18,w1,w3,w7,w0],[w60,w8,w1,w3,w4,w0],[w72,w60,w1,w3,w4,w0],[w17,w60,w1,w0,w2],[w18,w1,w53,w4,w0,w2],[w17,w18,w8,w1,w0,w2],[w18,w8,w1,w3,w7,w0],[w17,w18,w1,w0,w2,w135],[w217,w18,w1,w4,w0,w2],[w124,w18,w1,w3,w4,w2],[w72,w17,w18,w1,w0,w2],[w72,w18,w1,w3,w7,w0],[w17,w6,w18,w1,w0,w2],[w18,w3,w7,w50,w0,w2],[w44,w18,w3,w7,w0,w2],[w29,w1,w187,w4,w0,w2],[w1,w85,w187,w4,w0,w2],[w1,w187,w4,w0,w2],[w29,w1,w53,w4,w0,w2],[w49,w1,w53,w4,w0,w2],[w79,w1,w53,w4,w0,w2],[w6,w8,w1,w53,w4,w0],[w6,w1,w53,w4,w0,w2],[w8,w1,w53,w4,w0,w135],[w8,w1,w143,w4,w0,w2],[w83,w8,w1,w4,w0,w2],[w270,w8,w1,w53,w4,w0],[w8,w1,w53,w7,w4,w0],[w152,w8,w1,w53,w4,w0],[w1,w143,w53,w4,w0,w2],[w1,w143,w4,w0,w2],[w83,w1,w53,w4,w0,w2],[w83,w1,w4,w0,w2],[w270,w1,w53,w4,w0,w2],[w1,w53,w7,w4,w0,w2],[w44,w8,w3,w4,w0,w2],[w8,w1,w112,w4,w0,w2],[w8,w1,w3,w4,w43,w2],[w17,w49,w8,w1,w0,w2],[w79,w8,w1,w3,w7,w0],[w83,w79,w1,w4,w0,w2],[w79,w1,w3,w7,w0,w2],[w71,w8,w1,w3,w4,w0],[w17,w6,w8,w1,w4,w0],[w161,w8,w1,w3,w4,w0],[w161,w1,w3,w4,w0],[w17,w8,w1,w4,w0,w135],[w217,w8,w1,w4,w0],[w8,w1,w3,w93,w4,w0],[w8,w1,w3,w93,w0],[w124,w8,w1,w3,w4],[w17,w8,w1,w7,w0,w2],[w17,w8,w1,w7,w0],[w8,w3,w4,w50,w0,w2],[w8,w3,w7,w4,w50,w0],[w44,w8,w3,w7,w4,w0],[w8,w1,w423,w3,w4,w0],[w138,w1,w4,w0,w2],[w17,w1,w93,w0,w2],[w124,w17,w1,w4,w2],[w138,w1,w93,w4,w0,w2],[w138,w1,w93,w0,w2],[w17,w1,w235,w0,w2],[w72,w71,w1,w3,w4,w0],[w72,w17,w6,w1,w4,w0],[w72,w17,w1,w7,w0],[w17,w6,w71,w1,w0,w2],[w17,w71,w1,w0,w2],[w71,w1,w3,w7,w0,w2],[w17,w6,w1,w7,w0,w2],[w44,w6,w3,w4,w0,w2],[w17,w49,w1,w7,w0,w2],[w17,w1,w7,w50,w0,w2],[w44,w17,w1,w7,w0,w2],[w44,w17,w1,w0,w2],[w17,w62,w1,w7,w0,w2],[w1,w112,w7,w4,w0,w2],[w1,w3,w7,w4,w43,w2],[w49,w3,w4,w50,w0,w2],[w159,w1,w7,w4,w0,w2],[w109,w1,w3,w7,w4,w2],[w159,w1,w4,w0,w2],[w109,w1,w3,w4,w2],[w44,w62,w3,w4,w0,w2],[w284,w1,w300,w4,w0,w2],[w1,w300,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 59) (nx := s23_x_4) (decHints s23_P 446 [13839281115123211147,11244365408781458178,13095921262515982140,18000518667509806974,17362257220218076192,16283113487499607449,11461410004763848816,7839702653124516284,15334805548013766339,7116446830228058117,13840916724353555789,6728431679684163590,8481879981738736305,17802360647523241819,8081444965605818960,18190879465960174863,17705936508718987535,13194827645983611665,11597463681503180213,17304758054306694159,1060363581246749953,14894827902999400301,17450831488722246663,15140975796046394001,15294527948169423577,4777142890659945768,13883791094729204772,155779891636654183,18219892395522970416,2945308830280589760,52841566773079037,3148269783317459613,12745750868989260018,2480193855980750518,1154811228853070592,7061645259916309279,3098613999339776690,225036521595142187,14427878973903853152,13979740725336395818,2025611305478508794,7412200469089417984,17568295289044991247,2602850919883939745,5531264569332331714,18139287524421529903,2717741348538879746,2]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 109 = s23_d_5.length := by decide +kernel
def s23_d_6 : List (List Nat) := [[w29,w18,w1,w3,w0,w2],[w49,w18,w1,w3,w4,w0,w2],[w49,w1,w3,w4,w0,w2],[w18,w1,w3,w4,w0,w2,w198],[w203,w18,w1,w3,w4,w0,w2],[w60,w18,w1,w3,w4,w0,w2],[w60,w1,w3,w4,w0,w2],[w18,w8,w1,w3,w4,w0,w2],[w18,w1,w3,w4,w0,w2,w135],[w72,w18,w1,w3,w4,w0,w2],[w6,w18,w1,w3,w4,w0,w2],[w17,w18,w1,w0,w2],[w18,w1,w3,w7,w0,w2],[w62,w1,w3,w4,w0,w2],[w29,w1,w3,w4,w0,w2,w493],[w29,w1,w85,w3,w4,w0,w2],[w1,w85,w3,w4,w0,w2],[w29,w8,w1,w3,w4,w0,w2],[w72,w29,w1,w3,w4,w0,w2],[w8,w1,w53,w4,w0,w2],[w1,w53,w4,w0,w2],[w49,w8,w1,w3,w4,w0,w2],[w79,w8,w1,w3,w4,w0,w2],[w79,w1,w3,w4,w0,w2],[w6,w8,w1,w3,w4,w0,w2],[w6,w8,w1,w3,w4,w0],[w8,w1,w3,w4,w0,w135],[w17,w8,w1,w4,w0,w2],[w8,w1,w3,w7,w4,w0,w2],[w8,w1,w3,w7,w4,w0],[w152,w8,w1,w3,w4,w0],[w17,w1,w4,w0,w2,w135],[w217,w1,w4,w0,w2],[w1,w3,w93,w4,w0,w2],[w1,w3,w93,w0,w2],[w124,w1,w3,w4,w2],[w1,w3,w235,w4,w0,w2],[w72,w6,w1,w3,w4,w0],[w72,w17,w1,w4,w0,w2],[w72,w1,w3,w7,w4,w0],[w6,w71,w1,w3,w4,w0,w2],[w71,w1,w3,w4,w0,w2],[w17,w6,w1,w4,w0,w2],[w6,w1,w3,w7,w4,w0,w2],[w17,w1,w7,w0,w2],[w49,w1,w3,w7,w4,w0,w2],[w1,w3,w7,w4,w50,w0,w2],[w1,w3,w4,w50,w0,w2],[w44,w1,w3,w7,w4,w0,w2],[w44,w1,w3,w4,w0,w2],[w62,w1,w3,w7,w4,w0,w2],[w1,w425,w3,w4,w0,w2],[w284,w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 109) (nx := s23_x_5) (decHints s23_P 1122 [12754443736190235872,14537833740154637745,16933666407024689587,9278323012637167414,2270144711970547558,15448704673616109319,3526529963445653269,415949651402879007,14827552235049943045,3136126802733680782,11169051311045936776,3516217333822507023,1296686348006070303,6774502399278427004,140754470585353187,17374765282498590223,3697703560864195488,18184144882691412332,13859039504251420796,9359998679592226901,6164044795166765752,10515999038028910717,4148765260632236535,1988733505134749269,11313572344882040085,3174982474456083831,11671653529867647954,12252900203268344587,2495522753033473826,13974721835938029517,3404171300253089291,5751642129735316001,3452967467012804390,16354518009573659149,873549135310426113,1038561301604415211,2167019845264053881,1249220250366689552,2255285218825751741,3393830844850332150,284044613838119263,4545290987640012612,10890280179933933683,3891216440450032247,2468806579534820249,11053631140629407007,17599824284317253935,16169965494220288465,4563260450655962704,8746824414709349462,6994676969431800081,2621714008932027924,2338198325757289030,2607352383445987360,8354928422000863246,9507711456946167840,2098134567762457826,4747079817262030805,17702344761572450622,2823674442893361427,235367035104635710,13099878546973540369,3324185544465077338,1433303639274957903,2167326689470833758,16227579258535539170,14995586385463684641,2635715953245159861,5828014164151649041,6073736669437435695,10205976957566991,2972124107101070075,3436545561877225743,9435640517887111455,17357597482373149106,14218726109892141328,1317636159767331255,1228144811485175361,7145852741734915072,9640107006429059072,6668194062198291519,16179219230131094976,2248055649168045040,13269908138536603493,17683998589645796082,14861683073326198739,2175888521323082747,16407450373299828015,17657856795025280515,18320428007367266082,13785253749070419252,6536214344980443153,5812928126752504622,1519062936999739472,18137494564551479312,13907138744718218021,7187832296115750131,3585361251868327856,2025523739415478544,5700425847217061151,17683998983732572609,2450487429620191044,1153204436738572416,5040150238179107970,1153260443562016802,18984365855078]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 53 = s23_d_6.length := by decide +kernel
def s23_d_7 : List (List Nat) := [[w18,w1,w3,w4,w0,w2],[w29,w1,w3,w4,w0,w2],[w8,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w2,w135],[w72,w1,w3,w4,w0,w2],[w6,w1,w3,w4,w0,w2],[w17,w1,w4,w0,w2],[w1,w3,w7,w4,w0,w2],[w152,w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 53) (nx := s23_x_6) (decHints s23_P 449 [10055494729030700684,980618665986077580,2177692595152229057,148440730137766972,16365534653013614640,13570440220432375297,10028960902555178783,3882196156022665952,11538469765142034656,11187205365403023965,3331313871601206790,14728525733806656963,12595935807051734587,4484299503467695918,2586111344677734415,1517226290000348453,2458171694292801039,2378147997711142436,8939961018069844465,16226806874358472961,16222249131846988098,1445117617353318656,1953402192879555342,15195737844712989773,17383404377315885607,6833297782078890385,10169673662312284909,12595938467060108084,14180520590228778322,3377367784232984269,1235335590811180525,4689515064227449666,2175766527131793632,14988857012443535119,1124718060723445259,17346812407256527356,17374825854675312880,1576312697104936337,3674958050103418416,12821996426634539793,10233038253319001824,16156065658135581155,529076318175288]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 9 = s23_d_7.length := rfl
def s23_d_8 : List (List Nat) := [[w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 9) (nx := s23_x_7) (decHints s23_P 28 [2196590639973080651,5448280549073096091,10105020363228019531,511413420]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 47477650832796844
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,19,27),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s24_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s24_B s8_B s8_L (by decide +kernel)
def s24_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(14757395258967641292,4,[4,3,2,0],true),(18374966859414961920,4,[0,1,2,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,5,7,10,11,13,15,19,21,23],[0,1,4,6,8,9,12,14,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,32,128,1024,2048,8192,32768,524288,2097152,8388608]
def s24_QM : List Nat := [1,2,16,64,256,512,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,2,1,3]]
def s24_d_4 : List (List Nat) := [[w22,w1,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 6 [1061392]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 9839231351089002696
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (71777214294589695,6,[1,0,4,2],false) := mkSlice (w := 0) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (281470681808895,4,[2,1,0,3],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s25_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (23925738098196565,5,[1,2,4],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
def s25_Z : List SliceD := [(71777214294589695,6,[1,0,4,2],false),(6148914691236517205,6,[2,1,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(1229782938247303441,5,[2,3,4],false),(281470681808895,4,[2,1,0,3],false),(1085102592571150095,4,[0,1,4,3],false),(17361641481138401520,4,[1,0,3,4],false),(4222189076152335,3,[0,4,1],false),(71776119077928960,3,[2,1,0],true),(1085086035472220160,3,[3,1,0],true),(23925738098196565,5,[1,2,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(0,0,3)]),(2,[(0,1,3)]),(3,[(0,0,2)]),(1,[(1,0,3)]),(2,[(1,1,3)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(1,[(3,0,3)]),(2,[(3,1,3)]),(3,[(3,0,2)]),(10,[(0,1,2)]),(10,[(1,1,2)]),(1,[(2,0,3),(3,0,3)]),(2,[(2,1,3),(3,1,3)]),(3,[(2,0,2),(3,0,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,6,7,11,12,13,14,15,16,17,19,23,27,31],[0,1,2,4,5,8,9,10,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,64,128,2048,4096,8192,16384,32768,65536,131072,524288,8388608,134217728,2147483648]
def s25_QM : List Nat := [1,2,4,16,32,256,512,1024,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 25 25 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[4,1,3,5,0,2,6,7,16,12,9,15,25,26,27,8],[19,28,10,11,13,14,17,18,20,21,22,23,24]]
def s25_d_3 : List (List Nat) := [[w26,w4,w323,w2],[w257,w26,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 2 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w139,w3,w4,w55,w2],[w1,w3,w4,w323,w2],[w257,w1,w3,w4,w2],[w259,w139,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 2) (nx := s25_x_3) (decHints s25_P 2 [11035]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 4 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w1,w3,w4,w55,w2],[w259,w1,w3,w4,w2],[w152,w78,w1,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 4) (nx := s25_x_4) (decHints s25_P 24 [13741525556165024731,13893517373281941094,113]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 3 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w1,w3,w7,w4,w0,w2],[w1,w3,w4,w0,w2,w41],[w152,w1,w3,w4,w0,w2],[w78,w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 3) (nx := s25_x_5) (decHints s25_P 117 [3471873519876410235,8133553721842972420,2355587548423305648,5062292478906905099,1373126278314871622,1046581375311951905,5870225524180590211,13474841142644220432,64884076927947]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 4 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 4) (nx := s25_x_6) (decHints s25_P 15 [12804266720988582625,507950002]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 10005027534113669000
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,7,[3,0,2,4],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (3689292520605548544,5,[3,0,2],false) := mkSlice (w := 16) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (71777214294589695,4,[1,4,2,0],false) := mkSlice (w := 0) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (3472328296227680304,4,[3,0,4],false) := mkSlice (w := 4) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (67555025218437360,3,[1,4,0],false) := mkSlice (w := 4) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_12 : SliceProp true s26_R s26_T (71776119077928960,3,[1,2,0],false) := mkSlice (w := 16) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_13 : SliceProp true s26_R s26_T (17361376567555522560,3,[3,0,1],true) := mkSlice (w := 20) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,7,[3,0,2,4],false),(17361641481138401520,6,[1,0,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(14757395258967641292,5,[0,2,3,4],false),(3689292520605548544,5,[3,0,2],false),(71777214294589695,4,[1,4,2,0],false),(1085102592571150095,4,[0,3,1,4],false),(1229782938247303441,4,[2,3,4],false),(3472328296227680304,4,[3,0,4],false),(4919131752989213764,4,[2,3,4],false),(13889313184910721216,4,[0,3,4],false),(67555025218437360,3,[1,4,0],false),(71776119077928960,3,[1,2,0],false),(17361376567555522560,3,[3,0,1],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_13
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(2,[(0,0,2)]),(0,[(3,1,2)]),(2,[(3,0,2)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(1,[(1,1,2)]),(2,[(1,0,3)]),(1,[(2,1,2)]),(2,[(2,0,3)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(2,[(2,2,3)]),(1,[(3,2,3)]),(7,[(2,0,1)]),(7,[(0,0,2)]),(7,[(3,0,2)]),(2,[(3,0,2),(1,1,4)]),(0,[(3,1,2),(1,0,4)]),(7,[(1,0,1)]),(0,[(3,1,2),(2,0,4)]),(4,[(3,1,2)]),(0,[(3,1,2),(2,0,1)]),(0,[(3,1,2),(0,0,2)]),(0,[(2,0,1),(1,0,1)]),(0,[(3,1,3),(1,0,1)]),(2,[(1,0,3),(3,1,4)]),(0,[(1,0,1),(0,2,4)]),(0,[(1,0,1),(2,2,4)]),(0,[(0,2,3),(1,0,1)]),(0,[(3,2,3),(1,0,1)]),(0,[(1,0,1),(0,3,4)]),(0,[(1,0,1),(2,3,4)]),(0,[(2,0,1),(1,2,4)]),(0,[(2,0,1),(2,2,4)]),(4,[(2,0,1)]),(0,[(0,1,3),(0,0,2)]),(0,[(3,0,2),(0,1,3)]),(0,[(3,1,3),(2,2,4)]),(0,[(3,1,3),(1,0,4)]),(0,[(3,1,3),(3,0,4)]),(0,[(3,1,3),(2,0,4)]),(0,[(3,1,3),(0,0,2)]),(0,[(3,0,2),(3,1,3)]),(0,[(0,0,2),(1,1,4)]),(0,[(0,0,2),(2,1,4)]),(0,[(3,0,2),(0,0,2)]),(4,[(0,0,2)]),(9,[(2,0,1)]),(4,[(3,0,2)]),(4,[(1,1,2)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(4,[(1,0,1)]),(9,[(0,0,2)]),(1,[(2,1,2),(2,3,4)]),(4,[(0,0,1),(1,0,1)]),(2,[(2,0,3),(2,2,4)]),(10,[(3,0,1)]),(0,[(3,1,3),(2,2,4),(0,2,3)]),(0,[(3,1,3),(0,2,3),(1,0,4)]),(0,[(3,1,3),(0,0,3),(1,0,4)]),(0,[(0,2,3),(3,1,3),(2,0,5)]),(0,[(3,1,3),(2,0,4),(0,0,3)]),(0,[(3,1,3),(0,2,3),(1,4,5)]),(4,[(3,0,2),(2,0,2)]),(1,[(0,0,1),(1,1,2)]),(1,[(0,0,1),(3,1,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,8,9,10,11,12,13,14,15,19,20,22,23,25,27,31],[0,1,2,4,5,6,16,17,18,21,24,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,4194304,8388608,33554432,134217728,2147483648]
def s26_QM : List Nat := [1,2,4,16,32,64,65536,131072,262144,2097152,16777216,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 83 83 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[7,10,11,4,6,12,30,2,13,20,1,9,31,29,22,19],[21,24,70,8,0,50,69,36,68,16,18,27,28,97,17,64],[83,59,84,92,95,112,129,157,170,14,96,99,106,153,201,49],[62,89,109,126,198,65,85,86,87,90,93,98,101,102,118,121],[130,148,194,210,224,23,66,88,94,103,105,110,114,115,117,119],[125,127,128,131,134,136,137,144,149,161,162,175,199,202,203,219],[240,3,71,72,91,100,104,107,120,123,132,135,140,145,146,147],[151,152,155,156,168,172,182,184,197,204,205,209,220,223,229,44],[45,47,67,108,111,116,122,124,133,141,143,150,154,158,166,173],[176,177,180,181,183,189,190,192,195,206,207,208,211,212,213,217],[218,222,225,227,228,260,310,34,41,80,113,138,139,142,159,160],[163,165,167,169,171,174,178,185,188,191,193,196,200,214,215,216],[221,226,232,233,234,235,236,237,242,244,287,334,15,32,33,40],[43,53,54,56,63,77,164,179,186,187,230,238,239,241,246,261],[274,275,276,278,283,288,290,332,335,337,355,362,391,26,35,39],[42,46,48,73,231,250,253,256,257,259,262,264,272,280,281,285],[289,291,293,300,301,302,303,304,305,306,307]]
def s26_d_2 : List (List Nat) := [[w26,w461,w0],[w415,w196,w2],[w6,w417,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 3 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w180,w1,w106,w0],[w42,w10,w111,w2],[w75,w26,w0,w67],[w281,w3,w0,w67],[w1,w446,w196,w2],[w212,w6,w3,w20],[w1,w297,w106,w0],[w178,w1,w3,w106],[w33,w1,w3,w463],[w6,w26,w140,w0],[w1,w427,w3,w7],[w212,w6,w26,w0],[w174,w26,w7,w0],[w26,w283,w7,w0],[w42,w6,w111,w3],[w286,w3,w7,w43],[w279,w1,w3,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 3) (nx := s26_x_2) (decHints s26_P 3 [12418140]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 17 = s26_d_3.length := rfl
def s26_d_4_0 : List (List Nat) := [[w216,w1,w0,w148,w2],[w1,w142,w7,w0,w148],[w10,w1,w7,w0,w317],[w383,w10,w1,w0,w2],[w10,w1,w450,w0,w2],[w385,w10,w1,w0,w2],[w10,w1,w296,w7,w0],[w10,w1,w467,w0,w2],[w10,w1,w455,w0,w2],[w273,w10,w1,w7,w0],[w1,w142,w7,w304,w0],[w10,w1,w4,w0,w67],[w386,w1,w4,w0,w2],[w10,w1,w85,w7,w0],[w10,w6,w7,w0,w20],[w10,w1,w7,w0,w68],[w180,w1,w168,w0,w2],[w180,w80,w1,w0,w2],[w10,w33,w1,w106,w0],[w10,w140,w1,w0,w2],[w10,w222,w1,w0,w2],[w10,w110,w1,w0,w2],[w10,w98,w1,w7,w0],[w10,w1,w191,w0,w2],[w10,w179,w1,w0,w2],[w10,w1,w100,w0,w2],[w10,w66,w1,w7,w0],[w10,w6,w7,w50,w0],[w1,w449,w4,w0,w2],[w157,w10,w1,w7,w0],[w10,w111,w4,w0,w2],[w10,w1,w7,w0,w117],[w58,w42,w10,w1,w2],[w274,w1,w4,w0,w2],[w10,w1,w7,w16,w55],[w10,w111,w7,w0,w2],[w82,w42,w10,w1,w2],[w274,w1,w7,w0,w2],[w42,w10,w1,w7,w16],[w10,w1,w7,w0,w318],[w10,w1,w7,w0,w90],[w384,w10,w1,w0,w2],[w10,w224,w1,w0,w2],[w1,w3,w7,w0,w244],[w60,w1,w3,w0,w117],[w412,w1,w3,w0,w2],[w1,w3,w7,w0,w319],[w1,w88,w4,w0,w67],[w1,w88,w7,w16,w0],[w416,w1,w4,w0,w67],[w18,w1,w3,w0,w67],[w1,w3,w45,w0,w67],[w1,w3,w89,w0,w67],[w254,w1,w3,w89,w0],[w1,w3,w7,w0,w67],[w26,w1,w4,w0,w67],[w17,w1,w3,w0,w67],[w1,w3,w115,w0,w67],[w1,w3,w4,w16,w194],[w27,w1,w3,w196,w2],[w178,w418,w3,w0,w2],[w66,w1,w3,w7,w20],[w6,w61,w7,w0,w20],[w6,w3,w7,w57,w20],[w6,w66,w3,w7,w20],[w65,w6,w7,w0,w20],[w42,w6,w3,w4,w20],[w6,w3,w7,w20,w55],[w42,w6,w3,w7,w20],[w65,w1,w7,w0,w68],[w65,w1,w7,w16,w0],[w1,w3,w4,w68,w55],[w1,w3,w7,w68,w55],[w42,w1,w3,w7,w68],[w1,w3,w115,w16,w0],[w34,w1,w3,w115,w0],[w380,w1,w3,w0,w2],[w286,w3,w89,w0,w2],[w1,w3,w100,w0,w54],[w6,w3,w237,w0],[w1,w3,w237,w16,w0],[w269,w1,w3,w115,w0],[w140,w1,w3,w106,w0],[w33,w26,w1,w106,w0],[w64,w33,w1,w3,w106],[w33,w1,w3,w106,w55],[w26,w140,w1,w0,w2],[w6,w140,w1,w3,w0],[w222,w26,w1,w0,w2],[w80,w1,w3,w57,w2],[w6,w26,w80,w0,w2],[w26,w110,w1,w0,w2],[w98,w1,w3,w7,w55],[w6,w1,w3,w191,w0],[w26,w1,w191,w0,w2],[w179,w26,w1,w0,w2],[w64,w179,w1,w3,w2],[w26,w4,w309,w0,w2],[w110,w1,w61,w0,w2],[w98,w1,w61,w7,w0],[w1,w61,w100,w0,w2],[w66,w1,w61,w7,w0],[w6,w61,w7,w50,w0],[w34,w1,w3,w4,w320],[w280,w110,w1,w0,w2],[w110,w1,w3,w57,w2],[w6,w26,w110,w0,w2],[w421,w1,w3,w4,w2],[w280,w1,w100,w0,w2],[w6,w26,w100,w0,w2],[w212,w6,w1,w3,w0],[w1,w3,w4,w117,w57],[w26,w1,w100,w0,w2],[w1,w3,w100,w16,w0],[w70,w66,w1,w3,w7],[w82,w66,w1,w3,w7],[w26,w4,w307,w0,w2],[w174,w26,w4,w0,w2],[w174,w1,w3,w7,w0],[w6,w3,w7,w107,w0],[w58,w42,w6,w1,w3],[w6,w3,w114,w50,w0],[w109,w6,w3,w7,w0],[w6,w3,w7,w0,w316],[w6,w3,w7,w169,w0],[w283,w1,w3,w7,w0],[w6,w111,w3,w7,w0],[w82,w42,w6,w1,w3],[w6,w227,w3,w7,w0],[w26,w7,w107,w0,w2],[w26,w4,w308,w0,w2],[w26,w45,w4,w306,w0],[w26,w4,w169,w0,w2],[w363,w1,w3,w0,w2],[w1,w3,w7,w0,w321],[w177,w26,w4,w0,w2],[w1,w3,w7,w16,w43],[w34,w1,w3,w7,w43],[w1,w3,w7,w244,w43],[w279,w1,w3,w0,w2],[w49,w1,w3,w16,w55],[w159,w1,w7,w16,w0],[w364,w1,w3,w0,w2],[w1,w3,w7,w0,w473],[w1,w295,w7,w16,w0],[w1,w3,w7,w16,w194],[w42,w62,w1,w3,w16],[w26,w7,w169,w0,w2],[w177,w26,w7,w0,w2],[w1,w3,w7,w90,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_0 : LevelN true s26_T 4 s26_d_4_0 := levelStep_fast (nl := 17) (nx := s26_x_3) (decHints s26_P 81 [1286723669735977235,18292737518904790195,854337232557486962,15143466702575513531,10099543372056563190,18234908644633345420,17553933760810397632,16641412141647279846,17996631295184837682,9485]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_1 : List (List Nat) := [[w42,w1,w111,w3,w2],[w42,w1,w3,w7,w90],[w175,w1,w7,w16,w0],[w175,w1,w7,w0,w90],[w1,w3,w458,w16,w0],[w26,w224,w1,w0,w2],[w26,w4,w310,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_1 : LevelN true s26_T 4 s26_d_4_1 := levelStep_fast (nl := 17) (nx := s26_x_3) (decHints s26_P 2 [11388]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4 : List (List Nat) := (s26_d_4_0 ++ s26_d_4_1)
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := (LevelN_append s26_l_4_0 s26_l_4_1)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 157 = s26_d_4.length := by decide +kernel
def s26_d_5_0 : List (List Nat) := [[w1,w185,w4,w0,w148,w2],[w1,w142,w4,w0,w148,w2],[w10,w1,w7,w0,w148,w2],[w10,w1,w4,w0,w317,w2],[w354,w10,w1,w4,w0,w2],[w216,w10,w1,w185,w0,w2],[w216,w10,w1,w0,w2],[w10,w1,w296,w4,w0,w2],[w10,w387,w1,w4,w0,w2],[w10,w1,w185,w7,w0,w2],[w10,w1,w4,w0,w478,w2],[w273,w10,w1,w4,w0,w2],[w10,w1,w142,w7,w0],[w10,w1,w142,w4,w16,w0],[w10,w220,w1,w4,w0,w2],[w10,w1,w4,w0,w94,w2],[w153,w10,w1,w4,w0,w2],[w10,w1,w162,w4,w0,w2],[w10,w62,w1,w4,w0,w2],[w10,w1,w85,w4,w0,w2],[w10,w29,w1,w45,w0,w2],[w10,w29,w1,w7,w0,w2],[w1,w297,w4,w0,w20,w2],[w10,w33,w4,w0,w20,w2],[w10,w6,w4,w0,w20,w2],[w10,w1,w188,w4,w0,w2],[w10,w1,w7,w0,w20,w2],[w78,w10,w1,w0,w20,w2],[w10,w1,w4,w0,w68,w2],[w70,w10,w1,w4,w0,w2],[w33,w180,w1,w4,w0,w2],[w10,w33,w1,w168,w0,w2],[w10,w33,w80,w1,w0,w2],[w10,w80,w1,w4,w0,w2],[w10,w80,w1,w0,w2],[w10,w98,w1,w4,w0,w2],[w10,w1,w225,w4,w0,w2],[w10,w33,w1,w7,w0,w2],[w78,w10,w33,w1,w0,w2],[w10,w71,w1,w4,w0,w2],[w10,w1,w4,w0,w57,w2],[w10,w66,w1,w4,w0,w2],[w10,w6,w1,w7,w4,w0],[w10,w6,w1,w7,w0],[w10,w6,w1,w4,w16,w0],[w10,w1,w4,w107,w0,w2],[w58,w10,w1,w45,w0,w2],[w10,w1,w114,w4,w0,w2],[w157,w10,w1,w4,w0,w2],[w10,w1,w45,w7,w0,w2],[w10,w1,w182,w4,w0,w2],[w82,w10,w1,w4,w0,w2],[w10,w1,w4,w0,w117,w2],[w58,w10,w1,w7,w0,w2],[w10,w1,w4,w50,w0,w2],[w10,w1,w4,w0,w55,w2],[w42,w10,w1,w4,w0,w2],[w10,w1,w7,w4,w16,w0],[w10,w1,w7,w304,w0,w2],[w10,w1,w448,w7,w0,w2],[w10,w1,w7,w50,w0,w2],[w10,w62,w1,w7,w0,w2],[w10,w1,w114,w7,w0,w2],[w10,w1,w7,w0,w55,w2],[w82,w10,w1,w7,w0,w2],[w42,w10,w1,w7,w0,w2],[w10,w1,w7,w16,w0],[w10,w1,w4,w0,w318,w2],[w10,w1,w4,w0,w90,w2],[w207,w10,w1,w4,w0,w2],[w59,w10,w1,w4,w16,w0],[w10,w388,w1,w4,w0,w2],[w10,w1,w288,w4,w0,w2],[w10,w1,w301,w4,w0,w2],[w1,w3,w7,w0,w195,w2],[w1,w3,w4,w195,w2,w28],[w34,w1,w3,w4,w195,w2],[w1,w3,w4,w0,w244,w2],[w350,w1,w3,w4,w0,w2],[w80,w1,w3,w0,w2],[w62,w60,w1,w3,w0,w2],[w1,w3,w4,w0,w476,w2],[w58,w60,w1,w3,w0,w2],[w60,w1,w3,w7,w0],[w60,w1,w3,w4,w16,w0],[w18,w1,w3,w0,w117,w2],[w18,w1,w3,w0,w55,w2],[w18,w1,w3,w7,w16,w0],[w1,w3,w4,w0,w319,w2],[w1,w88,w4,w0,w94,w2],[w1,w162,w88,w4,w0,w2],[w1,w85,w88,w4,w0,w2],[w1,w88,w7,w0,w2],[w1,w88,w4,w16,w0,w2],[w59,w1,w88,w4,w0,w2],[w220,w26,w1,w4,w0,w2],[w29,w1,w3,w4,w0,w67],[w1,w3,w4,w94,w20,w2],[w33,w1,w3,w4,w94,w2],[w1,w3,w45,w0,w94,w2],[w1,w3,w89,w0,w94,w2],[w1,w3,w7,w0,w94,w2],[w1,w3,w4,w0,w67,w94],[w1,w3,w4,w0,w67,w2],[w1,w3,w4,w0,w67],[w254,w1,w3,w4,w0,w94],[w353,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w477,w2],[w153,w26,w1,w4,w0,w2],[w1,w162,w3,w4,w20,w2],[w1,w3,w4,w0,w194,w2],[w62,w1,w3,w4,w16,w0],[w6,w1,w85,w3,w4,w0],[w1,w3,w4,w0,w196,w2],[w1,w85,w3,w45,w0,w2],[w1,w85,w3,w7,w0],[w29,w6,w1,w3,w7,w0],[w157,w29,w1,w3,w0,w2],[w42,w29,w1,w3,w0,w2],[w29,w1,w3,w7,w16,w0],[w1,w3,w4,w0,w474,w2],[w221,w1,w3,w7,w4,w0],[w221,w1,w3,w7,w0],[w178,w3,w4,w0,w20,w2],[w178,w3,w4,w0,w2],[w80,w1,w3,w0,w20,w2],[w65,w33,w4,w0,w20,w2],[w1,w3,w4,w57,w20,w2],[w66,w1,w3,w4,w20,w2],[w6,w1,w3,w7,w0,w20],[w6,w1,w3,w4,w0,w68],[w6,w61,w4,w0,w20,w2],[w6,w3,w4,w57,w20,w2],[w6,w66,w3,w4,w20,w2],[w65,w6,w4,w0,w20,w2],[w6,w3,w7,w4,w0,w20],[w6,w3,w7,w0,w20],[w6,w3,w4,w16,w0,w20],[w6,w3,w4,w0,w68,w20],[w65,w1,w188,w4,w0,w2],[w153,w65,w1,w4,w0,w2],[w65,w1,w7,w0,w20,w2],[w78,w65,w1,w0,w20,w2],[w65,w1,w4,w0,w68,w2],[w70,w65,w1,w4,w0,w2],[w65,w1,w7,w0,w2],[w65,w1,w4,w16,w0,w2],[w59,w65,w1,w4,w0,w2],[w379,w1,w3,w4,w0,w2],[w1,w3,w4,w20,w55,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 157) (nx := s26_x_4) (decHints s26_P 418 [6637131286651351132,7908586021425634765,3465853300918637005,3565759996391164931,1081627797224870163,13874192696726101053,68339813499735567,15033843285128968883,1093014726026261168,2377636389511225586,14047836585125037297,1167414373938844913,3197590361206756835,14099662765371163446,3679987419130321402,3505191614754713887,3467713499622347295,7137978025136605905,17590832670949110047,2238257089695658816,3435038097443598833,4094143654587551502,12766345002478734080,7359463653461066049,3153389587445784644,13596706047909628865,7824151268091359515,17632733078092058411,284766865701486481,18234802176824132475,4574410312936815572,6481831811092035505,14631719631151494187,1244397346156647039,2048886914173088034,2383302536898773492,3109160438173357666,3657481584404072863,4587828474671410395,6988936002705241074,4554250671217254194,3736648200804839972,4266712618477417999,4556998781294578651,3304284305795789110,1437761]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w42,w1,w3,w4,w20,w2],[w1,w3,w7,w4,w0,w68],[w1,w3,w7,w20,w55,w2],[w42,w1,w3,w7,w20,w2],[w1,w3,w7,w16,w0,w20],[w1,w3,w7,w0,w68,w20],[w1,w3,w7,w0,w68],[w70,w1,w3,w4,w16,w0],[w59,w1,w3,w4,w0,w68],[w70,w1,w3,w4,w0,w68],[w70,w1,w293,w4,w0,w2],[w70,w1,w3,w4,w57,w2],[w215,w1,w3,w4,w0,w2],[w1,w3,w115,w0,w2],[w1,w3,w89,w0,w2,w495],[w215,w1,w3,w89,w0,w2],[w215,w1,w3,w0,w2],[w1,w3,w89,w16,w0,w2],[w1,w3,w89,w0,w2,w28],[w34,w1,w3,w89,w0,w2],[w59,w1,w3,w89,w0,w2],[w1,w3,w115,w0,w54,w2],[w211,w1,w3,w0,w54,w2],[w1,w3,w7,w4,w0,w54],[w1,w3,w7,w0,w54],[w78,w1,w3,w4,w0,w54],[w78,w1,w3,w0,w54],[w1,w3,w4,w16,w0,w54],[w59,w1,w3,w4,w0,w54],[w1,w3,w45,w4,w0,w54],[w1,w3,w4,w0,w54,w96],[w58,w1,w3,w4,w0,w54],[w27,w1,w3,w4,w0,w54],[w1,w3,w115,w4,w0,w54],[w1,w3,w115,w0,w54],[w1,w3,w4,w0,w54,w484],[w351,w1,w3,w4,w0,w54],[w211,w1,w3,w4,w0,w54],[w211,w1,w3,w0,w54],[w1,w3,w4,w0,w54,w57],[w70,w1,w3,w4,w0,w54],[w64,w6,w3,w7,w4,w0],[w64,w6,w3,w7,w0],[w64,w6,w3,w4,w16,w0],[w1,w3,w237,w0,w2],[w64,w1,w3,w7,w16,w0],[w269,w1,w3,w0,w2],[w80,w1,w186,w0,w2],[w1,w186,w7,w0,w2],[w33,w1,w3,w106,w0],[w140,w1,w3,w0,w2],[w222,w1,w3,w0,w2],[w6,w80,w1,w3,w0,w2],[w110,w1,w3,w0,w2],[w98,w1,w3,w7,w0],[w6,w1,w225,w3,w4,w0],[w33,w1,w3,w4,w57,w2],[w33,w6,w1,w3,w7,w0],[w33,w1,w3,w4,w55,w2],[w1,w3,w191,w0,w2],[w33,w1,w3,w7,w55,w2],[w179,w1,w3,w0,w2],[w1,w3,w4,w0,w475,w2],[w1,w3,w4,w245,w96,w2],[w27,w1,w3,w4,w245,w2],[w419,w1,w3,w0,w2],[w1,w3,w4,w309,w0,w2],[w8,w3,w4,w107,w0,w2],[w62,w1,w61,w4,w0,w2],[w71,w1,w61,w4,w0,w2],[w98,w1,w61,w4,w0,w2],[w1,w61,w4,w0,w57,w2],[w70,w1,w61,w4,w0,w2],[w66,w1,w61,w4,w0,w2],[w6,w1,w61,w7,w4,w0],[w6,w1,w61,w7,w0],[w6,w1,w61,w4,w16,w0],[w62,w6,w1,w3,w7,w0],[w6,w71,w1,w3,w7,w0],[w1,w3,w4,w0,w320,w2],[w71,w1,w3,w4,w16,w0],[w6,w110,w1,w3,w0,w2],[w98,w1,w3,w4,w57,w2],[w98,w6,w1,w3,w7,w0],[w6,w1,w3,w100,w0,w2],[w6,w1,w3,w7,w0,w57],[w6,w1,w3,w4,w16,w57],[w1,w3,w45,w4,w57,w2],[w58,w1,w3,w4,w57,w2],[w1,w3,w100,w0,w57,w2],[w1,w3,w100,w0,w2],[w371,w1,w3,w0,w57,w2],[w1,w3,w4,w16,w0,w57],[w70,w66,w1,w3,w4,w2],[w70,w6,w1,w3,w7,w0],[w6,w66,w1,w3,w7,w0],[w6,w66,w1,w3,w4,w16],[w66,w1,w3,w7,w0],[w1,w3,w4,w307,w0,w2],[w174,w1,w3,w4,w0,w2],[w6,w3,w4,w107,w0,w2],[w6,w1,w3,w114,w4,w0],[w6,w1,w3,w45,w7,w0],[w6,w1,w3,w4,w0,w117],[w58,w6,w1,w3,w7,w0],[w42,w6,w1,w3,w4,w0],[w6,w1,w3,w7,w462,w0],[w6,w1,w3,w7,w50,w0],[w6,w3,w7,w50,w0],[w44,w6,w3,w7,w0],[w6,w1,w3,w114,w7,w0],[w6,w1,w3,w7,w0,w55],[w82,w6,w1,w3,w7,w0],[w42,w6,w1,w3,w7,w0],[w6,w3,w4,w16,w0,w90],[w206,w6,w3,w4,w16,w0],[w207,w6,w1,w3,w4,w0],[w391,w1,w4,w107,w0,w2],[w1,w3,w7,w107,w0,w2],[w1,w3,w4,w308,w0,w2],[w1,w3,w45,w4,w306,w0],[w1,w3,w4,w169,w0,w2],[w157,w1,w3,w7,w0],[w1,w3,w45,w50,w0,w2],[w26,w1,w182,w4,w0,w2],[w1,w428,w3,w4,w0,w2],[w1,w182,w3,w7,w0,w2],[w1,w111,w3,w4,w0,w2],[w1,w3,w4,w0,w321,w2],[w1,w3,w7,w0,w117],[w58,w42,w1,w3,w2],[w109,w1,w3,w4,w0,w2],[w1,w3,w4,w50,w16,w0],[w177,w1,w3,w4,w0,w2],[w1,w227,w3,w4,w0,w2],[w1,w3,w7,w4,w0,w90],[w1,w3,w7,w0,w43,w2],[w1,w3,w7,w43,w2],[w411,w1,w3,w7,w2],[w49,w1,w3,w0,w55,w2],[w49,w1,w3,w7,w16,w0],[w159,w1,w7,w0,w2],[w1,w3,w114,w50,w0,w2],[w109,w1,w3,w7,w0,w2],[w1,w3,w7,w50,w16,w0],[w1,w3,w7,w0,w316,w2],[w82,w44,w1,w3,w0,w2],[w44,w1,w3,w7,w16,w0],[w1,w295,w7,w0,w2],[w1,w3,w7,w0,w194,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 157) (nx := s26_x_4) (decHints s26_P 651 [17583725377053597451,12885687211046976371,17478487588007303971,7206091465449553779,12746342695333639198,49618707039437233,3918420030003737691,8897776386397901155,8864715858344418075,14707484378627312507,12804269958882244655,817330898199077095,13334717727876797824,7027570317327934059,12804469062629687064,3109035088859675121,2643861600208229163,2773980050845994514,10084254397456397810,5913094309820929010,13375656780500099804,18050185714552972274,18064186655423763122,4601741073733067504,5382606766380651050,2455044011397863007,14551907731415106292,12844865027897829567,17427676046817972914,14119817280036224901,3331607866423567120,13511133937408916607,9651735145285143395,18266501122952265375,3079124986162297269,1004984826026614699,14127228528771678132,18257455442338189073,10338936736409826436,4302394769557643152,4413293025522728255,2536340288746531318,2174147344695616130,14110216406683430813,3412923493843660838,17636680128761630562,1382554470741749810,12471424187917791590,3930196065994039327,9863998536272821123,13505837362532085567,17934449677371063654,7386008602440329986,2414198547915605234,17671992236796764527,1378930994597643136,5837666957535702845,11261519470223548733,293005490227590187,2604328607438630673,2449517353864716817,1177393340140761845,1964103975494959857,4676462925187446159,10205423178465223269,9300797788662153970,3924603674135826875,16569174660215272434,12770100130653630258,2276275816661851068,43]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_2 : List (List Nat) := [[w42,w62,w1,w3,w0,w2],[w62,w1,w3,w7,w16,w0],[w1,w3,w7,w169,w0,w2],[w177,w1,w3,w7,w0,w2],[w1,w3,w7,w16,w0,w55],[w1,w3,w7,w16,w55],[w1,w111,w3,w7,w0,w2],[w82,w42,w1,w3,w2],[w82,w1,w3,w7,w16,w0],[w1,w227,w3,w7,w0,w2],[w1,w447,w7,w0,w2],[w42,w1,w3,w7,w16],[w1,w3,w7,w16,w0,w90],[w1,w3,w7,w0,w90],[w206,w1,w3,w7,w16,w0],[w1,w3,w7,w16,w0,w480],[w175,w1,w4,w16,w0,w2],[w175,w1,w4,w0,w90,w2],[w1,w3,w453,w16,w0,w2],[w59,w1,w3,w454,w0,w2],[w224,w1,w3,w0,w2],[w59,w1,w293,w4,w0,w2],[w1,w3,w4,w310,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 157) (nx := s26_x_4) (decHints s26_P 129 [12822740943619470959,1438336715267938034,17348600180069569491,9236734367927312304,1370487434537741071,6134545422867821108,17474389820036771618,6610079283699192598,17449247475873422261,3594603623373606772,13330006060115540623,11298562943649118095,5533673842669003042,4533240624777970]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (s26_d_5_0 ++ (s26_d_5_1 ++ s26_d_5_2))
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append s26_l_5_0 (LevelN_append s26_l_5_1 s26_l_5_2))
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 323 = s26_d_5.length := by decide +kernel
def s26_d_6 : List (List Nat) := [[w10,w1,w4,w0,w148,w2],[w10,w1,w185,w4,w0,w2],[w10,w1,w142,w4,w0,w2],[w10,w29,w1,w4,w0,w2],[w10,w1,w4,w0,w20,w2],[w10,w33,w1,w4,w0,w2],[w10,w6,w1,w4,w0,w2],[w10,w1,w45,w4,w0,w2],[w58,w10,w1,w4,w0,w2],[w10,w1,w7,w4,w0,w2],[w10,w1,w7,w0,w2],[w78,w10,w1,w0,w2],[w10,w1,w4,w16,w0,w2],[w59,w10,w1,w4,w0,w2],[w1,w3,w4,w0,w195,w2],[w410,w1,w3,w4,w0,w2],[w60,w1,w3,w4,w0,w2],[w58,w18,w1,w3,w0,w2],[w18,w1,w3,w7,w0,w2],[w18,w1,w3,w4,w16,w0,w2],[w59,w18,w1,w3,w4,w0,w2],[w29,w1,w88,w4,w0,w2],[w1,w88,w4,w0,w2],[w220,w1,w3,w4,w0,w2],[w29,w1,w3,w4,w0,w94,w2],[w1,w3,w4,w0,w94,w2],[w153,w1,w3,w4,w0,w2],[w29,w1,w162,w3,w4,w0,w2],[w1,w162,w3,w4,w0,w2],[w62,w1,w3,w4,w0,w2],[w29,w1,w85,w3,w4,w0,w2],[w1,w85,w3,w4,w0,w2],[w29,w1,w3,w4,w0,w20,w2],[w29,w33,w1,w3,w4,w0,w2],[w29,w6,w1,w3,w4,w0,w2],[w29,w1,w3,w45,w0,w2],[w29,w1,w3,w7,w0,w2],[w29,w1,w3,w4,w16,w0,w2],[w59,w29,w1,w3,w4,w0,w2],[w400,w1,w3,w4,w0,w2],[w221,w1,w3,w4,w0,w2],[w103,w3,w4,w0,w20,w2],[w103,w1,w3,w7,w4,w0,w2],[w103,w1,w3,w7,w0,w2],[w78,w103,w1,w3,w0,w2],[w33,w1,w3,w4,w0,w20,w2],[w33,w3,w4,w0,w20,w2],[w8,w3,w4,w0,w20,w2],[w6,w1,w3,w4,w0,w20,w2],[w6,w3,w4,w0,w20,w2],[w65,w1,w4,w0,w20,w2],[w65,w1,w4,w0,w2],[w1,w3,w45,w4,w0,w20,w2],[w58,w1,w3,w4,w0,w20,w2],[w1,w3,w188,w4,w0,w20,w2],[w1,w3,w188,w4,w0,w2],[w153,w1,w3,w4,w0,w20,w2],[w1,w3,w7,w4,w0,w20,w2],[w1,w3,w7,w0,w20,w2],[w78,w1,w3,w0,w20,w2],[w1,w3,w4,w16,w0,w20,w2],[w59,w1,w3,w4,w0,w20,w2],[w1,w3,w4,w0,w68,w20,w2],[w1,w3,w4,w0,w68,w2],[w70,w1,w3,w4,w0,w20,w2],[w70,w1,w3,w4,w0,w2],[w1,w3,w89,w4,w0,w2],[w1,w3,w89,w0,w2],[w1,w3,w4,w0,w54,w2],[w1,w3,w4,w0,w54],[w64,w33,w3,w4,w0,w2],[w64,w6,w3,w4,w0,w2],[w64,w1,w3,w45,w4,w0,w2],[w64,w58,w1,w3,w4,w0,w2],[w64,w1,w3,w7,w4,w0,w2],[w64,w1,w3,w7,w0,w2],[w64,w78,w1,w3,w0,w2],[w64,w1,w3,w4,w16,w0,w2],[w64,w59,w1,w3,w4,w0,w2],[w33,w1,w186,w4,w0,w2],[w1,w186,w4,w0,w2],[w33,w1,w3,w168,w0,w2],[w33,w80,w1,w3,w0,w2],[w80,w1,w3,w4,w0,w2],[w80,w1,w3,w0,w2],[w98,w1,w3,w4,w0,w2],[w1,w225,w3,w4,w0,w2],[w33,w6,w1,w3,w4,w0,w2],[w33,w1,w3,w7,w4,w0,w2],[w33,w1,w3,w7,w0,w2],[w78,w33,w1,w3,w0,w2],[w79,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w245,w2],[w402,w1,w3,w4,w0,w2],[w8,w1,w3,w45,w4,w0,w2],[w58,w8,w1,w3,w4,w0,w2],[w6,w1,w61,w4,w0,w2],[w1,w61,w4,w0,w2],[w62,w6,w1,w3,w4,w0,w2],[w6,w71,w1,w3,w4,w0,w2],[w71,w1,w3,w4,w0,w2],[w98,w6,w1,w3,w4,w0,w2],[w6,w1,w3,w4,w0,w57,w2],[w1,w3,w4,w0,w57,w2],[w70,w6,w1,w3,w4,w0,w2],[w6,w66,w1,w3,w4,w0,w2],[w66,w1,w3,w4,w0,w2],[w6,w1,w3,w45,w4,w0,w2],[w58,w6,w1,w3,w4,w0,w2],[w6,w1,w3,w7,w4,w0],[w6,w1,w3,w7,w0],[w6,w1,w3,w4,w16,w0],[w1,w3,w45,w4,w107,w0,w2],[w1,w3,w4,w107,w0,w2],[w362,w1,w3,w45,w4,w0,w2],[w58,w1,w3,w45,w0,w2],[w1,w3,w114,w4,w0,w2],[w157,w1,w3,w4,w0,w2],[w1,w3,w45,w7,w0,w2],[w1,w182,w3,w4,w0,w2],[w82,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w117,w2],[w58,w1,w3,w7,w0,w2],[w58,w59,w1,w3,w4,w0,w2],[w1,w3,w4,w50,w0,w2],[w1,w3,w4,w0,w55,w2],[w42,w1,w3,w4,w0,w2],[w1,w3,w7,w4,w16,w0],[w49,w1,w3,w7,w0,w2],[w1,w3,w7,w50,w0,w2],[w44,w1,w3,w7,w0,w2],[w62,w1,w3,w7,w0,w2],[w1,w3,w114,w7,w0,w2],[w1,w3,w7,w0,w55,w2],[w82,w1,w3,w7,w0,w2],[w42,w1,w3,w7,w0,w2],[w1,w3,w7,w16,w0],[w1,w3,w4,w16,w0,w90,w2],[w1,w3,w4,w0,w90,w2],[w206,w1,w3,w4,w16,w0,w2],[w207,w1,w3,w4,w0,w2],[w59,w1,w3,w4,w16,w0],[w352,w59,w1,w3,w4,w0,w2],[w1,w288,w3,w4,w0,w2],[w70,w59,w1,w3,w4,w0,w2],[w82,w59,w1,w3,w4,w0,w2],[w1,w3,w301,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 323) (nx := s26_x_5) (decHints s26_P 3346 [558547533574443232,15939308906544750910,1093835812858347744,1786010627295178012,2167885292542034688,1856345119693602285,1009120814314831809,17523804817574596396,16148552695014232096,17301987340054229234,553952216633282,2166160429431339343,5702103452687187997,15006542833995756026,216228874652151809,3400494035672035376,13524194898016974,626341330817987871,16208784942979670273,13913905354022904252,996685304911834907,12755305996303080384,1270561422208839960,6993820974183416067,9174097651413233425,11669375226688279024,5697584678385561825,3545204552050573086,3415934970944091804,17599842984328506941,4314763165862781280,4679715135464280849,4544065971721013219,7201626297157750533,2176032346383520753,776658733686452269,15196039266958383391,13601223879293931058,2248219750123827204,2454780784154914318,5900381838234357535,4690130974000677458,7491377203651787250,4822361202476056260,10661165064932970271,1347339896226062817,5530671092068454705,4676484631398069317,17360492630395282958,2256545587056025751,6866370138339152910,1225276011869019972,72340168794784064,1153221327868440587,11468967714950754222,2306421429718115826,4813080622054699506,1171574474351289330,6613237051028323487,261027427965597535,1195125551031861505,11513439552744151824,156041813368760829,17524732166767119892,5423542637843873717,4684908816791614644,1165411557060841488,2675792598026752001,17866417439611371652,4930144241209750564,14674966103348130923,2376969321266037787,121615939080493851,4911842835625483953,5322890413135088587,90402256036301803,83421049684828481,17510190176387784513,306545146609074645,16128499555606201348,10322779486992528928,3477680581374128401,12984797281494777904,3452924185934608862,6196586052530815249,2517867819056705315,5179199354221256532,16151074012400927249,3316089695425007941,6846036743091609151,580403947556107774,3536281381719249220,8016219381197784452,5900298329830581518,16263961765129303474,5471881195250454048,5921672630224609309,148058381700821515,806989415548061957,3407522406329188592,2950762595730787852,4121675780693370015,13001614265336662784,5692718441926422704,12889314229122076561,17613308783515160320,17295915562251383142,76570470106623848,792916116975402512,1832734222570946736,10086371497262403358,1448101073421342129,9580774084055594431,91215554512290992,12847437453534114832,17632759078417030912,1478452301488132950,7307042357165116180,17604363106282737893,10878742949492224836,7371068247656430223,10608565027364379791,12690955704640148657,3841382438024649505,10499493230694970703,13587136819433179443,18419494408892526387,12639623655906738986,2346539193361561904,11065084885873997561,15632750290375643567,17901638040824056665,5696512503925004760,11353359057337532422,215620084140000847,6576927672272766385,17585709945429116340,17617815607565464725,17356780578885570317,17582332271670529531,2301584686908960525,134891642123697343,4298396894828950450,2161656417273294651,18014925794529300336,16127423233814147101,4259554706262457857,9254546186506719,10583547245540418050,6553265369445827376,5421061763581259579,14919371408990270785,18212332666870038560,2159586183264688986,6981536642774623825,4255450188122799931,12804080683604883119,1378683520002629109,4259013487830309681,12804326494971477695,751883073460321057,13542826569347594994,2453899612457880307,16164072173293674721,72075196156813344,4472268288160366849,2676582804815798528,2243508994052268619,17447261048664297007,16330366662504870598,12836049818149646865,2446811760704758994,76565729768516386,5354583295558488098,2604246196400833570,17456685479178282020,12907082522045432093,2652432349298454306,2676586052175670093,2453918775646229001,16298802706987749855,4754315787805626192,1850773842749485285,3522471463127892245,13452028677437045138,2892185827006598912,6022757927992168772,4764237021349756145,3620770209215476821,13524122099860351827,2440706983265292122,3606840319496294934,1955196633757191715,4775823172180126386,16207129113480194833,10466727418818338299,161568874898034697,11681759231498919425,5918820767102022144,1005448455832667426,3521555441576890163,14964600754995594036,229930889471053051,4597897250067917043,1153857317636420063,49551694840795137,3594209919575659267,13599129067584192798,13000197566807132998,14363134595298054,1225621427632488465,7729420812009040368,16098962090198905311,12906747791663626801,16103179911901870770,17308335546844117809,17518437615696335645,3484932958793998128,1449578820789080112,16074494143629630964,4746768689410020417,2315891446465487797,16786692471465640117,13205081267675480543,15272075457457395,4746657796463757811,2382968321099379209,2409360897765158926,2932213766741161278,296658419651920351,3503533611692527090,10020599189962116527,16931899483946606401,7761654959602388787,17357755266634946225,8003730428958081873,17460982464165141237,3593641840327224282,1637679817391279668,16132771273637043702,4483968807250818881,7300861958892696461,7219031568771600863,16101808984657950383,17526410920587032657,8000981048742859549,6061281263170694922,243740715087951151,12615985884736213471,2793143615743456055,14348202795935566658,13894763704808776774,17311909419917836550,3486312846395700509,16075068859145243379,4688266187983948848,5917187519292837362,6062410667770842973,162733416591196319,4689676921091443445,1797437763329594161,17507130184165184597,17673358449304739316,4689444456843383770,2454818403671950132,279834320500285220,1161964219516654096,2493290101508005633,1154194867654975967,2038194718218707969,17311639202022376476,2157437567062966931,2387222404582916613,1018131335325092897,3621757450159513412,13766414320899539470,1291108962239902912,3549435857811219522,1028587295132095009,4049159381412663528,16105451179170816048,1120659492959235169,9254043530181937147,6057359851089436144,2892516597066597204,213390949280321928,2531604778264355104,10321442752309568274,13122910842815116584,8141771312096039461,2464039771323704028,1306358524364853811,16077361460963172882,3971600119473500529,16097569589985410756,12532487649186038897,4980409995412926287,9309283730140241400,5830040688202772959,17372651199039741432,16093722193951233821,5074050510153411185,2159587200714302566,17384884725321009335,16653731859989124893,5063385172265579604,13039924181171138539,16087490491528519158,5899526907459035521,6123476320304312631,5124519405894623812,9404043136437561592,4990323991836643807,2159537722627752165,9358270240206743624,13766457387056707141,16072422509458486464,14152594767623801169,6009358940042435568,1316323446557777393,2159582636628193841,6076663345318694903,5956043445539078623,8205372832248623587,9358234292876418553,3427007877280701947,3612786431359646863,17443035071209402915,2157817908428748829,2158267786661671592,4601362648112685048,2157506854796205605,2159765321483895049,2157945539826719176,16124326966264281369,1228955005709585793,16072261181905178946,3613346306378181969,10511151469281092354,16533834314724716434,1410153645807570946,136550569605087509,5977774992970256863,10511129123544650369,1382961396362363909,147442716946]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 147 = s26_d_6.length := by decide +kernel
def s26_d_7 : List (List Nat) := [[w10,w1,w4,w0,w2],[w18,w1,w3,w4,w0,w2],[w29,w1,w3,w4,w0,w2],[w103,w1,w3,w4,w0,w2],[w1,w3,w4,w0,w20,w2],[w64,w1,w3,w4,w0,w2],[w33,w1,w3,w4,w0,w2],[w8,w1,w3,w4,w0,w2],[w6,w1,w3,w4,w0,w2],[w1,w3,w45,w4,w0,w2],[w58,w1,w3,w4,w0,w2],[w1,w3,w7,w4,w0,w2],[w1,w3,w7,w0,w2],[w78,w1,w3,w0,w2],[w1,w3,w4,w16,w0,w2],[w59,w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 147) (nx := s26_x_6) (decHints s26_P 934 [17709894357006823198,1228310821649480802,17108333909777436877,14776049929927365361,12690609043918537529,4237529639329801,8061467385029068558,1878299706488693152,3973703422189818,12689437384940565233,9027553151763615241,8031183376135548959,1216197299708891647,1058527263700553729,72340851705053983,1450064634002252033,13692086273061354010,508347931297779201,215623368254041870,2677624307829768415,62207047976166943,8210075654140588107,17335778883836256188,18157123575475023745,8929957221744560,18424502092180025851,12718079537370319619,16497036268250693396,11093756627654064459,4897549778464013343,6904565650825283087,6048862576745361408,16147079083662902847,2737280068662031353,4268084183002987355,2250674994976783903,2101404472908807967,17536849763396336114,9175846030055366775,11885034652794108936,15854081155801751296,13851981996961808416,2678022850255928323,9155257008132531295,8071962420868746762,16173235850218320096,12572378592606905853,12695668746846073600,18104213978324174329,11518515146850582421,1022845593917022462,2234663953692126464,33496467489485560,17541651403427218183,9186322303535770549,1215843387376090751,17334308718224789785,17451723546074882259,195331910172884739,1779356238255000337,2833097458864214549,4440859100000128855,15286046185623822753,16260758836134035495,17923833004910915392,11608643391208755499,868271080399839018,1779241531817926271,4587512266678120843,1239587150205950495,18062883190002959244,1438090024252973328,3535392086985113548,8156356587344301584,17584014555402367345,18059783741911660594,1115328175137726963,2806146362723475064,4550322616151896943,4103315127489474170,4825460170547459215,8825395205094642151,9162562580937380147,8174439254758737395,15200249141117707038,10660590343242731266,2553808063282803954,16655210899888603698,2171054218622873377,16686108092529082615,17901642445422039284,17973588018317165920,1089434944370644274,17420431398535291769,6787460504869795136,10445227828287656423,743]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 16 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 16) (nx := s26_x_7) (decHints s26_P 31 [15982639192540404782,11428890071065353231,18205706716865092236,1013548]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 12303533665979133614
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,7,9,10,11,13,14,15,17,18,19,20,21,23,25,27,29,31],[0,4,6,8,12,16,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,128,512,1024,2048,8192,16384,32768,131072,262144,524288,1048576,2097152,8388608,33554432,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,16,64,256,4096,65536,4194304,16777216,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7 : List (List Nat) := [[w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [8702]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 16918030294899550954
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,4,[1,0,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s28_QM : List Nat := [1,4,16,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w1,w3,w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def stop_T : Nat := 13522673662446681856
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,0,8),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,9,[4,0,1,3,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,9,[3,4,5,2,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,3,5,2,1],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,4,3,2,1],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (93823560602965,7,[3,5,2,1],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (187647121205930,7,[3,5,2,1],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (361700864190383365,7,[3,4,1,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18374966859414961920,6,[1,5,2,0,4],true) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (868082074056920076,6,[0,4,3,5],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1085102592318504960,6,[4,0,1,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12297829379609722880,6,[4,3,2,1],false) := mkSlice (w := 33) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3689348814741910323,5,[3,4,0,2,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4919131752989213764,5,[3,4,5,2],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (9838263505978427528,5,[4,5,3,2],false) := mkSlice (w := 3) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (93823560581120,5,[2,3,1],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (187647121162240,5,[2,3,1],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (361700864106168320,5,[3,4,1],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4222189076152335,4,[0,5,1,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (57421771435671756,4,[0,4,5,2],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (217020518514230019,4,[4,3,0,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3689348813882916864,4,[3,4,0,2],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,5,2,4],true) := mkSlice (w := 9) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374966855136706560,4,[4,0,2,1],false) := mkSlice (w := 40) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (5519032976645,4,[1,3,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (75058848482372,4,[3,5,2],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (150117696964744,4,[3,5,2],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (289360691352306692,4,[3,4,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (578721382704613384,4,[4,3,5],false) := mkSlice (w := 3) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (93458488382720,3,[1,5,2],true) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3377751260921868,3,[0,5,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (4222189075169280,3,[0,1,4],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (57421771422302208,3,[2,4,0],true) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (868082073854803968,3,[3,4,0],true) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,9,[4,0,1,3,5],false),(6148914691236517205,9,[3,4,5,2,1],false),(12297829382473034410,8,[4,3,5,2,1],false),(18446744069414584320,8,[0,4,3,2,1],false),(93823560602965,7,[3,5,2,1],false),(187647121205930,7,[3,5,2,1],false),(361700864190383365,7,[3,4,1,5],false),(18374966859414961920,6,[1,5,2,0,4],true),(868082074056920076,6,[0,4,3,5],false),(1085102592318504960,6,[4,0,1,3],false),(12297829379609722880,6,[4,3,2,1],false),(3689348814741910323,5,[3,4,0,2,5],false),(4919131752989213764,5,[3,4,5,2],false),(9838263505978427528,5,[4,5,3,2],false),(93823560581120,5,[2,3,1],false),(187647121162240,5,[2,3,1],false),(361700864106168320,5,[3,4,1],false),(4222189076152335,4,[0,5,1,4],false),(57421771435671756,4,[0,4,5,2],false),(217020518514230019,4,[4,3,0,5],false),(3689348813882916864,4,[3,4,0,2],false),(12249977906276641280,4,[1,5,2,4],true),(18374966855136706560,4,[4,0,2,1],false),(5519032976645,4,[1,3,5],false),(75058848482372,4,[3,5,2],false),(150117696964744,4,[3,5,2],false),(289360691352306692,4,[3,4,5],false),(578721382704613384,4,[4,3,5],false),(93458488382720,3,[1,5,2],true),(3377751260921868,3,[0,5,4],false),(4222189075169280,3,[0,1,4],false),(57421771422302208,3,[2,4,0],true),(868082073854803968,3,[3,4,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(0,[(2,0,1)]),(1,[(0,0,4)]),(0,[(2,2,3)]),(0,[(0,2,3)]),(4,[(0,0,3)]),(3,[(0,2,4)]),(1,[(1,0,4)]),(3,[(1,2,4)]),(1,[(3,0,4)]),(4,[(3,0,3)]),(3,[(3,2,4)]),(1,[(2,0,4)]),(3,[(2,2,4)]),(0,[(3,0,2)]),(1,[(0,2,4)]),(0,[(0,2,4)]),(1,[(2,2,4)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(1,[(0,0,2)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(1,[(3,0,2)]),(0,[(3,0,4)]),(1,[(3,1,2)]),(0,[(2,0,1),(0,2,3)]),(3,[(3,0,1),(0,2,4)]),(3,[(3,0,1),(1,2,4)]),(0,[(2,0,1),(2,2,3)]),(3,[(3,0,1),(3,2,4)]),(3,[(2,2,4),(3,0,1)]),(0,[(2,0,1),(0,2,4)]),(0,[(2,0,1),(0,3,4)]),(0,[(2,0,1),(3,3,4)]),(1,[(3,0,4),(0,0,4)]),(0,[(0,2,3),(2,2,3)]),(1,[(0,0,4),(1,1,5)]),(5,[(0,0,3)]),(0,[(0,2,3),(1,0,5)]),(3,[(0,2,4),(1,1,5)]),(1,[(0,0,4),(0,2,5)]),(4,[(0,0,3),(0,1,4)]),(1,[(0,0,4),(2,2,5)]),(4,[(0,0,3),(2,1,4)]),(1,[(0,0,4),(1,0,4)]),(0,[(0,2,3),(3,0,2)]),(1,[(0,0,4),(0,2,4)]),(4,[(0,1,3),(0,0,3)]),(0,[(0,2,3),(0,2,4)]),(1,[(2,2,4),(0,0,4)]),(0,[(1,0,3),(0,2,3)]),(1,[(0,0,4),(0,0,2)]),(1,[(3,0,2),(0,0,4)]),(14,[(0,1,2)]),(0,[(0,2,3),(3,0,4)]),(1,[(3,1,2),(0,0,4)]),(1,[(0,0,2),(1,0,4)]),(14,[(1,1,2)]),(0,[(1,2,3),(3,0,4)]),(1,[(3,1,2),(1,0,4)]),(2,[(3,1,4)]),(5,[(3,0,3)]),(1,[(3,0,4),(2,2,5)]),(14,[(3,1,2)]),(1,[(3,0,4),(2,0,4)]),(3,[(3,2,4),(2,2,4)]),(1,[(3,0,4),(0,2,4)]),(1,[(3,0,4),(0,0,2)]),(0,[(2,2,3),(3,0,4)]),(1,[(3,1,2),(3,0,4)]),(14,[(2,1,2)]),(1,[(2,0,4),(0,2,4)]),(0,[(1,0,3),(3,2,3)]),(1,[(2,0,4),(0,0,2)]),(1,[(3,0,2),(2,0,4)]),(0,[(3,2,3),(3,0,4)]),(1,[(3,1,2),(2,0,4)]),(0,[(1,0,2),(3,3,4)]),(8,[(2,1,2)]),(8,[(0,1,3)]),(0,[(0,3,4),(3,0,2)]),(0,[(3,3,4),(3,0,2)]),(1,[(0,2,4),(0,0,5)]),(1,[(0,2,4),(1,0,5)]),(1,[(0,2,4),(3,0,5)]),(1,[(0,2,4),(2,0,5)]),(0,[(1,0,3),(0,2,4)]),(0,[(0,2,4),(3,0,3)]),(1,[(0,2,4),(0,0,2)]),(0,[(0,3,4),(0,2,4)]),(0,[(0,2,4),(3,0,4)]),(1,[(3,1,2),(0,2,4)]),(0,[(1,0,3),(3,2,4)]),(0,[(1,0,3),(0,2,5)]),(0,[(1,0,3),(3,2,5)]),(0,[(3,0,3),(1,0,3)]),(0,[(1,0,3),(0,3,4)]),(0,[(1,0,3),(0,4,5)]),(9,[(1,0,3)]),(1,[(0,0,2),(0,4,5)]),(1,[(0,0,2),(1,4,5)]),(1,[(0,0,2),(2,4,5)]),(1,[(0,0,2),(3,4,5)]),(0,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(3,3,4)]),(1,[(3,0,2),(0,0,2)]),(0,[(0,3,4),(3,0,4)]),(1,[(3,1,2),(0,0,2)]),(1,[(3,0,2),(1,4,5)]),(1,[(3,0,2),(2,4,5)]),(0,[(2,0,1),(0,2,3),(2,2,3)]),(0,[(2,0,1),(0,2,3),(0,2,4)]),(3,[(3,2,4),(2,2,4),(3,0,1)]),(0,[(2,0,1),(0,3,4),(0,2,4)]),(0,[(2,0,1),(0,3,4),(3,3,4)]),(1,[(3,0,4),(0,0,4),(1,1,6)]),(1,[(3,1,2),(3,0,4),(0,0,4)]),(5,[(0,0,3),(0,1,4)]),(5,[(0,0,3),(2,1,4)]),(1,[(0,0,4),(1,0,4),(1,1,5)]),(1,[(0,0,4),(1,1,5),(2,4,6)]),(1,[(0,0,4),(0,2,4),(1,1,5)]),(2,[(0,1,4),(0,2,4)]),(1,[(2,2,4),(0,0,4),(1,1,6)]),(4,[(0,0,3),(2,1,2)]),(10,[(0,1,3),(1,2,4)]),(6,[(0,0,2),(0,3,4)]),(14,[(0,1,2),(1,0,3)]),(3,[(0,2,4),(1,3,5)]),(1,[(3,1,2),(0,0,4),(0,2,6)]),(1,[(0,0,4),(2,2,5),(0,2,4)]),(16,[(0,0,2)]),(1,[(3,1,2),(0,0,4),(1,0,4)]),(1,[(3,1,2),(0,0,4),(0,2,4)]),(1,[(0,0,4),(0,2,4),(1,0,6)]),(1,[(0,0,4),(0,2,4),(2,0,6)]),(1,[(0,0,4),(0,2,4),(0,0,2)]),(0,[(0,2,3),(0,2,4),(3,0,4)]),(1,[(3,1,2),(0,0,4),(0,0,2)]),(16,[(1,0,2)]),(8,[(3,1,3)]),(1,[(3,1,2),(0,0,2),(1,0,4)]),(4,[(2,1,2),(3,0,3)]),(7,[(2,1,2)]),(16,[(3,0,2)]),(1,[(3,1,2),(3,0,4),(2,2,6)]),(10,[(3,1,3)]),(1,[(3,1,2),(3,0,4),(2,0,4)]),(1,[(3,1,2),(3,0,4),(0,2,4)]),(1,[(3,1,2),(3,0,4),(0,0,2)]),(1,[(2,0,4),(0,2,4),(0,0,2)]),(1,[(3,1,2),(2,0,4),(0,2,4)]),(1,[(3,1,2),(2,0,4),(0,0,2)]),(8,[(3,2,3)]),(4,[(1,0,3),(2,0,2)]),(4,[(2,1,2),(1,0,3)]),(4,[(2,0,3),(1,0,2)]),(4,[(2,0,3),(2,0,2)]),(4,[(2,1,2),(2,0,3)]),(15,[(2,1,2)]),(14,[(1,0,2)]),(14,[(3,0,2)]),(9,[(3,0,2)]),(1,[(3,1,2),(0,2,4),(0,0,6)]),(1,[(0,2,4),(0,0,2),(1,0,5)]),(1,[(3,1,2),(0,2,4),(1,0,6)]),(1,[(3,1,2),(0,2,4),(3,0,6)]),(1,[(0,2,4),(2,0,5),(0,0,2)]),(1,[(3,1,2),(0,2,4),(2,0,6)]),(16,[(2,0,2)]),(5,[(0,0,3),(0,1,3)]),(1,[(0,2,4),(0,0,2),(1,4,6)]),(1,[(0,2,4),(0,0,2),(2,4,6)]),(8,[(1,1,2)]),(14,[(3,0,1)]),(4,[(0,2,3),(3,0,3)]),(14,[(1,0,1)]),(1,[(3,1,2),(0,0,2),(0,4,6)]),(1,[(3,1,2),(0,0,2),(1,4,6)]),(1,[(3,1,2),(0,0,2),(2,4,6)]),(1,[(3,1,2),(0,0,2),(3,4,6)]),(0,[(3,0,4),(0,3,4),(1,0,6)]),(10,[(0,1,3)]),(15,[(0,1,2)]),(8,[(0,0,1),(1,1,2)]),(15,[(0,1,2),(1,0,3)]),(23,[(2,0,1)]),(3,[(3,2,4),(0,0,1),(2,2,4)]),(16,[(0,0,2),(1,1,3)]),(8,[(0,0,1),(3,1,3)]),(4,[(2,0,2),(2,1,2),(1,0,3)]),(24,[(2,1,2)]),(24,[(1,1,2)]),(4,[(2,0,2),(2,1,2),(2,0,3)]),(16,[(2,0,2),(3,0,2)]),(16,[(1,0,2),(3,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,10,11,12,13,17,19,21,23,24,25,26,27,28,29,31,34,35,44,45,49,51,53,55,56,57,59,60,61,63],[0,1,2,3,4,5,6,7,14,15,16,18,20,22,30,32,33,36,37,38,39,40,41,42,43,46,47,48,50,52,54,58,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,512,1024,2048,4096,8192,131072,524288,2097152,8388608,16777216,33554432,67108864,134217728,268435456,536870912,2147483648,17179869184,34359738368,17592186044416,35184372088832,562949953421312,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,16384,32768,65536,262144,1048576,4194304,1073741824,4294967296,8589934592,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,70368744177664,140737488355328,281474976710656,1125899906842624,4503599627370496,18014398509481984,288230376151711744,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 229 229 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,0]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[24,14,8,18,31,7,10,30,11,20,4,27,86,37,28,29],[21,19,103,22,96,160,17,32,38,42,176,3,26,43,90,173],[71,131,34,50,70,177,158,1,221,230,15,45,58,111,229,172],[0,164,51,130,159,36,41,53,231,65,73,202,232,40,56,75],[123,207,233,235,242,33,112,126,219,234,236,237,238,9,35,224],[240,245,247,255,256,311,54,136,222,257,268,270,324,347,79,239],[260,299,300,303,362,12,13,66,249,250,253,258,313,319,382,48],[192,241,244,248,254,271,272,275,277,278,289,290,292,326,23,46],[64,139,150,193,225,243,246,251,252,262,264,269,273,274,276,282],[283,298,307,310,322,342,352,422,25,61,67,68,78,95,122,161],[261,263,265,267,279,281,285,286,294,295,297,309,314,315,317,323],[340,345,348,354,356,358,383,72,83,118,119,146,151,259,280,288],[291,296,308,312,316,325,327,330,331,332,334,335,337,338,339,341],[346,350,355,357,369,371,378,425,458,463,473,546,590,2,87,98],[105,108,175,187,206,266,284,293,301,302,304,305,318,320,351,359],[364,379,401,407,410,414,438,462,469,483,510,589,626,59,81,91],[113,114,125,127,194,209,227,287,328,329,333]]
def stop_d_3 : List (List Nat) := [[w81,w8,w86,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w14,w15,w6,w128,w2],[w39,w8,w3,w19,w0],[w39,w15,w8,w3,w4],[w32,w8,w3,w0,w63],[w39,w8,w3,w0,w63],[w136,w8,w3,w0,w63],[w13,w15,w8,w3,w19],[w136,w8,w3,w19,w0],[w13,w183,w4,w0,w46],[w13,w31,w183,w4,w0],[w27,w275,w1,w2,w5],[w108,w8,w3,w0,w91],[w172,w108,w8,w3,w0],[w81,w15,w1,w128,w2],[w8,w86,w0,w41,w5],[w14,w8,w86,w0,w2],[w13,w8,w86,w4,w0],[w14,w6,w86,w0,w2],[w81,w1,w86,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 4 [33250512003295]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 19 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w32,w6,w3,w19,w0,w2],[w15,w32,w6,w3,w4,w2],[w15,w6,w3,w19,w2,w5],[w14,w6,w3,w19,w0,w2],[w154,w6,w3,w19,w0,w2],[w14,w6,w3,w167,w0,w2],[w14,w6,w3,w166,w0,w2],[w14,w6,w3,w0,w132,w2],[w6,w3,w19,w24,w2,w5],[w219,w6,w3,w4,w2,w5],[w27,w14,w6,w3,w24,w2],[w40,w6,w3,w0,w2,w91],[w40,w14,w6,w3,w0,w2],[w213,w40,w6,w3,w0,w2],[w172,w40,w6,w3,w0,w2],[w408,w3,w4,w0,w2,w5],[w125,w14,w6,w3,w0,w2],[w15,w6,w128,w4,w2,w5],[w27,w14,w15,w6,w3,w2],[w218,w6,w4,w0,w2,w5],[w123,w14,w6,w3,w0,w2],[w155,w14,w6,w3,w0,w2],[w22,w14,w6,w52,w0,w2],[w13,w8,w9,w4,w0,w46],[w8,w3,w19,w0,w25,w5],[w15,w8,w3,w4,w25,w5],[w39,w8,w21,w3,w4,w0],[w39,w1,w3,w19,w0,w2],[w39,w15,w1,w3,w4,w2],[w32,w8,w3,w4,w0,w69],[w32,w1,w3,w0,w2,w63],[w84,w8,w4,w0,w25,w5],[w48,w8,w9,w0,w25,w5],[w173,w8,w9,w4,w0,w5],[w8,w9,w4,w0,w36,w25],[w39,w8,w9,w12,w4,w0],[w8,w9,w3,w0,w63,w5],[w8,w3,w4,w24,w25,w5],[w39,w8,w12,w3,w4,w0],[w39,w8,w3,w4,w11,w0],[w8,w3,w0,w25,w63,w5],[w39,w8,w3,w4,w0,w69],[w39,w1,w3,w0,w2,w63],[w8,w3,w4,w0,w63,w5],[w8,w3,w0,w69,w63,w5],[w8,w3,w0,w63,w5],[w252,w8,w3,w0,w69,w5],[w264,w8,w3,w4,w0,w5],[w14,w8,w3,w4,w0,w69],[w14,w1,w3,w0,w2,w63],[w136,w1,w3,w0,w2,w63],[w285,w3,w4,w0,w25,w5],[w8,w3,w4,w236,w0,w5],[w14,w1,w3,w236,w0,w2],[w136,w8,w3,w4,w0,w5],[w39,w285,w3,w4,w0,w5],[w39,w14,w8,w3,w4,w0],[w8,w3,w144,w0,w41,w5],[w422,w3,w4,w0,w2,w5],[w403,w3,w4,w0,w2,w5],[w13,w31,w8,w9,w4,w0],[w32,w8,w3,w19,w0,w2],[w13,w8,w9,w3,w19,w0],[w15,w32,w8,w3,w4,w2],[w13,w15,w8,w9,w3,w4],[w13,w31,w8,w21,w4,w0],[w15,w8,w3,w19,w2,w5],[w8,w3,w19,w0,w47,w5],[w13,w8,w21,w3,w19,w0],[w13,w15,w1,w3,w19,w2],[w13,w1,w3,w19,w0,w47],[w81,w1,w3,w19,w0,w2],[w8,w3,w4,w0,w199,w5],[w8,w3,w19,w0,w199,w5],[w154,w8,w3,w19,w0,w2],[w13,w8,w3,w19,w0],[w136,w1,w3,w19,w0,w2],[w8,w3,w4,w0,w326,w5],[w158,w8,w3,w0,w47,w5],[w15,w8,w3,w4,w47,w5],[w13,w15,w8,w21,w3,w4],[w13,w15,w1,w3,w4,w47],[w404,w3,w4,w0,w47,w5],[w173,w84,w8,w4,w0,w5],[w13,w84,w8,w4,w0,w5],[w13,w48,w8,w9,w0,w5],[w73,w8,w9,w4,w0,w5],[w13,w8,w9,w4,w0,w36],[w73,w8,w9,w4,w0,w36],[w13,w8,w9,w12,w4,w24],[w13,w15,w8,w9,w12,w4],[w13,w48,w8,w3,w11,w0],[w13,w48,w426,w3,w0,w5],[w73,w8,w3,w4,w11,w0],[w73,w287,w3,w4,w0,w5],[w73,w287,w3,w4,w0,w36],[w407,w3,w4,w0,w2,w5],[w424,w3,w4,w0,w2,w5],[w8,w3,w104,w0,w41,w5],[w14,w8,w3,w104,w0,w2],[w14,w6,w3,w104,w0,w2],[w183,w4,w0,w46,w2,w5],[w13,w23,w8,w4,w0,w46],[w81,w1,w3,w0,w132,w2],[w13,w35,w15,w8,w3,w4],[w31,w183,w4,w0,w2,w5],[w13,w31,w23,w8,w4,w0],[w27,w1,w3,w4,w314,w2],[w369,w1,w3,w4,w129,w2],[w1,w3,w165,w0,w246,w2],[w8,w3,w19,w24,w2,w5],[w13,w8,w12,w3,w19,w0],[w8,w3,w4,w24,w47,w5],[w219,w8,w3,w4,w2,w5],[w13,w40,w8,w12,w3,w0],[w1,w3,w4,w24,w2,w489],[w27,w1,w228,w24,w2,w5],[w108,w8,w3,w4,w0,w5],[w108,w1,w3,w0,w2,w91],[w40,w1,w228,w0,w2,w5],[w40,w1,w440,w0,w2,w5],[w172,w108,w1,w3,w0,w2],[w108,w40,w8,w3,w0,w5],[w213,w40,w8,w3,w0,w2],[w275,w1,w4,w0,w2,w5],[w137,w14,w8,w3,w4,w0],[w13,w74,w15,w8,w3,w4],[w81,w125,w1,w3,w0,w2],[w263,w14,w1,w3,w0,w2],[w15,w1,w128,w2,w41,w5],[w14,w15,w1,w128,w2],[w13,w15,w1,w128,w4,w2],[w13,w15,w1,w3,w4,w247],[w81,w27,w15,w1,w3,w2],[w267,w14,w15,w1,w3,w2],[w15,w1,w3,w466,w2,w5],[w15,w393,w1,w3,w4,w2],[w1,w3,w192,w0,w2,w333],[w1,w3,w192,w0,w2,w334],[w406,w3,w4,w0,w170,w5],[w14,w277,w1,w76,w2],[w8,w230,w4,w0,w2,w5],[w6,w230,w4,w0,w2,w5],[w8,w86,w4,w0,w2,w5],[w6,w86,w4,w0,w2,w5],[w1,w86,w0,w2,w41,w5],[w14,w1,w86,w0,w2],[w13,w1,w86,w4,w0,w2],[w13,w8,w3,w19,w11,w0],[w13,w1,w3,w19,w0,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 109 [17068057707120153553,18289416789126352861,17792234556635156080,14829808064247081952,18293022223814740669,9295089601688358157,1148693584818124815,16073134503311239871,17302557157338512861,4825623570461731841,5624422261245211935,1114939686906696751,1134055050046141513,11888675981457162489,8583760814067021631,2265860691836794655,2742]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w218,w8,w4,w0,w2,w5],[w13,w156,w8,w3,w11,w0],[w31,w433,w4,w0,w2,w5],[w81,w123,w1,w3,w0,w2],[w8,w3,w4,w11,w0,w101],[w405,w3,w4,w0,w101,w5],[w265,w14,w1,w3,w0,w2],[w8,w229,w4,w0,w2,w5],[w6,w229,w4,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 19) (nx := stop_x_4) (decHints stop_P 2 [56492]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 159 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w6,w9,w4,w0,w46,w2,w5],[w31,w6,w9,w4,w0,w2,w5],[w6,w9,w3,w19,w0,w2,w5],[w15,w6,w9,w3,w4,w2,w5],[w32,w6,w21,w3,w4,w0,w2],[w31,w6,w21,w4,w0,w2,w5],[w6,w21,w3,w19,w0,w2,w5],[w6,w3,w4,w19,w0,w2,w5],[w6,w3,w19,w0,w2,w5],[w208,w6,w3,w4,w0,w2,w5],[w158,w6,w21,w3,w0,w2,w5],[w15,w6,w21,w3,w4,w2,w5],[w14,w6,w21,w3,w4,w0,w2],[w32,w6,w9,w12,w4,w0,w2],[w6,w3,w4,w167,w0,w2,w5],[w154,w6,w3,w4,w0,w2,w5],[w32,w6,w12,w3,w4,w0,w2],[w14,w32,w6,w3,w4,w0,w2],[w32,w6,w3,w4,w11,w0,w2],[w84,w6,w9,w4,w0,w2,w5],[w84,w6,w4,w0,w2,w5],[w48,w6,w9,w0,w2,w5],[w6,w9,w4,w0,w36,w2,w5],[w6,w9,w4,w0,w36,w2],[w6,w9,w3,w4,w24,w2,w5],[w6,w9,w12,w4,w24,w2,w5],[w15,w6,w9,w12,w4,w2,w5],[w6,w9,w12,w4,w11,w0,w2],[w6,w9,w4,w0,w242,w2,w5],[w48,w6,w3,w11,w0,w2,w5],[w200,w48,w6,w3,w0,w2,w5],[w6,w3,w4,w11,w0,w36,w2],[w6,w3,w4,w166,w0,w2,w5],[w74,w14,w6,w3,w4,w0,w2],[w23,w6,w4,w0,w46,w2,w5],[w6,w12,w3,w4,w0,w46,w2],[w6,w3,w4,w0,w132,w2,w5],[w210,w6,w3,w4,w0,w2,w5],[w14,w6,w3,w4,w0,w46,w2],[w35,w15,w6,w3,w4,w2,w5],[w223,w3,w4,w11,w0,w2,w5],[w38,w223,w3,w4,w0,w2,w5],[w6,w3,w87,w4,w11,w0,w2],[w23,w6,w12,w4,w11,w0,w2],[w31,w23,w6,w4,w0,w2,w5],[w6,w12,w3,w19,w0,w2,w5],[w6,w21,w3,w4,w24,w2,w5],[w40,w6,w12,w3,w0,w2,w5],[w6,w12,w3,w4,w11,w24,w2],[w27,w6,w3,w4,w24,w2,w5],[w40,w6,w3,w4,w0,w2,w5],[w40,w6,w3,w0,w2,w5],[w14,w6,w3,w4,w0,w24,w2],[w74,w15,w6,w3,w4,w2,w5],[w15,w6,w12,w3,w4,w11,w2],[w6,w3,w4,w239,w0,w2,w5],[w125,w6,w3,w4,w0,w2,w5],[w15,w6,w3,w4,w96,w2,w5],[w27,w15,w6,w3,w4,w2,w5],[w14,w15,w6,w3,w4,w0,w2],[w6,w12,w4,w11,w0,w118,w2],[w31,w6,w12,w4,w11,w0,w2],[w6,w3,w19,w11,w0,w2,w5],[w6,w21,w4,w0,w118,w2,w5],[w156,w6,w3,w11,w0,w2,w5],[w31,w127,w6,w4,w0,w2,w5],[w6,w3,w4,w238,w0,w2,w5],[w123,w6,w3,w4,w0,w2,w5],[w31,w14,w6,w3,w4,w0,w2],[w414,w3,w4,w11,w0,w2,w5],[w6,w52,w3,w4,w11,w0,w2],[w6,w3,w4,w313,w0,w2,w5],[w155,w6,w3,w4,w0,w2,w5],[w6,w52,w4,w116,w0,w2,w5],[w22,w6,w52,w4,w0,w2,w5],[w14,w6,w52,w3,w4,w0,w2],[w35,w8,w3,w4,w0,w25,w5],[w8,w9,w4,w0,w46,w2,w5],[w13,w1,w9,w4,w0,w46,w2],[w8,w21,w3,w4,w0,w25,w5],[w1,w3,w19,w0,w2,w25,w5],[w15,w1,w3,w4,w2,w25,w5],[w39,w1,w21,w3,w4,w0,w2],[w32,w8,w3,w4,w0,w25,w5],[w32,w1,w3,w4,w0,w2,w69],[w84,w1,w4,w0,w2,w25,w5],[w48,w1,w9,w0,w2,w25,w5],[w122,w1,w9,w4,w0,w25,w5],[w173,w1,w9,w4,w0,w2,w5],[w1,w9,w4,w0,w36,w2,w25],[w39,w1,w9,w12,w4,w0,w2],[w8,w9,w3,w4,w0,w69,w5],[w1,w9,w3,w0,w2,w63,w5],[w39,w8,w9,w3,w4,w0,w5],[w1,w3,w4,w24,w2,w25,w5],[w39,w1,w12,w3,w4,w0,w2],[w8,w3,w4,w11,w0,w25,w5],[w39,w1,w3,w4,w11,w0,w2],[w38,w8,w3,w4,w0,w25,w5],[w8,w3,w4,w0,w69,w25,w5],[w1,w3,w0,w2,w25,w63,w5],[w39,w1,w3,w4,w0,w2,w69],[w8,w3,w4,w0,w69,w5],[w1,w3,w4,w0,w2,w63,w5],[w1,w3,w0,w2,w69,w63,w5],[w1,w3,w0,w2,w63,w5],[w252,w1,w3,w0,w2,w69,w5],[w264,w1,w3,w4,w0,w2,w5],[w14,w1,w3,w4,w0,w2,w69],[w39,w8,w3,w4,w0,w25,w5],[w1,w3,w4,w236,w0,w2,w5],[w136,w1,w3,w4,w0,w2,w5],[w39,w8,w3,w4,w0,w5],[w39,w14,w1,w3,w4,w0,w2],[w8,w3,w4,w144,w0,w2,w5],[w6,w3,w4,w144,w0,w2,w5],[w1,w3,w144,w0,w2,w41,w5],[w1,w3,w144,w0,w2,w91],[w1,w441,w4,w0,w2,w5],[w201,w8,w3,w4,w0,w2,w5],[w201,w6,w3,w4,w0,w2,w5],[w1,w3,w457,w0,w2,w5],[w31,w8,w9,w4,w0,w2,w5],[w13,w31,w1,w9,w4,w0,w2],[w8,w9,w3,w19,w0,w2,w5],[w32,w1,w3,w19,w0,w2],[w13,w1,w9,w3,w19,w0,w2],[w15,w8,w9,w3,w4,w2,w5],[w15,w32,w1,w3,w4,w2],[w13,w15,w1,w9,w3,w4,w2],[w8,w9,w3,w4,w0,w47,w5],[w32,w8,w21,w3,w4,w0,w2],[w31,w8,w21,w4,w0,w2,w5],[w13,w31,w1,w21,w4,w0,w2],[w8,w21,w3,w19,w0,w2,w5],[w15,w1,w3,w19,w2,w5],[w1,w3,w19,w0,w2,w47,w5],[w13,w1,w21,w3,w19,w0,w2],[w1,w3,w19,w0,w2,w41,w5],[w14,w1,w3,w19,w0,w2],[w1,w3,w4,w0,w2,w199,w5],[w13,w1,w3,w4,w19,w0,w2],[w8,w3,w19,w0,w2,w5],[w1,w3,w19,w0,w2,w199,w5],[w154,w1,w3,w19,w0,w2],[w1,w3,w19,w0,w2,w28,w5],[w13,w1,w3,w19,w0,w2],[w1,w3,w4,w0,w2,w326,w5],[w13,w208,w1,w3,w4,w0,w2],[w158,w1,w3,w0,w2,w47,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 159) (nx := stop_x_5) (decHints stop_P 395 [16072999422212168640,15064817572212945296,13595167093412317657,1084220569665007804,16208664793905499905,795833121318690827,16144139060498198529,14996706318997385456,2236955241450766845,6573948845188670453,1294291260515879710,8213245255746651967,17888161314160899615,13569077271805636562,17509238702471111408,16082215668933054687,2237760785249946569,4539697809823076856,794163002423060720,12686445584097207536,1337476141798065137,17901538794666047519,15050755072991371233,12370559121808622329,4575124662378236479,17416369479161419259,2179649534012960723,12332538834519531871,2548944772328419118,8005996007695580479,13473280654865155578,17789693720442597147,7069510102291258246,1007324654667449841,14144322848125792413,18216907458684601461,13455928067756187600,13456526936612210506,358352036322804986,9947871416858684221,16284665851455763470,94299580917484719,813741339483885791,8067900007449689711,13595075307517726174,18406090708120192559,3405015758597926757,10885475001963738135,15092400981097164612,13272015381754014390,5385120699796615658,8579219785679913151,4903277510286554185,2530454245638908843,3127517722095712]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w13,w158,w1,w21,w3,w0,w2],[w15,w8,w21,w3,w4,w2,w5],[w15,w1,w3,w4,w2,w47,w5],[w13,w15,w1,w21,w3,w4,w2],[w8,w21,w3,w4,w0,w47,w5],[w13,w1,w21,w3,w4,w0,w47],[w8,w3,w4,w0,w47,w5],[w376,w1,w3,w4,w0,w2,w5],[w14,w1,w3,w4,w0,w2,w47],[w81,w1,w21,w3,w4,w0,w2],[w1,w3,w167,w0,w2,w41,w5],[w14,w1,w3,w167,w0,w2],[w346,w1,w3,w4,w0,w2,w5],[w39,w32,w8,w3,w4,w0,w5],[w32,w1,w3,w4,w0,w2,w56],[w32,w8,w3,w4,w11,w0,w2],[w84,w8,w9,w4,w0,w2,w5],[w173,w84,w1,w4,w0,w2,w5],[w84,w8,w4,w0,w2,w5],[w13,w84,w1,w4,w0,w2,w5],[w48,w8,w9,w0,w2,w5],[w13,w48,w1,w9,w0,w2,w5],[w73,w1,w9,w4,w0,w2,w5],[w122,w8,w9,w4,w0,w5],[w8,w9,w4,w0,w36,w2,w5],[w13,w1,w9,w4,w0,w36,w2],[w8,w9,w4,w0,w36,w2],[w73,w1,w9,w4,w0,w36,w2],[w37,w1,w9,w4,w11,w0,w2],[w14,w1,w9,w4,w0,w2,w134],[w8,w9,w3,w4,w24,w2,w5],[w13,w1,w9,w12,w4,w24,w2],[w13,w15,w1,w9,w12,w4,w2],[w214,w1,w9,w4,w0,w2,w5],[w14,w1,w9,w4,w0,w2,w77],[w1,w9,w12,w4,w0,w2,w56],[w1,w9,w12,w4,w0,w2,w51],[w8,w9,w4,w0,w242,w2,w5],[w48,w8,w3,w11,w0,w2,w5],[w13,w48,w8,w3,w0,w5],[w13,w48,w1,w3,w11,w0,w2],[w48,w1,w3,w0,w2,w485,w5],[w200,w13,w48,w1,w3,w0,w2],[w73,w1,w3,w4,w11,w0,w2],[w122,w8,w3,w4,w11,w0,w5],[w8,w3,w4,w11,w0,w36,w2],[w73,w8,w3,w4,w0,w5],[w73,w8,w3,w4,w0,w36,w5],[w13,w8,w3,w4,w0,w36],[w73,w8,w3,w4,w0,w36],[w8,w3,w4,w0,w2,w249,w5],[w6,w3,w4,w0,w2,w249,w5],[w14,w1,w3,w4,w0,w2,w324],[w372,w14,w1,w3,w4,w0,w2],[w8,w3,w4,w104,w0,w2,w5],[w6,w3,w4,w104,w0,w2,w5],[w1,w3,w104,w0,w2,w41,w5],[w14,w1,w3,w104,w0,w2,w5],[w14,w1,w3,w104,w0,w2],[w268,w1,w3,w4,w0,w2,w5],[w14,w1,w3,w4,w0,w2,w330],[w268,w14,w1,w3,w4,w0,w2],[w1,w3,w166,w0,w2,w41,w5],[w14,w1,w3,w166,w0,w2],[w14,w1,w3,w4,w0,w2,w325],[w23,w8,w4,w0,w46,w2,w5],[w13,w23,w1,w4,w0,w46,w2],[w8,w12,w3,w4,w0,w46,w2],[w1,w3,w0,w132,w2,w41,w5],[w14,w1,w3,w0,w132,w2],[w13,w1,w3,w4,w0,w132,w2],[w1,w3,w4,w0,w2,w490,w5],[w13,w210,w1,w3,w4,w0,w2],[w81,w1,w3,w4,w0,w46,w2],[w14,w1,w3,w4,w0,w2,w331],[w378,w1,w3,w4,w0,w2,w5],[w35,w15,w8,w3,w4,w2,w5],[w13,w35,w15,w1,w3,w4,w2],[w13,w1,w3,w4,w11,w0,w150],[w204,w1,w3,w4,w11,w0,w2],[w8,w3,w87,w4,w11,w0,w2],[w13,w8,w3,w87,w4,w0],[w1,w3,w87,w4,w0,w2,w56],[w1,w3,w87,w4,w0,w2,w51],[w37,w23,w1,w4,w11,w0,w2],[w23,w1,w12,w4,w0,w2,w56],[w23,w1,w12,w4,w0,w2,w51],[w31,w23,w8,w4,w0,w2,w5],[w13,w31,w23,w1,w4,w0,w2],[w1,w3,w0,w482,w2,w5],[w27,w14,w1,w3,w130,w2,w5],[w27,w14,w1,w3,w130,w2],[w126,w92,w1,w3,w4,w0,w2],[w126,w1,w3,w4,w0,w2,w5],[w126,w1,w3,w4,w0,w2],[w251,w92,w1,w3,w4,w0,w2],[w1,w3,w4,w303,w0,w2,w5],[w92,w1,w3,w0,w2,w91],[w92,w14,w1,w3,w0,w2,w5],[w92,w14,w1,w3,w0,w2],[w126,w92,w1,w3,w0,w2,w5],[w126,w92,w1,w3,w0,w2],[w251,w92,w1,w3,w0,w2],[w92,w1,w3,w303,w0,w2,w5],[w1,w3,w4,w0,w314,w2],[w14,w1,w3,w4,w0,w129,w2],[w126,w14,w1,w3,w4,w0,w2],[w1,w3,w456,w4,w0,w129,w2],[w1,w3,w452,w4,w0,w129,w2],[w1,w3,w4,w0,w483,w2],[w126,w1,w3,w4,w0,w129,w2],[w27,w14,w1,w3,w146,w2],[w30,w209,w1,w3,w0,w2,w5],[w30,w1,w3,w4,w11,w147,w2],[w1,w3,w165,w0,w96,w2,w5],[w14,w1,w3,w165,w0,w2],[w1,w3,w4,w165,w11,w0,w2],[w202,w27,w1,w3,w0,w2,w5],[w202,w1,w3,w4,w11,w0,w2],[w37,w209,w1,w3,w0,w2,w5],[w37,w1,w3,w4,w11,w147,w2],[w37,w1,w3,w4,w193,w11,w2],[w37,w1,w3,w4,w0,w322,w2],[w370,w1,w3,w4,w0,w2,w5],[w37,w368,w1,w3,w4,w0,w2],[w37,w27,w14,w1,w3,w0,w2],[w37,w1,w3,w4,w0,w246,w2],[w27,w1,w3,w0,w2,w250,w5],[w27,w14,w1,w3,w0,w2,w134],[w14,w1,w3,w0,w2,w250],[w30,w40,w1,w3,w0,w2,w5],[w30,w1,w52,w4,w11,w0,w2],[w8,w12,w3,w19,w0,w2,w5],[w1,w3,w19,w24,w2,w5],[w13,w1,w12,w3,w19,w0,w2],[w8,w12,w3,w4,w0,w47,w5],[w1,w3,w4,w24,w2,w47,w5],[w13,w1,w12,w3,w4,w0,w47],[w8,w21,w3,w4,w24,w2,w5],[w219,w1,w3,w4,w2,w5],[w37,w40,w1,w3,w0,w2,w5],[w40,w8,w12,w3,w0,w2,w5],[w13,w40,w1,w12,w3,w0,w2],[w1,w12,w3,w4,w24,w2,w56],[w1,w12,w3,w4,w24,w2,w51],[w137,w8,w12,w3,w4,w0,w5],[w1,w3,w4,w24,w2,w247,w5],[w27,w1,w3,w24,w2,w41,w5],[w27,w14,w1,w3,w24,w2],[w108,w1,w3,w4,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 159) (nx := stop_x_5) (decHints stop_P 528 [16644407979165791055,17897156418513205135,6874169438841479137,17417705676194212088,1953332936526290786,15914624989691370716,1013430256693104481,991080136605306733,3451163723090227263,16179446508489280261,17296940715831198149,391670234857136147,1009509007272646640,2025650073783504463,11387790366058939007,50523659044652655,4547500519078237055,16127950050913419586,9168771239130300737,347550148697460225,17314072177566305547,4327399038548516817,15258261509245369631,1246737394536783364,4032939183833022767,10321289360419451104,13327350662482088186,14924384601887411663,14524358367739768061,1306576609528045834,4233622200146512118,1129533770242625296,6965976323459718783,18433059453118274240,945609746959827452,6125030852641234814,8407001188597233904,18120228064533772980,2520886653012205420,4538254318086173179,5734473107988688816,2995328195408029881,17359335593781182962,12979165217793777473,10735653423974760383,3353840580123396878,14107736632831529439,17724762541102141363,18095053824775420697,5125734692191555467,4277049852316279007,1751764951016160091,6108441481906013873,12683549782647748021,10027815172180806479,2252357331120615563,2205373571381981460,17690111795357506372,6337466735582519097,5330132724283819615,3333965159266747888,16085551010296079859,15587485007837349713,3408458825732155380,9840212463329860]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w40,w1,w3,w0,w2,w41,w5],[w40,w1,w3,w0,w2,w91],[w40,w14,w1,w3,w0,w2],[w108,w40,w1,w3,w0,w2,w5],[w213,w40,w1,w3,w0,w2],[w172,w40,w1,w3,w0,w2],[w40,w8,w3,w0,w2,w5],[w13,w40,w1,w3,w0,w2,w5],[w1,w228,w4,w0,w24,w2,w5],[w34,w14,w1,w3,w4,w24,w2],[w137,w14,w1,w3,w4,w0,w2],[w137,w8,w3,w4,w0,w5],[w74,w15,w8,w3,w4,w2,w5],[w13,w74,w15,w1,w3,w4,w2],[w37,w15,w1,w3,w4,w11,w2],[w15,w1,w12,w3,w4,w2,w56],[w15,w1,w12,w3,w4,w2,w51],[w1,w3,w4,w0,w2,w497,w5],[w13,w1,w3,w4,w239,w0,w2],[w1,w3,w4,w0,w2,w487,w5],[w125,w1,w3,w0,w2,w41,w5],[w125,w14,w1,w3,w0,w2],[w13,w125,w1,w3,w4,w0,w2],[w263,w1,w3,w4,w0,w2,w5],[w14,w1,w3,w4,w0,w2,w197],[w15,w1,w3,w4,w2,w500,w5],[w13,w15,w1,w3,w4,w96,w2],[w15,w1,w128,w4,w2,w5],[w15,w1,w3,w4,w2,w247,w5],[w27,w15,w1,w3,w2,w41,w5],[w27,w14,w15,w1,w3,w2],[w13,w27,w15,w1,w3,w4,w2],[w81,w15,w1,w3,w4,w0,w2],[w14,w15,w1,w3,w4,w2,w28],[w15,w1,w3,w445,w4,w2,w5],[w267,w15,w1,w3,w4,w2,w5],[w1,w435,w4,w0,w2,w77,w5],[w1,w3,w4,w0,w322,w2,w77],[w214,w1,w3,w4,w11,w0,w2],[w1,w3,w4,w0,w246,w2,w77],[w209,w1,w12,w3,w0,w2,w5],[w1,w12,w3,w4,w11,w147,w2],[w1,w3,w241,w0,w2,w28,w5],[w1,w3,w241,w0,w2,w5],[w1,w99,w12,w4,w0,w2,w56],[w1,w99,w12,w4,w11,w0,w2],[w176,w1,w12,w4,w0,w2,w56],[w1,w3,w4,w192,w0,w2,w56],[w262,w1,w3,w4,w0,w2,w56],[w1,w12,w3,w4,w0,w2,w333],[w266,w1,w12,w3,w4,w0,w2],[w1,w3,w4,w192,w0,w2,w51],[w262,w1,w3,w4,w0,w2,w51],[w1,w12,w3,w4,w0,w2,w334],[w377,w1,w12,w3,w4,w0,w2],[w8,w141,w3,w4,w0,w170,w5],[w8,w3,w4,w0,w170,w5],[w160,w1,w3,w4,w0,w2,w56],[w360,w1,w3,w4,w0,w2,w5],[w14,w160,w1,w3,w4,w0,w2],[w160,w1,w3,w4,w11,w0,w2],[w1,w3,w233,w4,w0,w2,w56],[w1,w3,w241,w0,w2,w56,w5],[w22,w1,w3,w189,w0,w2,w5],[w14,w1,w3,w189,w0,w2],[w266,w1,w3,w4,w189,w0,w2],[w151,w22,w14,w1,w3,w0,w2],[w1,w439,w4,w0,w2,w5],[w8,w3,w4,w240,w0,w2,w5],[w6,w3,w4,w240,w0,w2,w5],[w277,w1,w76,w4,w2,w5],[w14,w1,w184,w76,w0,w2],[w14,w1,w3,w302,w0,w2],[w1,w230,w4,w0,w2,w5],[w22,w14,w1,w3,w0,w2,w133],[w1,w86,w4,w0,w2,w5],[w14,w1,w3,w0,w2,w329],[w8,w3,w19,w11,w0,w2,w5],[w1,w3,w19,w0,w2,w51,w5],[w13,w1,w3,w19,w11,w0,w2],[w8,w3,w4,w11,w0,w47,w5],[w13,w1,w3,w4,w11,w0,w47],[w8,w21,w4,w0,w118,w2,w5],[w218,w1,w4,w0,w2,w5],[w13,w1,w21,w3,w4,w0,w51],[w156,w8,w3,w11,w0,w2,w5],[w13,w156,w1,w3,w11,w0,w2],[w255,w8,w3,w4,w11,w0,w5],[w31,w127,w8,w4,w0,w2,w5],[w13,w1,w3,w4,w238,w0,w2],[w123,w1,w3,w0,w2,w41,w5],[w123,w14,w1,w3,w0,w2],[w13,w123,w1,w3,w4,w0,w2],[w81,w31,w1,w3,w4,w0,w2],[w13,w1,w3,w4,w11,w0,w327],[w1,w3,w233,w4,w0,w2,w51],[w8,w52,w3,w4,w11,w0,w2],[w1,w3,w4,w11,w0,w2,w101],[w38,w8,w3,w4,w0,w101,w5],[w1,w3,w4,w0,w2,w498,w5],[w1,w3,w4,w0,w2,w488,w5],[w155,w1,w3,w0,w2,w41,w5],[w155,w14,w1,w3,w0,w2],[w8,w52,w3,w4,w0,w101,w5],[w8,w3,w4,w0,w101,w5],[w265,w1,w3,w4,w0,w2,w5],[w14,w1,w3,w4,w0,w2,w101],[w22,w1,w52,w0,w2,w41,w5],[w22,w14,w1,w52,w0,w2],[w22,w14,w1,w3,w0,w2,w149],[w1,w229,w4,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 159) (nx := stop_x_5) (decHints stop_P 412 [2521088318736938192,2068810644497515211,13219823357280811284,4881737057814135733,18127264886190492446,17642464286079759563,5599649713608148132,6579000647500897851,8644236267752803643,405107755050332512,6862143912325669808,69248597278095866,4904868526482852704,2234059740982350913,17733098359148156918,12104356096440799113,16106594052420695111,16438863149608204641,17298082708362578929,17969889755306471281,13122918869502623488,5431868423910939640,13360942846313553835,2679186439011307546,17396555438727520735,17717279747397907997,13673418635092166429,6985383051977621937,13885321235902600719,3783901994771548449,17830957773110934799,1268313563219169232,17469989696198998735,6277442225536529577,2158477971438825956,1252272856103969911,2181837748223145487,18065268496378982879,3705321140053317405,2159400838383269567,16099235482723807431,1689152499430903153,3744599258887879361,991050849163886508,2469117655656549046,12718692349225348973,1997343968316998065,16079572236517760014,3192890727145591169,4864414435930845634,1095]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 411 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w35,w6,w9,w3,w4,w0,w2,w5],[w35,w6,w9,w4,w0,w2,w5],[w6,w21,w9,w3,w4,w0,w2,w5],[w6,w21,w3,w4,w0,w2,w5],[w32,w6,w9,w3,w4,w0,w2,w5],[w32,w6,w3,w4,w0,w2,w5],[w6,w9,w4,w0,w95,w2,w5],[w6,w9,w12,w3,w4,w0,w2,w5],[w6,w9,w12,w4,w0,w2,w5],[w97,w6,w9,w4,w0,w2,w5],[w6,w9,w3,w4,w11,w0,w2,w5],[w38,w6,w9,w3,w4,w0,w2,w5],[w48,w6,w3,w0,w2,w5],[w6,w3,w4,w11,w0,w95,w2,w5],[w6,w3,w4,w0,w36,w2,w5],[w6,w3,w4,w0,w36,w2],[w74,w6,w3,w4,w0,w2,w5],[w35,w6,w3,w4,w0,w46,w2,w5],[w6,w3,w4,w0,w46,w2,w5],[w35,w23,w6,w4,w0,w2,w5],[w35,w6,w12,w3,w4,w0,w2,w5],[w35,w6,w3,w4,w11,w0,w2,w5],[w223,w3,w4,w0,w2,w5],[w6,w3,w87,w4,w0,w2,w5],[w23,w6,w12,w4,w0,w2,w5],[w23,w6,w3,w4,w11,w0,w2,w5],[w38,w23,w6,w3,w4,w0,w2,w5],[w6,w21,w12,w3,w4,w0,w2,w5],[w6,w12,w3,w4,w0,w24,w2,w5],[w6,w3,w4,w0,w24,w2,w5],[w74,w6,w12,w3,w4,w0,w2,w5],[w15,w6,w12,w3,w4,w0,w2,w5],[w15,w6,w3,w4,w0,w2,w5],[w6,w12,w3,w4,w11,w0,w2],[w6,w3,w4,w0,w243,w2,w5],[w6,w141,w3,w4,w0,w2,w5],[w6,w21,w3,w4,w11,w0,w2,w5],[w6,w3,w4,w11,w0,w118,w2,w5],[w31,w6,w3,w4,w11,w0,w2,w5],[w31,w6,w3,w4,w0,w2,w5],[w127,w6,w3,w4,w11,w0,w2,w5],[w38,w6,w3,w4,w11,w0,w2],[w38,w6,w3,w234,w4,w0,w2,w5],[w38,w6,w52,w3,w4,w0,w2,w5],[w6,w52,w3,w4,w0,w2,w5],[w35,w1,w3,w4,w0,w2,w25,w5],[w1,w9,w4,w0,w2,w119,w5],[w1,w9,w4,w0,w46,w2,w5],[w35,w1,w9,w4,w0,w2,w25,w5],[w13,w35,w1,w9,w4,w0,w2,w5],[w102,w1,w3,w4,w0,w25,w5],[w1,w21,w3,w4,w0,w2,w25,w5],[w32,w1,w3,w4,w0,w2,w25,w5],[w1,w9,w4,w0,w95,w2,w25,w5],[w30,w1,w9,w4,w0,w25,w5],[w120,w1,w9,w4,w0,w2,w25,w5],[w1,w9,w12,w4,w0,w2,w25,w5],[w97,w1,w9,w4,w0,w2,w25,w5],[w1,w9,w3,w4,w0,w2,w69,w5],[w39,w1,w9,w3,w4,w0,w2,w5],[w30,w1,w3,w4,w0,w25,w5],[w120,w1,w3,w4,w0,w2,w25,w5],[w1,w12,w3,w4,w0,w2,w25,w5],[w34,w1,w3,w4,w0,w25,w5],[w1,w3,w4,w11,w0,w2,w25,w5],[w38,w1,w3,w4,w0,w2,w25,w5],[w1,w3,w4,w0,w2,w69,w25,w5],[w1,w3,w4,w0,w2,w69,w5],[w39,w1,w3,w4,w0,w2,w25,w5],[w39,w1,w3,w4,w0,w2,w5],[w1,w9,w76,w4,w0,w2,w5],[w102,w1,w76,w4,w0,w2,w5],[w1,w3,w4,w144,w0,w2,w5],[w201,w1,w3,w4,w0,w2,w5],[w340,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w491,w5],[w102,w1,w3,w4,w0,w2,w91],[w102,w14,w1,w3,w4,w0,w2],[w31,w1,w9,w4,w0,w2,w5],[w1,w9,w3,w19,w0,w2,w5],[w15,w1,w9,w3,w4,w2,w5],[w1,w9,w3,w4,w0,w2,w47,w5],[w32,w1,w21,w3,w4,w0,w2],[w13,w1,w21,w9,w3,w4,w0,w2],[w31,w1,w21,w4,w0,w2,w5],[w1,w21,w3,w19,w0,w2,w5],[w1,w3,w4,w19,w0,w2,w5],[w1,w3,w19,w0,w2,w5],[w208,w1,w3,w4,w0,w2,w5],[w158,w1,w21,w3,w0,w2,w5],[w15,w1,w21,w3,w4,w2,w5],[w1,w21,w3,w4,w0,w2,w47,w5],[w1,w3,w4,w0,w2,w47,w5],[w1,w21,w3,w4,w0,w2,w41,w5],[w14,w1,w21,w3,w4,w0,w2],[w1,w21,w3,w4,w0,w2,w28,w5],[w13,w1,w21,w3,w4,w0,w2],[w32,w1,w9,w12,w4,w0,w2],[w1,w3,w4,w167,w0,w2,w5],[w154,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w492,w5],[w39,w32,w1,w3,w4,w0,w2,w5],[w32,w1,w12,w3,w4,w0,w2],[w32,w1,w3,w4,w0,w2,w41,w5],[w14,w32,w1,w3,w4,w0,w2],[w32,w1,w3,w4,w0,w2,w28,w5],[w32,w1,w3,w4,w11,w0,w2],[w84,w1,w9,w4,w0,w2,w5],[w84,w1,w4,w0,w2,w5],[w48,w1,w9,w0,w2,w5],[w122,w1,w9,w4,w0,w2,w5],[w1,w9,w4,w0,w36,w2,w5],[w1,w9,w4,w0,w36,w2],[w13,w1,w9,w4,w0,w95,w2,w5],[w399,w1,w9,w4,w0,w2,w5],[w1,w9,w4,w0,w2,w248,w5],[w37,w1,w9,w4,w0,w2,w5],[w1,w9,w4,w0,w2,w134,w5],[w30,w1,w9,w4,w11,w0,w2,w5],[w30,w38,w1,w9,w4,w0,w2,w5],[w1,w9,w3,w4,w24,w2,w5],[w13,w1,w9,w12,w3,w4,w0,w2],[w1,w9,w12,w4,w24,w2,w5],[w15,w1,w9,w12,w4,w2,w5],[w1,w9,w4,w0,w2,w77,w5],[w1,w9,w12,w4,w0,w2,w28,w5],[w1,w9,w12,w4,w11,w0,w2],[w13,w1,w9,w12,w4,w0,w2],[w1,w9,w4,w0,w242,w2,w5],[w1,w9,w4,w0,w2,w328,w5],[w97,w1,w9,w4,w0,w2,w28,w5],[w1,w9,w3,w4,w0,w2,w56,w5],[w1,w9,w3,w4,w0,w2,w51,w5],[w13,w1,w9,w3,w4,w11,w0,w2],[w48,w8,w3,w0,w2,w5],[w34,w48,w1,w3,w0,w2,w5],[w48,w1,w3,w11,w0,w2,w5],[w200,w48,w1,w3,w0,w2,w5],[w48,w1,w3,w0,w2,w5,w501],[w13,w48,w1,w3,w0,w2,w5],[w34,w1,w3,w4,w0,w36,w2],[w122,w1,w3,w4,w11,w0,w2,w5],[w1,w3,w4,w11,w0,w36,w2],[w13,w1,w3,w4,w11,w0,w95,w2],[w73,w1,w3,w4,w0,w2,w5],[w122,w8,w3,w4,w0,w5],[w8,w3,w4,w0,w36,w2,w5],[w1,w3,w4,w0,w2,w332,w5],[w73,w1,w3,w4,w0,w36,w2,w5],[w13,w1,w3,w4,w0,w36,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 411) (nx := stop_x_6) (decHints stop_P 2868 [13799274509581529568,267317483356270597,15991191015259639280,1946030513138503435,18379050375719030574,13051162388138630913,4547258420639243015,1088587912562454966,17343837178456382217,1953154936421695396,17415901478515339504,3389028255145598900,410021896969564173,6562055822442778398,16262744618040254961,1232578970451119636,10660179605589981455,17415421621851609947,2237727034323175693,12731678010061291710,17366163496507609088,13177633095974568049,16356475978758619616,2163331524798447072,5728017231949873133,3412344994194484748,959003928856610229,4349161063963298718,800333438870020187,6573854358989288815,17993487669681305008,11170534223605619684,698088071233726896,13451983217451712335,13380294939334772473,15199749466259938057,16169881656437181184,1805369169973085616,2259668954435490139,135302945441166287,8897712025207966494,1232611955626082351,16175702740783325307,819093288988115906,12966391856754285323,4544607082034167931,211769357027598090,17734906115339433905,1819308408540831683,411429611427459248,1034687667951218779,856798514822256049,4104390522001099611,12953957475550916412,6561750911547016629,6576933032859212545,6194735672773775361,18135726387808942000,34756669399305142,14339213896242933777,17717511108278336719,15271806414234881800,40260753208335195,647180867487465279,6570195176497483919,2163339361651831520,4468099385675944347,12803928018629890331,17388241994939980017,11226065255962595296,5753064914754213167,8001519815877171968,700784799816313086,16839345949713825883,1953179463283635952,16096698159227406911,4111210182570521488,13091993828025667807,6582905973859443445,12682435668756344587,9439174399515886001,1973420714599603035,3725520375627329027,384130103287951363,167544832178472274,17606041355550996275,6175478048369946741,3483831142849951155,17818987474189495043,1756223568981465976,1984099634880225780,17343512858026307983,9349252857942146839,13339109878236134920,1005907701368029958,4559122471627725737,3656653571046181266,2396442217921228816,4547406341173743627,5621352165939027458,3461516286717593756,761353896153648624,1365014349250250742,1009140576172049200,12173231129754776363,90076549257102177,17075203493288352655,13659166000987353436,18342915543679762865,12705181354991521788,12804580021020858865,1957360772868458737,12746903214856139151,168871375895810049,13015136960622379025,2664546699566051761,3460790024159312667,8373411280433767227,8362686635538702387,16754830936769519712,6481937052016510976,509311883904426100,16389481896809281123,5571479920322885056,11489565763471565575,1953228646876586806,4901047106461703028,12700207093273358914,4904772826863704897,4733534044193158978,16665413965118026769,2842417263914411793,10439301115224113383,3603868377601558909,5135280322216154499,15930953664030325599,4229733206220566755,3330474043679993667,229930110495966024,4062026081379122992,17614761782005068830,576743202422570919,17897832280831034184,621248501605524336,11508369585740586779,4471958010330327031,13562923735936446238,2814248457284219805,4876058512124657459,11366098518399207551,592285958634079751,13255815500835906312,3490816889531090810,16649288236465586978,8780831264885644784,14545442208409574339,3330474305696629243,2159255514284046392,8205404894190548807,12340781806557191989,243325350521882356,4067277143349883107,10889128253406696496,18001904807027437367,17600969990095430466,17524948465043387243,3735487346343113546,17418655844906863092,4427565898594901876,17415905877407424259,17727858839071168541,16080558906439272052,216422612273836673,5700322492658096947,12920609211866815991,4911019754577321793,8520702061577772535,1689543682668589643,8426714605315916255,122080664622625247,4920215516789993499,17415897638026025830,16079853972950559890,8877710593211889521,522457414525001200,1029370731847368514,11886923587820981831,6349499829793603652,4620994931047298119,307160540139454943,17798319204194078822,5146373523519270999,4619315591692874868,8233217852830933056,3459296794554404980,16114429502777137392,483081446779537537,1028543899103211328,9358214255414035512,10311955917050171173,3694227280172839345,9358326262125041249,15106752182051808374,10311836941176780022,3531181945932750321,8213019665861194004,3611889237628252643,18123011772951774079,3760560110619976323,153124457516565028,144681725413826035,949993497574704389,5782094302022863620,2454041641808422149,3461865007797526048,16352817603241070672,3760561210399961152,656945278843114756,558165222955151584,2452648831134850830,49610810545266437,13782111339741983808,3461865763122712071,16069037260729753632,3521848088552408465,153261064069252148,12711724357044732389,16725794662409289472,2315413472456774111,2538622961976030293,3842100576674492850,12777083262385997891,7629512334727302,17944884214848288441,6394970837497514269,7734355088786815760,6072260020006286660,1004549088866560837,4573983698809068394,188008673313703257,9431806424471515972,1953358401701688196,2158571251850018884,16076445555194353113,11100797675930393488,3675239057398520095,8700747038533505652,1950535500164886755,4844361229281661503,1232609065330389428,1007294346314183951,11664117121775419306,6021363434801652208,2163172588158270981,16073364868614346761,4557134984907137,16071305435670978040,800653421069843360,800545627638336315,17878710321582644252,16157593004358368736,793483122487991794,5899791052615735264,793842055304447232,6125743233627709232,17605448698218696931,217029321840343581,5428248542729753392,17586082532244911316,5179179345906457117,4674828030303929355,12742354930498273344,5497784656349847040,41059191609220864,16159014547693362958,3459385404459888688,5779608436440323124,11664072754411410944,3425583396094478519,12984523281126142005,17605508842026755380,2449572127450288325,6775117391144919519,11470109790561420482,6866929562790338060,16197745678694089676,12948048903057305855,17420416703371719104,2161129941225929245,126594134218039353,16085472145484495883,11664074561162557601,838196456304975626,5526552595579036766,16159162029634048459,4323537701368103092,3842455330275328176,16069048108249531616,18033417900655761]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w8,w3,w4,w0,w36,w2],[w1,w3,w4,w0,w36,w2,w332],[w73,w1,w3,w4,w0,w36,w2],[w23,w1,w4,w0,w2,w119,w5],[w30,w1,w3,w4,w0,w119,w5],[w1,w3,w4,w0,w2,w249,w5],[w373,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w119,w91],[w14,w1,w3,w4,w0,w2,w119,w5],[w14,w1,w3,w4,w0,w2,w119],[w1,w3,w4,w0,w2,w324,w5],[w347,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w104,w0,w2,w5],[w1,w3,w4,w0,w2,w330,w5],[w120,w1,w3,w4,w0,w2,w91],[w120,w14,w1,w3,w4,w0,w2,w5],[w120,w14,w1,w3,w4,w0,w2],[w1,w3,w4,w166,w0,w2,w5],[w1,w3,w4,w0,w2,w325,w5],[w74,w8,w3,w4,w0,w2,w5],[w74,w1,w3,w4,w0,w2,w41,w5],[w74,w14,w1,w3,w4,w0,w2],[w13,w35,w1,w3,w4,w0,w46,w2],[w23,w1,w4,w0,w46,w2,w5],[w1,w12,w3,w4,w0,w46,w2],[w1,w3,w4,w0,w132,w2,w5],[w210,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w46,w2,w41,w5],[w14,w1,w3,w4,w0,w46,w2],[w1,w3,w4,w0,w2,w331,w5],[w13,w1,w3,w4,w0,w46,w2],[w13,w35,w23,w1,w4,w0,w2,w5],[w35,w15,w1,w3,w4,w2,w5],[w13,w35,w1,w12,w3,w4,w0,w2],[w13,w35,w1,w3,w4,w11,w0,w2],[w34,w1,w3,w4,w0,w150,w5],[w1,w3,w4,w11,w0,w2,w150,w5],[w38,w1,w3,w4,w0,w2,w150,w5],[w13,w1,w3,w4,w0,w150,w5],[w204,w1,w3,w4,w0,w2,w5],[w8,w3,w87,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w494,w5],[w204,w1,w3,w87,w4,w0,w2,w5],[w1,w3,w87,w4,w0,w2,w28,w5],[w1,w3,w87,w4,w11,w0,w2],[w13,w1,w3,w87,w4,w0,w2],[w37,w23,w1,w4,w0,w2,w5],[w30,w23,w1,w4,w11,w0,w2,w5],[w30,w38,w23,w1,w4,w0,w2,w5],[w23,w1,w4,w0,w2,w77,w5],[w37,w23,w1,w12,w4,w0,w2,w5],[w23,w1,w12,w4,w0,w2,w28,w5],[w23,w1,w12,w4,w11,w0,w2],[w13,w23,w1,w12,w4,w0,w2],[w23,w1,w3,w4,w0,w2,w56,w5],[w23,w1,w76,w4,w0,w2,w5],[w31,w23,w1,w4,w0,w2,w5],[w23,w1,w3,w4,w0,w2,w51,w5],[w13,w23,w1,w3,w4,w11,w0,w2],[w1,w3,w4,w468,w0,w2,w5],[w358,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w472,w2,w5],[w357,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w11,w0,w2,w248],[w1,w52,w4,w0,w2,w171,w5],[w1,w3,w4,w471,w0,w2,w5],[w339,w1,w3,w4,w0,w2,w5],[w27,w1,w3,w4,w130,w2,w5],[w92,w1,w3,w4,w0,w2,w5],[w92,w1,w3,w0,w2,w5],[w1,w3,w4,w0,w130,w2,w91],[w14,w1,w3,w4,w0,w130,w2,w5],[w14,w1,w3,w4,w0,w130,w2],[w1,w3,w4,w0,w129,w2,w5],[w1,w3,w4,w0,w129,w2],[w1,w3,w4,w0,w481,w2,w5],[w1,w3,w4,w146,w96,w2,w5],[w27,w1,w3,w4,w146,w2,w5],[w1,w3,w4,w146,w0,w2,w91],[w14,w1,w3,w4,w146,w0,w2],[w359,w1,w3,w4,w0,w2,w5],[w30,w1,w3,w4,w0,w147,w2,w5],[w30,w1,w3,w4,w193,w0,w2,w5],[w30,w1,w3,w4,w0,w77,w5],[w37,w30,w1,w3,w4,w11,w0,w2],[w1,w3,w4,w165,w0,w2,w5],[w202,w1,w3,w4,w0,w2,w5],[w37,w1,w3,w4,w0,w147,w2,w5],[w37,w1,w3,w4,w193,w0,w2,w5],[w1,w3,w4,w193,w0,w2,w5],[w37,w1,w3,w4,w0,w77,w5],[w37,w1,w3,w4,w0,w96,w2,w5],[w37,w27,w1,w3,w4,w0,w2,w5],[w37,w14,w1,w3,w4,w0,w2],[w37,w1,w3,w4,w11,w0,w2],[w1,w3,w4,w0,w96,w2,w134,w5],[w27,w1,w3,w4,w0,w2,w134,w5],[w1,w3,w4,w0,w2,w250,w5],[w14,w1,w3,w4,w0,w2,w134],[w344,w1,w3,w4,w0,w2,w5],[w30,w1,w3,w4,w0,w24,w2,w5],[w30,w15,w1,w3,w4,w0,w2,w5],[w30,w1,w12,w3,w4,w11,w0,w2],[w335,w1,w3,w4,w0,w2,w5],[w30,w38,w1,w3,w4,w11,w0,w2],[w341,w1,w3,w4,w0,w2,w5],[w30,w38,w1,w234,w4,w0,w2,w5],[w30,w38,w1,w52,w4,w0,w2,w5],[w30,w1,w52,w4,w0,w2,w5],[w1,w12,w3,w19,w0,w2,w5],[w1,w12,w3,w4,w0,w2,w47,w5],[w1,w21,w3,w4,w24,w2,w5],[w13,w1,w21,w12,w3,w4,w0,w2],[w37,w1,w3,w4,w0,w24,w2,w5],[w40,w1,w12,w3,w0,w2,w5],[w1,w12,w3,w4,w24,w2,w28,w5],[w1,w12,w3,w4,w11,w24,w2],[w137,w1,w12,w3,w4,w0,w2,w5],[w13,w1,w12,w3,w4,w0,w24,w2],[w27,w1,w3,w4,w24,w2,w5],[w40,w1,w3,w4,w0,w2,w5],[w40,w1,w3,w0,w2,w5],[w1,w3,w4,w0,w24,w2,w41,w5],[w14,w1,w3,w4,w0,w24,w2],[w34,w1,w3,w4,w24,w2,w5],[w137,w1,w3,w4,w0,w2,w5],[w74,w15,w1,w3,w4,w2,w5],[w13,w74,w1,w12,w3,w4,w0,w2],[w1,w12,w3,w4,w0,w2,w197,w5],[w37,w15,w1,w3,w4,w0,w2,w5],[w15,w1,w12,w3,w4,w2,w28,w5],[w15,w1,w12,w3,w4,w11,w2],[w13,w15,w1,w12,w3,w4,w0,w2],[w1,w3,w4,w239,w0,w2,w5],[w125,w1,w3,w4,w0,w2,w5],[w15,w1,w3,w4,w0,w2,w197,w5],[w1,w3,w4,w0,w2,w197,w5],[w338,w1,w3,w4,w0,w2,w5],[w15,w1,w3,w4,w96,w2,w5],[w27,w15,w1,w3,w4,w2,w5],[w15,w1,w3,w4,w0,w2,w41,w5],[w14,w15,w1,w3,w4,w0,w2],[w15,w1,w3,w4,w0,w2,w28,w5],[w15,w1,w3,w4,w2,w28,w5],[w34,w15,w1,w3,w4,w2,w5],[w13,w15,w1,w3,w4,w0,w2],[w13,w1,w12,w3,w4,w0,w77],[w1,w3,w4,w0,w96,w2,w77,w5],[w1,w3,w4,w0,w2,w499,w5],[w214,w1,w3,w4,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 411) (nx := stop_x_6) (decHints stop_P 3371 [12734456094725828576,13961354290568216755,14103200212495482881,13010350262896690099,3768582988150136896,12742354886440518965,15009591150665216,7574474085353074180,16158982283918098656,381474129925431378,16163511285048161550,15716987328759268148,4482829865657999839,3473599351044112943,9225630846878496432,5409169521451868211,1029982031276882747,2514244860849003419,4950777888193070116,3691615874942312718,17601387993088607767,12788806424821435165,4787975439567427092,13164604524523047716,2323873101601026996,3697544329245768484,231481296259666000,10596971174298845232,6944633371768888131,576716024187040223,12816996510421873637,12712307287219969524,6152023312437080342,2159964146815731720,6465252136526610811,2984524881230457109,10059275447223732409,7764020324179090329,8871511920772586993,1037711975216805561,2159113948793344363,5425480114260110171,7780931088149884825,4615703014037012731,5094774841829965392,4901803166551159263,289360346434715874,4261566606888752710,16442167595542191604,800298245874003968,4252440044678508767,13093569282304094267,8133390131220312547,6076089400321696693,16304923685929859780,16099034372209986352,2157729357484178097,11089263898795273147,3102401207173727351,6228420139149381859,10039461465796592499,5758729523971442003,9513015299763880783,6933592037877878328,578580006061452384,11046198617087121673,340339672664111435,13970049018635814073,216235673323058689,16405200313179619807,11217406871221783363,4157661512075555039,13066148153934170425,1495722481718863140,5413581398679930390,5445428222320387138,13380558826905870625,578866030995441929,6637735668568199833,11212643682244296961,361701206661241736,13380951917306013252,2159952924592010745,12920995560831442716,16130519469295351040,230954079085065392,12989288362161594115,17415895860876795716,16085733449781959437,16145651191787828912,3486067657229075504,21848506182337296,3696464694353465364,2158569696789848080,16168157892788124572,12889375874671725605,13884650292380300487,2035072538705441217,12745322993344956336,4764252352998546935,16158986124127335538,1276683289411584177,11816251212163047233,1243011160006144017,555011414565953347,13969935164701965150,18149755683872268,16160416041914462268,13735781480948039811,8934174501959076615,13027581986923888864,50595144310998364,15122941375146892096,16083216357109326656,6142998198218913712,2098097861110439747,3696464694353068291,17428960265142803972,5497773970851662605,12744093966929035772,3490343451185978872,3779706684252303840,4819790082513843998,17596817423983628767,14695556750228864285,18275345405989028016,17409823183402848489,12804584779020213005,2532379647121829937,122796770463004483,4787772464320612,3706713298397495732,3675785387082199136,10400220019551315122,2522068993250186499,5766023900437750963,4955793987443611,16163948250977210675,4733762642971411792,1005616693174869508,1963675051990668715,76689022394893595,1168124675225567664,1153901183194571008,6379265599003654913,2473270944373626549,1021625491180889381,6136119674823114175,11496878373961932290,16194132756468457247,17920617666110705751,2161114152679755037,18239000010804289773,16077320673846944223,136759476794295009,10058993436094193950,10025806517830293681,14108882490687826098,12763786046749586131,2159670740946516152,13677958930873385101,16108122402664095224,2304576062480168417,15902456347450807826,2448571535954719442,3253518540742733089,13168193120399860434,6332081012432830390,16275882738103035616,3337538194810386614,16275760949704605664,18005918575681730743,229701036251668729,16100675560479537008,3684657128427879856,2533008948480307687,1008437839453544227,9129041851341485035,13237229509463197508,8883141847912944151,5166773643942880375,16139509040195692302,2820580619561172912,1306456956624729927,1239180553509384415,96892654879792643,14852304093667399681,576886267623199728,16145479697220632862,14181305193501846288,9837260505887072287,13682462919418904833,17158143174047925494,12745867544955467091,9288252590215257862,11010038116050331648,1089297941213805007,3856125512654911161,284253644960215064,16073487911550145521,3463294191197881585,250797740138899235,3314897283660316944,2158262921882308161,2157370213178757854,2432141190944993631,17636517382372520415,12803997761387859741,17158141419886351894,1015200440426589035,7753247183125082591,16072819068043750220,2157312526560133089,13766963440955483455,1260759380029073912,12749753219211631375,674990127611310559,2164808513953783952,375273153491570585,1089326750919465278,2159920091555899691,17428843636679446409,12752273237226491691,3973828679133003703,303786130314313218,16077868330974950832,592141158226922993,580515768601469288,374660791161006208,1604807145903856464,8233706312513359807,12804859853994528804,10357999134712284993,13367885839997404424,17778250353630452608,4782821833475131899,3765012446426989700,4913678445634160063,206901897438915395,1048619491647157762,206904930960535632,16429181978200556533,7736694889485708785,16112555714644471860,12984986309078860034,8083388142372340661,4272997631158176528,5828843157040618308,3312930171366161221,6578073362669009808,3845142678722691295,16081875650613035955,206901714027432706,11238652334618713676,17673624985242913793,4964080406538539053,14690792515348615717,459461652043320132,3313717100179456008,6573884687388553217,6110061678778211131,13597419168673512254,1360029686336511820,12991956618075944275,12948995580993674844,13598076875024969212,13191851703526601795,16526878278715552693,13251048390912852915,17391559590087095363,1237912517254353197,4634224766948951356,5436533916994059444,8555920901014380897,14684909217598084971,13597153617826033140,1360082051267636732,4877930676350864154,17590586133484670548,4255448306903195949,144447187740262656,3311187719828623445,6562553057253211073,4055507158305817630,3784254938921776195,12984125313199588164,1014118590014570929,6049373338382697542,1046507668171162491,10091987404789392095,17378815038235821407,3531686521353211447,16225892487012413459,13470283392079175156,12610961003096770568,7134584577771774064,3707325816163533622,17298045862039137776,17614782460836570038,17847821888759554605,434509933459256147,16078043221956383734,216422999089723426,72114108022984755,12686930081585787408,69649879162898359,16690953709801737327,16077342910939540977,1018996393499900962,16297950069020226099,229108477056021575,1095767837715344882,3312325107939276720,8378708655286993826,4693332891746361102,3310558206771557490,5437172174036080530,13196441906950653812,3310152004073158577,3312544031803382579,3684839462022602658,12913823648823910011,8393437584159126583,8868482603925182388,3311028492512412795,1006475008311246706,16108282928915250076,63467638024436514,14646009457982636257,18208250865793040452,17393796717290214189,2181508052569051012,3836139224143298881,578255159847990341,9161887691523200,4957276945433730290,57266061425031631]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w14,w1,w3,w4,w0,w2,w77],[w1,w3,w4,w469,w0,w2,w5],[w1,w3,w4,w11,w0,w2,w77],[w1,w12,w3,w4,w0,w147,w2,w5],[w37,w1,w12,w3,w4,w11,w0,w2],[w1,w231,w3,w4,w0,w2,w28,w5],[w1,w231,w3,w4,w0,w2,w5],[w276,w1,w3,w4,w0,w2,w28,w5],[w276,w1,w3,w4,w0,w2,w5],[w1,w99,w12,w4,w0,w2,w28,w5],[w1,w99,w12,w4,w0,w2,w5],[w176,w1,w12,w4,w0,w2,w28,w5],[w1,w12,w3,w4,w11,w0,w2,w28],[w1,w12,w3,w4,w0,w2,w56,w28],[w1,w12,w3,w4,w0,w2,w56],[w1,w3,w444,w4,w0,w2,w5],[w1,w436,w3,w4,w0,w2,w5],[w121,w1,w12,w3,w4,w0,w2],[w1,w12,w4,w11,w0,w118,w2],[w31,w1,w12,w4,w11,w0,w2],[w1,w12,w3,w4,w11,w0,w2,w51],[w1,w12,w3,w4,w0,w2,w51],[w8,w3,w4,w0,w243,w2,w5],[w348,w1,w3,w4,w0,w2,w5],[w8,w141,w3,w4,w0,w2,w5],[w1,w141,w3,w4,w0,w2,w170,w5],[w1,w3,w4,w0,w2,w170,w5],[w342,w1,w3,w4,w0,w2,w5],[w1,w141,w3,w4,w0,w2,w28,w5],[w1,w291,w3,w4,w0,w2,w28,w5],[w1,w291,w3,w4,w0,w2,w5],[w97,w1,w99,w4,w0,w2,w28,w5],[w97,w1,w99,w4,w0,w2,w5],[w398,w1,w3,w4,w0,w2,w5],[w160,w1,w3,w4,w0,w2,w28,w5],[w1,w99,w3,w4,w0,w2,w56,w5],[w160,w1,w3,w4,w0,w2,w5],[w1,w99,w3,w4,w11,w0,w2,w5],[w1,w3,w233,w4,w0,w2,w28,w5],[w176,w1,w3,w4,w0,w2,w56,w5],[w1,w231,w3,w4,w0,w2,w56,w5],[w336,w1,w3,w4,w0,w2,w5],[w395,w1,w3,w4,w0,w2,w56,w5],[w1,w442,w3,w4,w0,w2,w5],[w1,w3,w4,w189,w0,w2,w5],[w151,w1,w3,w4,w116,w0,w2,w5],[w151,w22,w1,w3,w4,w0,w2,w5],[w151,w14,w1,w3,w4,w0,w2],[w102,w1,w292,w4,w0,w2,w5],[w34,w367,w1,w3,w0,w2,w5],[w34,w1,w3,w443,w4,w0,w2],[w253,w1,w76,w4,w0,w2,w5],[w1,w3,w4,w240,w0,w2,w5],[w366,w1,w3,w4,w0,w2,w5],[w397,w1,w3,w4,w0,w2,w5],[w1,w184,w76,w4,w0,w2,w5],[w17,w1,w76,w4,w0,w2,w5],[w1,w76,w3,w4,w0,w2,w91],[w14,w1,w76,w3,w4,w0,w2,w5],[w14,w1,w76,w3,w4,w0,w2],[w34,w1,w3,w4,w0,w51,w5],[w121,w1,w3,w4,w0,w2,w133],[w1,w438,w3,w4,w0,w2,w5],[w1,w3,w4,w302,w0,w2,w5],[w337,w1,w3,w4,w0,w2,w5],[w121,w1,w3,w4,w0,w51,w5],[w121,w14,w1,w3,w4,w0,w2],[w22,w1,w3,w4,w0,w2,w133,w5],[w343,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w329,w5],[w374,w1,w3,w4,w0,w2,w5],[w14,w1,w3,w4,w0,w2,w133],[w1,w3,w4,w11,w0,w2,w133],[w1,w3,w19,w11,w0,w2,w5],[w1,w3,w4,w11,w0,w2,w47,w5],[w1,w21,w4,w0,w118,w2,w5],[w1,w21,w3,w4,w0,w2,w51,w5],[w13,w1,w21,w3,w4,w11,w0,w2],[w156,w1,w3,w11,w0,w2,w5],[w255,w1,w3,w4,w11,w0,w2,w5],[w13,w1,w3,w4,w11,w0,w118,w2],[w31,w127,w1,w4,w0,w2,w5],[w13,w31,w1,w3,w4,w11,w0,w2],[w1,w3,w4,w238,w0,w2,w5],[w123,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w486,w5],[w31,w1,w3,w4,w0,w2,w41,w5],[w31,w14,w1,w3,w4,w0,w2],[w13,w31,w1,w3,w4,w0,w2],[w1,w3,w4,w11,w0,w2,w327,w5],[w127,w1,w3,w4,w0,w2,w51,w5],[w13,w127,w1,w3,w4,w11,w0,w2],[w1,w232,w3,w4,w11,w0,w2,w5],[w13,w1,w3,w4,w11,w0,w51],[w1,w232,w3,w4,w0,w2,w51,w5],[w1,w232,w3,w4,w0,w2,w5],[w396,w1,w3,w4,w0,w2,w51,w5],[w1,w52,w3,w4,w11,w0,w2],[w1,w3,w4,w11,w0,w2,w149],[w345,w38,w1,w3,w4,w0,w2,w5],[w38,w1,w3,w4,w0,w2,w101,w5],[w1,w3,w4,w313,w0,w2,w5],[w155,w1,w3,w4,w0,w2,w5],[w1,w52,w3,w4,w0,w2,w101,w5],[w1,w3,w4,w0,w2,w101,w5],[w1,w52,w4,w116,w0,w2,w5],[w22,w1,w52,w4,w0,w2,w5],[w1,w52,w3,w4,w0,w2,w41,w5],[w14,w1,w52,w3,w4,w0,w2],[w22,w1,w3,w4,w0,w2,w149,w5],[w1,w437,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w496,w5],[w375,w1,w3,w4,w0,w2,w5],[w14,w1,w3,w4,w0,w2,w149]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 411) (nx := stop_x_6) (decHints stop_P 2280 [14658290867076482065,2387307048666783691,12824981492697182788,2819306356726760966,1963572749406517059,9452476261405560339,9517606026056228676,16110270809465095429,4193659394419919410,3665777203174518256,9345450838731720907,9449265340047865896,10860879115486200032,1172630523189689115,4012760058047439104,13237428713633616128,15217083582322052593,1729631093915759033,13330797525725637505,16504294174068256246,3665742106312519152,18244890596696920382,4818574721704653613,1225592561266077169,15122995150118211664,4818609906037525248,72404195218562579,6124988963712273991,4270323615489130560,4623017878314770496,12818514683011925077,14370630182585142,8305961722759427251,4845889965731475683,1024320511013942131,5419013447675338513,1408312266091704547,6065772841185442830,7812619531661804255,4818570251367059935,13537874223631183350,13885636358426013187,16157678512904012225,16167976104600082865,293068578966686501,2020711048327938128,3310291058966924060,2026058742381011092,4818599820399854000,16182609873625680648,11165156791955150325,12759176229518159643,216211756224480001,6845483559401046291,1262661739845160461,10380057171268177929,10452857071725315337,1240143715794553263,1945854429386272772,16073365253436338575,362083280175499842,4611985271395684944,4818737809109581851,17870510989304728828,12628401746963653421,3312591155698339905,3310281072872447987,2912466115957918628,11212643679811407873,121467144429471928,9705913721848619147,7750703772430504194,433848294238696792,577918665095078134,5971542673934378248,16315534326370537761,7710175024126438896,16104873058326982661,1019720907857272914,2480109100168482299,7812642740739486315,7787125056229282082,3310198776324641503,12836231241342657093,302920091480818436,220116731159397559,9934243051724811,217092746979520003,4746847266003612462,3914436583074693895,4864137199621185079,221028685831996235,9247297555958104166,12948754408790014225,2563163927426911124,4006967005601075201,9282164079172301870,5971553766217032435,4000189538156482039,3496251207004786163,1447699778314973312,2387491179933055414,11188227784681013908,12760588939564436299,1590967930516321396,1318229948819798774,9596598589233766690,1165890538114322041,78550453702439184,3679723337729405233,2896434253772370036,2177543213709004801,12464502931540624200,8849325015637166131,543529425993654062,3459668737705173623,1024351567856471555,3981713551156790124,2370882664020509409,5414014914869163790,12786021121894774642,2604250758315630964,164139769893966559,1953225245093199889,436674280104882404,289369826128709124,5971569757570600772,6986327686465532221,5188287946360414788,4878444514462684420,2605069820487216756,8244882751858020919,16245659589788771394,16213769209447150391,3859555391203294261,4562954624629438286,16070582847173510059,2751118834717299042,17573913206498206961,16101760314080708141,17385410646580318034,2235524785945647908,7124574699948734386,3461865459349074357,280070916652032735,8515730971436450699,13286427163642822934,17446730611556741128,3329394735316694573,17992253578371542516,14268258733425380621,12986185613515679482,17595568170956161076,1306382026229720621,3704486418103436464,10716760320843395960,700799449388835551,2531075965618356995,2522090008632144971,1007041340582355679,2480329104849319995,17634208457409585483,4713943971931538989,8763846188273105604,4964706151958578247,7124595851782598502,11190616015298887965,1166539218612871067,1954506846612152067,12804121704759233727,5450339032903153,7124566784095227121,17415949092520507573,9807462714279768180,577334876935718578,32333443322354576,8310881938960855051,18154823132048727572,1257708322486816311,4710835669672726036,1401427749512414272,361845372422063622,17295318404323111396,315267848232978221,312769208495796452,5145131666887229987,13290930935474025588,1953247773276835313,6944580319495942879,3310714197392281823,824966991624139335,1945585018350661889,6288291735494635373,6071505760649767749,9404350377474330101,16081928152200512040,17473137461073247602,16083748755797731117,3767105449178451058,2469863734170228243,16073928859764782919,8635421351927184242,793269620260384991,4878442949910912804,18107858424071204,1108154092846441603,8277367927301473286,4905285809265181711,5188287946357294188,12949819735989572868,1290074658849403971,4788007994501064542,497703921444]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 414 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w6,w9,w3,w4,w0,w2,w5],[w6,w3,w4,w0,w95,w2,w5],[w35,w6,w3,w4,w0,w2,w5],[w23,w6,w3,w4,w0,w2,w5],[w6,w12,w3,w4,w0,w2,w5],[w97,w6,w3,w4,w0,w2,w5],[w6,w3,w4,w11,w0,w2,w5],[w38,w6,w3,w4,w0,w2,w5],[w35,w1,w9,w3,w4,w0,w2,w5],[w35,w1,w9,w4,w0,w2,w5],[w1,w9,w3,w4,w0,w2,w25,w5],[w1,w3,w4,w0,w2,w25,w5],[w102,w1,w9,w3,w4,w0,w2,w5],[w102,w1,w3,w4,w0,w2,w5],[w1,w21,w9,w3,w4,w0,w2,w5],[w1,w21,w3,w4,w0,w2,w5],[w32,w1,w9,w3,w4,w0,w2,w5],[w32,w1,w3,w4,w0,w2,w5],[w1,w9,w4,w0,w95,w2,w5],[w1,w9,w4,w0,w2,w171,w5],[w30,w1,w9,w3,w4,w0,w2,w5],[w30,w1,w9,w4,w0,w2,w5],[w1,w9,w12,w3,w4,w0,w2,w5],[w1,w9,w12,w4,w0,w2,w5],[w97,w1,w9,w4,w0,w2,w5],[w1,w9,w3,w4,w0,w2,w28,w5],[w34,w1,w9,w3,w4,w0,w2,w5],[w1,w9,w3,w4,w11,w0,w2,w5],[w38,w1,w9,w3,w4,w0,w2,w5],[w13,w1,w9,w3,w4,w0,w2,w5],[w48,w1,w3,w0,w2,w5],[w34,w1,w3,w4,w0,w95,w2,w5],[w1,w3,w4,w11,w0,w95,w2,w5],[w122,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w36,w2,w5],[w1,w3,w4,w0,w36,w2],[w13,w1,w3,w4,w0,w95,w2,w5],[w35,w1,w3,w4,w0,w2,w119,w5],[w1,w3,w4,w0,w2,w119,w5],[w120,w1,w3,w4,w0,w2,w5],[w74,w1,w3,w4,w0,w2,w5],[w35,w1,w3,w4,w0,w46,w2,w5],[w1,w3,w4,w0,w46,w2,w5],[w35,w23,w1,w4,w0,w2,w5],[w30,w35,w1,w3,w4,w0,w2,w5],[w35,w1,w12,w3,w4,w0,w2,w5],[w34,w35,w1,w3,w4,w0,w2,w5],[w35,w1,w3,w4,w11,w0,w2,w5],[w13,w35,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w150,w5],[w1,w3,w87,w4,w0,w2,w5],[w30,w23,w1,w4,w0,w2,w5],[w23,w1,w12,w4,w0,w2,w5],[w23,w1,w3,w4,w0,w2,w28,w5],[w34,w23,w1,w3,w4,w0,w2,w5],[w23,w1,w3,w4,w11,w0,w2,w5],[w38,w23,w1,w3,w4,w0,w2,w5],[w13,w23,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w470,w0,w2,w5],[w356,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w11,w0,w2,w171,w5],[w38,w1,w3,w4,w0,w2,w171,w5],[w1,w3,w4,w0,w2,w248,w5],[w102,w30,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w130,w2,w5],[w120,w30,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w146,w0,w2,w5],[w37,w30,w1,w3,w4,w0,w2,w5],[w37,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w134,w5],[w30,w1,w12,w3,w4,w0,w2,w5],[w30,w1,w3,w4,w11,w0,w2,w5],[w30,w38,w1,w3,w4,w0,w2,w5],[w1,w21,w12,w3,w4,w0,w2,w5],[w1,w12,w3,w4,w0,w24,w2,w5],[w1,w3,w4,w0,w24,w2,w5],[w74,w1,w12,w3,w4,w0,w2,w5],[w15,w1,w12,w3,w4,w0,w2,w5],[w15,w1,w3,w4,w0,w2,w5],[w1,w12,w3,w4,w0,w2,w77,w5],[w1,w3,w4,w0,w2,w77,w5],[w37,w1,w12,w3,w4,w0,w2,w5],[w1,w12,w3,w4,w0,w2,w28,w5],[w34,w1,w12,w3,w4,w0,w2,w5],[w1,w12,w3,w4,w11,w0,w2],[w13,w1,w12,w3,w4,w0,w2],[w1,w3,w4,w0,w243,w2,w5],[w1,w141,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w328,w5],[w97,w1,w3,w4,w0,w2,w28,w5],[w34,w97,w1,w3,w4,w0,w2,w5],[w1,w99,w3,w4,w0,w2,w28,w5],[w1,w99,w3,w4,w0,w2,w5],[w176,w1,w3,w4,w0,w2,w28,w5],[w34,w1,w3,w4,w0,w28,w5],[w1,w3,w4,w11,w0,w2,w28,w5],[w1,w3,w4,w0,w2,w56,w28,w5],[w1,w3,w4,w0,w2,w56,w5],[w151,w1,w3,w4,w0,w2,w5],[w102,w34,w1,w3,w4,w0,w2,w5],[w34,w1,w3,w292,w4,w0,w2,w5],[w253,w34,w1,w3,w4,w0,w2,w5],[w34,w1,w76,w3,w4,w0,w2,w5],[w1,w76,w3,w4,w0,w2,w5],[w121,w34,w1,w3,w4,w0,w2,w5],[w121,w1,w3,w4,w0,w2,w5],[w34,w1,w3,w4,w0,w2,w133,w5],[w1,w3,w4,w0,w2,w133,w5],[w34,w1,w3,w4,w11,w0,w2,w5],[w34,w38,w1,w3,w4,w0,w2,w5],[w1,w21,w3,w4,w11,w0,w2,w5],[w1,w3,w4,w11,w0,w118,w2,w5],[w31,w1,w3,w4,w11,w0,w2,w5],[w31,w1,w3,w4,w0,w2,w5],[w127,w1,w3,w4,w11,w0,w2,w5],[w1,w3,w4,w11,w0,w2,w51,w5],[w1,w3,w4,w0,w2,w51,w5],[w121,w1,w3,w4,w11,w0,w2,w5],[w38,w1,w3,w4,w11,w0,w2],[w13,w1,w3,w4,w11,w0,w2],[w38,w1,w3,w234,w4,w0,w2,w5],[w38,w1,w52,w3,w4,w0,w2,w5],[w1,w52,w3,w4,w0,w2,w5],[w38,w1,w3,w4,w0,w2,w149,w5],[w1,w3,w4,w0,w2,w149,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 414) (nx := stop_x_7) (decHints stop_P 8416 [3098524010001673120,3099233192359504640,13685380622610075260,11664499999921278731,17738818082750602795,1016971144109028908,194183564202406112,2234575964572020779,279733535697396177,2246437286146222891,724528332538915589,130672609615941582,801084651382956061,1005913566635348030,18036635732195433411,2228055724355772531,18329400942239956384,13411158736414661605,7940091754881614318,12685283383550735963,1058554532125010688,17429190304672517099,12746046698371014787,792843201398486448,12746874004517027423,6621151226273664702,16196335007494246064,12682331026983094945,5696497236040354306,16178043529539878413,801082047310394100,1008578578372223038,462188964867481587,459391377118463534,795763109325222630,17478193068825966879,721105494125916001,1104771738736986894,7197019320683069951,1176830064156409870,16498375454574700033,733534790336512486,463604682772712254,16167933855113629454,13167963593905319983,16581691646389649888,1577949707398159873,17829485860870812646,27006172104666896,7053081211367912495,796834819569774159,1217921532716728045,4495121706320408080,17703701126675587119,12781132112401678177,3441583253868441781,213361197755293884,13051184067773865190,13560090408779904437,2030892954901738933,2308951358214174238,12685236476422991950,17315817059570623104,9405735466747233061,8021722506134192770,6872031508494689616,3413547260252740483,6626472629043065317,500563620539621356,2993068257217879592,17325101953175201061,11041522610982023686,6056761930292071999,11244081662162643755,3098509924754079644,17550279298754773680,5039629536035897287,3122668789463452991,14338176046505206450,12692589792645096898,12889382388181553026,17488234001808239362,11722872785704342541,12694247243414242859,12682803965782132162,356350287011901442,136727328668054021,16555810969100495659,11723480064620112645,15491397315162210336,16641557271975766827,6914985616573200015,16153007455138396166,13262540751669229696,16721349757025966978,13361946451957746608,3100781685203544834,13144251048824248363,12866422600250863714,3102420199429167867,12652448191334234479,193702074522480143,9260157482602389547,16983927450969309872,17838968799410989824,547674449964442397,18301925954290888747,13269679866544775128,17296069662211602683,13311386715556415621,10212345641271791499,9815749012588470168,1141377768684632985,13527685171951908968,11516002416662937085,1728171156684378073,2431868172871725695,2157997212764994482,11671371183051438100,4051194038478977243,1007602760104515736,13495033791222758308,13527049269067624751,12731861954274762173,8730265889604540672,1123789157932619042,10884803441171448052,17981818741296437143,9892604741991106977,10394582523565319417,15821869611979522294,7577070927099787559,18361053377534793435,1125260126645018568,1114430849773289716,11366539200862568692,10706348878620564921,17863794998562626959,9209821233470489613,11027624147577438095,16288113236914015963,16200589084507571457,2158880133278105840,8912829571621581317,5775178376530503611,9155294258803107077,3101395777115802101,3099233137061965867,12694244244593705648,2157787356868922914,12875794625204597365,12691902701845537282,1009336852868639490,9358527489404625052,1011073521098563077,16321291487264901154,16325856641578633220,63756843385676419,6386860747199089088,12140186795180544,17329965681208198533,194265197659205721,193901259310246658,12682667071195230251,17480889090951566834,1655389671424193046,2517559655407752946,434037369747242905,9867654168941461515,351990541770451163,10200538868667680143,18138402882013659874,9403765086600314887,3424600046994358754,3671329971232060147,2246789301397565298,9693555887380733360,1006755693759853093,17591710602388805637,8468240595683178556,2623338081842137951,13340734273907795742,5827508931639892781,11365131470981692848,2692634291621953499,2954555810973908782,16151330963262058526,14335078700600529392,8412455696768342281,193895615908388272,6468623722590776875,3102426872011028677,15564316140710780971,6351519007469014399,1069589871799598885,10980302912753782827,3099236004490096729,3148773566175128094,12309798837598990,3326755706720989877,1509475193471286101,845470641852263211,13045727142186496085,5827388540427788546,3295429994483106548,12617885157327005734,18283401617279228860,6898250994601933577,11518855650376766247,689309895864729015,15805823680652075487,2703581947552794927,13043955406751302181,8454698325624886811,9058548309583402286,16532975604447252055,3099236004489969808,17622333629730584603,2457600350739333477,13383384979907484456,9587586031113604610,17559307342812487211,9867434247487426362,17559494706955194331,11469308216226476090,10588999627226742198,12704664436408881371,794391713830526720,414138330857283760,2157327995962745311,3314843046069006582,426437888842604578,843107579220476739,23842205010165885,1225148372667813893,10740511260978187008,3700746017251145999,5428470719599289522,199624258976357877,2818678413217563531,8205353351935292497,16186181333511712260,1010338894021001296,16169925924670545926,360300056825245222,16293466258512404238,6967075267857286405,792814888882216432,16309771628207341579,4631113659909030383,16086863718969072287,2307375589224216689,13398788334607925262,17296919549945644514,16305830980293288043,11093778896215732367,4323692166065020672,2652404814254571696,153218173426742611,16196366988883329314,3527672337553991154,17325874453216768240,2374648106369470240,4613480471318295264,239636631722995936,13741418499155054672,15352193933358576398,4950074088365772805,16157108231584372043,1012940687767441074,16099999258700873963,3479880354121150032,9151572841991572543,289391645954061067,16082999745994306899,17603190085446152321,324786080261089309,3833225403875787605,7158504545457537509,7306620905690362724,8655343598865588304,6200997869774708965,1058604495375818582,16936084026553992453,9259928944400205832,2159875207373790800,6128134515565918616,6221248302878301776,1034844810547934544,5768650985086918226,6175479297550353093,17704694389950855966,9504082064246910049,9358263552236422276,2158008364741932735,6004233753919481097,6005146467259725305,2805936700614315603,2965763851721988943,6125898613523827603,2806427888188488697,8026269307534398283,4123375970221683426,11365160343259395577,4115719658653953170,10511280804476824729,7574479208980624020,4089035995627690827,6437109744990065238,10845194811743375413,10511169064257982032,5795605319943922985,16296589655678473023,99324404454515289,5827130908335423246,702287786206684421,15352194848904044629,16163665915375694048,4477337254741705248,16152583933361909888,6363698436042187392,16346704195821655656,10511287242956243971,2941681104018475779,4663791820795643950,11038571738458874376,15352191356869841375,158948158966792971,3831244225498395984,16948511137076404277,6219564564092028395,3523258512934392657,17510189075269739797,3834061378460534285,255303940113058595,1538469181937521125,11170423958383336211,2948466533297348363,10616447041778856578,17514265733857938953,12745240775908873741,3205420431178469054,16962260434310238687,14740808916200734494,201977946709029570,16169295586680252681,5899904567191076385,16103601202472682160,16148252342868648097,12682666696170856544,792827177950969952,49773726920220144,15516967641134653963,16094209154886889472,17800413690783072929,936985147783739933,16158391958571098591,1018342148682948689,423904485341800896,13239072034262999742,2454283821537435127,12685234847285959518,9659640705826430496,8350248756694937824,11664263789909857364,16869903670548941309,15494367851940017927,16184826557009693952,3316066322880716960,51085562383237813,6125460702414898607,12620534965682707954,16091497055885721829,12694416592861614513,3522446031234015746,3481284967372889584,12745363832009787191,1011831133193681675,22765092672569610,1400625032064121607,3149066402129972835,17380476399682741027,2159248311605000477,4125198362536358010,5990827501526655931,4585191583508198227,232986186353916707,16101836577347776991,2370306323913332145,3820583369896522277,17389215463781754481,18113723400912833053,8627240970231015297,1158023296288362101,12716760309979541627,2315416224768138752,449804938393333627,3099337489942186510,7350051476239937760,15424248218679971072,15051201413531759328,966856301504830960,16285139455237289647,12694246756433702917,2499545083748035330,13543168634003661310,135864981604754279,6153324650600362867,6191130116133151232,16324174194812183808,796768664153294085,1031336401329594544,1157965027527774443,1383223243973213712,12913845754768974129,4305215848447036180,5986298882642027298,12816984029080379731,4675374134519554410,1238033459586997748,17614181922526003472,1460932191009884957,16077394232606777665,1612642577095687776,1153218377058158050,5899484756164612102,6105742005233188392,16261123801899277812,2382422899140136961,12718693783425058830,1265299323909335854,9259403792579563017,194464576486539744,747040167319484718,16941964440444734978,17364505705437995040,2026043425456917533,16163485161957220156,2157752125082312276,9502707492883390284,2499640594881053360,653456798656768107,576719197905673998,3316951737593366536,17150285733068408505,8943576220592161247,13970015540006215479,16170420937376266105,2163758841928097264,12830774994766661121,10214691225494061702,9223668972688296944,16178302137397182592,1616722997507222290,15122923893512864006,16105708062506082176,5556865597965882065,72340174398413809,9187484531391794689,7710445265607395334,76698761311998431,18010177555429978849,405062274122842593,18090868572448294142,9232727800855837,2157317546269602529,436288266927407341,157070054445351182,10233882600939194370,16275885709901029889,5622746600297138176,8052717685519098369,17548096683889582350,3471745316825903234,1655620325111715120,17329993069994500454,2170155659815935778,78196261125476129,6346112774051721233,13908528392366982917,8605524358844190319,16104890965181941589,16275875883008263649,17298608822355939111,1448929686291931627,9657407421269069582,9824753354269390916,9378896727696441900,16778434742233194244,4555543725803599936,10991465381671240834,6576447043600462699,14647080328097652832,16453209516386307252,14631716772370428112,2595769134155035780,16090431566337847780,1031009714903404001,4615941076959617503,4877945812579403298,5777649602298885556,4277090396367376398,14649283473763745627,5788909265604435796,5973177310893527054,5912753874316418862,2158267597367538143,1099458035429657439,16536969294386241010,10312663588151828720,4916529336219227397,3294538950989185551,4115719964852519556,4677033247650055240,9550430426109413448,10694809456522594692,7369371159444266489,2157373913118941248,4934580024968938687,5527170483195739775,5168427988676656952,10042825164700053983,16077284096093668404,287981836124812340,3472334894559096447,8143316473538900534,16077901179563163442,6053690793839768322,13726829274038215779,8928377136535303031,3797510526984351502,17544682271052859379,5777545696530075165,8896582747674566455,206945692872346951,15238967475545583097,16103536173935051584,5045739127987833858,1733906630410285334,6946821000067419583,3336236910017253632,459698127324977169,75999347535315310,1157548000697257488,17311861285516521675,27317087220320797,14690792510494670945,2661677906520969476,77369532549881803,206960257969111057,990578694686709060,1038130317716492305,17881660109433471233,3319172579549790509,2159702649441322680,7746192466573885647,3312029194113392120,63335035167629649,10157868407833325505,16077271115115655471,17870583076534944479,4996837550315233581,18410434425255367391,11614212698467237879,1165327152704066271,141847960521011713,16073700138188475908,7007651731183967762,157050152899776529,581577846200393539,1374723943139504768,16088914024702283951,17529556891255130224,1156940279753781293,2167077222350713089,1591483802437686806,2183979846728619542,11467347786848291598,6079826370991707178,5849598753404746739,3959591181671407519,234800653118861363,16082910750819187187,3959591196794491361,17501352326285538483,17370576409816158765,2458420099176190253,1517499841646694880,3314948466003741425,896461589971009793,16081880320220991504,12618507752103803873,3310428026499494367,5832250530893726160,14492003711416488176,1161454753684332016,361697553726640129,1010814982646924624,23083155888277103,153124723878666242,4476615455448105502,16501222375527109088,5840696772816678384,445863007426970629,10533339192623235630,2162326712467386592,12839193140383320034,4698747217438191091,154213240337990363,16069936394144718882,292087689957621026,17789329441621532891,2316222528373121191,874506491540005376,1215990454015761936,2512732652243317984,16132507332068597261,17328997030521016098,16146299598722236491,35168416058634773,3310199465252691459,433223026631181091,16149363112178659934,2162059886618674356,12745240044426363655,12705416514173741826,10142383504547486802,1359838609425883221,6179215830965678358,16114211451300752171,361711566985801778,12683708041325259534,5776713914325139554,12694242933372289712,13551203801631297106,3135264776235853862,3312705498459797504,16503454095413020755,12767133209094458880,869007171477434496,18162907412975069995,402336790673576128,5804023706233778219,8299553640550686800,6115976860222052320,65529952967142901,11625013513668386896,1545705419113300191,1880844467870781781,3797504123031137882,9286166650549257701,5836956371824539408,10016339157444547041,13965994442585484784,1005805852612413624,5836964532530835736,5828028802173832785,1517995652689056014,17332954269002518869,16225897929864725293,1789434115322853569,1225262656729191821,7931090813114977813,16777000430776738133,2166708468512595441,17919976235526075103,17378811567493063469,15171815811688485345,1520196740421853416,1536102476478238997,7013514079336664592,3665736926470668773,3337746067283202652,16099381383271421265,6778451170268413490,16248512753745924581,1022602137004350977,4689114669641500471,3310201458478820144,12898436272476401684,3491463075653235762,4818573553705168899,3459385406825635329,15500830298169685040,16163436810208587783,338897040245448515,1216143483378798083,774337846427283680,3310204962491008001,16159833568101757508,16505128254370416449,218195346873823283,16947050565902549727,16999750207160730435,4635049884658644787,229766382359900945,16937671925474288398,292365505887669936,6065771626991122667,86274142539886072,1374211379482389296,9260577278904890136,2157365384076078576,12900569991793541163,3311354152725001396,16936985827201643684,3462738905835717379,1672861862506600897,16283911317219119886,17380201512935304753,1156883144074453274,3474579000047788540,3482091143691427632,1320362961024406239,3329483319759936241,7931814424842269409,4747352647975260895,1941387757902841646,1676588382559471073,16213241442955498519,8349956150492389680,3311304692512140788,4747080246114911250,2622552884664734839,16250445351624191479,16213769639324606722,2167941234813231360,1517995678464439011,3666212711212979006,1369401134068871216,1526180487842828495,1257756520026084414,4991466152246914581,5842601646990888977,17581287745079304673,11902441099361208333,3310441713842837299,14208279789579735989,1024361619136790323,17596482124565533407,1006015837635667245,217234008188825432,3624029027685057251,13039378819083128119,1518891994362682932,17595852013534655541,7354768377548714409,1248922124864942897,13309035281841854643,3548611686145515320,4768735922267283214,10020004169528946915,9467374846417844403,3642762558562534960,3544954555467064031,16106669828068160048,4047665691334030049,10030846463558241155,2237896936063087499,3989964434801181391,9452074318817255182,8515731521327018691,7124461800796166987,3189327214700366648,1239446685616042692,17427580199594324195,794781839529322029,3675785045026594608,231727741206160095,16087759692649685727,10076010278238952546,4085844779934605195,8944020815911133919,17380202135077123979,5625859648228762925,12889836693517054347,13911669895235245336,7052371767716864367,3310674913835661497,16275880447776579574,2167958612068478450,13975199341925153823,2026551604811004082,1179398634167082798,1373053138773401406,1013329103704759830,1360999790881477395,2679062545598330739,16507188937331126497,16216997718245317874,3536824835207455008,17388768908783214945,16378244955633723405,9286267532555132498,9286160634457486201,17717535941506294137,16213333460548706809,17501489589134549330,16514121625289248545,3311098861336787599,17614105440015277974,17446696559983974685,2262203732579471204,17367535361699308786,5788253486972003885,383461473555578910,4600442369942442068,8378351030849979738,4703778862160499828,311966994189992977,4990240472747557093,4604945969569713989,8277357804353176923,16275803819446714693,16721285441463455302,16721293139019039158,2010872565384693531,2886347440170032910,2893412324933578231,3312523828168758549,350014250814404759,3312581341749294120,10066072143585969335,6114560417726980575,5599225270863001413,4980123931002744311,4991428874937939419,1513457214195582277,4931974186673599199,9214736340776736535,5124558697867174144,16087387031827542751,2166307157669072754,4648523241871197524,1333873828610367346,16228490312023138641,285794643]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 125 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w6,w3,w4,w0,w2,w5],[w1,w9,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w95,w2,w5],[w35,w1,w3,w4,w0,w2,w5],[w23,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w171,w5],[w30,w1,w3,w4,w0,w2,w5],[w1,w12,w3,w4,w0,w2,w5],[w97,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w0,w2,w28,w5],[w34,w1,w3,w4,w0,w2,w5],[w1,w3,w4,w11,w0,w2,w5],[w38,w1,w3,w4,w0,w2,w5],[w13,w1,w3,w4,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 125) (nx := stop_x_8) (decHints stop_P 1025 [17726413455972157930,2207062738213867168,2207302646307907343,17363179827521382927,14302490987558584810,17374608025905782503,3102458781118091825,11725420026824442618,2237403963164195407,141616145226380534,3446089614940578079,3399986489788747566,12514706023869239981,17489763873186306770,17491333057424907153,3038574418444280323,12895812202882542094,3437084549378669103,15019472261354795770,5774493842544741925,16330705424610186543,2175044448606676208,11922981087768349708,8940190754124748477,5972390985021464354,17703297326588603130,15726291656922377221,6616405722830459435,2242266961399770069,1581585577250263536,17451996465621771762,2243671338737857073,14210534421230727667,17734662135183371090,17357573001320718890,8002369600691954403,12896672928676929065,3432582048547469871,12896672928676909307,8008025698959882722,12611591085505052202,3201778756506144987,3326517625686469166,16322156527511318314,16342703361184752291,11718934614029322482,1054441275561407006,17303514363321450719,14623347356161150532,7561793255867809135,11720159537121726319,15200179525752859298,2173729605295222319,2616349830818194170,5711956605383158314,1291084972206005924,1303271070017132138,7426261440477992470,4605759796316938830,2157328726649438967,9651354159023611683,4543608927571025775,1904778959578449140,4895661346334597874,13982658773667431410,4543033129286321136,1725096413750150753,16296270727443800290,2495242923455715568,7003342706513928716,16353402448946007905,6971893219346604651,16072501136654909638,10660557712517690624,1449581557749931861,17373232775098922277,14206818237661154331,12162183601037296216,12272609353904979742,7016930352981517439,3096875714577348853,14479896306406716394,11686415693264181490,7017163472003956510,16703974068816048287,2208276487531889137,15125935821299980431,11853208858305592599,1590309609297518350,1591576162823706134,2191018129682915094,6338604518635000351,10516596851478579698,8286411227521217903,15189810365582274753,872815219062939884,2160057554746237126,17350715214948368261,6973280447945051170,8642795563725556750,15356694596726941345,2283872927561151058,6890804721909178203,3390262435261062651,1591483802437685442,2242351776326430943,17316089257259037163,2257906435874669018,14270887704261238555,7074886813744214512,12655412514253048846,2369211308734234274,17357428153390264545,10596389518140117432,7999502221142259946,7356613630377317367,17393290020074491665,1054148421550729776,3750]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 14 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w3,w4,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 14) (nx := stop_x_9) (decHints stop_P 33 [17014138829109325516,12110145289263845341,18067981017972526863,7201467757037367057,2431697098]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 13522673662446681856
def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [14, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [17, 6]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 40) (p2 := 44) (p3 := 46) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127580__k13

theorem PEqualNP.Outside.V_meta_127580__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522673662446681856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522673662446681856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127580__k13.upper, PEqualNP.Outside.V_meta_127580__k13.lower⟩
