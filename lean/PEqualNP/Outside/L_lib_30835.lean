import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30835

def ok (M : List (List ℕ)) (K : List (ℕ × ℕ)) : Prop := ∀ e ∈ K, e.2 ∈ M.getD e.1 []

def okV (M : List (List ℕ)) (V : List (ℕ × List ℕ)) : Prop := ∀ e ∈ V, ∃ x ∈ M.getD e.1 [], x ∈ e.2

theorem ok_nil (M : List (List ℕ)) : ok M [] := by
  intro e he
  cases he

theorem okV_nil (M : List (List ℕ)) : okV M [] := by
  intro e he
  cases he

theorem ok_cons {M : List (List ℕ)} {K : List (ℕ × ℕ)} {v w : ℕ} (h : w ∈ M.getD v []) (hK : ok M K) :
    ok M ((v, w) :: K) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hK e he

theorem okV_cons {M : List (List ℕ)} {V : List (ℕ × List ℕ)} {v : ℕ} {C : List ℕ}
    (h : ∃ x ∈ M.getD v [], x ∈ C) (hV : okV M V) : okV M ((v, C) :: V) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hV e he

theorem init {A L C : List ℕ} {n v : ℕ} (hc : 3 ≤ A.toFinset.card) (hA : ∀ w ∈ A, w < n ∧ w ≠ v)
    (hL : L.length ≤ 2) (hC : (List.range n).all (fun x => x == v || L.contains x || C.contains x) = true) :
    ∃ x ∈ A, x ∈ C := by
  have hex : ∃ w ∈ A, w ∉ L := by
    by_contra hne
    have hs : A.toFinset ⊆ L.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      by_contra hxL
      exact hne ⟨x, hx, hxL⟩
    have h1 := Finset.card_le_card hs
    have h2 := List.toFinset_card_le L
    omega
  obtain ⟨w, hw, hwL⟩ := hex
  have h1 := hA w hw
  have := List.all_eq_true.mp hC w (List.mem_range.mpr h1.1)
  exact ⟨w, hw, by simpa [h1.2, hwL] using this⟩

theorem split {M : List (List ℕ)} {V : List (ℕ × List ℕ)} (hV : okV M V) (u : ℕ) (C C1 C2 : List ℕ)
    (hm : V.contains (u, C) = true) (h : C.all (fun x => C1.contains x || C2.contains x) = true) :
    okV M ((u, C1) :: V) ∨ okV M ((u, C2) :: V) := by
  have hm' : (u, C) ∈ V := by simpa using hm
  obtain ⟨x, hx, hxC⟩ := hV _ hm'
  have := List.all_eq_true.mp h x hxC
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h1 | h1
  · exact Or.inl (okV_cons ⟨x, hx, h1⟩ hV)
  · exact Or.inr (okV_cons ⟨x, hx, h1⟩ hV)

def good (K : List (ℕ × ℕ)) (V : List (ℕ × List ℕ)) (P : List ℕ) (u : ℕ) : Bool :=
  P.any (fun x => K.contains (u, x)) || V.any (fun e => e.1 == u && e.2.all (fun x => P.contains x))

def chk (K : List (ℕ × ℕ)) (V : List (ℕ × List ℕ)) (a b : ℕ) (P Q : List ℕ) : Bool :=
  P.contains a && Q.contains b && P.all (good K V P) && Q.all (good K V Q) && P.all (fun u => !Q.contains u)

theorem good_ok {M : List (List ℕ)} {K : List (ℕ × ℕ)} {V : List (ℕ × List ℕ)} (hK : ok M K) (hV : okV M V)
    (P : List ℕ) (h : ∀ u ∈ P, good K V P u = true) : ∀ u ∈ P, ∃ x ∈ M.getD u [], x ∈ P := by
  intro u hu
  have hg := h u hu
  simp only [good, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hg
  rcases hg with ⟨x, hxP, hxK⟩ | ⟨e, heV, he1, he2⟩
  · exact ⟨x, hK _ hxK, hxP⟩
  · obtain ⟨x, hx, hxe⟩ := hV e heV
    rw [he1] at hx
    exact ⟨x, hx, by simpa using he2 x hxe⟩

theorem swalk {M : List (List ℕ)} {P : List ℕ} (hP : ∀ u ∈ P, ∃ x ∈ M.getD u [], x ∈ P) (a : ℕ) (ha : a ∈ P) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ i, p i ∈ P ∧ p (i + 1) ∈ M.getD (p i) [] := by
  classical
  let t : ℕ → ℕ := fun u => if hu : u ∈ P then Classical.choose (hP u hu) else 0
  have ht : ∀ u ∈ P, t u ∈ M.getD u [] ∧ t u ∈ P := by
    intro u hu
    have hs := Classical.choose_spec (hP u hu)
    have he : t u = Classical.choose (hP u hu) := by simp [t, hu]
    rw [he]
    exact hs
  let p : ℕ → ℕ := fun i => Nat.rec a (fun _ v => t v) i
  have hp : ∀ i, p i ∈ P := by
    intro i
    induction i with
    | zero => exact ha
    | succ k ih => exact (ht _ ih).2
  exact ⟨p, rfl, fun i => ⟨hp i, (ht _ (hp i)).1⟩⟩

theorem leaf {M : List (List ℕ)} {K : List (ℕ × ℕ)} {V : List (ℕ × List ℕ)} (hK : ok M K) (hV : okV M V)
    (a b : ℕ) (P Q : List ℕ) (h : chk K V a b P Q = true) :
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [chk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hP⟩, hQ⟩, hD⟩ := h
  have ha' : a ∈ P := by simpa using ha
  have hb' : b ∈ Q := by simpa using hb
  obtain ⟨p, hp0, hp⟩ := swalk (good_ok hK hV P (List.all_eq_true.mp hP)) a ha'
  obtain ⟨q, hq0, hq⟩ := swalk (good_ok hK hV Q (List.all_eq_true.mp hQ)) b hb'
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2, (hq i).2⟩, ?_⟩
  intro i j hij
  have hD' := List.all_eq_true.mp hD _ (hp i).1
  rw [hij] at hD'
  have := (hq j).1
  simp_all

set_option maxHeartbeats 0 in
theorem main : (let N : List (List ℕ) := [[1, 2], [2, 7], [3, 9], [4, 13], [5, 16], [6, 18], [0, 19], [2, 8], [2, 3], [3, 10], [4, 11], [3, 12], [3, 4], [4, 14], [5, 15], [4, 5], [5, 17], [5, 6], [0, 6], [0, 20], [1, 21], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_30835.ok_cons ((h 0 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 0 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 1 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 1 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 2 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 2 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 3 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 3 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 4 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 4 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 5 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 6 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 6 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 7 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 7 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 8 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 8 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 9 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 9 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 10 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 10 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 11 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 12 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 12 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 13 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 13 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 14 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 14 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 15 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 15 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 16 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 16 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 17 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 17 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 18 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 18 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 19 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 19 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 20 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 20 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 21 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_cons ((h 21 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30835.ok_nil M))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_30835.okV_nil M
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 0) (L := [1, 2]) (C := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 1) (L := [2, 7]) (C := [0, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 2) (L := [3, 9]) (C := [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 3) (L := [4, 13]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21]) (h 3 (by decide)).2.2 (h 3 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 4) (L := [5, 16]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]) (h 4 (by decide)).2.2 (h 4 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 5) (L := [6, 18]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 6) (L := [0, 19]) (C := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21]) (h 6 (by decide)).2.2 (h 6 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 7) (L := [2, 8]) (C := [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 7 (by decide)).2.2 (h 7 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 8) (L := [2, 3]) (C := [0, 1, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 8 (by decide)).2.2 (h 8 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 9) (L := [3, 10]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 10) (L := [4, 11]) (C := [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 10 (by decide)).2.2 (h 10 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 11) (L := [3, 12]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 11 (by decide)).2.2 (h 11 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 12) (L := [3, 4]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 12 (by decide)).2.2 (h 12 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 13) (L := [4, 14]) (C := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21]) (h 13 (by decide)).2.2 (h 13 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 14) (L := [5, 15]) (C := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21]) (h 14 (by decide)).2.2 (h 14 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 15) (L := [4, 5]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21]) (h 15 (by decide)).2.2 (h 15 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 16) (L := [5, 17]) (C := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21]) (h 16 (by decide)).2.2 (h 16 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 17) (L := [5, 6]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 18) (L := [0, 6]) (C := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21]) (h 18 (by decide)).2.2 (h 18 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 19) (L := [0, 20]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21]) (h 19 (by decide)).2.2 (h 19 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 20) (L := [1, 21]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) (h 20 (by decide)).2.2 (h 20 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30835.okV_cons (PEqualNP.Outside.L_lib_30835.init (n := 22) (v := 21) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_30835.split hV 15 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] [1, 3, 6, 7, 8, 11, 12, 13, 14, 16, 17, 19, 20, 21] [0, 2, 9, 10, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 5, 9, 10, 18] [1, 3, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 14 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21] [1, 3, 6, 7, 8, 11, 12, 13, 16, 17, 19, 20, 21] [0, 2, 4, 9, 10, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 5, 9, 10, 18] [1, 3, 6, 7, 8, 11, 12, 13, 14, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 18 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] [1, 3, 5, 7, 8, 11, 12, 13, 14, 15, 19, 20, 21] [2, 4, 9, 10, 16, 17] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 6, 9, 10, 16, 17] [1, 3, 5, 7, 8, 11, 12, 13, 14, 15, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] [1, 3, 7, 8, 11, 12, 13, 14, 15, 19, 20, 21] [0, 2, 4, 9, 10, 16, 17] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 6, 9, 10, 16, 17] [1, 3, 5, 7, 8, 11, 12, 13, 14, 15, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21] [1, 3, 6, 7, 8, 11, 12, 16, 17, 19, 20, 21] [0, 2, 5, 9, 10, 15, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 5, 9, 10, 18] [1, 3, 6, 7, 8, 11, 12, 13, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 13 [0, 2, 5, 9, 10, 15, 18] [18] [0, 2, 5, 9, 10, 15] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 5, 9, 10, 11, 12, 16, 17] [1, 3, 6, 7, 8, 13, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 17 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] [0, 2, 4, 9, 10, 11, 12, 15, 16, 18, 21] [1, 3, 7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 15, 16, 17, 18, 21] [1, 3, 5, 6, 7, 8, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 12 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 5, 6, 9, 10, 11, 18, 21] [1, 7, 8, 13, 14, 15, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 6, 9, 10, 11, 12, 18, 21] [1, 3, 4, 7, 8, 13, 14, 15, 16, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 14, 15, 16, 17, 19, 20] [14, 15] [1, 7, 8, 13, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 11, 12, 14, 15, 18] [1, 3, 4, 6, 7, 8, 13, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21] [0, 1, 6, 7, 8, 11, 12, 19, 20, 21] [2, 5, 9, 10, 14, 15, 16, 17, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 6, 7, 8, 11, 12, 19, 20, 21] [2, 4, 5, 9, 10, 13, 14, 15, 16, 17, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 4 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] [0, 2, 9, 10, 11, 12, 15, 18, 21] [1, 3, 6, 7, 8, 13, 14, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 15, 18, 21] [1, 3, 5, 6, 7, 8, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 4 [1, 3, 6, 7, 8, 13, 14, 17, 19, 20] [13] [1, 3, 6, 7, 8, 14, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 9, 10, 11, 12, 14, 15, 16, 17, 18] [4, 13] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 11 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 5, 6, 9, 10, 18, 21] [1, 4, 7, 8, 13, 14, 15, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 6, 9, 10, 11, 18, 21] [1, 3, 4, 7, 8, 13, 14, 15, 16, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 11 [1, 4, 7, 8, 13, 14, 15, 16, 17, 19, 20] [14, 15] [1, 4, 7, 8, 13, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 11, 14, 15, 18] [1, 3, 4, 6, 7, 8, 13, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 11 [1, 4, 7, 8, 13, 16, 17, 19, 20] [16] [1, 4, 7, 8, 13, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 11, 16, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 10 [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 5, 6, 9, 18, 21] [1, 3, 7, 8, 12, 13, 14, 15, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 6, 9, 10, 18, 21] [1, 3, 4, 7, 8, 13, 14, 15, 16, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 10 [1, 3, 7, 8, 12, 13, 14, 15, 16, 17, 19, 20] [14, 15] [1, 3, 7, 8, 12, 13, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 14, 15, 18] [1, 3, 4, 6, 7, 8, 13, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 10 [1, 3, 7, 8, 12, 13, 16, 17, 19, 20] [16] [1, 3, 7, 8, 12, 13, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 16, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 16 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21] [0, 2, 4, 9, 10, 11, 12, 15, 18, 21] [1, 3, 6, 7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 15, 16, 18, 21] [1, 3, 5, 6, 7, 8, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [5, 6, 18, 21] [3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 5, 6, 18, 21] [1, 3, 4, 7, 8, 13, 14, 15, 16, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] [14, 15] [3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 5, 14, 15, 18] [1, 3, 4, 6, 7, 8, 13, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20] [16] [3, 4, 7, 8, 9, 10, 11, 12, 13, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 5, 16, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13, 17, 19, 20] [17] [3, 4, 7, 8, 9, 10, 11, 12, 13, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 5, 17, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 16, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13, 19, 20] [19, 20] [3, 4, 7, 8, 9, 10, 11, 12, 13] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 19, 20, 21] [2, 4, 5, 9, 10, 13, 14, 15, 16, 17, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 9 [0, 1, 2, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 5, 6, 18, 21] [1, 4, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 6, 9, 18, 21] [1, 3, 4, 7, 8, 13, 14, 15, 16, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 9 [1, 4, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 20] [14, 15] [1, 4, 7, 8, 11, 12, 13, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 14, 15, 18] [1, 3, 4, 6, 7, 8, 13, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 9 [1, 4, 7, 8, 11, 12, 13, 16, 17, 19, 20] [16] [1, 4, 7, 8, 11, 12, 13, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 16, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 9 [1, 4, 7, 8, 11, 12, 13, 17, 19, 20] [17] [1, 4, 7, 8, 11, 12, 13, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 17, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 16, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 2 [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 5, 6, 18, 21] [1, 4, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 6, 18, 21] [1, 3, 4, 7, 8, 13, 14, 15, 16, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 2 [1, 4, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] [14, 15] [1, 4, 7, 8, 10, 11, 12, 13, 16, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 14, 15, 18] [1, 3, 4, 6, 7, 8, 13, 16, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 2 [1, 4, 7, 8, 10, 11, 12, 13, 16, 17, 19, 20] [16] [1, 4, 7, 8, 10, 11, 12, 13, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 16, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 2 [1, 4, 7, 8, 10, 11, 12, 13, 17, 19, 20] [17] [1, 4, 7, 8, 10, 11, 12, 13, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 17, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 16, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 8 [0, 1, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 1, 6, 7, 19, 20, 21] [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 6, 7, 8, 19, 20, 21] [2, 4, 5, 9, 10, 13, 14, 15, 16, 17, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 7 [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 1, 6, 19, 20, 21] [3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 6, 7, 19, 20, 21] [2, 4, 5, 9, 10, 13, 14, 15, 16, 17, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 1 [0, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 6, 19, 20, 21] [3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 6, 19, 20, 21] [2, 4, 5, 9, 10, 13, 14, 15, 16, 17, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 16, 17, 19, 20] [16] [1, 7, 8, 13, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 11, 12, 16, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 17, 19, 20] [17] [1, 7, 8, 13, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 11, 12, 17, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 16, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 15 [0, 2, 9, 10, 18] [18] [0, 2, 9, 10] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 5, 9, 10, 11, 12, 16, 17] [1, 3, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 2 [1, 4, 7, 8, 10, 11, 12, 13, 19, 20] [7] [1, 4, 8, 10, 11, 12, 13, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 7] [1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 2 [1, 4, 8, 10, 11, 12, 13, 19, 20] [8] [1, 4, 10, 11, 12, 13, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 8] [1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 14 [0, 2, 4, 9, 10, 18] [18] [0, 2, 4, 9, 10] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 5, 9, 10, 11, 12, 16, 17] [1, 3, 6, 7, 8, 13, 14, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 11 [1, 4, 7, 8, 13, 17, 19, 20] [17] [1, 4, 7, 8, 13, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 11, 17, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 16, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 3 [2, 5, 9, 10, 14, 15, 16, 17, 18] [2] [5, 9, 10, 14, 15, 16, 17, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3] [1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 10 [1, 3, 7, 8, 12, 13, 17, 19, 20] [17] [1, 3, 7, 8, 12, 13, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 5, 9, 10, 17, 18] [1, 3, 4, 6, 7, 8, 13, 14, 15, 16, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 15 [0, 2, 9, 10] [0] [2, 9, 10] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 14, 15, 16, 17, 18] [14, 15] [5, 9, 10, 16, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 7, 8, 14, 15] [2, 4, 5, 9, 10, 13, 16, 17, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [14, 15] [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 7, 8, 14, 15] [2, 4, 5, 9, 10, 13, 16, 17, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [14, 15] [3, 4, 5, 9, 10, 11, 12, 13, 16, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 7, 14, 15] [2, 4, 5, 9, 10, 13, 16, 17, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [14, 15] [3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 14, 15] [2, 4, 5, 9, 10, 13, 16, 17, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 4 [1, 3, 6, 7, 8, 14, 17, 19, 20] [14] [1, 3, 6, 7, 8, 17, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 9, 10, 11, 12, 16, 17, 18] [4, 13, 14, 15] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 18 [2, 4, 9, 10, 16, 17] [16] [2, 4, 9, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 17, 19, 20] [5, 13, 14, 15, 16, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 5 [0, 2, 4, 9, 10, 16, 17] [16] [0, 2, 4, 9, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 17, 19, 20] [5, 13, 14, 15, 16] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 14 [0, 2, 4, 9, 10] [0] [2, 4, 9, 10] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30835.split hV 18 [2, 4, 9, 10, 17] [2] [4, 9, 10, 17] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 16, 17] [5, 13, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 16, 17] [2, 3, 5, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 16, 17, 18] [9, 10] [5, 16, 17, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 9, 10, 11, 12] [1, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 16, 17, 18] [16, 17] [5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 6, 7, 8, 16, 17] [2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13] [3, 4] [7, 8, 9, 10, 11, 12, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 4, 6, 16, 17] [1, 2, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [7, 8, 9, 10, 11, 12, 13] [7, 8, 9] [10, 11, 12, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 7, 8, 9, 18] [1, 2, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [10, 11, 12, 13] [10, 11, 12] [13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 4, 6, 10, 11, 12, 16, 17] [2, 3, 5, 9, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] [3, 5, 7, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 18] [2, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [3, 5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] [0, 3, 5, 7, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 3, 5, 7, 18, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [3, 5, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [1, 3, 7, 8, 13, 14, 19, 20] [1] [3, 7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16, 17] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [3, 7, 8, 13, 14, 19, 20] [3] [7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 9, 10, 11, 12, 16, 17] [1, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 8, 13, 14, 19, 20] [7, 13, 14] [8, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 18] [2, 4, 7, 9, 10, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [8, 19, 20] [8] [19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 8, 9, 10, 11, 12, 16, 17] [1, 3, 5, 6, 7, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [1, 3, 5, 7, 8, 11, 12, 13, 14, 15, 18] [2, 4, 9, 10, 16, 17, 20, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 16, 17, 19, 20, 21] [1, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [2, 4, 9, 10, 16, 17, 20, 21] [2, 4, 9, 10, 16, 17] [20, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 18] [2, 4, 6, 9, 10, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [20, 21] [21] [20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16, 17, 19, 20] [3, 5, 6, 7, 8, 13, 14, 15, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 19, 20] [1, 19] [7, 8, 13, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12, 19] [3, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 12 [7, 8, 13, 20] [7] [8, 13, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 7, 9, 10, 11, 12] [1, 3, 5, 6, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 12 [8, 13, 20] [8] [13, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 8, 9, 10, 11, 12] [1, 3, 5, 6, 7, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 12 [13, 20] [13] [20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 4, 6, 7, 8, 16, 17] [2, 5, 9, 10, 11, 12, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 3, 5, 7, 18, 21] [1, 3, 5, 7, 18] [21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 9, 10, 11, 12, 20, 21] [1, 3, 5, 6, 7, 13, 14, 15, 18, 19] (by decide)
        exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12, 20] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 18 [4, 9, 10, 17] [4] [9, 10, 17] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 19, 20] [1, 7, 8, 19, 20] [13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 11, 12, 19, 20] [4, 5, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 11 [1, 4, 7, 8, 13, 19, 20] [1, 7, 8, 19, 20] [4, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 11, 19, 20] [4, 5, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 16, 17, 18] [9, 10, 16, 17] [5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 6, 9, 10, 11, 12, 16, 17] [4, 5, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] [5, 7, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] [0, 5, 7, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [3, 5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 5, 7, 8, 18, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 7, 8, 18, 21] [8] [1, 5, 7, 18, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 16, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 5, 7, 8, 18, 20, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 5, 7, 8, 18, 20, 21] [8] [1, 5, 7, 18, 20, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [1, 3, 7, 8, 13, 14, 19, 20] [1, 3] [7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 9, 10, 11, 12, 16, 17] [5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 8, 13, 14, 19, 20] [8, 13, 14] [7, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 8, 9, 10, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 19, 20] [19] [7, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 16, 17, 19] [1, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13] [3, 7, 8, 9] [4, 10, 11, 12, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 7, 8, 9, 18] [1, 2, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [4, 10, 11, 12, 13] [11, 12] [4, 10, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 11, 12, 18] [1, 2, 4, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 16 [1, 3, 6, 7, 8, 13, 14, 19, 20] [1, 3] [6, 7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 9, 10, 11, 12, 16] [5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 16 [6, 7, 8, 13, 14, 19, 20] [8, 13, 14] [6, 7, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 8, 9, 10, 13, 14, 15, 16] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 16 [6, 7, 19, 20] [19] [6, 7, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 16, 19] [1, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 5 [0, 2, 4, 9, 10, 17] [2, 9, 10, 17] [0, 4] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 4, 6, 7, 8, 16, 20] [2, 5, 9, 10, 11, 12, 13, 14, 15, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [3, 5, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 7, 18, 21] [1, 5, 18] [7, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 7, 9, 10, 11, 12, 16, 17, 20, 21] [1, 3, 5, 6, 8, 13, 14, 15, 18, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [7, 21] [7] [21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 18] [2, 4, 6, 7, 9, 10, 13, 14, 15, 16, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 20] [7] [20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 7, 9, 10, 11, 12, 16, 17] [1, 3, 5, 6, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16, 17, 20] [5, 6, 7, 8, 13, 14, 15, 18, 19, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 18 [9, 10, 17] [9] [10, 17] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 10, 11, 12, 16, 17] [5, 9, 13, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 6, 7, 8, 10, 11, 12, 16, 17] [3, 5, 9, 13, 14, 15, 18] (by decide)
        exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 18 [10, 17] [10] [17] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 12, 16, 17] [5, 9, 10, 11, 13, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 6, 7, 8, 12, 16, 17] [3, 5, 10, 11, 13, 14, 15, 18] (by decide)
        exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 4 [1, 3, 6, 7, 8, 17, 19, 20] [1, 3, 6, 7, 8, 19, 20] [17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 19, 20] [1, 7, 8, 19, 20] [13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 11, 12, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 16 [1, 3, 6, 7, 8, 13, 14, 19, 20] [1, 3, 6, 7, 8, 19, 20] [13, 14] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 16, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 16, 17, 18] [5, 9, 10, 17, 18] [16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 9, 10, 11, 12, 17, 18] [4, 13, 14, 15, 16] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 17] [5, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 16, 18] [1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 8 [5, 16, 18] [5, 18] [16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [4, 13, 14, 15, 16] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 17] [3, 5, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 16, 18] [1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 5, 16, 18] [5, 18] [3, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 18] [4, 13, 14, 15, 16] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20] [5, 7, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 16, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 21 [5, 7, 8, 16, 18] [8] [5, 7, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 16, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 17] [3, 5, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 16, 18] [1, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 5, 8, 16, 18] [5, 18] [3, 8, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 18] [4, 13, 14, 15, 16] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19] [0, 5, 7, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 16, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 5, 7, 8, 16, 18] [7] [0, 5, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 16, 18] [2, 4, 6, 7, 9, 10, 13, 14, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 5, 8, 16, 18] [8] [0, 5, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 16, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 17 [1, 3, 7, 8, 13, 14, 19, 20] [1, 3] [7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 9, 10, 11, 12, 17] [5, 6, 7, 8, 13, 14, 15, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 8, 13, 14, 19, 20] [7, 13, 14] [8, 19, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 16, 18] [2, 4, 7, 9, 10, 13, 14, 15, 17] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 17 [8, 19, 20] [8] [19, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 8, 9, 10, 11, 12, 17] [1, 3, 5, 6, 7, 13, 14, 15, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [1, 3, 5, 7, 8, 11, 12, 13, 14, 15, 16, 18] [2, 4, 9, 10, 17, 20, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 17, 19, 20, 21] [1, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 6 [2, 4, 9, 10, 17, 20, 21] [2, 4, 9, 10, 17] [20, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 16, 18] [2, 4, 6, 9, 10, 13, 14, 15, 17] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 6 [20, 21] [21] [20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 17, 19, 20] [5, 6, 7, 8, 13, 14, 15, 16, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17] [1, 5, 7, 8, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 16, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 7, 8, 16, 18, 21] [7] [1, 5, 8, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 16, 18] [2, 4, 6, 7, 9, 10, 13, 14, 15, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 8, 16, 18, 21] [8] [1, 5, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 16, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 11 [1, 4, 7, 8, 13, 19, 20] [1, 7, 8, 19, 20] [4, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 11, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 5 [0, 2, 4, 9, 10, 17] [2, 4, 9, 10] [0, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 6, 7, 8, 16, 17] [2, 4, 5, 9, 10, 13, 14, 15] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13] [3, 7, 8, 9] [4, 10, 11, 12, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 7, 8, 9, 16, 18] [1, 2, 4, 6, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 0 [4, 10, 11, 12, 13] [11, 12] [4, 10, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 11, 12, 16, 18] [1, 2, 4, 6, 7, 8, 9, 10, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 10 [1, 3, 7, 8, 12, 13, 19, 20] [1, 7, 8, 19, 20] [3, 12, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 9 [1, 4, 7, 8, 11, 12, 13, 19, 20] [1, 7, 8, 19, 20] [4, 11, 12, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 16 [13, 14] [14] [13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 9, 10, 11, 12, 14, 16] [4, 5, 13, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 17 [19, 20] [19] [20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 16, 17, 19] [1, 3, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 16, 18, 21] [1, 5, 16, 18] [21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 17, 20, 21] [1, 5, 6, 7, 8, 13, 14, 15, 16, 18, 19] (by decide)
      exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 17, 20] [5, 6, 7, 8, 13, 14, 15, 16, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 14 [2, 4, 9, 10] [2] [4, 9, 10] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 5, 9, 10, 11, 12, 16, 17, 18] [13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 5, 7, 8, 9, 10, 11, 12, 16, 17, 18] [2, 3, 13, 14] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 4 [1, 3, 6, 7, 8, 17, 19, 20] [1, 6, 7, 8, 19, 20] [3, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 9, 10, 11, 12, 16, 17, 18] [1, 4, 6, 7, 8, 13, 14, 15, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 4 [3, 17] [3] [17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 9, 10, 11, 12] [1, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 16, 17, 18] [5, 9, 10, 16, 18] [17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 9, 10, 11, 12, 16, 18] [1, 4, 6, 7, 8, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 16 [1, 3, 6, 7, 8, 13, 14, 19, 20] [1, 6, 7, 8, 13, 14, 19, 20] [3] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 9, 10, 11, 12, 17, 18] [1, 4, 6, 7, 8, 13, 14, 15, 16, 19, 20] (by decide)
      exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 9, 10, 11, 12, 16] [1, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 14 [4, 9, 10] [4] [9, 10] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30835.split hV 18 [2, 4, 9, 10, 17] [2] [4, 9, 10, 17] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 16, 17] [5, 13, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 16, 17] [2, 3, 5, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 16, 17, 18] [9, 10] [5, 16, 17, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 9, 10, 11, 12] [1, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 16, 17, 18] [16, 17] [5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 6, 7, 8, 16, 17] [2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13] [3, 4] [7, 8, 9, 10, 11, 12, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 4, 6, 16, 17] [1, 2, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [7, 8, 9, 10, 11, 12, 13] [7, 8, 9] [10, 11, 12, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 7, 8, 9, 18] [1, 2, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [10, 11, 12, 13] [10, 11, 12] [13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 4, 6, 10, 11, 12, 16, 17] [2, 3, 5, 9, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] [3, 5, 7, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 18] [2, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [3, 5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] [0, 3, 5, 7, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 3, 5, 7, 18, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [3, 5, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [1, 3, 7, 8, 13, 14, 19, 20] [1] [3, 7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16, 17] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [3, 7, 8, 13, 14, 19, 20] [3] [7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 9, 10, 11, 12, 16, 17] [1, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 8, 13, 14, 19, 20] [7, 13, 14] [8, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 18] [2, 4, 7, 9, 10, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [8, 19, 20] [8] [19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 8, 9, 10, 11, 12, 16, 17] [1, 3, 5, 6, 7, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [1, 3, 5, 7, 8, 11, 12, 13, 14, 15, 18] [2, 4, 9, 10, 16, 17, 20, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 16, 17, 19, 20, 21] [1, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [2, 4, 9, 10, 16, 17, 20, 21] [2, 4, 9, 10, 16, 17] [20, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 18] [2, 4, 6, 9, 10, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [20, 21] [21] [20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16, 17, 19, 20] [3, 5, 6, 7, 8, 13, 14, 15, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 19, 20] [1, 19] [7, 8, 13, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12, 19] [3, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 12 [7, 8, 13, 20] [7] [8, 13, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 7, 9, 10, 11, 12] [1, 3, 5, 6, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 12 [8, 13, 20] [8] [13, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 8, 9, 10, 11, 12] [1, 3, 5, 6, 7, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 12 [13, 20] [13] [20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 4, 6, 7, 8, 16, 17] [2, 5, 9, 10, 11, 12, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 3, 5, 7, 18, 21] [1, 3, 5, 7, 18] [21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 9, 10, 11, 12, 20, 21] [1, 3, 5, 6, 7, 13, 14, 15, 18, 19] (by decide)
        exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12, 20] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 18 [4, 9, 10, 17] [4] [9, 10, 17] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 19, 20] [1, 7, 8, 19, 20] [13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 11, 12, 19, 20] [4, 5, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 11 [1, 4, 7, 8, 13, 19, 20] [1, 7, 8, 19, 20] [4, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 11, 19, 20] [4, 5, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 16, 17, 18] [9, 10, 16, 17] [5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 6, 9, 10, 11, 12, 16, 17] [4, 5, 13, 14, 15, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] [5, 7, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] [0, 5, 7, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [3, 5, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 5, 7, 8, 18, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 7, 8, 18, 21] [8] [1, 5, 7, 18, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 16, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17] [1, 5, 7, 8, 18, 20, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 5, 7, 8, 18, 20, 21] [8] [1, 5, 7, 18, 20, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [1, 3, 7, 8, 13, 14, 19, 20] [1, 3] [7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 9, 10, 11, 12, 16, 17] [5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 8, 13, 14, 19, 20] [8, 13, 14] [7, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 8, 9, 10, 13, 14, 15, 16, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 19, 20] [19] [7, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 16, 17, 19] [1, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13] [3, 7, 8, 9] [4, 10, 11, 12, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 7, 8, 9, 18] [1, 2, 4, 6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 0 [4, 10, 11, 12, 13] [11, 12] [4, 10, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 11, 12, 18] [1, 2, 4, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 16 [1, 3, 6, 7, 8, 13, 14, 19, 20] [1, 3] [6, 7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 9, 10, 11, 12, 16] [5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 16 [6, 7, 8, 13, 14, 19, 20] [8, 13, 14] [6, 7, 19, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 18] [2, 4, 8, 9, 10, 13, 14, 15, 16] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 16 [6, 7, 19, 20] [19] [6, 7, 20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 16, 19] [1, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 5 [0, 2, 4, 9, 10, 17] [2, 9, 10, 17] [0, 4] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 4, 6, 7, 8, 16, 20] [2, 5, 9, 10, 11, 12, 13, 14, 15, 17] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 16, 17] [3, 5, 8, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 18] [1, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 7, 18, 21] [1, 5, 18] [7, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 7, 9, 10, 11, 12, 16, 17, 20, 21] [1, 3, 5, 6, 8, 13, 14, 15, 18, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 19 [7, 21] [7] [21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 18] [2, 4, 6, 7, 9, 10, 13, 14, 15, 16, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 20] [7] [20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 7, 9, 10, 11, 12, 16, 17] [1, 3, 5, 6, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
        exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16, 17, 20] [5, 6, 7, 8, 13, 14, 15, 18, 19, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 18 [9, 10, 17] [9] [10, 17] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 10, 11, 12, 16, 17] [5, 9, 13, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 6, 7, 8, 10, 11, 12, 16, 17] [3, 5, 9, 13, 14, 15, 18] (by decide)
        exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 18 [10, 17] [10] [17] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 12, 16, 17] [5, 9, 10, 11, 13, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 6, 7, 8, 12, 16, 17] [3, 5, 10, 11, 13, 14, 15, 18] (by decide)
        exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 4 [1, 3, 6, 7, 8, 17, 19, 20] [1, 3, 6, 7, 8, 19, 20] [17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 19, 20] [1, 7, 8, 19, 20] [13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 11, 12, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 16 [1, 3, 6, 7, 8, 13, 14, 19, 20] [1, 3, 6, 7, 8, 19, 20] [13, 14] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 16, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 16, 17, 18] [5, 9, 10, 17, 18] [16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 9, 10, 11, 12, 17, 18] [4, 13, 14, 15, 16] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 17] [5, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 16, 18] [1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 8 [5, 16, 18] [5, 18] [16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 18] [4, 13, 14, 15, 16] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 17] [3, 5, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 16, 18] [1, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 5, 16, 18] [5, 18] [3, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 18] [4, 13, 14, 15, 16] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20] [5, 7, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 16, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 21 [5, 7, 8, 16, 18] [8] [5, 7, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 16, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 18] [4, 9, 10, 11, 12, 13, 17] [3, 5, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 16, 18] [1, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 5, 8, 16, 18] [5, 18] [3, 8, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 18] [4, 13, 14, 15, 16] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19] [0, 5, 7, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 16, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 5, 7, 8, 16, 18] [7] [0, 5, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 16, 18] [2, 4, 6, 7, 9, 10, 13, 14, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 5, 8, 16, 18] [8] [0, 5, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 16, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 17 [1, 3, 7, 8, 13, 14, 19, 20] [1, 3] [7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 3, 4, 9, 10, 11, 12, 17] [5, 6, 7, 8, 13, 14, 15, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 17 [7, 8, 13, 14, 19, 20] [7, 13, 14] [8, 19, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 16, 18] [2, 4, 7, 9, 10, 13, 14, 15, 17] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 17 [8, 19, 20] [8] [19, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 8, 9, 10, 11, 12, 17] [1, 3, 5, 6, 7, 13, 14, 15, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [1, 3, 5, 7, 8, 11, 12, 13, 14, 15, 16, 18] [2, 4, 9, 10, 17, 20, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 17, 19, 20, 21] [1, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 6 [2, 4, 9, 10, 17, 20, 21] [2, 4, 9, 10, 17] [20, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 16, 18] [2, 4, 6, 9, 10, 13, 14, 15, 17] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 6 [20, 21] [21] [20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 17, 19, 20] [5, 6, 7, 8, 13, 14, 15, 16, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17] [1, 5, 7, 8, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 16, 18] [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 7, 8, 16, 18, 21] [7] [1, 5, 8, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 8, 16, 18] [2, 4, 6, 7, 9, 10, 13, 14, 15, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 8, 16, 18, 21] [8] [1, 5, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 16, 18] [2, 4, 6, 8, 9, 10, 13, 14, 15, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 11 [1, 4, 7, 8, 13, 19, 20] [1, 7, 8, 19, 20] [4, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 11, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 5 [0, 2, 4, 9, 10, 17] [2, 4, 9, 10] [0, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 6, 7, 8, 16, 17] [2, 4, 5, 9, 10, 13, 14, 15] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13] [3, 7, 8, 9] [4, 10, 11, 12, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 7, 8, 9, 16, 18] [1, 2, 4, 6, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 0 [4, 10, 11, 12, 13] [11, 12] [4, 10, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 5, 11, 12, 16, 18] [1, 2, 4, 6, 7, 8, 9, 10, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 10 [1, 3, 7, 8, 12, 13, 19, 20] [1, 7, 8, 19, 20] [3, 12, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 10, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 9 [1, 4, 7, 8, 11, 12, 13, 19, 20] [1, 7, 8, 19, 20] [4, 11, 12, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 7, 8, 9, 19, 20] [5, 13, 14, 15, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 16 [13, 14] [14] [13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 9, 10, 11, 12, 14, 15, 16] [4, 5, 13, 17, 18] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 17 [19, 20] [19] [20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 16, 17, 19] [1, 3, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 5, 16, 18, 21] [1, 5, 16, 18] [21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 17, 20, 21] [1, 5, 6, 7, 8, 13, 14, 15, 16, 18, 19] (by decide)
      exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 17, 20] [5, 6, 7, 8, 13, 14, 15, 16, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 14 [9, 10] [9] [10] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 5, 10, 11, 12, 16, 17, 18] [9, 13] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 5, 7, 8, 10, 11, 12, 16, 17, 18] [3, 9, 13, 14] (by decide)
      exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 16, 17, 18] [4, 5, 12, 16, 17, 18] [9, 10, 11, 13] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 5, 7, 8, 12, 16, 17, 18] [3, 10, 11, 13, 14] (by decide)
    exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 15 [2, 9, 10] [2] [9, 10] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [4, 5, 9, 10, 11, 12, 16, 17, 18] [13, 14, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 5, 7, 8, 9, 10, 11, 12, 16, 17, 18] [2, 3, 13, 14, 15] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 7 [3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [4, 5, 9, 10, 11, 12, 16, 17, 18] [3, 13, 14, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 5, 7, 9, 10, 11, 12, 16, 17, 18] [2, 3, 13, 14, 15] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 0 [3, 4, 7, 8, 9, 10, 11, 12, 13] [3, 4] [7, 8, 9, 10, 11, 12, 13] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 4, 6, 16, 17] [1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 0 [7, 8, 9, 10, 11, 12, 13] [9, 10, 11, 12] [7, 8, 13] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 4, 6, 9, 10, 11, 12, 16, 17] [2, 3, 13, 14, 15] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 1 [3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [4, 5, 9, 10, 11, 12, 16, 17, 18] [3, 8, 13, 14, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 5, 9, 10, 11, 12, 16, 17, 18] [2, 3, 13, 14, 15] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 7, 8, 13, 19, 20] [7] [1, 8, 13, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 7, 9, 10, 11, 12] [1, 3, 5, 6, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 8, 13, 19, 20] [8] [1, 13, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 8, 9, 10, 11, 12] [1, 3, 5, 6, 7, 13, 14, 15, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 13, 19, 20] [13] [1, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 4, 6, 7, 8, 16, 17] [2, 9, 10, 11, 12, 13, 14, 15] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 18 [2, 4, 9, 10, 16, 17] [4, 16, 17] [2, 9, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12, 19, 20] [4, 5, 13, 14, 15, 16, 17, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 18 [2, 9, 10] [9, 10] [2] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 3 [5, 9, 10, 14, 15, 16, 17, 18] [5, 9, 10, 18] [14, 15, 16, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 5, 9, 10, 11, 12, 18] [1, 4, 6, 7, 8, 13, 14, 15, 16, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 3 [14, 15, 16, 17] [16, 17] [14, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 6, 7, 8, 16, 17] [2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [2, 4, 9, 10, 11, 12, 13, 16, 17] [1, 3, 5, 7, 8, 14, 15, 18, 20, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 14, 15, 18] [2, 4, 6, 9, 10, 11, 12, 13, 16, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 6 [1, 3, 5, 7, 8, 14, 15, 18, 20, 21] [3, 5, 7, 8, 14, 15, 18] [1, 20, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12, 19, 20] [3, 5, 6, 7, 8, 13, 14, 15, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 17 [1, 3, 7, 8, 13, 14, 19, 20] [3, 7, 8, 13, 14] [1, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12, 19, 20] [3, 4, 7, 8, 13, 14, 15, 16, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 17 [1, 19, 20] [19] [1, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 16, 17, 19] [1, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [2, 4, 6, 9, 10, 11, 12, 13, 16, 17] [1, 3, 5, 7, 8, 14, 15, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 14, 15, 18] [2, 4, 6, 9, 10, 11, 12, 13, 16, 17, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 3, 5, 7, 8, 14, 15, 18, 21] [3, 5, 7, 8, 14, 15, 18] [1, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16, 17, 20] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [2, 4, 6, 9, 10, 11, 12, 13, 16, 17, 19, 20] [3, 5, 7, 8, 14, 15, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 14, 15, 18] [2, 4, 6, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 21 [3, 5, 7, 8, 14, 15, 18] [5, 18] [3, 7, 8, 14, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 9, 10, 11, 12, 14, 15] [4, 5, 6, 13, 16, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 16 [1, 3, 6, 7, 8, 13, 14, 19, 20] [1] [3, 6, 7, 8, 13, 14, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 16 [3, 6, 7, 8, 13, 14, 19, 20] [3, 7, 8, 13, 14] [6, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12, 19, 20] [3, 4, 7, 8, 13, 14, 15, 16] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 16 [6, 19, 20] [19] [6, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 4, 9, 10, 11, 12, 16, 19] [1, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 5 [0, 2, 4, 9, 10, 16, 17] [4, 9, 10, 16, 17] [0, 2] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 14, 15] [4, 5, 9, 10, 13, 16, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 11 [1, 4, 7, 8, 13, 19, 20] [1] [4, 7, 8, 13, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 11 [4, 7, 8, 13, 19, 20] [7, 19] [4, 8, 13, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 7, 9, 10, 11, 19] [1, 3, 5, 6, 8, 13, 14, 15, 18, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 11 [4, 8, 13, 20] [8] [4, 13, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 8, 9, 10, 11] [1, 3, 5, 6, 7, 13, 14, 15, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 11 [4, 13, 20] [13] [4, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 4, 6, 7, 8, 16, 17] [2, 5, 9, 10, 11, 13, 14, 15, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] [2, 4, 6, 9, 10, 11, 12, 13, 16, 17, 19] [0, 3, 5, 7, 8, 14, 15, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 3, 5, 7, 8, 14, 15, 18] [2, 4, 6, 9, 10, 11, 12, 13, 16, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 20 [0, 3, 5, 7, 8, 14, 15, 18] [5, 18] [0, 3, 7, 8, 14, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 9, 10, 11, 12, 14, 15] [4, 5, 6, 13, 16, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 0 [7, 8, 13] [7, 8] [13] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 3, 4, 6, 7, 8, 16, 17] [1, 2, 5, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 8 [13, 14, 15] [13] [14, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 9, 10, 11, 12, 14, 15] [1, 4, 6, 7, 8, 13, 16, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 8 [14, 15] [15] [14] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 6, 7, 8, 15, 16, 17] [2, 3, 5, 9, 10, 11, 12, 13, 14, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 13 [0, 2, 5, 9, 10, 15] [2, 5, 9, 10] [0, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 6, 7, 8, 14, 15, 16, 17] [2, 3, 5, 9, 10, 11, 12, 13, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 13 [0, 15] [15] [0] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 5, 7, 8, 14, 18] [2, 3, 9, 10, 11, 12, 13, 15] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 12 [1, 19, 20] [1] [19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 9, 10, 11, 12] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 12 [19, 20] [19] [20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 9, 10, 11, 12, 19] [1, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30835.split hV 19 [1, 21] [1] [21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 9, 10, 11, 12, 20, 21] [1, 5, 6, 7, 8, 13, 14, 15, 18, 19] (by decide)
    exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 2, 4, 9, 10, 11, 12, 16, 17, 20] [3, 5, 6, 7, 8, 13, 14, 15, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 15 [9, 10] [9] [10] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [4, 5, 10, 11, 12, 16, 17, 18] [9, 13, 14, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 5, 7, 8, 10, 11, 12, 16, 17, 18] [3, 9, 13, 14, 15] (by decide)
    exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30835.split hV 8 [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] [4, 5, 12, 16, 17, 18] [9, 10, 11, 13, 14, 15] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 1, 4, 5, 7, 8, 12, 16, 17, 18] [3, 10, 11, 13, 14, 15] (by decide)
  exact PEqualNP.Outside.L_lib_30835.leaf hK hV 0 13 [0, 2, 3, 4, 6, 16, 17] [1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20] (by decide)

end PEqualNP.Outside.L_lib_30835

theorem PEqualNP.Outside.L_lib_30835 : (let N : List (List ℕ) := [[1, 2], [2, 7], [3, 9], [4, 13], [5, 16], [6, 18], [0, 19], [2, 8], [2, 3], [3, 10], [4, 11], [3, 12], [3, 4], [4, 14], [5, 15], [4, 5], [5, 17], [5, 6], [0, 6], [0, 20], [1, 21], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_30835.main
