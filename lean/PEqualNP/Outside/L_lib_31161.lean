import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31161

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
theorem main : (let N : List (List ℕ) := [[1, 5], [2, 11], [3, 17], [4, 22], [0, 25], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [3, 13], [2, 14], [3, 15], [2, 16], [2, 3], [3, 18], [4, 19], [3, 20], [4, 21], [3, 4], [4, 23], [0, 24], [0, 4], [0, 26], [1, 27], [0, 28], [0, 1]]
∀ M : List (List ℕ), M.length = 29 →
  (∀ v : ℕ, v < 29 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 25 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_31161.ok_cons ((h 0 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 0 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 1 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 1 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 2 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 2 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 3 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 3 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 4 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 4 (by decide)).1 25 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 5 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 6 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 6 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 7 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 7 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 8 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 8 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 9 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 9 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 10 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 10 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 11 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 12 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 12 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 13 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 13 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 14 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 14 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 15 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 15 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 16 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 16 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 17 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 17 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 18 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 18 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 19 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 19 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 20 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 20 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 21 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 21 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 22 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 22 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 23 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 23 (by decide)).1 24 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 24 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 24 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 25 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 25 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 26 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 26 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 27 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 27 (by decide)).1 28 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 28 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_cons ((h 28 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31161.ok_nil M))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_31161.okV_nil M
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 0) (L := [1, 5]) (C := [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 1) (L := [2, 11]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 2) (L := [3, 17]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 3) (L := [4, 22]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28]) (h 3 (by decide)).2.2 (h 3 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 4) (L := [0, 25]) (C := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28]) (h 4 (by decide)).2.2 (h 4 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 5) (L := [1, 6]) (C := [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 6) (L := [2, 7]) (C := [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 6 (by decide)).2.2 (h 6 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 7) (L := [1, 8]) (C := [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 7 (by decide)).2.2 (h 7 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 8) (L := [2, 9]) (C := [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 8 (by decide)).2.2 (h 8 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 9) (L := [1, 10]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 10) (L := [1, 2]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 10 (by decide)).2.2 (h 10 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 11) (L := [2, 12]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 11 (by decide)).2.2 (h 11 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 12) (L := [3, 13]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 12 (by decide)).2.2 (h 12 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 13) (L := [2, 14]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 13 (by decide)).2.2 (h 13 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 14) (L := [3, 15]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 14 (by decide)).2.2 (h 14 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 15) (L := [2, 16]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 15 (by decide)).2.2 (h 15 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 16) (L := [2, 3]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 16 (by decide)).2.2 (h 16 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 17) (L := [3, 18]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 18) (L := [4, 19]) (C := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (h 18 (by decide)).2.2 (h 18 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 19) (L := [3, 20]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28]) (h 19 (by decide)).2.2 (h 19 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 20) (L := [4, 21]) (C := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28]) (h 20 (by decide)).2.2 (h 20 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 21) (L := [3, 4]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 22) (L := [4, 23]) (C := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28]) (h 22 (by decide)).2.2 (h 22 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 23) (L := [0, 24]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28]) (h 23 (by decide)).2.2 (h 23 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 24) (L := [0, 4]) (C := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28]) (h 24 (by decide)).2.2 (h 24 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 25) (L := [0, 26]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28]) (h 25 (by decide)).2.2 (h 25 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 26) (L := [1, 27]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28]) (h 26 (by decide)).2.2 (h 26 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 27) (L := [0, 28]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) (h 27 (by decide)).2.2 (h 27 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31161.okV_cons (PEqualNP.Outside.L_lib_31161.init (n := 29) (v := 28) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) (h 28 (by decide)).2.2 (h 28 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_31161.split hV 28 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27] [3, 11, 12, 22, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 11, 12, 22, 23] [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 24 [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28] [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 26, 27, 28] [2, 5, 6, 17, 18, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 24 [2, 5, 6, 17, 18, 25] [25] [2, 5, 6, 17, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [3, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28] [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 26, 27, 28] [2, 4, 5, 6, 17, 18, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 23 [2, 4, 5, 6, 17, 18, 25] [25] [2, 4, 5, 6, 17, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [3, 11, 12, 22, 23, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26] [1, 3, 11, 12, 22, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 11, 12, 22, 23] [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28] [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25] [0, 3, 11, 12, 22, 23, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 11, 12, 22, 23] [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 26, 27, 28] [0, 2, 5, 6, 17, 18, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28] [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24] [1, 3, 11, 12, 22, 23, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 11, 12, 22, 23] [2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28] [1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 26, 27, 28] [0, 2, 5, 6, 17, 18, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 21 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28] [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20] [11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21] [3, 4, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 20 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19] [3, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20] [3, 4, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 19 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18] [4, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19] [3, 4, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 1 [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 7, 8, 9, 10, 20, 21] [3, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 7, 8, 9, 10, 20, 21] [2, 3, 5, 6, 11, 12, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] [5, 6] [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 5, 6, 7] [3, 4, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] [24] [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 24] [2, 3, 4, 5, 6, 11, 12, 17, 18, 22, 23, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28] [26, 27, 28] [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 26, 27, 28] [0, 2, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 18 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] [3, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18] [3, 4, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 26, 27, 28] [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 19, 20, 21, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 17 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16] [4, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17] [3, 4, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 2 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16] [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16] [3, 4, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [1, 7, 8, 9, 10, 11, 12, 13, 14, 26, 27, 28] [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 19, 20, 21, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [1, 7, 8, 9, 10, 11, 12, 13, 26, 27, 28] [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 7, 8, 9, 10, 11, 12, 13, 14, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 19, 20, 21, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [1, 7, 8, 9, 10, 11, 12, 26, 27, 28] [0, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 7, 8, 9, 10, 11, 12, 13, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 19, 20, 21, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [1, 7, 8, 9, 10, 11, 26, 27, 28] [0, 2, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 7, 8, 9, 10, 11, 12, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 19, 20, 21, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [1, 7, 8, 9, 10, 26, 27, 28] [0, 3, 4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 7, 8, 9, 10, 11, 26, 27, 28] [0, 2, 4, 5, 6, 17, 18, 19, 20, 21, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [4, 20, 21, 25, 26, 27, 28] [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [0, 4, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 24 [2, 5, 6, 17, 18] [2] [5, 6, 17, 18] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 25, 26, 27, 28] [3, 11, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 9 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 25, 26, 27, 28] [2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 8 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 17, 18, 19, 20, 21, 25, 26, 27, 28] [1, 3, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 5, 6, 7, 8, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 7 [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] [2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 5, 6, 7, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 6 [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 17, 18, 19, 20, 21, 25, 26, 27, 28] [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 5 [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 17, 18, 19, 20, 21, 25, 26, 27, 28] [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 5, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 4 [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28] [1, 2, 17, 18, 19, 20, 21, 26, 27, 28] [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 17, 18, 19, 20, 21, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [11, 12, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 20, 21, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [3, 11, 12, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 20, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [4, 11, 12, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25] [17, 18, 19] [3, 12, 13, 14, 15, 16, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 17, 18, 19, 20, 21] [2, 3, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [3, 11, 12, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [4, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [4, 11, 12, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [17, 18, 19] [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [3] [11, 12, 22, 23] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4, 5, 6, 17, 18, 19, 20, 21] [22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [2, 3, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 16 [22, 23, 24, 25] [22, 23, 24] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 11, 12, 13, 14, 15, 16, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4, 5, 6, 17, 18, 19, 20, 21] [3, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 5, 6, 7, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] [2, 3, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 15 [3, 22, 23, 24, 25] [22, 23, 24] [3, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 11, 12, 13, 14, 15, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25] [11, 12, 22, 23, 24] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [5, 6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24] [3, 6, 7, 11, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 6, 7, 11, 12] [0, 2, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 7, 11, 12] [3, 7, 11, 12] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 6, 17, 18, 19, 20, 21] [0, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4, 5, 6, 17, 18, 19, 20, 21] [2, 16, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 5, 6, 7, 11, 12, 13, 14, 17, 18, 19, 20, 21] [2, 3, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 14 [2, 16, 22, 23, 24, 25] [22, 23, 24] [2, 16, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 11, 12, 13, 14, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4, 5, 6, 17, 18, 19, 20, 21] [3, 15, 16, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 5, 6, 7, 11, 12, 13, 17, 18, 19, 20, 21] [2, 3, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 13 [3, 15, 16, 22, 23, 24, 25] [22, 23, 24] [3, 15, 16, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 11, 12, 13, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25] [11, 12, 22, 23, 24] [3, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4, 5, 6, 17, 18, 19, 20, 21] [2, 14, 15, 16, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 5, 6, 7, 11, 12, 17, 18, 19, 20, 21] [2, 3, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 12 [2, 14, 15, 16, 22, 23, 24, 25] [22, 23, 24] [2, 14, 15, 16, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 11, 12, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 3, 11, 12, 22, 23] [11, 12] [1, 3, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [11, 12, 13, 14, 15, 16, 25, 26, 27] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 3, 22, 23] [22, 23] [1, 3] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 3, 4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4, 5, 6, 17, 18, 19, 20, 21] [3, 13, 14, 15, 16, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 5, 6, 7, 11, 17, 18, 19, 20, 21] [2, 3, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 11 [3, 13, 14, 15, 16, 22, 23, 24, 25] [22, 23, 24] [3, 13, 14, 15, 16, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 11, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25] [11, 12, 22, 23, 24] [4, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11, 12, 13, 14, 15, 16] [3, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 3, 11, 12, 22, 23, 28] [11, 12] [0, 3, 22, 23, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [11, 12, 13, 14, 15, 16, 25, 26] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 3, 22, 23, 28] [22, 23] [0, 3, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25] [11, 12, 22, 23, 24] [3, 20, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 9 [2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11, 12, 13, 14, 15, 16] [2, 3, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [5, 6] [5] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24] [3, 7, 11, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 6, 7, 11, 12] [0, 2, 5, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 6, 17, 18, 19, 20, 21] [0, 3, 5, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 28 [11, 12, 22, 23] [11] [12, 22, 23] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 22, 23, 25] [3, 12, 13, 14, 15, 16, 22, 23] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 12, 13, 14, 15, 16, 22, 23, 24] [2, 4, 11, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 5, 6, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 2, 5, 6, 16, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25] [22, 23, 24] [11, 12, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 13, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 2, 5, 6, 14, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 3, 4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 13, 14, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25] [22, 23, 24] [3, 11, 12, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 20, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25] [22, 23, 24] [4, 11, 12, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25] [22, 23, 24] [3, 11, 12, 20, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 17 [4, 11, 12, 19, 20, 21, 22, 23, 24, 25] [22, 23, 24] [4, 11, 12, 19, 20, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25] [22, 23, 24] [4, 11, 12, 18, 19, 20, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 3, 11, 12, 22, 23] [3] [1, 11, 12, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23] [3, 4, 25, 26, 27] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 3, 11, 12, 22, 23, 28] [3] [0, 11, 12, 22, 23, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23] [3, 4, 25, 26] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24, 25] [25] [0, 2, 5, 6, 17, 18, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [3, 11, 12, 13, 14, 15, 16, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 3, 11, 12, 22, 23, 27, 28] [3] [1, 11, 12, 22, 23, 27, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23] [3, 4, 25] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 2, 5, 6, 17, 18, 23, 24, 25] [25] [0, 2, 5, 6, 17, 18, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [3, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6, 22, 23] [22] [0, 5, 6, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 17, 18, 19, 20, 21, 23, 24] [4, 11, 12, 13, 14, 15, 16, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 11, 12, 22, 23] [22] [1, 11, 12, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24] [4, 22, 25, 26, 27] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 5, 6, 22, 23] [22] [0, 3, 5, 6, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 17, 18, 19, 20, 21, 23, 24] [4, 11, 12, 13, 14, 15, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 11, 12, 22, 23, 28] [22] [0, 11, 12, 23, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24] [4, 22, 25, 26] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 5, 6, 16, 22, 23] [22] [0, 2, 5, 6, 16, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 17, 18, 19, 20, 21, 23, 24] [4, 11, 12, 13, 14, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 11, 12, 22, 23, 27, 28] [22] [1, 11, 12, 23, 27, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24] [4, 22, 25] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 5, 6, 15, 16, 22, 23] [22] [0, 3, 5, 6, 15, 16, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 17, 18, 19, 20, 21, 23, 24] [4, 11, 12, 13, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 5, 6, 14, 15, 16, 22, 23] [22] [0, 2, 5, 6, 14, 15, 16, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 17, 18, 19, 20, 21, 23, 24] [4, 11, 12, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 3, 5, 6, 13, 14, 15, 16, 22, 23] [22] [0, 3, 5, 6, 13, 14, 15, 16, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 17, 18, 19, 20, 21, 23, 24] [4, 11, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 25] [11] [12, 25] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [3, 12, 13, 14, 15, 16, 22, 23, 24] [11] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 19, 20, 21] [0, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24] [2, 17, 18, 24] [0, 5, 6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 5, 6] [5, 6] [0] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6, 23] [0, 5, 6] [23] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
        exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 17, 18, 19, 20, 21, 22] [4, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [12, 25] [12] [25] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [3, 14, 15, 16, 22, 23, 24] [11, 12, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 17, 18, 19, 20, 21] [0, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24] [2, 17, 18, 24] [0, 5, 6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 5, 6] [5, 6] [0] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6, 23] [0, 5, 6] [23] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
        exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 17, 18, 19, 20, 21, 22] [4, 11, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [5, 6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24] [3, 6, 7, 11, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 6, 7, 11, 12] [0, 2, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 7, 11, 12] [3, 7, 11, 12] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 6, 17, 18, 19, 20, 21] [0, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [5, 6] [5] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24] [3, 7, 11, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 6, 7, 11, 12] [0, 2, 5, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 6, 17, 18, 19, 20, 21] [0, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 28 [12, 22, 23] [12] [22, 23] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 3, 4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 3, 5, 6, 14, 15, 16, 19, 20, 21, 22, 23, 24] [4, 13, 17, 18, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 5, 6, 7, 11, 14, 15, 16, 19, 20, 21, 22, 23, 24] [2, 4, 12, 13, 17, 18, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 11 [4, 13, 17, 18, 25] [4, 17, 18] [13, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 11, 17, 18] [2, 3, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25] [11, 22, 23, 24] [12, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 22, 23, 25] [3, 14, 15, 16, 22, 23] [12, 13, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 14, 15, 16, 22, 23, 24] [2, 12, 13, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 5, 6, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25] [11, 22, 23, 24] [3, 12, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 19, 20, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 2, 5, 6, 16, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 11 [13, 25] [13] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 13, 14, 15, 16, 22, 23] [3, 4, 12, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25] [11, 22, 23, 24] [4, 12, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 19, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 13, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 2, 5, 6, 14, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25] [11, 22, 23, 24] [3, 12, 20, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 17 [4, 11, 12, 19, 20, 21, 22, 23, 24, 25] [11, 22, 23, 24] [4, 12, 19, 20, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25] [11, 22, 23, 24] [4, 12, 18, 19, 20, 21, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 1 [12, 13, 25] [13] [12, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 13, 14, 15, 16, 22, 23] [3, 4, 12, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 3, 11, 12, 22, 23] [3] [1, 11, 12, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23] [3, 4, 25, 26, 27] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 11, 12, 22, 23] [11] [1, 12, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [11, 25, 26, 27] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 3, 11, 12, 22, 23, 28] [3] [0, 11, 12, 22, 23, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23] [3, 4, 25, 26] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 11, 12, 22, 23, 28] [11] [0, 12, 22, 23, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [11, 25, 26] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 3, 11, 12, 22, 23, 27, 28] [3] [1, 11, 12, 22, 23, 27, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 22, 23] [3, 4, 25] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 11, 12, 22, 23, 27, 28] [11] [1, 12, 22, 23, 27, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18, 19, 20, 21] [11, 25] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24, 25] [25] [0, 2, 5, 6, 17, 18, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 17, 18, 19, 20, 21] [3, 12, 13, 14, 15, 16, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 2, 5, 6, 17, 18, 23, 24, 25] [25] [0, 2, 5, 6, 17, 18, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 17, 18, 19, 20, 21] [3, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 12, 22, 23] [22] [1, 12, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24] [4, 22, 25, 26, 27] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6, 22, 23] [22] [0, 5, 6, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 17, 18, 19, 20, 21, 23, 24] [4, 12, 13, 14, 15, 16, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 12, 22, 23, 28] [22] [0, 12, 23, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24] [4, 22, 25, 26] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 5, 6, 22, 23] [22] [0, 3, 5, 6, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 17, 18, 19, 20, 21, 23, 24] [4, 12, 13, 14, 15, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 12, 22, 23, 27, 28] [22] [1, 12, 23, 27, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24] [4, 22, 25] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 5, 6, 16, 22, 23] [22] [0, 2, 5, 6, 16, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 17, 18, 19, 20, 21, 23, 24] [4, 12, 13, 14, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 5, 6, 15, 16, 22, 23] [22] [0, 3, 5, 6, 15, 16, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 17, 18, 19, 20, 21, 23, 24] [4, 12, 13, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 5, 6, 14, 15, 16, 22, 23] [22] [0, 2, 5, 6, 14, 15, 16, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 11, 17, 18, 19, 20, 21, 23, 24] [4, 12, 22, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11] [3, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 9 [2, 3, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11] [2, 3, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 11, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 8 [1, 3, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11] [1, 3, 10, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 11, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 7 [2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11] [2, 3, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 11, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 6 [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11] [1, 3, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 11, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11] [2, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 11, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11] [2, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 11, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [11] [3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 11, 17, 18, 19, 20, 21] [0, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 1 [12, 25] [12] [25] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_31161.split hV 21 [12, 25] [12] [25] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 12, 13, 14, 15, 16, 22, 23, 24] [3, 14, 15, 16, 22, 23, 24] [12, 13] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 17, 18, 19, 20, 21] [0, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24] [2, 17, 18, 24] [0, 5, 6] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 17, 18, 19, 20, 21, 22, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 23, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 5, 6] [5, 6] [0] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 17, 18, 19, 20, 21] [3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6, 23] [0, 5, 6] [23] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
          exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 17, 18, 19, 20, 21, 22] [4, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] [3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] [5, 6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24] [3, 6, 7, 12] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 6, 7, 11, 12] [0, 2, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 7, 12] [3, 7, 12] [6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 6, 11, 17, 18, 19, 20, 21] [0, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 4 [5, 6] [5] [6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24] [3, 7, 12] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 6, 7, 11, 12] [0, 2, 5, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
        exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 6, 11, 17, 18, 19, 20, 21] [0, 3, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [12, 25] [12] [25] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 12, 13, 14, 15, 16, 22, 23, 24] [3, 14, 15, 16, 22, 23, 24] [12, 13] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 17, 18, 19, 20, 21] [0, 3, 5, 6, 7, 8, 9, 10, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24] [2, 17, 18, 24] [0, 5, 6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 17, 18, 19, 20, 21, 22, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 23, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 5, 6] [5, 6] [0] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 17, 18, 19, 20, 21] [3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6, 23] [0, 5, 6] [23] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
        exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 17, 18, 19, 20, 21, 22] [4, 12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] [3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] [5, 6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24] [3, 6, 7, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 6, 7, 11, 12] [0, 2, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 7, 12] [3, 7, 12] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 6, 11, 17, 18, 19, 20, 21] [0, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [5, 6] [5] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 22, 23, 24] [3, 7, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 6, 7, 11, 12] [0, 2, 5, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 6, 11, 17, 18, 19, 20, 21] [0, 3, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 28 [22, 23] [22] [23] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25] [11, 12, 23, 24] [22, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24] [4, 22, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25] [11, 12] [22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [4, 23, 24, 25, 26, 27, 28] (by decide)
    exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 24 [5, 6, 17, 18] [5] [6, 17, 18] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 9 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 2, 4, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 8 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 4, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 7 [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 6, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 2, 4, 9, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 6 [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 4, 8, 9, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [2, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19] [3, 11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 5, 11, 12, 22, 23, 24] [0, 2, 4, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 4 [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28] [3, 11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28] [0, 3, 11, 12, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 5 [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 25, 26, 27, 28] [2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 5, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [3, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24] [2, 4, 7, 8, 9, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25, 26, 27, 28] [25, 26, 27, 28] [11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [11, 12, 26, 27, 28] [4, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 26, 27, 28] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 18, 19, 20, 21, 22, 23, 24, 25] [25] [4, 18, 19, 20, 21, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25, 26, 27, 28] [25, 26, 27, 28] [3, 11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28] [25, 26, 27, 28] [4, 11, 12, 21, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 18, 19, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28] [25, 26, 27, 28] [3, 11, 12, 20, 21, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [4, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [25, 26, 27, 28] [4, 11, 12, 19, 20, 21, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [0, 4, 17, 18] [0] [4, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25] [17, 18, 19] [3, 12, 13, 14, 15, 16, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 17, 18, 19, 20, 21] [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 2, 5, 6, 17, 18, 23, 24, 25] [2] [0, 5, 6, 17, 18, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 5, 6, 17, 18, 23, 24, 25] [17] [0, 5, 6, 18, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17] [0, 2, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 9 [0, 2, 4, 17, 18] [0] [2, 4, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 5, 6, 7, 8, 9, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [3] [11, 12, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 22, 23, 25] [3, 14, 15, 16] [12, 13, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 14, 15, 16] [2, 5, 6, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 11, 12, 22, 23, 24] [3] [11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [0, 3, 4, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 8 [0, 1, 4, 10, 17, 18] [0] [1, 4, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 5, 6, 7, 8, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 23 [2, 4, 5, 6, 17, 18] [2] [4, 5, 6, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 3, 11, 12, 22, 23] [3] [1, 11, 12, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 25, 26, 27] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 7 [0, 2, 4, 9, 10, 17, 18] [0] [2, 4, 9, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 5, 6, 7, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 3, 11, 12, 22, 23, 28] [3] [0, 11, 12, 22, 23, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 25, 26] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 18, 19, 20, 21, 22, 23, 24] [24] [4, 18, 19, 20, 21, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 6 [0, 1, 4, 8, 9, 10, 17, 18] [0] [1, 4, 8, 9, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 5, 6, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24, 25] [2] [0, 5, 6, 17, 18, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 3, 11, 12, 22, 23, 27, 28] [3] [1, 11, 12, 22, 23, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [4, 17, 18] [4] [17, 18] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24] [11, 12] [22, 23, 24] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 28 [11, 12, 22, 23] [11, 12] [22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [17, 18] [17] [18] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 3, 4] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 2, 4, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 18, 19, 20, 21, 22, 23] [4, 18, 19, 20, 21] [22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 18, 19, 20, 21] [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 28 [11, 12, 22, 23] [11, 12] [22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 5, 6, 7, 8, 9, 10, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 3, 4] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 2, 4, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 3, 4, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 2, 4, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [4, 11, 12, 19, 20, 21, 22, 23, 24] [4, 20, 21] [11, 12, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 20, 21] [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [11, 12, 19, 22, 23, 24] [11, 12] [19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 28 [11, 12, 22, 23] [22, 23] [11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 11, 12, 13, 14, 15, 16] [2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [19, 22, 23, 24] [22, 23, 24] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24] [11, 12] [22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] [0, 4, 5, 6, 7, 8, 9, 10, 18, 25, 26, 27, 28] (by decide)
    exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 24 [6, 17, 18] [6] [17, 18] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 9 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 2, 4, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 5 [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 2, 4, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28] [3, 7, 11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 6, 7, 11, 12, 22, 23, 24] [0, 2, 4, 5, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 5 [3, 7, 11, 12, 22, 23, 24] [7] [3, 11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 6, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 5, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 8 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 4, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 4 [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28] [1, 2, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28] [3, 5, 11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28] [0, 3, 5, 11, 12, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 7 [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 6, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 2, 4, 9, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 6 [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 5, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 1, 4, 8, 9, 10, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 18] [3, 5, 6, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [2, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19] [3, 6, 7, 11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 6, 7, 11, 12, 22, 23, 24] [0, 2, 4, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 7, 11, 12, 22, 23, 24] [7] [3, 6, 11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 6, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 4, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [11, 12, 26, 27, 28] [4, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 26, 27, 28] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [11, 12, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 20, 21, 26, 27, 28] [0, 3, 5, 11, 12, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [3, 11, 12, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 20, 26, 27, 28] [0, 3, 5, 11, 12, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [4, 11, 12, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 26, 27, 28] [0, 3, 5, 11, 12, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25] [17, 18, 19] [3, 12, 13, 14, 15, 16, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 17, 18, 19, 20, 21] [2, 3, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [3, 11, 12, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 26, 27, 28] [0, 3, 5, 11, 12, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [4, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [26, 27, 28] [4, 11, 12, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 26, 27, 28] [0, 3, 5, 11, 12, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 2, 5, 6, 17, 18, 23, 24, 25] [2] [0, 5, 6, 17, 18, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 5, 6, 17, 18, 23, 24, 25] [17] [0, 5, 6, 18, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17] [0, 2, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 23 [2, 4, 5, 6, 17, 18] [2] [4, 5, 6, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22, 23] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24, 25] [2] [0, 5, 6, 17, 18, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 12, 13, 14, 15, 16, 22] [0, 4, 5, 6, 7, 8, 9, 10, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [0, 4, 17, 18] [0] [4, 17, 18] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 11, 12, 22, 23, 24] [3, 11, 12, 22, 23, 24] [5] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 17, 18, 19, 20, 21] [0, 3, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [4, 17, 18] [4] [17, 18] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 23 [4, 5, 6, 17, 18] [17, 18] [4, 5, 6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23] [0, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25] [11, 12] [22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [22, 23, 24, 25] [24] [22, 23, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 18, 19, 20, 21, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 11, 12, 22, 23, 24] [3, 11, 12, 24] [5, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25] [11, 12] [3, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [0, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 22, 23, 24, 25] [24] [3, 22, 23, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 18, 19, 20, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [22, 23] [3, 11, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [22, 23, 25] [22, 23] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 11, 12, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [5, 22, 23] [22, 23] [5] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 11, 12, 22, 23, 24] [3, 11, 12, 22, 23, 24] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 17, 18, 19, 20, 21] [0, 3, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [17, 18] [17] [18] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 18, 19, 20, 21, 22, 23, 24, 25] [4, 18, 19, 20, 21] [22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 18, 19, 20, 21] [3, 6, 7, 8, 9, 10, 11, 12, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 2 [22, 23, 24, 25] [24] [22, 23, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 11, 12, 22, 23, 24] [3, 11, 12, 24] [5, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 24] [0, 2, 5, 6, 7, 8, 9, 10, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [22, 23] [3, 11, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 6, 7, 8, 9, 10, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 2 [22, 23, 25] [22, 23] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 22, 23, 24] [3, 4, 11, 12, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [5, 22, 23] [22, 23] [5] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 11, 12, 22, 23, 24] [3, 11, 12, 22, 23, 24] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 17, 18, 19, 20, 21] [0, 3, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 6, 7, 8, 9, 10, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [4, 11, 12, 19, 20, 21, 22, 23, 24, 25] [4, 20, 21] [11, 12, 19, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 20, 21] [3, 6, 7, 8, 9, 10, 11, 12, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [11, 12, 19, 22, 23, 24, 25] [11, 12] [19, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 18, 19, 20, 21, 22, 23, 24, 25] [4, 20, 21] [18, 19, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 20, 21] [3, 6, 7, 8, 9, 10, 11, 12, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [18, 19, 22, 23, 24, 25] [24] [18, 19, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 22, 23, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 23 [4, 5, 6, 17, 18] [17] [4, 5, 6, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23] [0, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [19, 22, 23, 24, 25] [24] [19, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 22, 23, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 5, 6, 17, 18, 24, 25] [17] [0, 5, 6, 18, 24, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22] [0, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [19, 22, 23, 25] [19] [22, 23, 25] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25] [3, 11, 12, 21, 22, 23, 24, 25] [20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 20] [3, 6, 7, 8, 9, 10, 11, 12, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25] [4, 21] [11, 12, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 21] [3, 6, 7, 8, 9, 10, 11, 12, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [11, 12, 22, 23, 24, 25] [11, 12] [22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 19] [0, 4, 5, 6, 7, 8, 9, 10, 18, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [22, 23, 24, 25] [24] [22, 23, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 19, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 11, 12, 22, 23, 24] [3, 11, 12, 24] [5, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25] [11, 12] [22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] [0, 4, 5, 6, 7, 8, 9, 10, 18, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [22, 23, 24, 25] [24] [22, 23, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 19, 20, 21, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25] [11, 12] [3, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 19, 20] [0, 4, 5, 6, 7, 8, 9, 10, 18, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 22, 23, 24, 25] [24] [3, 22, 23, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 19, 20, 24] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [22, 23] [3, 11, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [22, 23, 25] [22, 23] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 18, 19, 22, 23, 24] [3, 4, 11, 12, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [5, 22, 23] [22, 23] [5] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 18, 19, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 11, 12, 22, 23, 24] [3, 11, 12, 22, 23, 24] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 17, 18, 19, 20, 21] [0, 3, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 6, 7, 8, 9, 10, 17, 18, 19, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [22, 23, 25] [22] [23, 25] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [3, 11, 12] [22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 22, 23, 24] [3, 4, 11, 12, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [2, 6, 7, 8, 9, 10, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [23, 25] [23] [25] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [3, 11, 12, 22] [23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 23, 24] [3, 4, 11, 12, 22, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16, 22] [2, 6, 7, 8, 9, 10, 17, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 11, 12, 22, 23, 24] [3, 11, 12, 22, 23, 24] [5] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 0 [3, 6, 11, 12, 22, 23, 24] [3, 11, 12, 22, 23, 24] [6] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 17, 18, 19, 20, 21] [0, 3, 11, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
    exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 5, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 6, 7, 8, 9, 10, 17, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 24 [17, 18] [17] [18] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [4, 18, 19, 20, 21, 25, 26, 27, 28] [11, 12, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [0, 2, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 8, 9, 18, 19, 20, 21, 25, 26, 27, 28] [3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [0, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 9 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 8, 18, 19, 20, 21, 25, 26, 27, 28] [2, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [0, 4, 5, 6, 7, 8, 9, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 8 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 18, 19, 20, 21, 25, 26, 27, 28] [1, 3, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [0, 4, 5, 6, 7, 8, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 7 [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 18, 19, 20, 21, 25, 26, 27, 28] [2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [0, 4, 5, 6, 7, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 6 [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 18, 19, 20, 21, 25, 26, 27, 28] [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [0, 4, 5, 6, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 5 [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 18, 19, 20, 21, 25, 26, 27, 28] [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [0, 4, 5, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [3] [11, 12, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 11, 12, 13, 14, 15, 16, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 4, 5, 6] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 3, 4, 5, 6] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 2, 4, 5, 6, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25] [3, 14, 15, 16] [12, 13, 17, 18, 19, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 14, 15, 16] [2, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [12, 13, 17, 18, 19, 22, 23, 25] [13, 18, 19] [12, 17, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 5, 6, 7, 13, 14, 15, 16, 18, 19, 20] [3, 11, 12, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 3, 4, 5, 6, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [11, 12, 13, 14, 15, 16] [3, 17, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 2, 4, 5, 6, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [11, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 28 [11, 12, 22, 23] [22, 23] [11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16] [3, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [11, 12, 22, 23, 24] [11, 12] [22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16] [0, 3, 5, 6, 7, 8, 9, 10, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
    exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 17 [4, 11, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [4, 20, 21, 25, 26, 27, 28] [11, 12, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24] [0, 2, 4, 5, 6, 7, 8, 9, 10, 17, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 2 [4, 11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [4, 20, 21, 25, 26, 27, 28] [11, 12, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24] [0, 2, 4, 5, 6, 7, 8, 9, 10, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 10 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 8, 9, 20, 21, 25, 26, 27, 28] [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24] [0, 4, 5, 6, 7, 8, 9, 10, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 9 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 8, 20, 21, 25, 26, 27, 28] [2, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24] [0, 4, 5, 6, 7, 8, 9, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 8 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 7, 20, 21, 25, 26, 27, 28] [1, 3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24] [0, 4, 5, 6, 7, 8, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 7 [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 6, 20, 21, 25, 26, 27, 28] [2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24] [0, 4, 5, 6, 7, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 6 [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 5, 20, 21, 25, 26, 27, 28] [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24] [0, 4, 5, 6, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 5 [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] [0, 4, 20, 21, 25, 26, 27, 28] [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24] [0, 4, 5, 20, 21, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 28 [3, 11, 12, 22, 23] [3] [11, 12, 22, 23] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_31161.split hV 17 [11, 12, 19, 22, 23, 24] [11, 12, 22, 23, 24] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28] [3, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 20] [3, 11, 12, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28] [4, 11, 12] [21, 22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 12, 13, 14, 15, 16, 17, 19] [3, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [21, 22, 23, 24, 25, 26, 27, 28] [21] [22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 21] [3, 11, 12, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [22, 23, 24, 25, 26, 27, 28] [22, 23, 24] [25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [3, 4, 25, 26, 27, 28] (by decide)
    exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 19, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 28 [11, 12, 22, 23] [11] [12, 22, 23] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25] [3, 12, 13, 14, 15, 16, 19, 22, 23] [17, 18, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 12, 13, 14, 15, 16, 19, 22, 23, 24] [2, 4, 11, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [17, 18, 25] [17] [18, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 17] [2, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 5, 6, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6, 22, 23] [22, 23] [0, 5, 6] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 5, 6, 22, 23] [22, 23] [0, 3, 5, 6] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 2, 5, 6, 16, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 5, 6, 16, 22, 23] [22, 23] [0, 2, 5, 6, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 13, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 5, 6, 15, 16, 22, 23] [22, 23] [0, 3, 5, 6, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 2, 5, 6, 14, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 12, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 5, 6, 14, 15, 16, 22, 23] [22, 23] [0, 2, 5, 6, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [11, 12, 19, 22, 23, 24] [22, 23, 24] [11, 12, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 17, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 3, 11, 12, 22, 23] [3, 22, 23] [1, 11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16] [3, 4, 22, 23, 24, 25, 26, 27] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [3, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [11, 12, 18, 19, 22, 23, 24] [11, 12] [18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16] [0, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [18, 19, 22, 23, 24] [22, 23, 24] [18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 3, 4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 13, 14, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 22, 23] [4, 11, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 3, 11, 12, 22, 23, 28] [3, 22, 23] [0, 11, 12, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16] [3, 4, 22, 23, 24, 25, 26] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 9 [2, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [2, 3, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 8 [1, 3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [1, 3, 10, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 3, 11, 12, 22, 23, 27, 28] [3, 22, 23] [1, 11, 12, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16] [3, 4, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 7 [2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [2, 3, 9, 10, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 6 [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [1, 3, 8, 9, 10, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25, 26, 27, 28] [22, 23, 24] [11, 12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [18, 25] [18] [25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 18] [2, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25, 26, 27, 28] [22, 23, 24] [3, 11, 12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 20, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28] [22, 23, 24] [4, 11, 12, 21, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 19, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24, 25] [17, 25] [0, 2, 5, 6, 18, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 18, 19, 20, 21] [3, 11, 12, 13, 14, 15, 16, 17, 22, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28] [22, 23, 24] [3, 11, 12, 20, 21, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 17, 18, 22, 23, 24] [3, 4, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 2, 5, 6, 17, 18, 23, 24, 25] [17, 25] [0, 2, 5, 6, 18, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 18, 19, 20, 21] [3, 11, 12, 13, 14, 15, 16, 17, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 23 [2, 4, 5, 6, 17, 18] [17] [2, 4, 5, 6, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23] [0, 2, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 3, 5, 6, 13, 14, 15, 16, 22, 23] [22] [0, 3, 5, 6, 13, 14, 15, 16, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 5, 6, 17, 18, 19, 20, 21, 23, 24] [4, 11, 22, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6] [0] [5, 6] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [2, 3, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 5, 6] [5] [0, 3, 6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 5, 11, 12, 13, 14, 15] [0, 2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 5, 6, 16] [5] [0, 2, 6, 16] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 5, 11, 12, 13, 14] [0, 2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 5, 6, 15, 16] [5] [0, 3, 6, 15, 16] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 5, 11, 12, 13] [0, 2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 5, 6, 14, 15, 16] [5] [0, 2, 6, 14, 15, 16] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 5, 11, 12] [0, 2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 3, 5, 6, 13, 14, 15, 16, 23] [5] [0, 3, 6, 13, 14, 15, 16, 23] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 5, 11] [0, 2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 6] [0] [3, 6] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_31161.split hV 17 [11, 12, 19] [11] [12, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 18, 19, 22, 23, 24] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 3, 5, 6, 7, 8, 9, 10, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
            exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 18, 19, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 17 [12, 19] [12] [19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 18, 19, 22, 23, 24] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 3, 5, 6, 7, 8, 9, 10, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
            exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 18, 19, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 25, 26, 27, 28] [3, 11, 12, 21, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 20] [3, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 25, 26, 27, 28] [4, 21] [11, 12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 21] [3, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 19 [11, 12, 25, 26, 27, 28] [25, 26, 27, 28] [11, 12] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 19, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 17, 22, 23, 24] [18, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 18, 19] [0, 3, 5, 6, 7, 8, 9, 10, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 10 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 19] [0, 4, 5, 6, 7, 8, 9, 10, 18, 25, 26, 27, 28] (by decide)
          exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 15 [3, 6] [3] [6] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_31161.split hV 17 [11, 12, 19] [11] [12, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 18, 19, 22, 23, 24] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 3, 5, 6, 7, 8, 9, 10, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
            exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 18, 19, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 17 [12, 19] [12] [19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 18, 19, 22, 23, 24] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 3, 5, 6, 7, 8, 9, 10, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
            exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 18, 19, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 25, 26, 27, 28] [3, 11, 12, 21, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 20] [3, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 25, 26, 27, 28] [4, 21] [11, 12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 21] [3, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 19 [11, 12, 25, 26, 27, 28] [25, 26, 27, 28] [11, 12] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 19, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 17, 22, 23, 24] [18, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 18, 19] [0, 3, 5, 6, 7, 8, 9, 10, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
          rcases PEqualNP.Outside.L_lib_31161.split hV 10 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 19] [0, 4, 5, 6, 7, 8, 9, 10, 18, 25, 26, 27, 28] (by decide)
          exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24] [2, 3, 8, 9, 10, 17, 18, 19, 22, 23, 24] [7] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 6, 7, 11, 12, 13, 14, 15] [0, 2, 3, 5, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [17, 18, 19, 22, 23, 24] [3] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24] [2, 3, 8, 9, 10, 17, 18, 19, 22, 23, 24] [6, 7] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 6, 7, 11, 12, 13, 14, 15] [0, 2, 3, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 25, 26, 27, 28] [11, 12, 26, 27, 28] [25] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 22, 23, 25] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 4 [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28] [1, 2, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28] [3, 6, 7, 8, 9, 10, 22, 23] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28] [0, 3, 6, 7, 8, 9, 10, 22, 23, 25] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 6, 7, 8, 9, 10, 22, 23] [3, 7, 8, 9, 10, 22, 23] [6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
        exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 3, 5, 7, 8, 9, 10, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 16 [5, 6] [5] [6] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [17, 18, 19, 22, 23, 24] [3] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 25, 26, 27, 28] [11, 12, 26, 27, 28] [25] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 22, 23, 25] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 4 [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28] [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28] [3, 5, 6, 7, 8, 9, 10, 22, 23] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 22, 23, 25] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 6, 7, 8, 9, 10, 22, 23] [3, 7, 8, 9, 10, 22, 23] [5, 6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 5, 11, 12, 13, 14, 15, 16] [0, 2, 3, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 6, 17, 18, 19, 20, 21] [0, 3, 11, 12, 13, 14, 15, 16, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [17, 18, 19, 22, 23, 24] [3] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 25, 26, 27, 28] [11, 12, 26, 27, 28] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 22, 23, 25] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28] [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28] [3, 5, 6, 7, 8, 9, 10, 22, 23] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 22, 23, 25] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 4 [3, 5, 6, 7, 8, 9, 10, 22, 23] [3, 7, 8, 9, 10, 22, 23] [5, 6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24] [0, 2, 5, 6, 17, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [2, 3, 8, 9, 10, 17, 18, 19, 22, 23, 24] [6, 7, 11, 12, 13, 14, 15, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 6, 7, 11, 12, 13, 14, 15, 16] [0, 2, 3, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 0 [6, 7, 11, 12, 13, 14, 15, 16] [7, 11, 12, 13, 14, 15, 16] [6] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 4, 5, 6, 17, 18, 19, 20, 21] [0, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 9 [2, 3, 17, 18, 19, 22, 23, 24] [17, 18, 19, 22, 23, 24] [2, 3] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4] [6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 25, 26, 27, 28] [11, 12, 26, 27, 28] [3, 25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 22, 23, 25] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 17 [11, 12, 19] [11, 12] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 3, 5, 6, 7, 8, 9, 10, 22, 23, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 25, 26, 27, 28] [3, 11, 12, 21, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 20] [3, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 25, 26, 27, 28] [4, 21] [11, 12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 17, 19, 21] [3, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [11, 12, 25, 26, 27, 28] [11, 12, 26, 27, 28] [25] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 27, 28] [0, 3, 5, 6, 7, 8, 9, 10, 22, 23, 25] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 19, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 25, 26, 27, 28] [3, 11, 12, 21, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 19, 20] [3, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 25, 26, 27, 28] [4, 21] [11, 12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 19, 21] [3, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [11, 12, 25, 26, 27, 28] [25, 26, 27, 28] [11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 19, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 17, 18, 22, 23, 24] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 19] [0, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 22, 23, 24, 25, 26, 27, 28] (by decide)
    exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 28 [12, 22, 23] [12] [22, 23] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_31161.split hV 11 [0, 3, 4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [0, 3, 5, 6, 14, 15, 16, 19, 20, 21, 22, 23, 24] [4, 13, 17, 18, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 5, 6, 7, 11, 14, 15, 16, 19, 20, 21, 22, 23, 24] [2, 4, 12, 13, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 11 [4, 13, 17, 18, 25] [4] [13, 17, 18, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 11] [3, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 5, 6, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 16 [0, 5, 6, 22, 23] [22, 23] [0, 5, 6] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [3, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25] [3, 14, 15, 16, 17] [12, 13, 18, 19, 22, 23, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 14, 15, 16, 17] [2, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [12, 13, 18, 19, 22, 23, 25] [13, 22, 23] [12, 18, 19, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 13, 14, 15, 16, 22, 23] [3, 4, 12, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [12, 18, 19, 25] [19] [12, 18, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 19, 20, 21, 22, 23, 24] [2, 4, 12, 13, 14, 15, 16, 17, 18, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 4, 5, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 15 [0, 3, 5, 6, 22, 23] [22, 23] [0, 3, 5, 6] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 17 [11, 12, 19, 22, 23, 24] [11, 22, 23, 24] [12, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 11, 17, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 2, 5, 6, 16, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 14 [0, 2, 5, 6, 16, 22, 23] [22, 23] [0, 2, 5, 6, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 3, 5, 6, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 13, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 13 [0, 3, 5, 6, 15, 16, 22, 23] [22, 23] [0, 3, 5, 6, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [4, 17, 18, 19, 20, 21, 24, 25] [0, 2, 5, 6, 14, 15, 16, 22, 23] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 11, 22, 23] [4, 12, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 12 [0, 2, 5, 6, 14, 15, 16, 22, 23] [22, 23] [0, 2, 5, 6, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 4, 17] [11, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [11, 12, 18, 19, 22, 23, 24] [11, 22, 23, 24] [12, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 11, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 11 [13, 17, 18, 25] [13] [17, 18, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 13, 14, 15, 16] [3, 4, 12, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 11 [17, 18, 25] [17] [18, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 11, 17, 22, 23, 24] [2, 4, 12, 13, 14, 15, 16, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 3, 11, 12, 22, 23] [3, 22, 23] [1, 11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16] [3, 4, 22, 23, 24, 25, 26, 27] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 27 [1, 11, 12] [11] [1, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 17, 22, 23, 24] [4, 11, 18, 19, 20, 21, 25, 26, 27] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 3, 11, 12, 22, 23, 28] [3, 22, 23] [0, 11, 12, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16] [3, 4, 22, 23, 24, 25, 26] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 26 [0, 11, 12, 28] [11] [0, 12, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 17, 22, 23, 24] [4, 11, 18, 19, 20, 21, 25, 26] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 3, 11, 12, 22, 23, 27, 28] [3, 22, 23] [1, 11, 12, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 5, 6, 7, 11, 12, 13, 14, 15, 16] [3, 4, 22, 23, 24, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 25 [1, 11, 12, 27, 28] [11] [1, 12, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 3, 17, 22, 23, 24] [4, 11, 18, 19, 20, 21, 25] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [3, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25, 26, 27, 28] [11, 22, 23, 24] [12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 19, 20, 21, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 11 [18, 25] [18] [25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 11, 18] [2, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 9 [2, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [2, 3, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 20 [3, 11, 12, 22, 23, 24, 25, 26, 27, 28] [11, 22, 23, 24] [3, 12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 19, 20, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 8 [1, 3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [1, 3, 10, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 7 [2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [2, 3, 9, 10, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 7, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 11, 12, 21, 22, 23, 24, 25, 26, 27, 28] [11, 22, 23, 24] [4, 12, 21, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 19, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 6 [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11, 12, 13, 14, 15, 16] [1, 3, 8, 9, 10, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 6, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [12, 18, 25] [18] [12, 25] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 4, 18] [2, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [12, 18, 19] [12] [18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16] [0, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27, 28] [11, 22, 23, 24] [3, 12, 20, 21, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 17, 18, 22, 23, 24] [3, 4, 12, 13, 14, 15, 16, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 22 [0, 2, 5, 6, 17, 18, 24, 25] [17, 25] [0, 2, 5, 6, 18, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 18, 19, 20, 21] [3, 12, 13, 14, 15, 16, 17, 22, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 3 [0, 2, 5, 6, 17, 18, 23, 24, 25] [17, 25] [0, 2, 5, 6, 18, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 18, 19, 20, 21] [3, 12, 13, 14, 15, 16, 17, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 23 [2, 4, 5, 6, 17, 18] [17] [2, 4, 5, 6, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 17, 22, 23] [0, 2, 4, 5, 6, 7, 8, 9, 10, 18, 19, 20, 21, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 5 [2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11] [2, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 5, 11, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 0 [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] [11] [2, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 24] [0, 11, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 1 [12, 25] [12] [25] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 2 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_31161.split hV 17 [12, 19] [12] [19] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 18, 19, 22, 23, 24] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 3, 5, 6, 7, 8, 9, 10, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
          exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 18, 19, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 12, 20, 21, 25, 26, 27, 28] [3, 12, 21, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 17, 19, 20] [3, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 12, 21, 25, 26, 27, 28] [4, 21] [12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 17, 19, 21] [3, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 19 [12, 25, 26, 27, 28] [25, 26, 27, 28] [12] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 19, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 17, 22, 23, 24] [18, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 18, 19] [0, 3, 5, 6, 7, 8, 9, 10, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
        rcases PEqualNP.Outside.L_lib_31161.split hV 10 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 19] [0, 4, 5, 6, 7, 8, 9, 10, 18, 25, 26, 27, 28] (by decide)
        exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 17, 18, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 12, 20, 21, 25, 26, 27, 28] [3, 12, 21, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 19, 20] [3, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 12, 21, 25, 26, 27, 28] [4, 21] [12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 19, 21] [3, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [12, 25, 26, 27, 28] [25, 26, 27, 28] [12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 19, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 17, 18, 22, 23, 24] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 19] [0, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 22, 23, 24, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 17, 18, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 2 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_31161.split hV 17 [12, 19] [12] [19] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 18, 19, 22, 23, 24] [17] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17] [0, 3, 5, 6, 7, 8, 9, 10, 18, 19, 22, 23, 24, 25, 26, 27, 28] (by decide)
        exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 18, 19, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 12, 20, 21, 25, 26, 27, 28] [3, 12, 21, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 17, 19, 20] [3, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 12, 21, 25, 26, 27, 28] [4, 21] [12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 17, 19, 21] [3, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 19 [12, 25, 26, 27, 28] [25, 26, 27, 28] [12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 17, 19, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 17, 22, 23, 24] [18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 18, 19] [0, 3, 5, 6, 7, 8, 9, 10, 17, 22, 23, 24, 25, 26, 27, 28] (by decide)
      rcases PEqualNP.Outside.L_lib_31161.split hV 10 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 19] [0, 4, 5, 6, 7, 8, 9, 10, 18, 25, 26, 27, 28] (by decide)
      exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 17, 18, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 18 [3, 12, 20, 21, 25, 26, 27, 28] [3, 12, 21, 25, 26, 27, 28] [20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 19, 20] [3, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [4, 12, 21, 25, 26, 27, 28] [4, 21] [12, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 2, 4, 11, 19, 21] [3, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 19 [12, 25, 26, 27, 28] [25, 26, 27, 28] [12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24] [0, 2, 5, 6, 7, 8, 9, 10, 19, 25, 26, 27, 28] (by decide)
    rcases PEqualNP.Outside.L_lib_31161.split hV 10 [3, 17, 18, 19, 22, 23, 24] [3, 17, 18, 22, 23, 24] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 19] [0, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 22, 23, 24, 25, 26, 27, 28] (by decide)
    exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 3, 11, 17, 18, 20, 21, 22, 23, 24] [0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 28 [22, 23] [22] [23] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25, 26, 27, 28] [11, 12, 23, 24] [22, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24] [4, 22, 25, 26, 27, 28] (by decide)
    exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31161.split hV 21 [11, 12, 22, 23, 24, 25, 26, 27, 28] [11, 12] [22, 23, 24, 25, 26, 27, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [4, 23, 24, 25, 26, 27, 28] (by decide)
  exact PEqualNP.Outside.L_lib_31161.leaf hK hV 1 25 [0, 1, 3, 4, 11, 12, 13, 14, 15, 16] [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] (by decide)

end PEqualNP.Outside.L_lib_31161

theorem PEqualNP.Outside.L_lib_31161 : (let N : List (List ℕ) := [[1, 5], [2, 11], [3, 17], [4, 22], [0, 25], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [3, 13], [2, 14], [3, 15], [2, 16], [2, 3], [3, 18], [4, 19], [3, 20], [4, 21], [3, 4], [4, 23], [0, 24], [0, 4], [0, 26], [1, 27], [0, 28], [0, 1]]
∀ M : List (List ℕ), M.length = 29 →
  (∀ v : ℕ, v < 29 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 25 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_31161.main
