import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30731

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
theorem main : (let N : List (List ℕ) := [[3, 4], [0, 2], [0, 27], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8, 9], [1, 2, 9, 10], [1, 2, 10, 11], [1, 2, 11, 12], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14, 15], [1, 2, 15, 16], [1, 2, 16, 17], [1, 2, 17, 18], [1, 2, 18, 19], [1, 2, 19, 20], [1, 2, 20, 21], [1, 2, 21, 22], [1, 2, 22, 23], [1, 2, 23, 24], [1, 2, 24, 25], [1, 2, 25, 26], [1, 2, 26], [1, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 28 →
  (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_30731.ok_cons ((h 0 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 0 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 1 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 1 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 2 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 2 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 3 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 3 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 3 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 3 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 4 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 4 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 4 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 4 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 5 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 5 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 5 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 6 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 6 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 6 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 6 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 7 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 7 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 7 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 7 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 8 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 8 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 8 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 8 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 9 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 9 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 9 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 9 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 10 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 10 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 10 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 10 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 11 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 11 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 11 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 12 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 12 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 12 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 12 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 13 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 13 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 13 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 13 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 14 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 14 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 14 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 14 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 15 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 15 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 15 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 15 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 16 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 16 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 16 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 16 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 17 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 17 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 17 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 17 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 18 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 18 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 18 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 18 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 19 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 19 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 19 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 19 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 20 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 20 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 20 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 20 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 21 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 21 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 21 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 21 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 22 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 22 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 22 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 22 (by decide)).1 24 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 23 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 23 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 23 (by decide)).1 24 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 23 (by decide)).1 25 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 24 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 24 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 24 (by decide)).1 25 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 24 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 25 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 25 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 25 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 26 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 26 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 27 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_cons ((h 27 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30731.ok_nil M)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_30731.okV_nil M
  have hV := PEqualNP.Outside.L_lib_30731.okV_cons (PEqualNP.Outside.L_lib_30731.init (n := 28) (v := 0) (L := [3, 4]) (C := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30731.okV_cons (PEqualNP.Outside.L_lib_30731.init (n := 28) (v := 1) (L := [0, 2]) (C := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30731.okV_cons (PEqualNP.Outside.L_lib_30731.init (n := 28) (v := 2) (L := [0, 27]) (C := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30731.okV_cons (PEqualNP.Outside.L_lib_30731.init (n := 28) (v := 26) (L := [1, 2]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27]) (h 26 (by decide)).2.2 (h 26 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30731.okV_cons (PEqualNP.Outside.L_lib_30731.init (n := 28) (v := 27) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) (h 27 (by decide)).2.2 (h 27 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_30731.split hV 1 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27] [4, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30731.leaf hK hV 8 19 [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27] [0, 2, 4, 19] (by decide)
  exact PEqualNP.Outside.L_lib_30731.leaf hK hV 8 19 [0, 2, 3, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 27] [1, 4, 19, 21, 23, 25] (by decide)

end PEqualNP.Outside.L_lib_30731

theorem PEqualNP.Outside.L_lib_30731 : (let N : List (List ℕ) := [[3, 4], [0, 2], [0, 27], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8, 9], [1, 2, 9, 10], [1, 2, 10, 11], [1, 2, 11, 12], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14, 15], [1, 2, 15, 16], [1, 2, 16, 17], [1, 2, 17, 18], [1, 2, 18, 19], [1, 2, 19, 20], [1, 2, 20, 21], [1, 2, 21, 22], [1, 2, 22, 23], [1, 2, 23, 24], [1, 2, 24, 25], [1, 2, 25, 26], [1, 2, 26], [1, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 28 →
  (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_30731.main
