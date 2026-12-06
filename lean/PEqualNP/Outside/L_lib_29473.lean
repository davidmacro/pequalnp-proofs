import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29473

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
theorem main : (let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [6, 18], [7, 19], [8, 20], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_29473.ok_cons ((h 0 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 0 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 1 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 1 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 2 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 2 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 3 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 3 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 4 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 4 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 5 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 6 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 6 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 7 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 7 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 8 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 8 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 9 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 9 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 10 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 10 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 11 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 11 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 12 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 12 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 13 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 13 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 14 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 14 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 14 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 15 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 15 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 16 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 16 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 17 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 17 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 18 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 18 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 19 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 19 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 20 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 20 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 21 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 21 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 22 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 22 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 23 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_cons ((h 23 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_29473.ok_nil M))))))))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_29473.okV_nil M
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 0) (L := [11, 12]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 1) (L := [2, 13]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 2) (L := [14, 15]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 3) (L := [4, 16]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]) (h 3 (by decide)).2.2 (h 3 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 4) (L := [5, 17]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23]) (h 4 (by decide)).2.2 (h 4 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 5) (L := [6, 18]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 6) (L := [7, 19]) (C := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23]) (h 6 (by decide)).2.2 (h 6 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 7) (L := [8, 20]) (C := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]) (h 7 (by decide)).2.2 (h 7 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 8) (L := [9, 21]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23]) (h 8 (by decide)).2.2 (h 8 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 9) (L := [10, 22]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 10) (L := [0, 23]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (h 10 (by decide)).2.2 (h 10 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 12) (L := [1, 2]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (h 12 (by decide)).2.2 (h 12 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 13) (L := [2, 3]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (h 13 (by decide)).2.2 (h 13 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 15) (L := [3, 4]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23]) (h 15 (by decide)).2.2 (h 15 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 16) (L := [4, 5]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]) (h 16 (by decide)).2.2 (h 16 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 17) (L := [5, 6]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 18) (L := [6, 7]) (C := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23]) (h 18 (by decide)).2.2 (h 18 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 19) (L := [7, 8]) (C := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23]) (h 19 (by decide)).2.2 (h 19 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 20) (L := [8, 9]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]) (h 20 (by decide)).2.2 (h 20 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 21) (L := [9, 10]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 22) (L := [0, 10]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23]) (h 22 (by decide)).2.2 (h 22 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29473.okV_cons (PEqualNP.Outside.L_lib_29473.init (n := 24) (v := 23) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (h 23 (by decide)).2.2 (h 23 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [1, 3, 5, 7, 11, 13, 14, 16, 18, 20, 23] [0, 2, 4, 6, 8, 12, 15, 17, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 9, 11, 13, 14, 16, 18, 20, 23] [0, 2, 4, 6, 8, 10, 12, 15, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 2, 4, 6, 8, 12, 15, 17, 19, 21] [8] [0, 2, 4, 6, 12, 15, 17, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [8, 9] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 2, 4, 6, 12, 15, 17, 19, 21] [12, 15] [0, 2, 4, 6, 17, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 9, 12, 13, 15, 16, 18, 20] [0, 2, 4, 6, 8, 10, 11, 14, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 20 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [1, 3, 5, 7, 10, 11, 13, 14, 16, 18, 21, 23] [0, 2, 4, 6, 12, 15, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 10, 11, 13, 14, 16, 18, 20, 21, 23] [0, 2, 4, 6, 8, 9, 12, 15, 17, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 20 [0, 2, 4, 6, 12, 15, 17, 19, 22] [12, 15, 22] [0, 2, 4, 6, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 10, 12, 13, 15, 16, 18, 20, 22, 23] [0, 2, 4, 6, 8, 9, 11, 14, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23] [1, 3, 5, 7, 9, 11, 13, 14, 16, 18, 20, 23] [2, 4, 6, 8, 12, 15, 17, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 9, 11, 13, 14, 16, 18, 20, 22, 23] [0, 2, 4, 6, 8, 10, 12, 15, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 22 [2, 4, 6, 8, 12, 15, 17, 19, 21] [8, 21] [2, 4, 6, 12, 15, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 5, 6, 7, 12, 15, 16, 17, 18, 19, 20] [8, 9, 21, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 22 [2, 4, 6, 12, 15, 17, 19] [12, 15] [2, 4, 6, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 9, 12, 13, 15, 16, 18, 20, 22] [0, 2, 4, 6, 8, 10, 11, 14, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 12 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [0, 3, 5, 7, 9, 11, 13, 14, 16, 18, 20, 22] [4, 6, 8, 10, 15, 17, 19, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 7, 9, 11, 12, 13, 14, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 15, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 12 [4, 6, 8, 10, 15, 17, 19, 21, 23] [8, 10, 21, 23] [4, 6, 15, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 4, 5, 6, 7, 9, 15, 16, 17, 18, 19, 20, 22] [0, 8, 10, 12, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 12 [4, 6, 15, 17, 19] [15] [4, 6, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 7, 9, 12, 15, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] [0, 1, 3, 5, 10, 11, 12, 13, 14, 16, 18, 21, 23] [2, 4, 6, 9, 15, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 3, 5, 7, 10, 11, 12, 13, 14, 16, 18, 21, 23] [2, 4, 6, 8, 9, 15, 17, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 7 [2, 4, 6, 9, 15, 17, 19, 22] [2, 15] [4, 6, 9, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 5, 7, 15, 16, 18] [0, 4, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 7 [4, 6, 9, 17, 19, 22] [22] [4, 6, 9, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 10, 13, 16, 18, 22, 23] [0, 2, 4, 6, 8, 9, 12, 15, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 13 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [0, 1, 8, 10, 11, 12, 20, 21, 23] [4, 5, 6, 7, 9, 14, 15, 16, 17, 18, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 4, 5, 6, 7, 9, 15, 16, 17, 18, 19, 22] [0, 1, 8, 10, 11, 12, 13, 20, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 13 [4, 5, 6, 7, 9, 14, 15, 16, 17, 18, 19, 22] [4, 6, 14, 17, 19] [5, 7, 9, 15, 16, 18, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 7, 9, 12, 15, 16, 18, 20, 22] [1, 4, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 13 [5, 7, 9, 15, 16, 18, 22] [9, 22] [5, 7, 15, 16, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 5, 6, 7, 12, 15, 16, 17, 18, 19, 20] [1, 8, 9, 10, 13, 21, 22, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 13 [5, 7, 15, 16, 18] [15] [5, 7, 16, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22] [1, 4, 6, 8, 10, 13, 15, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 1 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [0, 8, 10, 11, 12, 20, 21, 23] [3, 4, 5, 6, 7, 9, 14, 15, 16, 17, 18, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 4, 5, 6, 7, 9, 15, 16, 17, 18, 19, 22] [0, 1, 8, 10, 11, 12, 20, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 1 [3, 4, 5, 6, 7, 9, 14, 15, 16, 17, 18, 19, 22] [4, 6, 14, 17, 19] [3, 5, 7, 9, 15, 16, 18, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 7, 9, 12, 15, 16, 18, 20, 22] [1, 4, 6, 8, 10, 14, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 1 [3, 5, 7, 9, 15, 16, 18, 22] [9, 22] [3, 5, 7, 15, 16, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 5, 6, 7, 12, 15, 16, 17, 18, 19, 20] [1, 8, 9, 10, 21, 22, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 1 [3, 5, 7, 15, 16, 18] [15] [3, 5, 7, 16, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22] [1, 4, 6, 8, 10, 15, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 23 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [2, 4, 6, 8, 10, 11, 13, 14, 15, 17, 19, 21] [3, 5, 7, 9, 12, 16, 18, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 3, 5, 7, 9, 12, 16, 18, 20, 22] [2, 4, 6, 8, 10, 11, 13, 14, 15, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 23 [3, 5, 7, 9, 12, 16, 18, 20, 22] [9, 22] [3, 5, 7, 12, 16, 18, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 5, 6, 7, 12, 15, 16, 17, 18, 19, 20] [8, 9, 10, 21, 22, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 23 [3, 5, 7, 12, 16, 18, 20] [12] [3, 5, 7, 16, 18, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 7, 9, 11, 15, 16, 18, 20, 22] [4, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 23 [3, 5, 7, 16, 18, 20] [20] [3, 5, 7, 16, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 19, 22] [8, 10, 20, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [3, 5, 7, 9, 13, 14, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 15, 17, 19, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 7, 9, 13, 14, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 15, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 0 [1, 2, 4, 6, 8, 10, 15, 17, 19, 21, 23] [8, 10, 21, 23] [1, 2, 4, 6, 15, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 4, 5, 6, 7, 9, 15, 16, 17, 18, 19, 20, 22] [0, 8, 10, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 0 [1, 2, 4, 6, 15, 17, 19] [15] [1, 2, 4, 6, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 7, 9, 15, 16, 18, 20, 22] [1, 2, 4, 6, 8, 10, 13, 14, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23] [0, 1, 2, 4, 6, 11, 12, 13, 14, 15, 17, 19, 22] [3, 5, 7, 10, 16, 18, 20, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 7, 9, 10, 16, 18, 20, 23] [0, 1, 2, 4, 6, 8, 11, 12, 13, 14, 15, 17, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 8 [3, 5, 7, 10, 16, 18, 20, 23] [7] [3, 5, 10, 16, 18, 20, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] [7, 8] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 8 [3, 5, 10, 16, 18, 20, 23] [20] [3, 5, 10, 16, 18, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 6, 7, 9, 10, 16, 17, 18, 19, 22, 23] [8, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 10 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [2, 4, 6, 8, 11, 13, 14, 15, 17, 19, 21] [1, 3, 5, 7, 9, 12, 16, 18, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 3, 5, 7, 9, 12, 16, 18, 20, 22] [2, 4, 6, 8, 10, 11, 13, 14, 15, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 10 [1, 3, 5, 7, 9, 12, 16, 18, 20, 22] [9, 22] [1, 3, 5, 7, 12, 16, 18, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 5, 6, 7, 12, 15, 16, 17, 18, 19, 20] [8, 9, 10, 21, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 10 [1, 3, 5, 7, 12, 16, 18, 20] [12] [1, 3, 5, 7, 16, 18, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 7, 9, 11, 15, 16, 18, 20, 22] [4, 6, 8, 10, 12, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 10 [1, 3, 5, 7, 16, 18, 20] [20] [1, 3, 5, 7, 16, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 19, 22] [8, 10, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23] [0, 1, 2, 4, 6, 8, 11, 12, 13, 14, 15, 17, 19, 22] [3, 5, 7, 16, 18, 20, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 7, 9, 10, 16, 18, 20, 23] [0, 1, 2, 4, 6, 8, 11, 12, 13, 14, 15, 17, 19, 21, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 21 [3, 5, 7, 16, 18, 20, 23] [20] [3, 5, 7, 16, 18, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 6, 7, 9, 10, 16, 17, 18, 19, 22, 23] [8, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 21 [3, 5, 7, 16, 18, 23] [23] [3, 5, 7, 16, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 9, 10, 16, 18, 20, 22] [0, 2, 4, 6, 8, 12, 15, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 18 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23] [0, 1, 3, 5, 10, 11, 12, 13, 14, 16, 21, 23] [2, 4, 8, 9, 15, 17, 19, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 3, 5, 10, 11, 12, 13, 14, 16, 18, 21, 23] [2, 4, 6, 8, 9, 15, 17, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 18 [2, 4, 8, 9, 15, 17, 19, 20, 22] [2, 15] [4, 8, 9, 17, 19, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 5, 15, 16, 18] [0, 4, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 8, 9, 17, 19, 20, 22] [22] [4, 8, 9, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 10, 13, 16, 18, 22, 23] [0, 2, 4, 6, 8, 9, 12, 15, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23] [0, 1, 10, 11, 12, 13, 14, 21, 23] [2, 5, 6, 7, 8, 9, 15, 17, 18, 19, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 3, 10, 11, 12, 13, 14, 21, 23] [2, 4, 6, 8, 9, 15, 17, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 3 [2, 5, 6, 7, 8, 9, 15, 17, 18, 19, 20, 22] [2, 9, 15, 20, 22] [5, 6, 7, 8, 17, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 9, 12, 15, 20, 22] [1, 5, 7, 8, 10, 13, 16, 18, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23] [0, 1, 3, 10, 11, 12, 13, 14, 16, 21, 23] [2, 4, 7, 8, 9, 15, 17, 19, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 3, 5, 10, 11, 12, 13, 14, 16, 21, 23] [2, 4, 6, 8, 9, 15, 17, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 5 [2, 4, 7, 8, 9, 15, 17, 19, 20, 22] [2, 15] [4, 7, 8, 9, 17, 19, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 5, 15, 16] [0, 4, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 5 [4, 7, 8, 9, 17, 19, 20, 22] [22] [4, 7, 8, 9, 17, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 10, 13, 16, 22, 23] [0, 2, 4, 6, 8, 9, 12, 15, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 16 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23] [0, 1, 3, 10, 11, 12, 13, 14, 21, 23] [2, 6, 7, 8, 9, 15, 17, 18, 19, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 3, 10, 11, 12, 13, 14, 16, 21, 23] [2, 4, 6, 8, 9, 15, 17, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 16 [2, 6, 7, 8, 9, 15, 17, 18, 19, 20, 22] [2, 15] [6, 7, 8, 9, 17, 18, 19, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 15, 16] [0, 4, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 16 [6, 7, 8, 9, 17, 18, 19, 20, 22] [22] [6, 7, 8, 9, 17, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 10, 13, 16, 22, 23] [0, 2, 4, 6, 8, 9, 12, 15, 17, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 19 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23] [0, 2, 3, 4, 6, 9, 11, 12, 14, 15, 17, 20, 22] [1, 5, 10, 13, 16, 18, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 6, 9, 11, 12, 14, 15, 17, 19, 20, 22] [1, 5, 7, 8, 10, 13, 16, 18, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 15 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23] [0, 2, 7, 8, 9, 11, 12, 14, 20, 22] [1, 5, 6, 10, 13, 16, 17, 18, 19, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 18, 19, 21, 23] [0, 2, 7, 8, 9, 11, 12, 14, 15, 20, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 15 [1, 5, 6, 10, 13, 16, 17, 18, 19, 21, 23] [1, 10, 13, 21, 23] [5, 6, 16, 17, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 19, 20, 22] [1, 2, 8, 10, 13, 15, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 4 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23] [0, 2, 3, 9, 11, 12, 14, 15, 20, 22] [1, 6, 7, 8, 10, 13, 16, 18, 19, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 9, 11, 12, 14, 15, 20, 22] [1, 5, 7, 8, 10, 13, 16, 18, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 4 [1, 6, 7, 8, 10, 13, 16, 18, 19, 21, 23] [1, 10, 13, 21, 23] [6, 7, 8, 16, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 4, 10, 13, 21, 23] [0, 2, 5, 6, 8, 9, 12, 15, 16, 17, 18, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 4 [6, 7, 8, 16, 18, 19] [7, 8] [6, 16, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 18, 19, 21, 23] [0, 2, 4, 7, 8, 9, 12, 15, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 2 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23] [0, 7, 8, 9, 11, 12, 20, 22] [1, 3, 4, 5, 6, 10, 13, 16, 17, 18, 19, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 18, 19, 21, 23] [0, 2, 7, 8, 9, 11, 12, 20, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 2 [1, 3, 4, 5, 6, 10, 13, 16, 17, 18, 19, 21, 23] [1, 10, 13, 21, 23] [3, 4, 5, 6, 16, 17, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 19, 20, 22] [1, 2, 8, 10, 13, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 17 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23] [0, 2, 3, 4, 9, 11, 12, 14, 15, 20, 22] [1, 7, 8, 10, 13, 16, 18, 19, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 9, 11, 12, 14, 15, 17, 20, 22] [1, 5, 7, 8, 10, 13, 16, 18, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 17 [1, 7, 8, 10, 13, 16, 18, 19, 21, 23] [7, 8] [1, 10, 13, 16, 18, 19, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 18, 19, 21, 23] [0, 2, 4, 7, 8, 9, 12, 15, 17, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 6 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23] [0, 2, 3, 4, 9, 11, 12, 14, 15, 17, 20, 22] [1, 5, 8, 10, 13, 16, 18, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 6, 9, 11, 12, 14, 15, 17, 20, 22] [1, 5, 7, 8, 10, 13, 16, 18, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 20 [0, 2, 4, 6, 17, 19] [0] [2, 4, 6, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 1, 3, 5, 7, 12, 16, 18, 20] [2, 4, 6, 8, 9, 15, 17, 19, 21, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 20 [2, 4, 6, 17, 19] [2] [4, 6, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 5, 7, 15, 16, 18, 20] [0, 4, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 2, 4, 6, 17, 19, 21] [2] [0, 4, 6, 17, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 5, 7, 9, 15, 16, 18, 20] [0, 4, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 4, 6, 17, 19, 21] [21] [0, 4, 6, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 6, 7, 16, 17, 18, 19, 20] [8, 9, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 22 [2, 4, 6, 17, 19] [2] [4, 6, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [2, 3, 5, 7, 9, 15, 16, 18, 20, 22] [0, 4, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 8 [3, 5, 10, 16, 18, 23] [23] [3, 5, 10, 16, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 7, 9, 10, 16, 18, 20, 22] [0, 2, 4, 6, 8, 12, 15, 17, 19, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 8, 9, 17, 19, 20] [19] [4, 8, 9, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 10, 13, 16, 18, 19, 21, 23] [0, 2, 4, 6, 7, 8, 9, 12, 15, 17, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 4 [6, 16, 18, 19] [6] [16, 18, 19] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_29473.split hV 12 [4, 6, 17, 19] [17] [4, 6, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 7, 9, 12, 16, 17, 18, 20, 22] [1, 2, 4, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 20 [4, 6, 17, 19] [17] [4, 6, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 7, 16, 17, 18, 20] [1, 2, 4, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 22 [4, 6, 17, 19] [17] [4, 6, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 7, 9, 16, 17, 18, 20, 22] [1, 2, 4, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 7 [4, 6, 9, 17, 19] [17] [4, 6, 9, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 7, 16, 17, 18] [1, 2, 4, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 4, 6, 17, 19] [17] [0, 4, 6, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 7, 9, 16, 17, 18, 20] [1, 2, 4, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 8, 9, 17, 20] [17] [4, 8, 9, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 16, 17, 18] [1, 2, 4, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 0 [1, 2, 4, 6, 17, 19] [17] [1, 2, 4, 6, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 7, 9, 16, 17, 18, 20, 22] [1, 2, 4, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 5 [4, 7, 8, 9, 17, 19, 20] [17] [4, 7, 8, 9, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 16, 17] [1, 2, 4, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 12 [4, 6, 19] [4] [6, 19] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_29473.split hV 15 [5, 6, 16, 17, 18, 19] [6, 17, 19] [5, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 5, 7, 9, 12, 16, 18, 20, 22] [1, 2, 6, 8, 10, 13, 15, 17, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 8, 9, 20] [8, 9] [4, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 17, 19, 20] [1, 2, 5, 8, 9, 10, 13, 15, 16, 18, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 20] [20] [4] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 9, 17, 19, 22] [1, 2, 5, 8, 10, 13, 15, 16, 18, 20, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 17 [1, 10, 13, 16, 18, 19, 21, 23] [1, 10, 13, 21, 23] [16, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 4, 10, 13, 17, 21, 23] [0, 2, 5, 7, 8, 9, 12, 15, 16, 18, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 17 [16, 18, 19] [19] [16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 7, 9, 12, 17, 19, 20, 22] [1, 2, 5, 6, 8, 10, 13, 15, 16, 18, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 22 [4, 6, 19] [6, 19] [4] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 16, 18] [6, 8, 9, 19, 21, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 19 [1, 5, 10, 13, 16, 18, 21, 23] [1, 10, 13, 21, 23] [5, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 4, 6, 10, 13, 17, 19, 21, 23] [0, 2, 5, 7, 8, 9, 12, 15, 16, 18, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 6 [1, 5, 8, 10, 13, 16, 18, 21, 23] [1, 10, 13, 21, 23] [5, 8, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 4, 6, 10, 13, 17, 21, 23] [0, 2, 5, 7, 8, 9, 12, 15, 16, 18, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 4, 6, 19] [6, 19] [0, 4] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 16, 18] [6, 8, 9, 19, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 13 [5, 7, 16, 18] [5, 7] [16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17, 18] [1, 5, 6, 7, 8, 10, 13, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 3 [5, 6, 7, 8, 17, 18, 19] [5, 6, 7, 19] [8, 17, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 6, 7, 9, 12, 15, 19, 20, 22] [1, 4, 8, 10, 13, 16, 17, 18, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 3 [8, 17, 18] [17] [8, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 6, 7, 9, 12, 15, 17, 19, 20, 22] [1, 4, 5, 8, 10, 13, 16, 18, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 2 [3, 4, 5, 6, 16, 17, 18, 19] [5, 6, 19] [3, 4, 16, 17, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17, 18] [1, 2, 5, 6, 8, 10, 13, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 2 [3, 4, 16, 17, 18] [17] [3, 4, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 5, 7, 9, 12, 16, 18, 20, 22] [1, 2, 6, 8, 10, 13, 17, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 0 [1, 2, 4, 6, 19] [6, 19] [1, 2, 4] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 7, 9, 16, 18, 20, 22] [0, 6, 8, 10, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 1 [3, 5, 7, 16, 18] [5, 7] [3, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17, 18] [1, 5, 6, 7, 8, 10, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 21 [3, 5, 7, 16, 18] [5, 7] [3, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17, 18] [5, 6, 7, 8, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 23 [3, 5, 7, 16, 18] [5, 7] [3, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17, 18] [5, 6, 7, 8, 10, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 15 [5, 16, 18] [5] [16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17, 18] [1, 2, 5, 6, 8, 10, 13, 15, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 10 [1, 3, 5, 7, 16, 18] [5, 7] [1, 3, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17, 18] [5, 6, 7, 8, 10, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 8 [3, 5, 10, 16, 18] [5] [3, 10, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17, 18] [5, 6, 8, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 5 [4, 7, 8, 9, 19, 20] [4] [7, 8, 9, 19, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5] [1, 2, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 3 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 4] [0] [4] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29473.split hV 13 [16, 18] [16] [18] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29473.split hV 16 [6, 7, 8, 9, 17, 18, 19, 20] [6, 7, 8, 9, 17, 19, 20] [18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 18] [1, 6, 7, 8, 9, 10, 13, 16, 17, 19, 20, 21, 23] (by decide)
            rcases PEqualNP.Outside.L_lib_29473.split hV 5 [7, 8, 9, 19, 20] [7, 9, 20] [8, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 7, 9, 17, 20, 22] [1, 2, 6, 8, 10, 13, 15, 16, 18, 19, 21, 23] (by decide)
            exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 9, 17, 20, 22] [1, 5, 8, 10, 13, 16, 19, 21, 23] (by decide)
          rcases PEqualNP.Outside.L_lib_29473.split hV 17 [16, 18] [16] [18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17] [1, 7, 8, 10, 13, 18, 21, 23] (by decide)
          exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 6, 7, 9, 12, 15, 16, 19, 20, 22] [1, 4, 8, 10, 13, 17, 18, 21, 23] (by decide)
        rcases PEqualNP.Outside.L_lib_29473.split hV 13 [16, 18] [16] [18] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29473.split hV 16 [6, 7, 8, 9, 17, 18, 19, 20] [6, 7, 8, 9, 17, 19, 20] [18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 18] [1, 6, 7, 8, 9, 10, 13, 16, 17, 19, 20, 21, 23] (by decide)
          rcases PEqualNP.Outside.L_lib_29473.split hV 5 [7, 8, 9, 19, 20] [7, 9, 20] [8, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 7, 9, 17, 20] [1, 2, 6, 8, 10, 13, 15, 16, 18, 19, 21, 23] (by decide)
          exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 9, 17, 20] [1, 5, 8, 10, 13, 16, 19, 21, 23] (by decide)
        rcases PEqualNP.Outside.L_lib_29473.split hV 17 [16, 18] [16] [18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17] [1, 7, 8, 10, 13, 18, 21, 23] (by decide)
        exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 6, 7, 9, 12, 15, 16, 19, 20, 22] [1, 4, 8, 10, 13, 17, 18, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 13 [16, 18] [16] [18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 7, 9, 12, 15, 18, 20, 22] [1, 5, 6, 8, 10, 13, 16, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 17 [16, 18] [16] [18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16, 17] [1, 7, 8, 10, 13, 18, 21, 23] (by decide)
      exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 6, 7, 9, 12, 15, 16, 19, 20, 22] [1, 4, 8, 10, 13, 17, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 12 [6, 19] [6] [19] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_29473.split hV 17 [1, 10, 13, 16, 18, 19, 21, 23] [1, 10, 13, 16, 21, 23] [18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 4, 10, 13, 16, 17, 21, 23] [0, 6, 8, 9, 12, 19, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 17 [18, 19] [19] [18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 6, 7, 9, 12, 16, 18, 20, 22] [1, 2, 4, 8, 10, 13, 15, 17, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 19 [1, 5, 10, 13, 16, 18, 21, 23] [1, 5, 10, 13, 16, 21, 23] [18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 19, 21, 23] [0, 2, 4, 7, 8, 9, 12, 15, 17, 18, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 6 [1, 5, 8, 10, 13, 16, 18, 21, 23] [1, 5, 10, 13, 16, 21, 23] [8, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 21, 23] [0, 2, 4, 7, 8, 9, 12, 15, 17, 18, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 7 [4, 6, 9, 19] [4] [6, 9, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 7, 16, 18] [0, 6, 8, 10, 12, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 7 [6, 9, 19] [6, 19] [9] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 6, 7, 16, 19] [1, 2, 4, 8, 9, 10, 13, 15, 17, 18, 20, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 13 [5, 7, 16, 18] [5, 16] [7, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 7, 9, 12, 15, 17, 18, 20, 22] [1, 5, 6, 8, 10, 13, 16, 19, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 13 [7, 18] [7] [18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 6, 16, 18, 19] [1, 7, 8, 10, 13, 21, 23] (by decide)
      rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 8, 9, 20] [4, 8, 20] [9] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 6, 7, 9, 12, 16, 19, 22] [1, 2, 4, 8, 10, 13, 15, 17, 18, 20, 21, 23] (by decide)
      exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 6, 7, 16, 19, 20] [1, 8, 9, 10, 13, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 6 [1, 5, 8, 10, 13, 16, 18, 21, 23] [1, 5, 10, 13, 16, 18, 21, 23] [8] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 18, 21, 23] [0, 8, 9, 12, 19, 22] (by decide)
    exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 7, 9, 12, 16, 18, 19, 20, 22] [1, 2, 4, 6, 8, 10, 13, 15, 17, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 4 [16, 18, 19] [16] [18, 19] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_29473.split hV 15 [5, 6, 16, 17, 18, 19] [5, 6, 17, 18, 19] [16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16] [1, 2, 5, 6, 8, 10, 13, 15, 17, 18, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 12 [4, 6, 17, 19] [6, 17, 19] [4] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16] [0, 6, 8, 10, 12, 17, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 17 [1, 10, 13, 16, 18, 19, 21, 23] [1, 10, 13, 21, 23] [16, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 4, 10, 13, 17, 21, 23] [0, 2, 5, 7, 8, 9, 12, 15, 16, 18, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 17 [16, 18, 19] [18] [16, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 7, 9, 12, 17, 18, 20, 22] [1, 2, 5, 6, 8, 10, 13, 15, 16, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 17 [16, 19] [19] [16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 7, 9, 12, 17, 19, 20, 22] [1, 2, 5, 6, 8, 10, 13, 15, 16, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 13 [5, 7, 16, 18] [5, 7, 18] [16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16] [1, 5, 7, 8, 10, 13, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 3 [5, 6, 7, 8, 17, 18, 19] [5, 6, 7, 17, 18, 19] [8] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 6, 7, 9, 12, 15, 17, 18, 19, 20, 22] [1, 4, 8, 10, 13, 16, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 22 [4, 6, 17, 19] [6, 17, 19] [4] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16] [6, 8, 9, 17, 19, 21, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 16 [6, 7, 8, 9, 17, 18, 19, 20] [6, 8, 17, 19] [7, 9, 18, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 7, 9, 18, 20, 22] [1, 2, 6, 8, 10, 13, 15, 16, 17, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 16 [7, 9, 18, 20] [9] [7, 18, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 17, 19, 20] [1, 2, 8, 9, 10, 13, 15, 16, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 16 [7, 18, 20] [20] [7, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 9, 17, 19, 22] [1, 2, 8, 10, 13, 15, 16, 20, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 5 [4, 7, 8, 9, 17, 19, 20] [4, 9, 17, 20] [7, 8, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 9, 17, 20, 22] [1, 2, 7, 8, 10, 13, 15, 16, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 5 [7, 8, 19] [8, 19] [7] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 9, 17, 20, 22] [1, 2, 5, 8, 10, 13, 15, 16, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 19 [1, 5, 10, 13, 16, 18, 21, 23] [1, 5, 10, 13, 21, 23] [16, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 4, 5, 6, 10, 13, 17, 19, 21, 23] [0, 2, 7, 8, 9, 12, 15, 16, 18, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 19 [16, 18] [18] [16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 17, 18, 19] [1, 2, 5, 7, 8, 10, 13, 15, 16, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 6 [1, 5, 8, 10, 13, 16, 18, 21, 23] [1, 5, 10, 13, 21, 23] [8, 16, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 4, 5, 6, 10, 13, 17, 21, 23] [0, 2, 7, 8, 9, 12, 15, 16, 18, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 6 [8, 16, 18] [18] [8, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 17, 18] [1, 2, 5, 7, 8, 10, 13, 15, 16, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 2 [3, 4, 5, 6, 16, 17, 18, 19] [5, 6, 17, 18, 19] [3, 4, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16] [1, 2, 5, 6, 8, 10, 13, 17, 18, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 1 [3, 5, 7, 16, 18] [5, 7, 18] [3, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16] [1, 5, 7, 8, 10, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 9 [0, 4, 6, 17, 19] [6, 17, 19] [0, 4] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 16] [6, 8, 9, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 8, 9, 17, 20] [8, 9] [4, 17, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 17, 19, 20] [1, 2, 5, 8, 9, 10, 13, 15, 16, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 17, 20] [20] [4, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 6, 7, 9, 17, 19, 22] [1, 2, 5, 8, 10, 13, 15, 16, 18, 20, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 16 [7, 18] [7] [18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 17, 18] [1, 2, 7, 8, 10, 13, 15, 16, 21, 23] (by decide)
    exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 6, 16, 18, 19] [1, 2, 4, 5, 7, 8, 10, 13, 15, 17, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 4 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_29473.split hV 19 [1, 5, 10, 13, 16, 18, 21, 23] [1, 5, 10, 13, 16, 21, 23] [18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 19, 21, 23] [0, 2, 4, 7, 8, 9, 12, 15, 18, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 6 [1, 5, 8, 10, 13, 16, 18, 21, 23] [1, 5, 10, 13, 16, 21, 23] [8, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 21, 23] [0, 2, 4, 7, 8, 9, 12, 15, 18, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 13 [5, 7, 16, 18] [5, 16] [7, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 7, 9, 12, 15, 18, 20, 22] [1, 5, 6, 8, 10, 13, 16, 19, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 13 [7, 18] [7] [18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 6, 16, 18, 19] [1, 7, 8, 10, 13, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 17 [1, 10, 13, 16, 18, 19, 21, 23] [1, 10, 13, 21, 23] [16, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 5, 6, 16, 18, 19] [1, 2, 4, 8, 10, 13, 15, 17, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 17 [16, 18, 19] [16, 19] [18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 4, 7, 9, 12, 15, 16, 17, 19, 20, 22] [1, 6, 8, 10, 13, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 18 [4, 8, 9, 17, 20] [4, 8, 17] [9, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 2, 3, 5, 6, 7, 9, 12, 15, 16, 19, 20, 22] [1, 4, 8, 10, 13, 17, 18, 21, 23] (by decide)
    rcases PEqualNP.Outside.L_lib_29473.split hV 18 [9, 20] [9] [20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 6, 7, 16, 17, 19, 20] [1, 8, 9, 10, 13, 18, 21, 23] (by decide)
    exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [3, 4, 5, 6, 7, 9, 16, 17, 19, 22] [1, 8, 10, 13, 18, 20, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 6 [1, 5, 8, 10, 13, 16, 18, 21, 23] [1, 5, 10, 13, 16, 18, 21, 23] [8] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [1, 3, 5, 6, 10, 13, 16, 18, 21, 23] [0, 2, 4, 8, 9, 12, 15, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 12 [4, 6, 17, 19] [6, 17] [4, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 6, 7, 9, 12, 16, 17, 18, 20, 22] [1, 2, 4, 8, 10, 13, 15, 19, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 12 [4, 19] [19] [4] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 5, 7, 9, 12, 16, 18, 19, 20, 22] [1, 2, 4, 6, 8, 10, 13, 15, 17, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_29473.split hV 15 [5, 6, 16, 17, 18, 19] [5, 6, 16, 17, 18] [19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 7, 9, 12, 19, 20, 22] [1, 2, 5, 6, 8, 10, 13, 15, 16, 17, 18, 21, 23] (by decide)
  exact PEqualNP.Outside.L_lib_29473.leaf hK hV 3 8 [0, 3, 4, 5, 7, 9, 12, 16, 18, 20, 22] [1, 2, 8, 10, 13, 15, 19, 21, 23] (by decide)

end PEqualNP.Outside.L_lib_29473

theorem PEqualNP.Outside.L_lib_29473 : (let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [6, 18], [7, 19], [8, 20], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_29473.main
