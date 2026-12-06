import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31298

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
theorem main : (let N : List (List ℕ) := [[1, 3], [2, 11], [0, 32], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [2, 28], [0, 29], [2, 30], [0, 31], [0, 2], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_31298.ok_cons ((h 0 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 0 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 1 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 1 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 2 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 2 (by decide)).1 32 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 3 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 3 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 4 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 4 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 5 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 6 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 6 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 7 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 7 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 8 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 8 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 9 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 9 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 10 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 10 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 11 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 12 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 12 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 13 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 13 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 14 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 14 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 15 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 15 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 16 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 16 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 17 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 17 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 18 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 18 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 19 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 19 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 20 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 20 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 21 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 21 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 22 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 22 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 23 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 23 (by decide)).1 24 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 24 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 24 (by decide)).1 25 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 25 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 25 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 26 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 26 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 27 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 27 (by decide)).1 28 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 28 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 28 (by decide)).1 29 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 29 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 29 (by decide)).1 30 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 30 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 30 (by decide)).1 31 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 31 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 31 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 32 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 32 (by decide)).1 33 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 33 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 33 (by decide)).1 34 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 34 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 34 (by decide)).1 35 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 35 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 35 (by decide)).1 36 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 36 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 36 (by decide)).1 37 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 37 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 37 (by decide)).1 38 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 38 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_cons ((h 38 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31298.ok_nil M))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_31298.okV_nil M
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 0) (L := [1, 3]) (C := [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 1) (L := [2, 11]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 2) (L := [0, 32]) (C := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 3) (L := [1, 4]) (C := [0, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 3 (by decide)).2.2 (h 3 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 4) (L := [2, 5]) (C := [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 4 (by decide)).2.2 (h 4 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 5) (L := [1, 6]) (C := [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 6) (L := [2, 7]) (C := [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 6 (by decide)).2.2 (h 6 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 7) (L := [1, 8]) (C := [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 7 (by decide)).2.2 (h 7 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 8) (L := [2, 9]) (C := [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 8 (by decide)).2.2 (h 8 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 9) (L := [1, 10]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 10) (L := [1, 2]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 10 (by decide)).2.2 (h 10 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 11) (L := [2, 12]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 11 (by decide)).2.2 (h 11 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 12) (L := [0, 13]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 12 (by decide)).2.2 (h 12 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 13) (L := [2, 14]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 13 (by decide)).2.2 (h 13 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 14) (L := [0, 15]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 14 (by decide)).2.2 (h 14 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 15) (L := [2, 16]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 15 (by decide)).2.2 (h 15 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 16) (L := [0, 17]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 16 (by decide)).2.2 (h 16 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 17) (L := [2, 18]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 18) (L := [0, 19]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 18 (by decide)).2.2 (h 18 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 19) (L := [2, 20]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 19 (by decide)).2.2 (h 19 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 20) (L := [0, 21]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 20 (by decide)).2.2 (h 20 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 21) (L := [2, 22]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 22) (L := [0, 23]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 22 (by decide)).2.2 (h 22 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 23) (L := [2, 24]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 23 (by decide)).2.2 (h 23 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 24) (L := [0, 25]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 24 (by decide)).2.2 (h 24 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 25) (L := [2, 26]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 25 (by decide)).2.2 (h 25 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 26) (L := [0, 27]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 26 (by decide)).2.2 (h 26 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 27) (L := [2, 28]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 27 (by decide)).2.2 (h 27 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 28) (L := [0, 29]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38]) (h 28 (by decide)).2.2 (h 28 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 29) (L := [2, 30]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38]) (h 29 (by decide)).2.2 (h 29 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 30) (L := [0, 31]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38]) (h 30 (by decide)).2.2 (h 30 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 31) (L := [0, 2]) (C := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38]) (h 31 (by decide)).2.2 (h 31 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 32) (L := [0, 33]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38]) (h 32 (by decide)).2.2 (h 32 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 33) (L := [1, 34]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38]) (h 33 (by decide)).2.2 (h 33 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 34) (L := [0, 35]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38]) (h 34 (by decide)).2.2 (h 34 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 35) (L := [1, 36]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38]) (h 35 (by decide)).2.2 (h 35 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 36) (L := [0, 37]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38]) (h 36 (by decide)).2.2 (h 36 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 37) (L := [1, 38]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 37 (by decide)).2.2 (h 37 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31298.okV_cons (PEqualNP.Outside.L_lib_31298.init (n := 39) (v := 38) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]) (h 38 (by decide)).2.2 (h 38 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_31298.split hV 38 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37] [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37] [11, 12, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 1, 11, 12, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 38 [11, 12, 18, 19, 20] [18, 19, 20] [11, 12] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 12, 13, 14, 15, 16] [2, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 1 [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [12, 13, 19, 32, 33, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 11, 12, 13, 19, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 1 [12, 13, 19, 32, 33, 34, 35, 36, 37, 38] [19] [12, 13, 32, 33, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 9, 10, 11, 12, 13, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 1 [12, 13, 32, 33, 34, 35, 36, 37, 38] [32, 33, 34, 35, 36, 37, 38] [12, 13] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 9, 10, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 37 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 12, 13, 14, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37] [0, 1, 12, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 37 [0, 12, 13, 14, 18, 19, 20] [13, 14, 18, 19, 20] [0, 12] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 12] [2, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 10 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [19, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [1, 2, 19, 32, 33] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 36 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [1, 12, 13, 14, 18, 19, 20, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 12, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 36 [1, 12, 13, 14, 18, 19, 20, 38] [13, 14, 18, 19, 20] [1, 12, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 12] [2, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 8 [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [1, 10, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 32, 33] [0, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 9 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [2, 19, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [1, 2, 19, 32, 33] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 31 [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38] [3, 4, 8, 9, 10] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 31 [3, 4, 8, 9, 10] [10] [3, 4, 8, 9] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 35 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [0, 12, 13, 14, 18, 19, 20, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [0, 1, 12, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 35 [0, 12, 13, 14, 18, 19, 20, 37, 38] [13, 14, 18, 19, 20] [0, 12, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 12] [2, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 7 [0, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [2, 9, 10, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 32, 33] [0, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 30 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38] [2, 3, 4, 8, 9, 10] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 30 [2, 3, 4, 8, 9, 10] [10] [2, 3, 4, 8, 9] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 34 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] [1, 12, 13, 14, 18, 19, 20, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [0, 1, 12, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 34 [1, 12, 13, 14, 18, 19, 20, 36, 37, 38] [13, 14, 18, 19, 20] [1, 12, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 12] [2, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 6 [0, 1, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [1, 8, 9, 10, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 32, 33] [0, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 29 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 8, 9, 10, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 29 [0, 3, 4, 8, 9, 10, 31] [10] [0, 3, 4, 8, 9, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 33 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 12, 13, 14, 18, 19, 20, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] [0, 1, 12, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 33 [0, 12, 13, 14, 18, 19, 20, 35, 36, 37, 38] [13, 14, 18, 19, 20] [0, 12, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 12] [2, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 5 [0, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [2, 7, 8, 9, 10, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 32, 33] [0, 3, 4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 28 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38] [2, 3, 4, 8, 9, 10, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 28 [2, 3, 4, 8, 9, 10, 30, 31] [10] [2, 3, 4, 8, 9, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [1, 12, 13, 14, 18, 19, 20, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 1, 12, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 32 [1, 12, 13, 14, 18, 19, 20, 34, 35, 36, 37, 38] [13, 14, 18, 19, 20] [1, 12, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 12] [2, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 2 [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38] [3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [1, 12, 13, 14, 18, 19, 20, 33, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [0, 1, 12, 13, 14, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 2 [1, 12, 13, 14, 18, 19, 20, 33, 34, 35, 36, 37, 38] [13, 14, 18, 19, 20] [1, 12, 33, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 12] [2, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 4 [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [1, 6, 7, 8, 9, 10, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 32, 33] [0, 3, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 4 [1, 6, 7, 8, 9, 10, 32, 33] [32] [1, 6, 7, 8, 9, 10, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 12, 13, 33, 34, 35, 36, 37, 38] [0, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 3 [0, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [2, 5, 6, 7, 8, 9, 10, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 32, 33] [0, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 3 [2, 5, 6, 7, 8, 9, 10, 32, 33] [32] [2, 5, 6, 7, 8, 9, 10, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 12, 13, 33, 34, 35, 36, 37, 38] [0, 3, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 27 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 8, 9, 10, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 27 [0, 3, 4, 8, 9, 10, 29, 30, 31] [10] [0, 3, 4, 8, 9, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 0 [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] [2, 4, 5, 6, 7, 8, 9, 10, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 32, 33] [0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 0 [2, 4, 5, 6, 7, 8, 9, 10, 32, 33] [32] [2, 4, 5, 6, 7, 8, 9, 10, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 2, 9, 10, 12, 13, 33, 34, 35, 36, 37, 38] [0, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 26 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 35, 36, 37, 38] [2, 4, 5, 6, 7, 8, 9, 10, 28, 29, 30, 31, 32, 33, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 26 [2, 4, 5, 6, 7, 8, 9, 10, 28, 29, 30, 31, 32, 33, 34] [5, 6, 7, 32, 33, 34] [2, 4, 8, 9, 10, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 26 [2, 4, 8, 9, 10, 28, 29, 30, 31] [10] [2, 4, 8, 9, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 25 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 35, 36, 37, 38] [0, 4, 5, 6, 7, 8, 9, 10, 27, 28, 29, 30, 31, 32, 33, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 25 [0, 4, 5, 6, 7, 8, 9, 10, 27, 28, 29, 30, 31, 32, 33, 34] [5, 6, 7, 32, 33, 34] [0, 4, 8, 9, 10, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 25 [0, 4, 8, 9, 10, 27, 28, 29, 30, 31] [10] [0, 4, 8, 9, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 35, 36, 37, 38] [2, 4, 5, 6, 7, 8, 9, 10, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 24 [2, 4, 5, 6, 7, 8, 9, 10, 26, 27, 28, 29, 30, 31, 32, 33, 34] [5, 6, 7, 32, 33, 34] [2, 4, 8, 9, 10, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 24 [2, 4, 8, 9, 10, 26, 27, 28, 29, 30, 31] [10] [2, 4, 8, 9, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 23 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 36, 37, 38] [0, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 23 [0, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [5, 6, 7, 32, 33, 34] [0, 4, 8, 9, 10, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 23 [0, 4, 8, 9, 10, 25, 26, 27, 28, 29, 30, 31] [10] [0, 4, 8, 9, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 35, 36, 37, 38] [2, 4, 5, 6, 7, 8, 9, 10, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 22 [2, 4, 5, 6, 7, 8, 9, 10, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [5, 6, 7, 32, 33, 34] [2, 4, 8, 9, 10, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 22 [2, 4, 8, 9, 10, 24, 25, 26, 27, 28, 29, 30, 31] [10] [2, 4, 8, 9, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 21 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 35, 36, 37, 38] [0, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 21 [0, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [5, 6, 7, 32, 33, 34] [0, 4, 8, 9, 10, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 21 [0, 4, 8, 9, 10, 23, 24, 25, 26, 27, 28, 29, 30, 31] [10] [0, 4, 8, 9, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 20 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 35, 36, 37, 38] [2, 4, 5, 6, 7, 8, 9, 10, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 20 [2, 4, 5, 6, 7, 8, 9, 10, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [5, 6, 7, 32, 33, 34] [2, 4, 8, 9, 10, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 20 [2, 4, 8, 9, 10, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [10] [2, 4, 8, 9, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 18 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 32, 33, 34, 35, 36, 37, 38] [2, 3, 4, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 19 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 35, 36, 37, 38] [0, 4, 5, 6, 7, 8, 9, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34] [1, 3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 19 [0, 4, 5, 6, 7, 8, 9, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [5, 6, 7, 32, 33, 34] [0, 4, 8, 9, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 4, 9, 10] [1, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 19 [0, 4, 8, 9, 10, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [10] [0, 4, 8, 9, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9] [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33, 34, 35, 36, 37, 38] [0, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35, 36, 37, 38] [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 38 [11, 12] [11] [12] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 9, 10, 11, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 12, 13, 14, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 11 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [13, 19, 32, 33, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 12, 13, 19, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 11 [13, 19, 32, 33, 34, 35, 36, 37, 38] [19] [13, 32, 33, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 9, 10, 12, 13, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 11, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 11 [13, 32, 33, 34, 35, 36, 37, 38] [32, 33, 34, 35, 36, 37, 38] [13] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 9, 10, 11, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 12 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 8, 9, 10, 11, 32, 33, 34, 35, 36, 37, 38] [2, 3, 4, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 5, 6, 7, 8, 9, 10, 11, 12, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 12 [2, 3, 4, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 3, 4, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [14] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 13, 14] [2, 3, 4, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 13 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [12, 15, 19, 32, 33, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 12, 14, 15, 19, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 13 [12, 15, 19, 32, 33, 34, 35, 36, 37, 38] [12, 32, 33, 34, 35, 36, 37, 38] [15, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 9, 10, 11, 12, 13, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 13 [15, 19] [19] [15] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 9, 10, 12, 14, 15, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 11, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 14 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 32, 33, 34, 35, 36, 37, 38] [2, 3, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 14 [2, 3, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 3, 4, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [16] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 13, 15, 16] [2, 3, 4, 12, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 15 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [12, 14, 17, 19, 32, 33, 34, 35, 36, 37, 38] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 12, 14, 16, 17, 19, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 15 [12, 14, 17, 19, 32, 33, 34, 35, 36, 37, 38] [12, 14, 32, 33, 34, 35, 36, 37, 38] [17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35, 36, 37, 38] [0, 2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 15 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 9, 10, 12, 14, 16, 17, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 11, 13, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 16 [2, 3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 9, 10, 11, 13, 15, 17, 18] [2, 3, 4, 12, 14, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 17 [0, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [0, 3, 4, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 3, 4, 5, 9, 10, 11, 13, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 12, 14, 16, 18, 19, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 18 [2, 3, 4, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [2, 3, 4, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 3, 4, 9, 10, 12, 14, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] [0, 1, 11, 13, 15, 17, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 19 [0, 4, 8, 9, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [0, 4, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [8, 9, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [2, 9, 10, 12, 14, 16, 18, 20, 21, 32, 33, 34, 35, 36, 37, 38] [0, 1, 3, 4, 5, 6, 7, 11, 13, 15, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 31 [3, 4, 8, 9] [3] [4, 8, 9] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 4, 5, 6, 7, 8, 9, 10, 32, 33, 34, 35, 36, 37, 38] [1, 3, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 31 [4, 8, 9] [8, 9] [4] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] [0, 2, 3, 4, 19, 32, 33, 34, 35, 36, 37, 38] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 3 [2, 5, 6, 7, 8, 9, 10, 33] [2, 6, 7, 8, 9, 10, 33] [5] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 6, 7, 8, 9, 10, 32, 33, 34, 35, 36, 37, 38] [1, 4, 5, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 4 [1, 6, 7, 8, 9, 10, 33] [1, 7, 8, 9, 10, 33] [6] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33] [0, 2, 3, 5, 6, 19, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 5 [2, 7, 8, 9, 10, 32, 33] [2, 8, 9, 10, 32, 33] [7] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 5, 8, 9, 10, 32, 33, 34, 35, 36, 37, 38] [1, 4, 6, 7, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 6 [1, 8, 9, 10, 32, 33] [1, 9, 10, 32, 33] [8] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [1, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] [0, 2, 3, 5, 7, 8, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_31298.split hV 8 [1, 10, 32, 33] [1] [10, 32, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 2, 3, 5, 7, 9, 10, 32, 33, 34, 35, 36, 37, 38] [1, 4, 6, 8, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide)
  exact PEqualNP.Outside.L_lib_31298.leaf hK hV 9 19 [0, 1, 2, 9, 11] [4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide)

end PEqualNP.Outside.L_lib_31298

theorem PEqualNP.Outside.L_lib_31298 : (let N : List (List ℕ) := [[1, 3], [2, 11], [0, 32], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [2, 28], [0, 29], [2, 30], [0, 31], [0, 2], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_31298.main
