import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31090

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
theorem main : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [35, 36], [0, 36], [0, 1]]
∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_31090.ok_cons ((h 0 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 0 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 1 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 1 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 2 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 2 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 3 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 3 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 4 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 4 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 5 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 6 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 6 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 7 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 7 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 8 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 8 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 9 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 9 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 10 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 10 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 11 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 12 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 12 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 13 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 13 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 14 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 14 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 15 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 15 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 16 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 16 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 17 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 17 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 18 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 18 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 19 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 19 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 20 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 20 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 21 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 21 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 22 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 22 (by decide)).1 24 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 23 (by decide)).1 24 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 23 (by decide)).1 25 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 24 (by decide)).1 25 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 24 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 25 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 25 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 26 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 26 (by decide)).1 28 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 27 (by decide)).1 28 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 27 (by decide)).1 29 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 28 (by decide)).1 29 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 28 (by decide)).1 30 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 29 (by decide)).1 30 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 29 (by decide)).1 31 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 30 (by decide)).1 31 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 30 (by decide)).1 32 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 31 (by decide)).1 32 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 31 (by decide)).1 33 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 32 (by decide)).1 33 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 32 (by decide)).1 34 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 33 (by decide)).1 34 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 33 (by decide)).1 35 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 34 (by decide)).1 35 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 34 (by decide)).1 36 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 35 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 35 (by decide)).1 36 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 36 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_cons ((h 36 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_31090.ok_nil M))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_31090.okV_nil M
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 0) (L := [1, 2]) (C := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 1) (L := [2, 3]) (C := [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 2) (L := [3, 4]) (C := [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 3) (L := [4, 5]) (C := [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 3 (by decide)).2.2 (h 3 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 4) (L := [5, 6]) (C := [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 4 (by decide)).2.2 (h 4 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 5) (L := [6, 7]) (C := [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 6) (L := [7, 8]) (C := [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 6 (by decide)).2.2 (h 6 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 7) (L := [8, 9]) (C := [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 7 (by decide)).2.2 (h 7 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 8) (L := [9, 10]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 8 (by decide)).2.2 (h 8 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 9) (L := [10, 11]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 10) (L := [11, 12]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 10 (by decide)).2.2 (h 10 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 11) (L := [12, 13]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 11 (by decide)).2.2 (h 11 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 12) (L := [13, 14]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 12 (by decide)).2.2 (h 12 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 13) (L := [14, 15]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 13 (by decide)).2.2 (h 13 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 14) (L := [15, 16]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 14 (by decide)).2.2 (h 14 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 15) (L := [16, 17]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 15 (by decide)).2.2 (h 15 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 16) (L := [17, 18]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 16 (by decide)).2.2 (h 16 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 17) (L := [18, 19]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 18) (L := [19, 20]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 18 (by decide)).2.2 (h 18 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 19) (L := [20, 21]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 19 (by decide)).2.2 (h 19 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 20) (L := [21, 22]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 20 (by decide)).2.2 (h 20 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 21) (L := [22, 23]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 22) (L := [23, 24]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 22 (by decide)).2.2 (h 22 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 23) (L := [24, 25]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 23 (by decide)).2.2 (h 23 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 24) (L := [25, 26]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 24 (by decide)).2.2 (h 24 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 25) (L := [26, 27]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36]) (h 25 (by decide)).2.2 (h 25 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 26) (L := [27, 28]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36]) (h 26 (by decide)).2.2 (h 26 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 27) (L := [28, 29]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36]) (h 27 (by decide)).2.2 (h 27 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 28) (L := [29, 30]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36]) (h 28 (by decide)).2.2 (h 28 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 29) (L := [30, 31]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36]) (h 29 (by decide)).2.2 (h 29 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 30) (L := [31, 32]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36]) (h 30 (by decide)).2.2 (h 30 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 31) (L := [32, 33]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36]) (h 31 (by decide)).2.2 (h 31 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 32) (L := [33, 34]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36]) (h 32 (by decide)).2.2 (h 32 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 33) (L := [34, 35]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36]) (h 33 (by decide)).2.2 (h 33 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 34) (L := [35, 36]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]) (h 34 (by decide)).2.2 (h 34 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 35) (L := [0, 36]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]) (h 35 (by decide)).2.2 (h 35 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_31090.okV_cons (PEqualNP.Outside.L_lib_31090.init (n := 37) (v := 36) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) (h 36 (by decide)).2.2 (h 36 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_31090.split hV 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 0 [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [36] [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 36] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 1 [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0] [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 1 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 3 [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 2] [1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 3] [1, 5, 7, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 3 [1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 5 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 2, 4] [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 5] [1, 3, 7, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 5 [1, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 3, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 7 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 2, 4, 6] [1, 3, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 7] [1, 3, 5, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 7 [1, 3, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 3, 5, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 7, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 2, 4, 6, 8] [1, 3, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 9] [1, 3, 5, 7, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 9 [1, 3, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 3, 5, 7, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 7, 9, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 2, 4, 6, 8, 10] [1, 3, 5, 7, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 11] [1, 3, 5, 7, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 11 [1, 3, 5, 7, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [1, 3, 5, 7, 9, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 36 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 36 [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [5] [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 3, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 36 [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [7] [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 36 [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [9] [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 36 [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [11] [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 36 [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [13] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 12 [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 12, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 7, 9, 11, 13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 10 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 7, 9, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 8 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 2, 3, 4, 5, 6, 7] [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 2, 3, 4, 5, 6, 7, 8] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 8 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 7, 9, 10, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 6 [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 2, 3, 4, 5] [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 2, 3, 4, 5, 6] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 6 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 7, 8, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 2, 3] [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 2, 3, 4] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 4 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 5, 6, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 2 [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 2] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 2 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [1, 3, 4, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 34 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] [5] [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 3, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 34 [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] [7] [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 34 [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] [9] [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 34 [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] [11] [0, 1, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 34 [0, 1, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] [13] [0, 1, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 32 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] [5] [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 3, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 32 [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] [7] [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 32 [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] [9] [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 32 [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] [11] [0, 1, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 32 [0, 1, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] [13] [0, 1, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [13, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 30 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] [5] [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 3, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 30 [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] [7] [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 30 [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] [9] [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 30 [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] [11] [0, 1, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 30 [0, 1, 13, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] [13] [0, 1, 15, 17, 19, 21, 23, 25, 27, 29, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [13, 14, 16, 18, 20, 22, 24, 26, 28, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 28 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] [5] [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 3, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 28 [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] [7] [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 28 [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] [9] [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 28 [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] [11] [0, 1, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [11, 12, 14, 16, 18, 20, 22, 24, 26, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 28 [0, 1, 13, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] [13] [0, 1, 15, 17, 19, 21, 23, 25, 27, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [13, 14, 16, 18, 20, 22, 24, 26, 28] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24] [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 26 [0, 1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] [5] [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 3, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 26 [0, 1, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] [7] [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 26 [0, 1, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] [9] [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 7, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [9, 10, 12, 14, 16, 18, 20, 22, 24, 26] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 26 [0, 1, 11, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] [11] [0, 1, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [11, 12, 14, 16, 18, 20, 22, 24, 26] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 26 [0, 1, 13, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] [13] [0, 1, 15, 17, 19, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 11, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] [13, 14, 16, 18, 20, 22, 24, 26] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 35 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] [1, 3, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [1, 3, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 35] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 33 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] [14] [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [14, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 31 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] [14] [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [14, 15, 17, 19, 21, 23, 25, 27, 29, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 29 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28] [14] [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [14, 15, 17, 19, 21, 23, 25, 27, 29] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 29] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 27 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26] [14] [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [14, 15, 17, 19, 21, 23, 25, 27] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 27] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 25 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24] [14] [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36] [14, 15, 17, 19, 21, 23, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 13 [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [16, 17, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 15 [2, 4, 6, 8, 10, 12, 14, 18, 19, 20, 21, 22, 23, 24, 25] [2, 4, 6, 8, 10, 12, 14] [18, 19, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 33, 35] [2, 4, 6, 8, 10, 12, 14, 15] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 17 [2, 4, 6, 8, 10, 12, 14, 16, 20, 21, 22, 23, 24, 25] [2, 4, 6, 8, 10, 12, 14, 16] [20, 21, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 33, 35] [2, 4, 6, 8, 10, 12, 14, 16, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 19 [2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 23, 24, 25] [2, 4, 6, 8, 10, 12, 14, 16, 18] [22, 23, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 21, 22, 23, 24, 25, 27, 29, 31, 33, 35] [2, 4, 6, 8, 10, 12, 14, 16, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 21 [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 25] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20] [24, 25] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 23, 24, 25, 27, 29, 31, 33, 35] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_31090.split hV 23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 25] (by decide)
  exact PEqualNP.Outside.L_lib_31090.leaf hK hV 0 14 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 24, 25, 27, 29, 31, 33, 35] [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 23] (by decide)

end PEqualNP.Outside.L_lib_31090

theorem PEqualNP.Outside.L_lib_31090 : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [35, 36], [0, 36], [0, 1]]
∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_31090.main
