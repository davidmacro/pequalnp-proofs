import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30756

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
theorem main : (let N : List (List ℕ) := [[1, 9], [10, 11, 12, 13], [3, 14], [15, 16, 17], [18, 19, 20, 21, 32], [22, 23], [24, 25, 26, 27], [28, 29, 30], [0, 31], [1, 2], [2, 3, 11, 12, 13], [2, 3, 12, 13], [2, 3, 13], [2, 3], [3, 4], [4, 5, 16, 17], [4, 5, 17], [4, 5], [5, 6, 19, 20, 21, 32], [5, 6, 20, 21], [5, 6, 21], [5, 6], [6, 7, 23], [6, 7], [7, 8, 25, 26, 27], [7, 8, 26, 27], [7, 8, 27], [7, 8], [0, 8, 29, 30], [0, 8, 30], [0, 8], [0, 1], [5, 6, 20, 21]]
∀ M : List (List ℕ), M.length = 33 →
  (∀ v : ℕ, v < 33 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_30756.ok_cons ((h 0 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 0 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 1 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 1 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 1 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 1 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 2 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 2 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 3 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 3 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 3 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 4 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 4 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 4 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 4 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 4 (by decide)).1 32 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 5 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 5 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 6 (by decide)).1 24 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 6 (by decide)).1 25 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 6 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 6 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 7 (by decide)).1 28 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 7 (by decide)).1 29 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 7 (by decide)).1 30 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 8 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 8 (by decide)).1 31 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 9 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 9 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 10 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 10 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 10 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 10 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 10 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 11 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 11 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 11 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 12 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 12 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 12 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 13 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 13 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 14 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 14 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 15 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 15 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 15 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 15 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 16 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 16 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 16 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 17 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 17 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 18 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 18 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 18 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 18 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 18 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 18 (by decide)).1 32 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 19 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 19 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 19 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 19 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 20 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 20 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 20 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 21 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 21 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 22 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 22 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 22 (by decide)).1 23 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 23 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 23 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 24 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 24 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 24 (by decide)).1 25 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 24 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 24 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 25 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 25 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 25 (by decide)).1 26 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 25 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 26 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 26 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 26 (by decide)).1 27 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 27 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 27 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 28 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 28 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 28 (by decide)).1 29 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 28 (by decide)).1 30 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 29 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 29 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 29 (by decide)).1 30 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 30 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 30 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 31 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 31 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 32 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 32 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 32 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_cons ((h 32 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30756.ok_nil M)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_30756.okV_nil M
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 0) (L := [1, 9]) (C := [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 2) (L := [3, 14]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 5) (L := [22, 23]) (C := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 8) (L := [0, 31]) (C := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32]) (h 8 (by decide)).2.2 (h 8 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 9) (L := [1, 2]) (C := [0, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 13) (L := [2, 3]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 13 (by decide)).2.2 (h 13 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 14) (L := [3, 4]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 14 (by decide)).2.2 (h 14 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 17) (L := [4, 5]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 21) (L := [5, 6]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 23) (L := [6, 7]) (C := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (h 23 (by decide)).2.2 (h 23 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 27) (L := [7, 8]) (C := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32]) (h 27 (by decide)).2.2 (h 27 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 30) (L := [0, 8]) (C := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32]) (h 30 (by decide)).2.2 (h 30 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30756.okV_cons (PEqualNP.Outside.L_lib_30756.init (n := 33) (v := 31) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32]) (h 31 (by decide)).2.2 (h 31 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_30756.split hV 14 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 2, 5, 7, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30] [1, 6, 8, 13, 17, 27, 31, 32] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 3, 4, 6, 8, 13, 17, 27, 31, 32] [0, 2, 5, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 14 [1, 6, 8, 13, 17, 27, 31, 32] [13, 17, 27, 32] [1, 6, 8, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 3, 4, 6, 8, 12, 16, 20, 26, 31] [0, 2, 5, 7, 9, 13, 14, 17, 21, 23, 27, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 21 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 2, 4, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 32] [1, 3, 8, 13, 17, 23, 27, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 3, 5, 6, 8, 13, 17, 23, 27, 31] [0, 2, 4, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 21 [1, 3, 8, 13, 17, 23, 27, 31] [3, 13, 17] [1, 8, 23, 27, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 2, 6, 8, 12, 14, 27, 31] [3, 4, 13, 17, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 21 [1, 8, 23, 27, 31] [23, 27] [1, 8, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 3, 5, 6, 8, 13, 17, 22, 26, 31] [0, 2, 4, 7, 9, 14, 21, 23, 27, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 9 [0, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 3, 4, 5, 7, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32] [6, 8, 13, 14, 27, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 2, 6, 8, 13, 14, 27, 31] [0, 3, 4, 5, 7, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 9 [6, 8, 13, 14, 27, 31] [6, 13, 27] [8, 14, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [0, 3, 5, 6, 7, 9, 13, 17, 23, 27, 30] [1, 2, 4, 8, 12, 14, 21, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 30 [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32] [1, 2, 3, 5, 7, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29] [4, 6, 9, 14, 27, 31, 32] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [0, 4, 6, 8, 9, 14, 27, 31, 32] [1, 2, 3, 5, 7, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 30 [4, 6, 9, 14, 27, 31, 32] [4, 27, 32] [6, 9, 14, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 2, 6, 8, 13, 14, 26, 31] [4, 5, 7, 21, 23, 27, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 30 [6, 9, 14, 31] [6] [9, 14, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [6, 7, 27, 30] [1, 3, 4, 8, 13, 17, 21, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 30 [9, 14, 31] [31] [9, 14] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [0, 2, 4, 6, 8, 9, 14, 27, 32] [1, 3, 5, 7, 13, 17, 21, 23, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 0 [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [3, 4, 5, 7, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32] [2, 6, 8, 13, 14, 27, 31] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 2, 6, 8, 13, 14, 27, 31] [0, 3, 4, 5, 7, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 0 [2, 6, 8, 13, 14, 27, 31] [6, 8, 27, 31] [2, 13, 14] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [0, 6, 8, 27, 31] [2, 4, 5, 7, 9, 14, 21, 23, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 0 [2, 13, 14] [13] [2, 14] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 2, 6, 8, 12, 14, 27, 31] [0, 3, 5, 7, 13, 17, 21, 23, 30] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 23 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 1, 3, 5, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 31] [2, 4, 9, 14, 27, 30, 32] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [2, 4, 6, 7, 9, 14, 27, 30, 32] [0, 1, 3, 5, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 23 [2, 4, 9, 14, 27, 30, 32] [2, 32] [4, 9, 14, 27, 30] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [0, 4, 6, 8, 9, 14, 20, 27, 31] [2, 3, 5, 17, 21, 23, 32] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 23 [4, 9, 14, 27, 30] [4] [9, 14, 27, 30] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 2, 6, 8, 13, 14, 27, 31] [4, 5, 21, 23] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 23 [9, 14, 27, 30] [9, 27, 30] [14] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [0, 2, 4, 6, 7, 14, 26, 29, 32] [1, 3, 5, 8, 9, 13, 17, 21, 23, 27, 30, 31] (by decide)
  rcases PEqualNP.Outside.L_lib_30756.split hV 2 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] [0, 1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] [5, 17, 21, 23] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32] [3, 5, 14, 17, 21, 23] (by decide)
  exact PEqualNP.Outside.L_lib_30756.leaf hK hV 6 21 [1, 3, 4, 6, 8, 13, 16, 27, 31, 32] [0, 2, 5, 7, 9, 17, 21, 23, 30] (by decide)

end PEqualNP.Outside.L_lib_30756

theorem PEqualNP.Outside.L_lib_30756 : (let N : List (List ℕ) := [[1, 9], [10, 11, 12, 13], [3, 14], [15, 16, 17], [18, 19, 20, 21, 32], [22, 23], [24, 25, 26, 27], [28, 29, 30], [0, 31], [1, 2], [2, 3, 11, 12, 13], [2, 3, 12, 13], [2, 3, 13], [2, 3], [3, 4], [4, 5, 16, 17], [4, 5, 17], [4, 5], [5, 6, 19, 20, 21, 32], [5, 6, 20, 21], [5, 6, 21], [5, 6], [6, 7, 23], [6, 7], [7, 8, 25, 26, 27], [7, 8, 26, 27], [7, 8, 27], [7, 8], [0, 8, 29, 30], [0, 8, 30], [0, 8], [0, 1], [5, 6, 20, 21]]
∀ M : List (List ℕ), M.length = 33 →
  (∀ v : ℕ, v < 33 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_30756.main
