import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30785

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
theorem main : (let N : List (List ℕ) := [[1, 7], [2, 8], [3, 10], [4, 15], [5, 16], [6, 17], [0, 18], [1, 2], [2, 9, 21], [2, 3], [3, 11], [4, 12], [3, 13], [4, 14], [3, 4], [4, 5], [5, 6], [0, 6], [0, 19], [1, 20], [0, 1], [2, 3]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_30785.ok_cons ((h 0 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 0 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 1 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 1 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 2 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 2 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 3 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 3 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 4 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 4 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 5 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 6 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 6 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 7 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 7 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 8 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 8 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 8 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 9 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 9 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 10 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 10 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 11 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 12 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 12 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 13 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 13 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 14 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 14 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 15 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 15 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 16 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 16 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 17 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 17 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 18 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 18 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 19 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 19 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 20 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 20 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 21 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_cons ((h 21 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30785.ok_nil M)))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_30785.okV_nil M
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 0) (L := [1, 7]) (C := [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 1) (L := [2, 8]) (C := [0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 2) (L := [3, 10]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 3) (L := [4, 15]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21]) (h 3 (by decide)).2.2 (h 3 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 4) (L := [5, 16]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]) (h 4 (by decide)).2.2 (h 4 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 5) (L := [6, 17]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 6) (L := [0, 18]) (C := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21]) (h 6 (by decide)).2.2 (h 6 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 7) (L := [1, 2]) (C := [0, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 7 (by decide)).2.2 (h 7 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 9) (L := [2, 3]) (C := [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 10) (L := [3, 11]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 10 (by decide)).2.2 (h 10 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 11) (L := [4, 12]) (C := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 11 (by decide)).2.2 (h 11 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 12) (L := [3, 13]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21]) (h 12 (by decide)).2.2 (h 12 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 13) (L := [4, 14]) (C := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21]) (h 13 (by decide)).2.2 (h 13 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 14) (L := [3, 4]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21]) (h 14 (by decide)).2.2 (h 14 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 15) (L := [4, 5]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21]) (h 15 (by decide)).2.2 (h 15 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 16) (L := [5, 6]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]) (h 16 (by decide)).2.2 (h 16 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 17) (L := [0, 6]) (C := [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 18) (L := [0, 19]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21]) (h 18 (by decide)).2.2 (h 18 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 19) (L := [1, 20]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21]) (h 19 (by decide)).2.2 (h 19 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 20) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21]) (h 20 (by decide)).2.2 (h 20 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30785.okV_cons (PEqualNP.Outside.L_lib_30785.init (n := 22) (v := 21) (L := [2, 3]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_30785.split hV 20 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] [2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19] [3, 5, 8, 15, 17, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 5, 8, 15, 17, 21] [2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 20 [3, 5, 8, 15, 17, 21] [21] [3, 5, 8, 15, 17] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 5, 7, 8, 9, 15, 17] [2, 4, 6, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 9 [0, 1, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [1, 4, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20] [0, 5, 7, 15, 17, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 7, 15, 17] [1, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] [2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18] [0, 3, 5, 8, 15, 17, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 5, 8, 15, 17, 21] [2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 5, 8, 15, 17, 21] [21] [0, 3, 5, 8, 15, 17] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 5, 7, 8, 9, 15, 17] [2, 4, 6, 10, 11, 12, 13, 14, 16, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [1, 4, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20] [0, 5, 7, 9, 15, 17] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 7, 15, 17] [1, 4, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 7 [0, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 3, 5, 8, 9, 12, 13, 14, 15, 17, 20, 21] [4, 6, 10, 11, 16, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 7, 8, 9, 12, 13, 14, 15, 17, 20, 21] [1, 2, 4, 6, 10, 11, 16, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 17 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] [1, 2, 3, 5, 8, 9, 12, 13, 14, 15, 21] [4, 7, 10, 11, 16, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 2, 3, 5, 8, 9, 12, 13, 14, 15, 17, 21] [0, 4, 6, 7, 10, 11, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 7, 10, 11, 16, 18, 19, 20] [20] [4, 7, 10, 11, 16, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 8, 15, 17, 20, 21] [1, 2, 4, 6, 10, 11, 12, 13, 14, 16, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [3, 5, 8, 9, 12, 13, 14, 15, 17, 20, 21] [2, 4, 6, 10, 11, 16, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 8, 9, 12, 13, 14, 15, 17, 20, 21] [1, 2, 4, 6, 10, 11, 16, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 1 [0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [4, 6, 10, 11, 12, 13, 14, 16, 18, 19, 20] [0, 3, 5, 7, 9, 15, 17, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 7, 15, 17] [1, 4, 6, 10, 11, 12, 13, 14, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] [1, 2, 8, 9, 12, 13, 14, 21] [0, 5, 6, 7, 10, 11, 16, 17, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 2, 3, 8, 9, 12, 13, 14, 21] [0, 4, 6, 7, 10, 11, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 7, 10, 11, 16, 17, 18, 19, 20] [7] [0, 5, 6, 10, 11, 16, 17, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 7, 8, 21] [0, 2, 4, 6, 10, 11, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 10, 11, 16, 17, 18, 19, 20] [10, 11] [0, 5, 6, 16, 17, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 10, 11, 12] [0, 1, 5, 7, 8, 9, 15, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] [1, 2, 3, 8, 9, 12, 13, 14, 15, 21] [0, 4, 7, 10, 11, 16, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 2, 3, 5, 8, 9, 12, 13, 14, 15, 21] [0, 4, 6, 7, 10, 11, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 7, 10, 11, 16, 18, 19, 20] [7] [0, 4, 10, 11, 16, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 7, 8, 15, 21] [0, 2, 4, 6, 10, 11, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] [1, 2, 3, 8, 9, 12, 13, 14, 21] [0, 6, 7, 10, 11, 16, 17, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 2, 3, 8, 9, 12, 13, 14, 15, 21] [0, 4, 6, 7, 10, 11, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 7, 10, 11, 16, 17, 18, 19, 20] [7] [0, 6, 10, 11, 16, 17, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 7, 8, 15, 21] [0, 2, 4, 6, 10, 11, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21] [2, 3, 4, 6, 10, 11, 12, 13, 14, 16] [1, 5, 7, 8, 9, 15, 17, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 6, 10, 11, 12, 13, 14, 16, 18] [0, 1, 5, 7, 8, 9, 15, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] [2, 3, 4, 10, 11, 12, 13, 14, 16] [1, 5, 7, 8, 9, 15, 17, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 6, 10, 11, 12, 13, 14, 16] [0, 1, 5, 7, 8, 9, 15, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 16 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] [2, 3, 4, 10, 11, 12, 13, 14] [0, 1, 7, 8, 9, 15, 17, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 10, 11, 12, 13, 14, 16] [0, 1, 5, 7, 8, 9, 15, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 4 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] [2, 3, 10, 11, 12, 13, 14] [0, 1, 6, 7, 8, 9, 15, 17, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 10, 11, 12, 13, 14] [0, 1, 5, 7, 8, 9, 15, 17, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 20 [3, 5, 8, 15, 17] [8] [3, 5, 15, 17] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 5, 7, 9, 15, 17, 21] [2, 4, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 5, 8, 15, 17] [8] [0, 3, 5, 15, 17] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 5, 7, 9, 15, 17, 21] [2, 4, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 7, 10, 11, 16, 18, 19] [7] [4, 10, 11, 16, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 7, 8, 15, 17, 21] [0, 2, 4, 6, 10, 11, 16, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 20 [3, 5, 15, 17] [3] [5, 15, 17] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19, 20] [20] [0, 5, 6, 16, 17, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 20] [1, 2, 4, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 10, 11, 16, 18, 19, 20] [20] [0, 4, 10, 11, 16, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 15, 20] [1, 2, 4, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19, 20] [20] [0, 6, 10, 11, 16, 17, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 15, 20] [1, 2, 4, 6, 8, 10, 11, 12, 13, 14, 16, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 7, 8, 9, 15, 17, 20, 21] [20] [1, 5, 7, 8, 9, 15, 17, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 6, 16, 18, 20] [0, 1, 5, 7, 8, 9, 15, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 4, 6, 10, 11, 16, 18, 19] [19] [2, 4, 6, 10, 11, 16, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 7, 8, 9, 15, 17, 18, 21] [0, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [0, 5, 7, 15, 17, 21] [7] [0, 5, 15, 17, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 6, 10, 11, 15, 16, 17, 18] [1, 7, 8, 9, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 5, 7, 9, 15, 17] [7] [0, 5, 9, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 6, 10, 11, 15, 16, 17, 18] [1, 7, 8, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 6 [1, 5, 7, 8, 9, 15, 17, 19, 20, 21] [7, 20] [1, 5, 8, 9, 15, 17, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 6, 7, 16, 20] [0, 1, 5, 8, 9, 15, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 16 [0, 1, 7, 8, 9, 15, 17, 18, 19, 20, 21] [7, 20] [0, 1, 8, 9, 15, 17, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 7, 16, 20] [0, 1, 5, 8, 9, 15, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 4 [0, 1, 6, 7, 8, 9, 15, 17, 18, 19, 20, 21] [7, 20] [0, 1, 6, 8, 9, 15, 17, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 7, 20] [0, 1, 5, 8, 9, 15, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 1 [0, 3, 5, 7, 9, 15, 17, 21] [7] [0, 3, 5, 9, 15, 17, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 6, 10, 11, 15, 16, 17, 18] [1, 7, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 7, 8, 9, 15, 17, 21] [7] [1, 5, 8, 9, 15, 17, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 6, 7, 16, 18] [0, 1, 5, 8, 9, 15, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 14 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21] [0, 2, 7, 10, 11, 12, 13, 19, 20] [1, 5, 6, 8, 9, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 2, 7, 10, 11, 12, 13, 14, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21] [0, 2, 7, 10, 11, 12, 19, 20] [1, 3, 5, 6, 8, 9, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 2, 7, 10, 11, 12, 13, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 7, 10, 11, 19, 20] [1, 4, 5, 6, 8, 9, 14, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 2, 7, 10, 11, 12, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 11 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 7, 10, 19, 20] [1, 3, 5, 6, 8, 9, 13, 14, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 2, 7, 10, 11, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 10 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 7, 19, 20] [1, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 2, 7, 10, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 16 [0, 1, 8, 9, 15, 17, 18, 19, 21] [0, 19] [1, 8, 9, 15, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 2, 4, 7, 10, 11, 12, 13, 14, 16, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 2 [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 7, 19, 20] [1, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 2, 7, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 4 [0, 1, 6, 8, 9, 15, 17, 18, 19, 21] [0, 19] [1, 6, 8, 9, 15, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 2, 4, 7, 10, 11, 12, 13, 14, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 18, 19] [18] [4, 10, 11, 16, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 8, 9, 15, 17, 18, 21] [0, 2, 4, 6, 7, 10, 11, 12, 13, 14, 16, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 7 [4, 6, 10, 11, 16, 18, 19] [19] [4, 6, 10, 11, 16, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 18, 21] [0, 7, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 2 [1, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21] [1, 8, 9, 21] [4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 7, 10, 11, 15, 16, 17, 18] [1, 2, 8, 9, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [0, 5, 15, 17, 21] [0] [5, 15, 17, 21] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 19] [4, 10, 11, 16] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16, 17] [0, 1, 8, 9, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 5, 15, 17] [5, 15, 17] [0, 3] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16, 18] [5, 15, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 5, 9, 15, 17] [5, 15, 17] [0, 9] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16, 18] [1, 5, 8, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 10, 11, 16, 18, 19] [4, 10, 11, 16] [0, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16] [0, 1, 8, 9, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 8, 9, 15, 17, 21] [5, 15, 17, 21] [1, 8, 9] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 6, 15, 17, 18, 21] [0, 1, 8, 9, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19] [6, 16, 18] [0, 10, 11, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 6, 8, 9, 15, 16, 18] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 10, 11, 17, 19] [10, 11] [0, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 10, 11, 12, 15] [0, 1, 8, 9, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 6 [1, 5, 8, 9, 15, 17, 19, 21] [5, 15, 17, 21] [1, 8, 9, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 6, 15, 17, 21] [0, 1, 8, 9, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 1 [0, 3, 5, 9, 15, 17, 21] [5, 15, 17] [0, 3, 9, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16, 18] [1, 5, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19] [6, 16, 18] [0, 5, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 6, 8, 9, 16, 18] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 9, 15, 17, 18, 21] [15, 21] [1, 8, 9, 17, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 15, 16, 21] [0, 1, 8, 9, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 9, 17, 18] [17] [1, 8, 9, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 18] [0, 2, 4, 7, 10, 11, 12, 13, 14, 16, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 14 [1, 5, 6, 8, 9, 15, 16, 17, 18, 21] [5, 6, 15, 17, 21] [1, 8, 9, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 16, 18] [0, 2, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [4, 6, 10, 11, 16, 18] [4, 6] [10, 11, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 7, 15, 17] [1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [10, 11, 16, 18] [18] [10, 11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 7, 15, 17, 18] [1, 2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18] [5, 6, 15, 17] [4, 11, 12, 13, 14, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 16, 18] [0, 2, 5, 6, 7, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 11, 12, 13, 14, 16, 18] [18] [4, 11, 12, 13, 14, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 6, 7, 10, 11, 12, 15, 16, 17] [1, 2, 8, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 4, 6, 10, 11, 16, 18] [4, 6] [2, 10, 11, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 15, 17] [1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 10, 11, 16, 18] [10, 18] [2, 11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 10, 15, 17, 18] [1, 2, 4, 6, 8, 9, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 13 [1, 3, 5, 6, 8, 9, 15, 16, 17, 18, 21] [5, 6, 15, 17, 21] [1, 3, 8, 9, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 16, 18] [0, 2, 5, 6, 7, 10, 11, 12, 13, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 12 [1, 4, 5, 6, 8, 9, 14, 15, 16, 17, 18, 21] [5, 6, 15, 17, 21] [1, 4, 8, 9, 14, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 16, 18] [0, 2, 5, 6, 7, 10, 11, 12, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 11 [1, 3, 5, 6, 8, 9, 13, 14, 15, 16, 17, 18, 21] [5, 6, 15, 17, 21] [1, 3, 8, 9, 13, 14, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 16, 18] [0, 2, 5, 6, 7, 10, 11, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 4 [1, 6, 8, 9, 15, 17, 18, 21] [15, 21] [1, 6, 8, 9, 17, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 15, 21] [1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 4 [1, 6, 8, 9, 17, 18] [17] [1, 6, 8, 9, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 18] [0, 2, 4, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [10, 11, 16] [10] [11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 6, 7, 10, 15, 17] [1, 2, 4, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [11, 16] [16] [11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 7, 15, 16, 17] [1, 2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [1, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 21] [1, 4, 6, 8, 9, 13, 14, 16, 18, 21] [5, 12, 15, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 7, 11, 12, 15, 17] [1, 2, 4, 6, 8, 9, 10, 13, 14, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [5, 12, 15, 17] [5, 15, 17] [12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 6, 7, 11, 16, 18] [1, 2, 5, 8, 10, 15, 17, 19, 20, 21] (by decide)
      exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 7, 11, 15, 17] [1, 2, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [5, 15, 17, 21] [5] [15, 17, 21] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19] [0, 6, 18] [10, 11, 16, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 15, 18] [1, 4, 5, 8, 9, 10, 11, 16, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [10, 11, 16, 17, 19] [10, 11, 17] [16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [1, 5, 6, 8, 9, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19] [0, 6, 18] [5, 16, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 18] [1, 4, 5, 8, 9, 10, 11, 16, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [5, 16, 17, 19] [17] [5, 16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 17] [1, 5, 6, 8, 9, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 9, 15, 17, 18, 21] [15, 17, 21] [1, 8, 9, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 15, 16, 17, 21] [1, 5, 6, 8, 9, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 6 [1, 5, 8, 9, 15, 17, 19, 21] [5, 15, 17, 21] [1, 8, 9, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 6, 15, 17, 21] [1, 2, 4, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 4 [1, 6, 8, 9, 15, 17, 18, 21] [15, 17, 18, 21] [1, 6, 8, 9] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 15, 17, 18, 21] [1, 5, 6, 8, 9, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [4, 6, 10, 11, 16, 18] [6] [4, 10, 11, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 6, 7, 15, 17] [1, 2, 4, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [4, 10, 11, 16, 18] [16, 18] [4, 10, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 7, 15, 16, 17, 18] [1, 2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 4, 6, 10, 11, 16, 18] [6] [2, 4, 10, 11, 16, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 6, 15, 17] [1, 2, 4, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 4, 10, 11, 16, 18] [16, 18] [2, 4, 10, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 15, 16, 17, 18] [1, 2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 10, 11, 16, 18, 19] [16] [0, 4, 10, 11, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 15, 16] [1, 2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 10, 11, 18, 19] [18, 19] [0, 4, 10, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 15, 16] [1, 5, 8, 9, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18] [6, 15, 16, 17, 18] [4, 5, 11, 12, 13, 14] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 7, 10, 11] [1, 2, 6, 8, 15, 16, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 19] [16] [4, 10, 11, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 15, 16, 17] [1, 2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 19] [19] [4, 10, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 15, 16, 18] [1, 5, 8, 9, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 5, 9, 15, 17] [0, 15] [5, 9, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 17] [0, 1, 6, 8, 15, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 21 [5, 9, 17] [17] [5, 9] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 7, 10, 11, 15] [1, 6, 8, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [16, 19] [16] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 15, 16, 18] [1, 4, 5, 8, 9, 10, 11, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 1 [0, 3, 5, 9, 15, 17, 21] [0, 15] [3, 5, 9, 17, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 16, 17] [0, 1, 15, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 1 [3, 5, 9, 17, 21] [17] [3, 5, 9, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 7, 10, 11, 15] [1, 6, 17, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 5, 15, 17] [15, 17] [0, 3, 5] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 7, 10, 11, 16] [6, 15, 17, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [5, 16, 19] [16] [5, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 16, 18] [1, 4, 5, 8, 9, 10, 11, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 8, 9, 15, 17, 21] [15, 21] [1, 5, 8, 9, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 6, 15, 16, 18, 21] [0, 1, 5, 8, 9, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 9, 18] [18] [1, 8, 9] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 15, 16, 18] [1, 5, 6, 8, 9, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 14 [1, 5, 6, 8, 9, 15, 16, 17, 18, 21] [5, 6, 15, 17, 18, 21] [1, 8, 9, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 16] [0, 2, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 5, 11, 12, 13, 14] [5] [4, 11, 12, 13, 14] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 15, 16] [0, 2, 5, 7, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 11, 12, 13, 14] [12, 13, 14] [4, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 7, 10, 11, 15, 17, 18] [1, 2, 8, 9, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [4, 10, 11] [4] [10, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 7, 15, 17, 18] [1, 2, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [10, 11] [10] [11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 6, 7, 10, 15, 17, 18] [1, 2, 4, 8, 9, 11, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [1, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 21] [1, 4, 6, 8, 9, 13, 14, 16, 18, 21] [5, 12, 15, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 7, 11, 12, 15, 17] [1, 2, 4, 6, 8, 9, 10, 13, 14, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [5, 12, 15, 17] [5, 15, 17] [12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 16] [0, 2, 5, 7, 10, 15, 17, 19, 20] (by decide)
      exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 7, 11, 15, 17, 18] [1, 2, 8, 9, 10, 12, 13, 14, 16, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [15, 17, 21] [15] [17, 21] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19] [0, 5, 17] [6, 16, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 7, 17] [1, 4, 6, 8, 9, 15, 16, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [6, 16, 18, 19] [6, 18] [16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 18] [1, 4, 5, 8, 9, 10, 11, 15, 16, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19] [6, 16, 18, 19] [0, 10, 11, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 17] [1, 6, 8, 9, 15, 16, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 10, 11, 16, 18, 19] [18, 19] [0, 4, 10, 11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16] [1, 5, 8, 9, 15, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 5, 15, 17] [5] [0, 3, 15, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [5, 6, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 15, 17] [17] [0, 3, 15] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 10, 11, 15, 16] [6, 17, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 5, 9, 15, 17] [5] [0, 9, 15, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [1, 5, 6, 8, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 9, 15, 17] [17] [0, 9, 15] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 10, 11, 15, 16] [1, 6, 8, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 1 [0, 3, 5, 9, 15, 17, 21] [5] [0, 3, 9, 15, 17, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [1, 5, 6, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 1 [0, 3, 9, 15, 17, 21] [17] [0, 3, 9, 15, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 10, 11, 15, 16] [1, 6, 17, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 9, 15, 17, 18, 21] [17, 21] [1, 8, 9, 15, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 16, 17, 21] [1, 5, 6, 8, 9, 15, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 10, 11, 17] [17] [0, 10, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 10, 11, 16] [1, 6, 8, 9, 15, 17, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 4 [1, 6, 8, 9, 15, 17, 18, 21] [17, 21] [1, 6, 8, 9, 15, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 17, 21] [1, 5, 6, 8, 9, 15, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [16, 19] [16] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 7, 16, 17] [1, 4, 6, 8, 9, 15, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 19] [19] [4, 10, 11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16, 18] [1, 5, 8, 9, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 10, 11] [0] [10, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 16, 17] [0, 1, 8, 9, 15, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18] [4, 5, 6, 13, 14, 16, 17, 18] [11, 12, 15] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 10, 11, 12, 15] [1, 2, 4, 5, 6, 8, 13, 14, 16, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 14 [1, 5, 6, 8, 9, 15, 16, 17, 18, 21] [1, 6, 8, 9, 15, 16, 18] [5, 17, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 17] [1, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 9, 15, 18] [1, 8, 9, 15] [18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 9, 15, 16] [0, 2, 5, 7, 10, 11, 12, 13, 14, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 9, 15] [0] [9, 15] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16, 17] [0, 1, 8, 19, 20, 21] (by decide)
      exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 16, 18] [1, 5, 6, 8, 9, 15, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [17, 21] [17] [21] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 9, 15, 17, 18, 21] [1, 8, 9, 17, 18] [15, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 6, 7, 15] [1, 4, 8, 9, 10, 11, 16, 17, 18, 19, 20] (by decide)
      exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 15, 16, 21] [1, 6, 8, 9, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 5, 9, 15, 17] [9] [0, 5, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 6, 7, 15, 17, 18] [1, 8, 9, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 9, 15, 17, 18, 21] [9] [1, 8, 15, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 9, 16] [0, 1, 5, 8, 15, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 8, 9, 15, 17, 21] [9] [1, 5, 8, 15, 17, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 6, 9, 16, 18] [0, 1, 5, 8, 15, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 4 [1, 6, 8, 9, 15, 17, 18, 21] [9] [1, 6, 8, 15, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 15, 17, 18, 21] [0, 2, 4, 7, 9, 10, 11, 12, 13, 14, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 6 [1, 5, 8, 9, 15, 17, 19, 21] [9] [1, 5, 8, 15, 17, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 6, 9, 16] [0, 1, 5, 8, 15, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 14 [1, 5, 6, 8, 9, 15, 16, 17, 18, 21] [9] [1, 5, 6, 8, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 15, 17, 18, 21] [0, 2, 7, 9, 10, 11, 12, 13, 14, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 13 [1, 3, 5, 6, 8, 9, 15, 16, 17, 18, 21] [9] [1, 3, 5, 6, 8, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 15, 17, 18, 21] [0, 2, 7, 9, 10, 11, 12, 13, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 12 [1, 4, 5, 6, 8, 9, 14, 15, 16, 17, 18, 21] [9] [1, 4, 5, 6, 8, 14, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 15, 17, 18, 21] [0, 2, 7, 9, 10, 11, 12, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 11 [1, 3, 5, 6, 8, 9, 13, 14, 15, 16, 17, 18, 21] [9] [1, 3, 5, 6, 8, 13, 14, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 15, 17, 18, 21] [0, 2, 7, 9, 10, 11, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 10 [1, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 21] [9] [1, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 15, 17, 18, 21] [0, 2, 7, 9, 10, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 5, 15, 17] [0] [5, 15, 17] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 19] [4, 10, 11, 16] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16, 17] [0, 1, 8, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 5, 15, 17] [5, 15, 17] [0, 3] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16, 18] [5, 15, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 10, 11, 16, 18, 19] [4, 10, 11, 16] [0, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16] [0, 1, 8, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 8, 15, 17, 21] [5, 15, 17] [1, 8, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 6, 15, 17, 18] [0, 1, 8, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19] [6, 16, 18] [0, 10, 11, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 6, 8, 15, 16, 18, 21] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 10, 11, 17, 19] [10, 11] [0, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 10, 11, 12, 15] [0, 1, 8, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 1 [0, 3, 5, 9, 15, 17, 21] [5, 15, 17] [0, 3, 9, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16, 18] [1, 5, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19] [6, 16, 18] [0, 5, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 6, 8, 16, 18, 21] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 6 [1, 5, 8, 15, 17, 19, 21] [5, 15, 17] [1, 8, 19, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 6, 15, 17] [0, 1, 8, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 18, 19] [18] [0, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 8, 15, 18, 21] [0, 2, 4, 6, 7, 10, 11, 12, 13, 14, 16, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 14 [1, 5, 6, 8, 15, 16, 17, 18, 21] [5, 15, 17] [1, 6, 8, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 16, 18, 21] [0, 2, 5, 7, 10, 11, 12, 13, 14, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 14 [1, 6, 8, 16, 18, 21] [16] [1, 6, 8, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 15, 17, 18, 21] [0, 2, 5, 7, 10, 11, 12, 13, 14, 16, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [4, 6, 10, 11, 16, 18] [4, 16] [6, 10, 11, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 7, 15, 16, 17] [1, 2, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [6, 10, 11, 18] [18] [6, 10, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 7, 15, 17, 18] [1, 2, 4, 6, 8, 10, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18] [5, 15, 17, 18] [4, 6, 11, 12, 13, 14, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 6, 7, 10, 11, 16] [1, 2, 5, 8, 15, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 6, 11, 12, 13, 14, 16] [16] [4, 6, 11, 12, 13, 14] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 15, 17, 18, 21] [0, 2, 5, 7, 16, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 4, 6, 10, 11, 16, 18] [4, 16] [2, 6, 10, 11, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 15, 16, 17] [1, 2, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 6, 10, 11, 18] [10, 18] [2, 6, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 10, 15, 17, 18] [1, 2, 4, 6, 8, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 13 [1, 3, 5, 6, 8, 15, 16, 17, 18, 21] [5, 15, 17] [1, 3, 6, 8, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 16, 18, 21] [0, 2, 5, 7, 10, 11, 12, 13, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 13 [1, 3, 6, 8, 16, 18, 21] [16] [1, 3, 6, 8, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 15, 17, 18, 21] [0, 2, 5, 7, 10, 11, 12, 13, 16, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 12 [1, 4, 5, 6, 8, 14, 15, 16, 17, 18, 21] [5, 15, 17] [1, 4, 6, 8, 14, 16, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 16, 18, 21] [0, 2, 5, 7, 10, 11, 12, 15, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 12 [1, 4, 6, 8, 14, 16, 18, 21] [16] [1, 4, 6, 8, 14, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 15, 17, 18, 21] [0, 2, 5, 7, 10, 11, 12, 16, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [6, 10, 11] [10] [6, 11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 7, 10, 15, 17] [1, 2, 4, 6, 8, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [1, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 21] [1, 5, 8, 15, 17, 18, 21] [4, 6, 12, 13, 14, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 6, 7, 11, 16] [1, 2, 5, 8, 10, 15, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [4, 6, 12, 13, 14, 16] [16] [4, 6, 12, 13, 14] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 15, 17, 18, 21] [0, 2, 5, 7, 10, 16, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 17, 19] [17] [0, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 6, 8, 15, 17, 18, 21] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 16, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 15, 17, 18, 21] [15] [1, 8, 17, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 15, 16] [1, 2, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 17, 18, 21] [17] [1, 8, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 15, 18, 21] [0, 2, 4, 7, 10, 11, 12, 13, 14, 16, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [4, 6, 12, 13, 14] [4, 13, 14] [6, 12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 6, 7, 11, 12, 15, 17] [1, 2, 4, 8, 10, 13, 14, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [6, 12] [6] [12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 15, 16, 18, 21] [0, 2, 6, 7, 10, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [6, 11] [6] [11] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 6, 7, 15, 17] [1, 2, 4, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] (by decide)
      exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 7, 11, 15, 17] [1, 2, 6, 8, 10, 12, 13, 14, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [5, 15, 17] [5] [15, 17] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19] [0, 6, 18] [10, 11, 16, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 15, 18] [1, 4, 5, 8, 10, 11, 16, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [10, 11, 16, 17, 19] [10, 11, 17] [16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [1, 5, 6, 8, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19] [0, 6, 18] [5, 16, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 18] [1, 4, 5, 8, 10, 11, 16, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [5, 16, 17, 19] [17] [5, 16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 17] [1, 5, 6, 8, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 15, 17, 18, 21] [15, 17] [1, 8, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 15, 16, 17] [1, 5, 6, 8, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 18, 21] [18] [1, 8, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 16, 18] [1, 5, 6, 8, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 5, 15, 17] [5, 15, 17] [0, 3] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 16, 21] [5, 6, 15, 17, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 14 [1, 5, 6, 8, 15, 16, 17, 18, 21] [5, 6, 15, 17, 18] [1, 8, 16, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 16, 21] [0, 2, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [16, 19] [16] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 8, 15, 16, 21] [0, 2, 4, 5, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 7 [4, 6, 10, 11, 16, 18] [4, 6, 18] [10, 11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 7, 15, 17, 18] [1, 2, 8, 10, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 8, 15, 17, 21] [5, 15, 17] [1, 8, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 6, 15, 17, 18] [1, 2, 4, 8, 10, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 13 [1, 3, 5, 6, 8, 15, 16, 17, 18, 21] [5, 6, 15, 17, 18] [1, 3, 8, 16, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 16, 21] [0, 2, 5, 6, 7, 10, 11, 12, 13, 15, 17, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 2 [4, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18] [5, 6, 15, 17, 18] [4, 11, 12, 13, 14, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 16, 21] [0, 2, 5, 6, 7, 15, 17, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 19] [4] [10, 11, 16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 15, 17] [1, 2, 8, 10, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 17 [10, 11, 16, 19] [10] [11, 16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 10, 15, 17] [1, 2, 4, 8, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 17 [11, 16, 19] [19] [11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 15, 16, 18] [1, 5, 8, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [1, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 21] [1, 6, 8, 15, 18, 21] [4, 5, 12, 13, 14, 16, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 11, 16, 17] [1, 2, 6, 8, 10, 15, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [4, 5, 12, 13, 14, 16, 17] [5, 17] [4, 12, 13, 14, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 15, 16, 18, 21] [0, 2, 5, 7, 10, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 4, 6, 10, 11, 16, 18] [4, 6, 18] [2, 10, 11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 4, 5, 6, 15, 17, 18] [1, 2, 8, 10, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 10, 11, 16] [10] [2, 11, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 3, 5, 6, 10, 15, 17, 18] [1, 2, 4, 8, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 4 [1, 6, 8, 15, 17, 18, 21] [6, 15, 18] [1, 8, 17, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 15, 18] [1, 5, 8, 11, 12, 13, 14, 16, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 4 [1, 8, 17, 21] [17] [1, 8, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 15, 18, 21] [0, 2, 4, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [4, 12, 13, 14, 16] [4, 13, 14] [12, 16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 11, 12, 15, 16, 17] [1, 2, 4, 8, 10, 13, 14, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 10 [12, 16] [16] [12] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 15, 21] [0, 2, 6, 7, 10, 16, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 17 [11, 16] [11] [16] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 11, 15, 17] [1, 2, 8, 10, 12, 13, 14, 16, 19, 20, 21] (by decide)
      exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 15, 16, 17] [1, 2, 4, 8, 10, 11, 12, 13, 14, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [15, 17] [15] [17] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19] [0, 5, 6] [16, 17, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 6, 7] [1, 4, 8, 10, 11, 15, 16, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [16, 17, 18, 19] [17] [16, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 17] [1, 5, 6, 8, 15, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [16, 18, 19] [18] [16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 18] [1, 5, 6, 8, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19] [6, 16, 18, 19] [0, 10, 11, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 17] [1, 6, 8, 15, 16, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 15, 17, 18, 21] [17] [1, 8, 15, 18, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 16, 17] [1, 5, 6, 8, 15, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 15, 18, 21] [18] [1, 8, 15, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 16, 18] [1, 5, 6, 8, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 14 [1, 5, 6, 8, 15, 16, 17, 18, 21] [5, 6, 17, 18] [1, 8, 15, 16, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 8, 15, 16, 21] [0, 2, 5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 10, 11, 17] [10, 11] [0, 17] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 6, 7, 17, 18] [1, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 10, 11, 16, 18, 19] [4, 10, 11, 16] [0, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 16] [0, 1, 8, 15, 17, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 18, 19] [18, 19] [0] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16] [1, 5, 8, 15, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 3 [16, 19] [16] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 7, 16] [1, 4, 6, 8, 15, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 17] [17] [0] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 16] [1, 6, 8, 15, 17, 18, 19, 20, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 19] [4, 10, 11, 16] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 16, 17] [0, 1, 8, 15, 19, 20, 21] (by decide)
      exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16, 18] [1, 5, 8, 15, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 16 [1, 8, 15, 17, 18, 21] [1, 8, 17, 18, 21] [15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 6, 7, 15] [1, 4, 8, 10, 11, 16, 17, 18, 19, 20, 21] (by decide)
    exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 15, 16] [1, 6, 8, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 20 [5, 15, 17] [5] [15, 17] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30785.split hV 16 [0, 1, 7, 8, 9, 15, 17, 18, 19, 20, 21] [0, 1, 7, 8, 9, 15, 17, 21] [18, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 4, 7, 8, 9, 15, 16, 17, 21] [5, 6, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 6 [1, 5, 7, 8, 9, 15, 17, 19, 20, 21] [1, 5, 8, 9, 15, 17, 21] [7, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 8, 9, 15, 17, 21] [0, 2, 4, 7, 10, 11, 12, 13, 14, 16, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19, 20] [0, 6] [10, 11, 16, 17, 18, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 15] [4, 5, 10, 11, 16, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 15 [10, 11, 16, 17, 18, 19, 20] [10, 11, 17] [16, 18, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [5, 6, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 15 [16, 18, 19, 20] [18] [16, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 8, 15, 18, 21] [2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 4 [0, 1, 6, 7, 8, 9, 15, 17, 18, 19, 20, 21] [0, 1, 7, 8, 9, 15, 17, 21] [6, 18, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 4, 7, 8, 9, 15, 17, 21] [5, 6, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 18, 19] [16] [4, 10, 11, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 15, 16, 17] [1, 2, 4, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 18, 19] [18, 19] [4, 10, 11] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 15, 16] [5, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [0, 5, 7, 15, 17, 21] [0, 7, 15] [5, 17, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 17] [0, 1, 6, 7, 8, 9, 15, 16, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [5, 17, 21] [17] [5, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 6, 7, 15] [1, 4, 8, 9, 10, 11, 16, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 5, 7, 9, 15, 17] [0, 7, 15] [5, 9, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 17] [0, 1, 6, 7, 8, 15, 16, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [5, 9, 17] [17] [5, 9] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 6, 7, 15] [1, 4, 8, 10, 11, 16, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19, 20] [0, 6, 16, 18, 20] [5, 17, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 16, 18, 20] [1, 4, 5, 8, 9, 10, 11, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 3 [5, 17, 19] [17] [5, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 17] [1, 5, 6, 8, 9, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 15 [16, 19, 20] [16, 20] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 6, 7, 15, 16, 18, 20] [1, 4, 5, 8, 9, 10, 11, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 2 [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 1, 6, 7, 8, 9, 15, 16, 18, 19, 20, 21] [4, 5, 11, 12, 13, 14, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 17] [0, 1, 2, 6, 7, 8, 9, 15, 16, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 7 [4, 6, 10, 11, 16, 18, 19] [6, 16, 18, 19] [4, 10, 11] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 17] [0, 6, 7, 16, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 4, 6, 10, 11, 16, 18, 19] [6, 16, 18, 19] [2, 4, 10, 11] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 17] [0, 6, 16, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 16 [18, 19, 20] [18] [19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 10, 11, 15, 16, 18] [1, 5, 6, 7, 8, 9, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 16 [19, 20] [20] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 7, 15, 16, 20] [1, 5, 6, 8, 9, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 7, 8, 9, 15, 17, 20, 21] [1, 5, 7, 8, 9, 15, 17, 21] [20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 5, 6, 7, 8, 9, 15, 17, 18, 21] [0, 2, 4, 10, 11, 16, 19, 20] (by decide)
    exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 6, 15, 17, 18, 20] [1, 2, 4, 8, 10, 11, 12, 13, 14, 16, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 20 [15, 17] [15] [17] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30785.split hV 16 [0, 1, 7, 8, 9, 15, 17, 18, 19, 20, 21] [0, 1, 7, 8, 9, 17, 21] [15, 18, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 4, 7, 8, 9, 16, 17, 21] [5, 6, 15, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 4 [0, 1, 6, 7, 8, 9, 15, 17, 18, 19, 20, 21] [0, 1, 7, 8, 9, 17, 21] [6, 15, 18, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 4, 7, 8, 9, 17, 21] [5, 6, 15, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 3 [0, 5, 6, 16, 17, 18, 19, 20] [0, 5, 6, 17] [16, 18, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 6, 7, 17] [4, 15, 16, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 3 [16, 18, 19, 20] [16] [18, 19, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 7, 16, 17] [4, 6, 15, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 6, 10, 11, 16, 17, 18, 19, 20] [6, 16, 18, 19, 20] [0, 10, 11, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 17] [6, 15, 16, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 5 [0, 4, 10, 11, 16, 18, 19, 20] [18, 19, 20] [0, 4, 10, 11, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16] [5, 15, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 5, 15, 17] [5] [0, 3, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [5, 6, 18, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 19 [0, 3, 15, 17] [17] [0, 3, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 10, 11, 15, 16] [6, 17, 18, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [0, 5, 7, 15, 17, 21] [5] [0, 7, 15, 17, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [1, 5, 6, 8, 9, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [0, 7, 15, 17, 21] [17] [0, 7, 15, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 10, 11, 15, 16] [1, 6, 8, 9, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 17 [4, 10, 11, 16, 18, 19] [18, 19] [4, 10, 11, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 6, 7, 16] [5, 15, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [0, 5, 7, 9, 15, 17] [0, 7] [5, 9, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16, 17] [0, 1, 7, 8, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [5, 9, 15, 17] [5] [9, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 10, 11, 12, 15, 17] [1, 5, 6, 8, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 21 [9, 15, 17] [17] [9, 15] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 10, 11, 15, 16] [1, 6, 8, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 2 [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 1, 6, 7, 8, 9, 18, 19, 20, 21] [4, 5, 11, 12, 13, 14, 15, 16, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16, 17] [0, 1, 2, 6, 7, 8, 9, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 9 [0, 7, 15, 21] [0, 7] [15, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16, 17] [0, 1, 7, 8, 9, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 3 [18, 19, 20] [18, 20] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 7, 18, 20] [1, 4, 5, 8, 9, 10, 11, 15, 16, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 15 [0, 10, 11, 17] [0] [10, 11, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 16, 17] [0, 1, 8, 9, 15, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 15 [10, 11, 17] [17] [10, 11] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 10, 11, 16] [1, 6, 8, 9, 15, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 14 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21] [1, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21] [0, 2, 5, 7, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 17] [1, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 14 [0, 2, 5, 7, 17] [2, 7] [0, 5, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 4, 6, 8, 16, 18, 21] [2, 7, 10, 11, 12, 13, 14, 15, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21] [1, 6, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21] [0, 2, 3, 5, 7, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 17] [1, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 13 [0, 2, 3, 5, 7, 17] [2, 7] [0, 3, 5, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 4, 6, 8, 16, 18, 21] [2, 7, 10, 11, 12, 13, 15, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 18 [1, 5, 7, 8, 9, 15, 17, 20, 21] [1, 8, 9, 15, 21] [5, 7, 17, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [1, 3, 4, 6, 8, 9, 15, 16, 18, 21] [0, 2, 5, 7, 10, 11, 12, 13, 14, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 18 [5, 7, 17, 20] [7] [5, 17, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [2, 3, 4, 6, 7, 16, 18] [0, 1, 5, 8, 9, 15, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 18 [5, 17, 20] [20] [5, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 6, 15, 16, 18, 20] [0, 1, 2, 5, 8, 10, 11, 12, 13, 14, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21] [0, 1, 2, 7, 8, 9, 10, 11, 15, 19, 20, 21] [4, 5, 6, 14, 16, 17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 6, 16, 17, 18] [0, 1, 2, 7, 8, 9, 10, 11, 12, 15, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 12 [4, 5, 6, 14, 16, 17, 18] [6, 16, 18] [4, 5, 14, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 5, 7, 17] [1, 6, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 16 [15, 18, 19, 20] [15, 20] [18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 15, 16, 20] [0, 1, 2, 5, 8, 10, 11, 12, 13, 14, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 16 [18, 19] [19] [18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 5, 6, 15, 17, 18] [1, 2, 4, 8, 10, 11, 12, 13, 14, 16, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30785.split hV 0 [2, 4, 6, 10, 11, 16, 18, 19] [2, 4, 10, 11, 16, 18] [6, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 4, 10, 11, 16, 18] [1, 5, 6, 7, 8, 9, 15, 17, 19, 20, 21] (by decide)
    exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [3, 4, 5, 10, 11, 15, 16, 17] [0, 6, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30785.split hV 16 [0, 1, 7, 8, 9, 15, 17, 18, 19, 20, 21] [0, 1, 7, 8, 9, 15, 21] [17, 18, 19, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 1, 3, 4, 7, 8, 9, 15, 16, 21] [6, 17, 18, 19, 20] (by decide)
  exact PEqualNP.Outside.L_lib_30785.leaf hK hV 3 19 [0, 2, 3, 5, 6, 7, 15] [4, 10, 11, 16, 17, 18, 19, 20] (by decide)

end PEqualNP.Outside.L_lib_30785

theorem PEqualNP.Outside.L_lib_30785 : (let N : List (List ℕ) := [[1, 7], [2, 8], [3, 10], [4, 15], [5, 16], [6, 17], [0, 18], [1, 2], [2, 9, 21], [2, 3], [3, 11], [4, 12], [3, 13], [4, 14], [3, 4], [4, 5], [5, 6], [0, 6], [0, 19], [1, 20], [0, 1], [2, 3]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_30785.main
