import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30601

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
theorem main : (let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 14], [5, 6], [6, 16], [7, 18], [8, 20], [0, 21], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 15], [4, 5], [6, 17], [6, 7], [7, 19], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_30601.ok_cons ((h 0 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 0 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 1 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 1 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 2 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 2 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 3 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 3 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 4 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 4 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 5 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 6 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 6 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 7 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 7 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 8 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 8 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 9 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 9 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 10 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 10 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 11 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 12 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 12 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 13 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 13 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 14 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 14 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 15 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 15 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 16 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 16 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 17 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 17 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 18 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 18 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 19 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 19 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 20 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 20 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 21 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_cons ((h 21 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_30601.ok_nil M))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_30601.okV_nil M
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 0) (L := [1, 9]) (C := [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 1) (L := [2, 11]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 2) (L := [3, 13]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 3) (L := [4, 14]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21]) (h 3 (by decide)).2.2 (h 3 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 4) (L := [5, 6]) (C := [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 4 (by decide)).2.2 (h 4 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 5) (L := [6, 16]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 6) (L := [7, 18]) (C := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21]) (h 6 (by decide)).2.2 (h 6 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 7) (L := [8, 20]) (C := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21]) (h 7 (by decide)).2.2 (h 7 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 8) (L := [0, 21]) (C := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (h 8 (by decide)).2.2 (h 8 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 9) (L := [1, 10]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 10) (L := [1, 2]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 10 (by decide)).2.2 (h 10 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 11) (L := [2, 12]) (C := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 11 (by decide)).2.2 (h 11 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 12) (L := [2, 3]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 12 (by decide)).2.2 (h 12 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 13) (L := [3, 4]) (C := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21]) (h 13 (by decide)).2.2 (h 13 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 14) (L := [4, 15]) (C := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21]) (h 14 (by decide)).2.2 (h 14 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 15) (L := [4, 5]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21]) (h 15 (by decide)).2.2 (h 15 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 16) (L := [6, 17]) (C := [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21]) (h 16 (by decide)).2.2 (h 16 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 17) (L := [6, 7]) (C := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 18) (L := [7, 19]) (C := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21]) (h 18 (by decide)).2.2 (h 18 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 19) (L := [7, 8]) (C := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21]) (h 19 (by decide)).2.2 (h 19 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 20) (L := [0, 8]) (C := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21]) (h 20 (by decide)).2.2 (h 20 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_30601.okV_cons (PEqualNP.Outside.L_lib_30601.init (n := 22) (v := 21) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_30601.split hV 13 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 5, 7, 9, 10, 14, 15, 16, 17, 20] [1, 6, 8, 11, 12, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 6, 8, 11, 12, 18, 19, 21] [0, 2, 5, 7, 9, 10, 13, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 2, 7, 9, 10, 13, 16, 17, 20] [1, 3, 8, 11, 12, 14, 15, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 12, 14, 15, 18, 19, 21] [0, 2, 4, 7, 9, 10, 13, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 4 [1, 3, 8, 11, 12, 14, 15, 18, 19, 21] [3, 14, 15] [1, 8, 11, 12, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 14, 15] [1, 2, 6, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21] [1, 3, 5, 8, 11, 12, 14, 15, 18, 19, 21] [0, 2, 4, 7, 9, 10, 13, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 8, 11, 12, 14, 15, 16, 18, 19, 21] [0, 2, 4, 6, 7, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 16 [0, 2, 4, 7, 9, 10, 13, 20] [4] [0, 2, 7, 9, 10, 13, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 5, 14, 15, 16] [1, 2, 6, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 2 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21] [0, 5, 6, 7, 9, 10, 14, 15, 16, 17, 20] [1, 4, 8, 11, 12, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 8, 11, 12, 18, 19, 21] [0, 2, 5, 6, 7, 9, 10, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] [1, 3, 8, 11, 12, 14, 15, 18, 19, 21] [0, 2, 4, 7, 9, 10, 13, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 8, 11, 12, 14, 15, 18, 19, 21] [0, 2, 4, 6, 7, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 5 [0, 2, 4, 7, 9, 10, 13, 17, 20] [4] [0, 2, 7, 9, 10, 13, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 5, 14, 15] [1, 2, 6, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 5 [0, 2, 7, 9, 10, 13, 17, 20] [13] [0, 2, 7, 9, 10, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 13, 14, 15] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 15 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21] [1, 3, 6, 8, 11, 12, 14, 16, 18, 19, 21] [0, 2, 7, 9, 10, 13, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 6, 8, 11, 12, 14, 15, 16, 18, 19, 21] [0, 2, 4, 5, 7, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 15 [0, 2, 7, 9, 10, 13, 17, 20] [13] [0, 2, 7, 9, 10, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 13, 14, 15] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21] [1, 6, 8, 11, 12, 16, 18, 19, 21] [0, 2, 5, 7, 9, 10, 13, 15, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 6, 8, 11, 12, 16, 18, 19, 21] [0, 2, 4, 5, 7, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 3 [0, 2, 5, 7, 9, 10, 13, 15, 17, 20] [2] [0, 5, 7, 9, 10, 13, 15, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3] [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 3 [0, 5, 7, 9, 10, 13, 15, 17, 20] [13] [0, 5, 7, 9, 10, 15, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 13] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 14 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21] [1, 3, 6, 8, 11, 12, 16, 18, 19, 21] [0, 2, 5, 7, 9, 10, 13, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 6, 8, 11, 12, 14, 16, 18, 19, 21] [0, 2, 4, 5, 7, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 14 [0, 2, 5, 7, 9, 10, 13, 17, 20] [13] [0, 2, 5, 7, 9, 10, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 13, 14] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 10 [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 5, 6, 7, 9, 14, 15, 16, 17, 20] [3, 4, 8, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 8, 11, 12, 18, 19, 21] [0, 5, 6, 7, 9, 10, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 9 [0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [0, 5, 6, 7, 14, 15, 16, 17, 20] [2, 3, 4, 8, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 8, 11, 12, 18, 19, 21] [0, 5, 6, 7, 9, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 12 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21] [1, 4, 6, 8, 11, 17, 18, 19, 21] [0, 5, 7, 9, 10, 13, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [1, 4, 6, 8, 11, 12, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [5, 6, 7, 14, 15, 16, 17, 20] [2, 3, 4, 8, 10, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 8, 11, 12, 18, 19, 21] [0, 5, 6, 7, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 6 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] [3, 5, 13, 14, 15, 16] [0, 1, 2, 4, 8, 9, 10, 11, 12, 17, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 13, 14, 15, 16] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 6 [0, 1, 2, 4, 8, 9, 10, 11, 12, 17, 19, 20, 21] [4, 17] [0, 1, 2, 8, 9, 10, 11, 12, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [4, 6, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 11 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21] [1, 4, 6, 8, 17, 18, 19, 21] [0, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [1, 4, 6, 8, 11, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 1 [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [4, 6, 8, 17, 18, 19, 21] [0, 3, 5, 7, 9, 10, 12, 13, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [1, 4, 6, 8, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] [5, 6, 14, 15, 16, 17] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 8, 11, 12, 18, 19, 21] [5, 6, 7, 14, 15, 16, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 18, 19, 21] [18] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21] [7, 17, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 20 [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] [5, 6, 7, 14, 15, 16, 17] [1, 2, 3, 4, 9, 10, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 8, 11, 12, 18, 19, 21] [5, 6, 7, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 21 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [4, 6, 8, 17, 18, 19] [2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [4, 6, 8, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 8 [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] [4, 6, 17, 18, 19] [1, 2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [4, 6, 8, 17, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 17 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] [5, 14, 15, 16] [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 6, 8, 11, 12, 18, 19, 21] [5, 14, 15, 16, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 19 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] [4, 6, 17, 18] [0, 1, 2, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [4, 6, 17, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21] [4, 6, 17] [0, 1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [4, 6, 17, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 16 [0, 2, 7, 9, 10, 13, 20] [13] [0, 2, 7, 9, 10, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 13, 14, 15, 16] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 8 [1, 2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20] [7] [1, 2, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] [7, 8, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 8 [1, 2, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 20] [13] [1, 2, 3, 5, 9, 10, 11, 12, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 14, 15, 16, 20] [4, 6, 8, 13, 17, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 13 [1, 6, 8, 11, 12, 18, 19, 21] [6] [1, 8, 11, 12, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 4, 8, 11, 12, 14, 15, 18, 19, 21] [0, 2, 6, 7, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 12 [0, 5, 7, 9, 10, 13, 14, 15, 16, 20] [13] [0, 5, 7, 9, 10, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 14, 15, 16, 20] [1, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 21 [2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 20] [2, 3, 13] [5, 7, 9, 10, 11, 12, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 4, 6, 8, 13, 18, 19, 21] [0, 1, 5, 7, 9, 10, 11, 12, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 10 [3, 4, 8, 11, 12, 13, 18, 19, 21] [11, 12] [3, 4, 8, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 2, 3, 4, 6, 8, 18, 19, 21] [0, 5, 7, 9, 10, 11, 12, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 19 [0, 1, 2, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21] [2, 3, 13] [0, 1, 5, 9, 10, 11, 12, 14, 15, 16, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 4, 6, 13, 18, 19] [0, 1, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 18 [0, 1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21] [2, 3, 13] [0, 1, 5, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 4, 6, 13, 18] [0, 1, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 8 [1, 2, 3, 5, 9, 10, 11, 12, 14, 15, 16, 20] [2, 3] [1, 5, 9, 10, 11, 12, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 4, 6, 8, 18, 19] [0, 1, 5, 7, 9, 10, 11, 12, 14, 15, 16, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 6 [0, 1, 2, 8, 9, 10, 11, 12, 19, 20, 21] [2] [0, 1, 8, 9, 10, 11, 12, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 4, 6] [0, 1, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 11 [0, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [13] [0, 3, 5, 7, 9, 10, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 14, 15, 16, 20] [1, 4, 6, 8, 11, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 1 [0, 3, 5, 7, 9, 10, 12, 13, 14, 15, 16, 20] [13] [0, 3, 5, 7, 9, 10, 12, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 5, 7, 9, 10, 14, 15, 16, 20] [1, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 19, 21] [19] [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21] [7, 17, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 16 [0, 2, 7, 9, 10, 20] [0] [2, 7, 9, 10, 20] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 7, 9, 10, 11, 12, 14, 15, 16, 20] [7, 9, 10, 20] [5, 11, 12, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 11, 12, 14, 15, 16] [2, 4, 6, 7, 8, 9, 10, 13, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 11, 12, 14, 15, 16] [11] [5, 12, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 9, 10, 12, 14, 15, 16, 20] [2, 4, 6, 8, 11, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 12, 14, 15, 16] [12] [5, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 9, 10, 11, 14, 15, 16, 20] [2, 4, 6, 8, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 6 [0, 1, 8, 9, 10, 11, 12, 19, 20, 21] [0, 1, 9, 10, 11, 12, 20] [8, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 4, 6, 9, 10, 11, 12, 20] [5, 7, 8, 14, 15, 16, 17, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [1, 2, 3, 4, 9, 10, 11, 12, 13, 18, 19, 21] [2, 4, 9, 10, 13, 18, 19] [1, 3, 11, 12, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 11, 12, 14, 15, 16] [2, 4, 6, 7, 9, 10, 13, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [1, 3, 11, 12, 21] [21] [1, 3, 11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 4, 6, 8, 9, 10, 18, 19] [5, 7, 14, 15, 16, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 3 [0, 5, 7, 9, 10, 15, 17, 20] [0, 7, 9, 10, 20] [5, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 7, 9, 10, 20] [5, 6, 8, 14, 15, 16, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 3, 4, 8, 11, 12, 13, 18, 19, 21] [3, 4] [2, 8, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 4, 5, 9, 14, 15, 16] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 8, 11, 12, 13, 18, 19, 21] [11, 12, 18] [2, 8, 13, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 7, 9, 11, 12, 14, 15, 16, 18, 20] [1, 2, 4, 6, 8, 13, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 8, 13, 19, 21] [13] [2, 8, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 9, 13, 14, 15, 16] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 19 [0, 1, 5, 9, 10, 11, 12, 14, 15, 16, 20, 21] [0, 1, 9, 10, 11, 12, 20] [5, 14, 15, 16, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 4, 6, 9, 10, 11, 12, 18, 19, 20] [5, 7, 8, 14, 15, 16, 17, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 4 [1, 8, 11, 12, 18, 19, 21] [1, 8, 11, 12] [18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 14, 15, 16, 18, 19, 21] [0, 1, 2, 4, 7, 8, 9, 10, 11, 12, 13, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 4 [18, 19, 21] [18] [19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 8, 14, 15, 16, 19, 21] [0, 2, 4, 7, 9, 10, 13, 17, 18, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 18 [0, 1, 5, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21] [0, 1, 9, 10, 11, 12, 20] [5, 8, 14, 15, 16, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 4, 6, 9, 10, 11, 12, 18, 20] [5, 7, 8, 14, 15, 16, 17, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 18 [5, 8, 14, 15, 16, 21] [5, 14, 15, 16] [8, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 14, 15, 16, 18] [1, 2, 4, 7, 8, 11, 12, 13, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [3, 4, 8, 13, 18, 19, 21] [3, 4] [8, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 4, 5, 9, 10, 14, 15, 16] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [8, 13, 18, 19, 21] [8] [13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 14, 15, 16, 18, 19, 21] [0, 7, 8, 9, 10, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [13, 18, 19, 21] [13] [18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 9, 10, 13, 14, 15, 16] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [18, 19, 21] [18] [19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 8, 14, 15, 16, 19, 21] [0, 7, 9, 10, 17, 18, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [19, 21] [19] [21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 8, 14, 15, 16, 18, 21] [0, 7, 9, 10, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 8 [1, 5, 9, 10, 11, 12, 14, 15, 16, 20] [1, 5, 11, 12, 14, 15, 16] [9, 10, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 12, 14, 15, 16, 18, 19] [0, 7, 9, 10, 17, 20, 21] (by decide)
    exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 11, 12, 14, 15, 16] [2, 4, 6, 7, 8, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 16 [2, 7, 9, 10, 20] [2] [7, 9, 10, 20] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30601.split hV 10 [3, 4, 8, 13, 18, 19, 21] [4, 8, 13, 18, 19, 21] [3] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16] [0, 4, 6, 7, 8, 9, 10, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 5 [0, 2, 7, 9, 10, 17, 20] [0, 7, 9, 10, 20] [2, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 7, 9, 10, 14, 15, 20] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 15 [0, 2, 7, 9, 10, 17, 20] [0, 7, 9, 10, 20] [2, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 9, 10, 14, 15, 20] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 17 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21] [1, 2, 4, 8, 11, 12, 13, 18, 19, 21] [0, 3, 9, 10, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 6, 7, 9, 10, 14, 15, 16, 20] [1, 2, 4, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 3 [0, 5, 7, 9, 10, 15, 17, 20] [0, 7, 9, 10, 20] [5, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 9, 10, 20] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 14 [0, 2, 5, 7, 9, 10, 17, 20] [0, 7, 9, 10, 20] [2, 5, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 9, 10, 14, 20] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 3, 4, 8, 11, 12, 13, 18, 19, 21] [4, 8, 13, 18, 19, 21] [2, 3, 11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16] [0, 4, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 12 [0, 5, 7, 9, 10, 14, 15, 16, 20] [0, 7, 9, 10, 20] [5, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16] [0, 1, 7, 8, 9, 10, 11, 12, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 3, 4, 8, 10, 11, 12, 13, 18, 19, 21] [4, 8, 13, 18, 19, 21] [2, 3, 10, 11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16] [0, 4, 6, 7, 8, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 3, 10, 11, 12] [11, 12] [2, 3, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 2, 3, 4, 6, 8, 18, 19, 21] [0, 5, 7, 11, 12, 14, 15, 16, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [1, 2, 3, 4, 9, 10, 11, 12, 13, 18, 19, 21] [1, 9, 11, 12, 21] [2, 3, 4, 10, 13, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 4, 6, 8, 10, 18, 19] [1, 5, 7, 9, 11, 12, 14, 15, 16, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 3, 4, 10, 13, 18, 19] [4, 13, 18, 19] [2, 3, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16] [4, 6, 7, 13, 17, 18, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 21] [1, 9, 11, 12, 21] [0, 2, 3, 4, 10, 13] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 4, 6, 8, 10, 18, 19] [1, 5, 7, 9, 11, 12, 14, 15, 16, 17, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 2, 3, 4, 10, 13] [4, 13] [0, 2, 3, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16] [4, 6, 7, 13, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 17 [0, 3, 9, 10, 20] [0, 9] [3, 10, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 4, 6, 7, 10, 18, 19, 20] [0, 1, 5, 9, 11, 12, 14, 15, 16, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 17 [3, 10, 20] [20] [3, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 4, 6, 7, 10, 18, 19] [1, 5, 8, 11, 12, 14, 15, 16, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 3, 11, 12] [11, 12] [2, 3] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 2, 3, 4, 6, 8, 18, 19, 21] [0, 5, 7, 9, 11, 12, 14, 15, 16, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 17 [3, 10] [10] [3] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 4, 6, 8, 9, 18, 19, 21] [1, 5, 10, 11, 12, 14, 15, 16, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 11 [0, 3, 5, 7, 9, 10, 14, 15, 16, 20] [0, 7, 9, 10, 20] [3, 5, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16] [0, 1, 7, 8, 9, 10, 11, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 1 [0, 3, 5, 7, 9, 10, 12, 14, 15, 16, 20] [0, 7, 9, 10, 20] [3, 5, 12, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16] [0, 1, 7, 8, 9, 10, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 6 [0, 1, 8, 9, 10, 11, 12, 19, 20, 21] [0, 9, 10, 20] [1, 8, 11, 12, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 6, 9, 10, 14, 15, 16, 20] [1, 2, 4, 7, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 4 [1, 8, 11, 12, 18, 19, 21] [11] [1, 8, 12, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 12, 14, 15, 16, 18, 19, 21] [0, 2, 4, 7, 9, 10, 11, 13, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 4 [1, 8, 12, 18, 19, 21] [12] [1, 8, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 14, 15, 16, 18, 19, 21] [0, 2, 4, 7, 9, 10, 12, 13, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 4 [1, 8, 18, 19, 21] [18] [1, 8, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 12, 14, 15, 16, 19, 21] [0, 2, 4, 7, 9, 10, 13, 17, 18, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 18 [0, 1, 5, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21] [0, 5, 9, 10, 11, 12, 14, 15, 16, 20] [1, 8, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 6, 9, 10, 11, 12, 14, 15, 16, 18, 20] [1, 2, 4, 7, 8, 13, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 13 [1, 8, 11, 12, 18, 19, 21] [11, 19] [1, 8, 12, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 12, 14, 15, 16, 18, 21] [0, 2, 7, 9, 10, 11, 13, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 13 [1, 8, 12, 18, 21] [12] [1, 8, 18, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 14, 15, 16, 18, 19, 21] [0, 2, 7, 9, 10, 12, 13, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 13 [1, 8, 18, 21] [18] [1, 8, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 12, 14, 15, 16, 19, 21] [0, 2, 7, 9, 10, 13, 17, 18, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 19 [0, 1, 5, 9, 10, 11, 12, 14, 15, 16, 20, 21] [0, 5, 9, 10, 11, 12, 14, 15, 16, 20] [1, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 6, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20] [1, 2, 7, 8, 13, 17, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 8 [1, 5, 9, 10, 11, 12, 14, 15, 16, 20] [5, 11, 12, 14, 15, 16, 20] [1, 9, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 2, 3, 4, 6, 18, 19, 21] [5, 7, 8, 11, 12, 14, 15, 16, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 8 [1, 9, 10] [9, 10] [1] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 6, 8, 9, 10, 18, 19] [0, 1, 5, 7, 11, 12, 14, 15, 16, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 4 [1, 8, 19, 21] [8] [1, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 11, 14, 15, 16, 18, 19, 21] [0, 2, 4, 7, 8, 9, 10, 13, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 4 [1, 19, 21] [19] [1, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 14, 15, 16, 18, 21] [0, 2, 4, 7, 9, 10, 13, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 4 [1, 21] [21] [1] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 14, 15, 16, 18, 19] [0, 2, 4, 7, 9, 10, 13, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 7, 9, 10, 11, 12, 14, 15, 16, 20] [5, 7, 11, 12, 14, 15, 16, 20] [9, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 2, 3, 4] [5, 7, 8, 11, 12, 14, 15, 16, 17, 20, 21] (by decide)
    exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 8, 9, 10, 14, 15, 16, 18, 19, 21] [0, 1, 2, 4, 7, 11, 12, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 16 [7, 9, 10, 20] [7] [9, 10, 20] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 21] [1, 3, 11, 12, 21] [0, 2, 4, 9, 10, 13] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 7, 11, 12, 14, 15, 16, 21] [0, 2, 4, 6, 8, 9, 10, 13, 17, 18, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 2, 4, 9, 10, 13] [4] [0, 2, 9, 10, 13] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 5, 7, 14, 15, 16] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 2, 9, 10, 13] [13] [0, 2, 9, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 7, 13, 14, 15, 16] [1, 2, 4, 6, 8, 11, 12, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 6 [0, 1, 8, 9, 10, 11, 12, 19, 20, 21] [0, 9, 10, 20] [1, 8, 11, 12, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 7, 8, 11, 12, 14, 15, 16, 21] [0, 2, 4, 6, 9, 10, 13, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 6 [1, 8, 11, 12, 19, 21] [11] [1, 8, 12, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16, 20, 21] [2, 4, 6, 11, 13, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 6 [1, 8, 12, 19, 21] [12] [1, 8, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 8, 9, 10, 11, 14, 15, 16, 20, 21] [2, 4, 6, 12, 13, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [1, 2, 3, 4, 9, 10, 11, 12, 13, 18, 19, 21] [1, 3, 11, 12, 21] [2, 4, 9, 10, 13, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 7, 11, 12, 14, 15, 16, 20, 21] [0, 2, 4, 6, 8, 9, 10, 13, 17, 18, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 4, 9, 10, 13, 18, 19] [4] [2, 9, 10, 13, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 5, 7, 14, 15, 16, 20] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 9, 10, 13, 18, 19] [13] [2, 9, 10, 18, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 7, 13, 14, 15, 16, 20] [1, 2, 4, 6, 8, 11, 12, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 9, 10, 18, 19] [18] [2, 9, 10, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 12, 14, 15, 16, 19, 21] [7, 17, 18, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 3, 4, 8, 11, 12, 13, 18, 19, 21] [3, 4] [2, 8, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 4, 5, 7, 9, 14, 15, 16, 20] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 8, 11, 12, 13, 18, 19, 21] [11, 12, 18] [2, 8, 13, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 7, 9, 11, 12, 14, 15, 16, 18, 20] [1, 2, 4, 6, 8, 13, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 8, 13, 19, 21] [13] [2, 8, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 7, 9, 13, 14, 15, 16, 20] [1, 2, 4, 6, 8, 11, 12, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [3, 4, 8, 13, 18, 19, 21] [3, 4] [8, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 4, 5, 7, 9, 10, 14, 15, 16, 20] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [8, 13, 18, 19, 21] [13] [8, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 7, 9, 10, 13, 14, 15, 16, 20] [1, 2, 4, 6, 8, 11, 12, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [8, 18, 19, 21] [18] [8, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 6, 8, 11, 12, 14, 15, 16, 19, 21] [0, 7, 9, 10, 17, 18, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 18 [0, 1, 5, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21] [0, 1] [5, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21] [0, 1, 2, 4, 6, 13, 17, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 18 [5, 8, 9, 10, 11, 12, 14, 15, 16, 20, 21] [5, 11, 12, 14, 15, 16] [8, 9, 10, 20, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 6, 11, 12, 14, 15, 16, 18] [0, 7, 8, 9, 10, 17, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 18 [8, 9, 10, 20, 21] [9, 10, 20] [8, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 7, 8, 11, 12, 14, 15, 16, 21] [0, 2, 4, 6, 9, 10, 13, 17, 18, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 3, 4, 8, 10, 11, 12, 13, 18, 19, 21] [3, 4] [2, 8, 10, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 4, 5, 7, 14, 15, 16, 20] [1, 2, 6, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 8, 10, 11, 12, 13, 18, 19, 21] [8, 13, 18, 21] [2, 10, 11, 12, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 7, 9, 10, 14, 15, 16, 19, 20] [0, 4, 6, 8, 13, 17, 18, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 10, 11, 12, 19] [11, 12, 19] [2, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 7, 11, 12, 14, 15, 16, 19, 20] [1, 2, 4, 6, 8, 13, 17, 18, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 9, 10, 19] [2] [9, 10, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 7, 14, 15, 16, 20] [0, 6, 8, 9, 10, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 20 [9, 10, 19] [9, 19] [10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 7, 9, 11, 12, 14, 15, 16, 19, 20] [0, 2, 4, 6, 8, 10, 13, 17, 18, 21] (by decide)
    exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 7, 10, 11, 12, 14, 15, 16, 20] [0, 2, 4, 6, 8, 9, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 16 [9, 10, 20] [9] [10, 20] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 3, 4, 8, 10, 11, 12, 13, 18, 19, 21] [2, 4, 8, 10, 13, 18, 19, 21] [3, 11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 9, 11, 12, 14, 15, 16] [0, 2, 4, 6, 7, 8, 10, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 3, 4, 8, 11, 12, 13, 18, 19, 21] [3, 4] [2, 8, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 5, 9, 14, 15, 16] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 8, 11, 12, 13, 18, 19, 21] [11, 12] [2, 8, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 9, 11, 12, 14, 15, 16] [1, 2, 4, 6, 7, 8, 13, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 8, 13, 18, 19, 21] [13] [2, 8, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 9, 13, 14, 15, 16] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 5 [0, 2, 7, 9, 10, 17, 20] [0, 7, 20] [2, 9, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 7, 11, 12, 14, 15, 20] [1, 2, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 5 [2, 9, 10, 17] [10] [2, 9, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 10, 11, 12, 14, 15] [0, 2, 4, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 15 [0, 2, 7, 9, 10, 17, 20] [0, 7, 20] [2, 9, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 11, 12, 14, 15, 20] [1, 2, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 15 [2, 9, 10, 17] [10] [2, 9, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 10, 11, 12, 14, 15] [0, 2, 4, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 3 [0, 5, 7, 9, 10, 15, 17, 20] [0, 7, 20] [5, 9, 10, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 11, 12, 20] [1, 2, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 3 [5, 9, 10, 15, 17] [10] [5, 9, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 10, 11, 12] [0, 2, 4, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 14 [0, 2, 5, 7, 9, 10, 17, 20] [0, 7, 20] [2, 5, 9, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 11, 12, 14, 20] [1, 2, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 14 [2, 5, 9, 10, 17] [10] [2, 5, 9, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 10, 11, 12, 14] [0, 2, 4, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 7, 9, 10, 11, 12, 14, 15, 16, 20] [7, 10, 20] [5, 9, 11, 12, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 9, 11, 12, 14, 15, 16] [2, 4, 6, 7, 8, 10, 13, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 9, 11, 12, 14, 15, 16] [11] [5, 9, 12, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 9, 10, 12, 14, 15, 16, 20] [2, 4, 6, 8, 11, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 9, 12, 14, 15, 16] [12] [5, 9, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 9, 10, 11, 14, 15, 16, 20] [2, 4, 6, 8, 12, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [3, 4, 8, 13, 18, 19, 21] [3, 4] [8, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 5, 9, 10, 14, 15, 16] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [8, 13, 18, 19, 21] [8, 18, 19, 21] [13] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 8, 9, 10, 14, 15, 16, 18, 19, 21] [0, 1, 2, 4, 6, 7, 11, 12, 13, 17, 20] (by decide)
    exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 9, 10, 13, 14, 15, 16] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 16 [10, 20] [10] [20] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 3, 4, 8, 11, 12, 13, 18, 19, 21] [2, 4, 8, 13, 18, 19, 21] [3, 11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 10, 11, 12, 14, 15, 16] [0, 2, 4, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 3, 4, 8, 10, 11, 12, 13, 18, 19, 21] [2, 4, 8, 13, 18, 19, 21] [3, 10, 11, 12] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 10, 11, 12, 14, 15, 16] [0, 2, 4, 6, 7, 8, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 5 [0, 2, 7, 9, 10, 17, 20] [0, 7, 9, 20] [2, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 7, 9, 11, 12, 14, 15, 20] [1, 2, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 15 [0, 2, 7, 9, 10, 17, 20] [0, 7, 9, 20] [2, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 9, 11, 12, 14, 15, 20] [1, 2, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 3 [0, 5, 7, 9, 10, 15, 17, 20] [0, 7, 9, 20] [5, 10, 15, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 9, 11, 12, 20] [1, 2, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 14 [0, 2, 5, 7, 9, 10, 17, 20] [0, 7, 9, 20] [2, 5, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 7, 9, 11, 12, 14, 20] [1, 2, 4, 6, 8, 13, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 12 [0, 5, 7, 9, 10, 14, 15, 16, 20] [0, 7, 9, 20] [5, 10, 14, 15, 16] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 10, 14, 15, 16] [0, 1, 7, 8, 9, 11, 12, 17, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [3, 4, 8, 13, 18, 19, 21] [3, 4] [8, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 5, 10, 14, 15, 16] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 10 [8, 13, 18, 19, 21] [13] [8, 18, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 10, 13, 14, 15, 16] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 20, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 7, 9, 10, 11, 12, 14, 15, 16, 20] [5, 9, 10, 11, 12, 14, 15, 16] [7, 20] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21] [0, 1, 2, 4, 6, 7, 13, 17, 20] (by decide)
    exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 10, 14, 15, 16] [7, 8, 17, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 20 [1, 2, 3, 4, 9, 10, 11, 12, 13, 18, 19, 21] [1, 3, 11, 12, 21] [2, 4, 9, 10, 13, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 11, 12, 14, 15, 16, 20, 21] [0, 2, 4, 6, 7, 8, 9, 10, 13, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 4, 9, 10, 13, 18, 19] [4] [2, 9, 10, 13, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 4, 5, 14, 15, 16, 20] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 9, 10, 13, 18, 19] [13] [2, 9, 10, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 13, 14, 15, 16, 20] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 7 [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 21] [0, 2, 4, 9, 10, 13] [1, 3, 11, 12, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 8, 11, 12, 14, 15, 16, 20, 21] [0, 2, 4, 6, 7, 9, 10, 13, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 6 [0, 1, 8, 9, 10, 11, 12, 19, 20, 21] [0, 9, 10] [1, 8, 11, 12, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 8, 11, 12, 14, 15, 16, 20, 21] [0, 2, 4, 6, 9, 10, 13, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 6 [1, 8, 11, 12, 19, 20, 21] [11] [1, 8, 12, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 8, 9, 10, 12, 14, 15, 16, 20, 21] [2, 4, 6, 11, 13, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 6 [1, 8, 12, 19, 20, 21] [12] [1, 8, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 8, 9, 10, 11, 14, 15, 16, 20, 21] [2, 4, 6, 12, 13, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 3, 4, 8, 11, 12, 13, 18, 19, 21] [3, 4] [2, 8, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 4, 5, 9, 14, 15, 16, 20] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 8, 11, 12, 13, 18, 19, 21] [11, 12] [2, 8, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 9, 11, 12, 14, 15, 16, 20] [1, 2, 4, 6, 7, 8, 13, 17, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 9 [2, 8, 13, 18, 19, 21] [13] [2, 8, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 9, 13, 14, 15, 16, 20] [1, 2, 4, 7, 8, 11, 12, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 7, 9, 10, 11, 12, 14, 15, 16, 20] [7, 9, 10] [5, 11, 12, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 11, 12, 14, 15, 16, 20] [2, 4, 6, 7, 8, 9, 10, 13, 17, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 11, 12, 14, 15, 16, 20] [11] [5, 12, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 9, 10, 12, 14, 15, 16, 20] [2, 4, 6, 8, 11, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 21 [5, 12, 14, 15, 16, 20] [12] [5, 14, 15, 16, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 7, 9, 10, 11, 14, 15, 16, 20] [2, 4, 6, 8, 12, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 7 [1, 3, 11, 12, 21] [1, 11, 12] [3, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 8, 14, 15, 16, 20, 21] [1, 2, 4, 6, 7, 11, 12, 13, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 3 [0, 5, 7, 9, 10, 15, 17, 20] [0, 9, 10] [5, 7, 15, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 2, 3, 9, 10] [5, 7, 8, 14, 15, 16, 17, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 3 [5, 7, 15, 17, 20] [7] [5, 15, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 7, 11, 12, 21] [0, 2, 4, 6, 8, 9, 10, 13, 17, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 19 [0, 1, 5, 9, 10, 11, 12, 14, 15, 16, 20, 21] [0, 1, 9, 10, 11, 12] [5, 14, 15, 16, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 8, 14, 15, 16, 20, 21] [0, 1, 2, 4, 6, 9, 10, 11, 12, 13, 17, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 9, 10, 18, 19] [10] [2, 9, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 10, 11, 12, 14, 15, 16, 20] [0, 2, 4, 6, 7, 8, 9, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 9, 18, 19] [18, 19] [2, 9] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [3, 5, 14, 15, 16, 18, 19, 20, 21] [0, 2, 4, 6, 7, 8, 9, 10, 13, 17] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 3, 4, 8, 10, 11, 12, 13, 18, 19, 21] [3, 4] [2, 8, 10, 11, 12, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 4, 5, 14, 15, 16, 20] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 8, 10, 11, 12, 13, 18, 19, 21] [8, 13, 18, 19, 21] [2, 10, 11, 12] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 9, 10, 14, 15, 16, 20] [0, 4, 6, 7, 8, 13, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 0 [2, 10, 11, 12] [11, 12] [2, 10] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 5, 11, 12, 14, 15, 16, 20] [1, 2, 4, 6, 7, 8, 13, 17, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 5 [0, 2, 7, 9, 10, 17, 20] [0] [2, 7, 9, 10, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 5, 11, 12, 14, 15] [2, 4, 6, 7, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 5 [2, 7, 9, 10, 17, 20] [7, 9] [2, 10, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 7, 9, 11, 12, 14, 15, 21] [0, 2, 4, 6, 8, 10, 13, 17, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 5 [2, 10, 17, 20] [10] [2, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 10, 11, 12, 14, 15] [0, 2, 4, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 15 [0, 2, 7, 9, 10, 17, 20] [0] [2, 7, 9, 10, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 1, 3, 11, 12, 14, 15] [2, 4, 6, 7, 9, 10, 13, 17, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 15 [2, 7, 9, 10, 17, 20] [7, 9] [2, 10, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 7, 9, 11, 12, 14, 15, 21] [0, 2, 4, 6, 8, 10, 13, 17, 18, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 15 [2, 10, 17, 20] [10] [2, 17, 20] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 10, 11, 12, 14, 15] [0, 2, 4, 6, 7, 8, 9, 13, 17, 18, 19, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 20 [2, 9] [9] [2] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [1, 3, 5, 9, 11, 12, 14, 15, 16, 20] [0, 2, 4, 6, 7, 8, 10, 13, 17, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_30601.split hV 10 [3, 4, 8, 13, 18, 19, 21] [3, 4] [8, 13, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [0, 3, 4, 5, 9, 10, 14, 15, 16, 20] [1, 2, 7, 8, 11, 12, 13, 17, 18, 19, 21] (by decide)
  exact PEqualNP.Outside.L_lib_30601.leaf hK hV 3 17 [2, 3, 5, 14, 15, 16, 20] [0, 4, 6, 7, 8, 9, 10, 13, 17, 18, 19, 21] (by decide)

end PEqualNP.Outside.L_lib_30601

theorem PEqualNP.Outside.L_lib_30601 : (let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 14], [5, 6], [6, 16], [7, 18], [8, 20], [0, 21], [1, 10], [1, 2], [2, 12], [2, 3], [3, 4], [4, 15], [4, 5], [6, 17], [6, 7], [7, 19], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_30601.main
