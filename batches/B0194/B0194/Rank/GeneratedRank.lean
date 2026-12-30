module

public import B0194.Rank.SchurComplement

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {R : Type*} [Ring R] (S : Set R) {x y : R}

def Linearizable (x : R) : Prop :=
  ∀ U : Set R, S ⊆ U → HasLinearization S U →
    ∃ V : Set R, U ⊆ V ∧ HasLinearization S V ∧ x ∈ V

variable {S}

theorem linearizable_of_mem (hx : x ∈ S) : Linearizable S x :=
  fun U hs h => ⟨U, Set.Subset.rfl, h, hs hx⟩

theorem Linearizable.sub_mul (hz : 0 ∈ S) (ho : 1 ∈ S) {z : R}
    (hx : Linearizable S x) (hy : Linearizable S y) (ht : Linearizable S z) :
    Linearizable S (x - y * z) := by
  intro U hs h
  obtain ⟨V, hv, hV, hx'⟩ := hx U hs h
  obtain ⟨W, hw, hW, hy'⟩ := hy V (hs.trans hv) hV
  obtain ⟨Z, hu, hZ, ht'⟩ := ht W ((hs.trans hv).trans hw) hW
  have he := (hv.trans hw).trans hu
  have hi := hZ.insert_schur (he (hs hz)) (hu (hw hx')) (hu hy') ht'
    (he (hs ho)) (one_mul 1) (one_mul 1)
  rw [mul_one] at hi
  exact ⟨_, he.trans (Set.subset_insert _ _), hi, Set.mem_insert _ _⟩

theorem closure_linearization (hz : 0 ∈ S) (ho : 1 ∈ S) :
    HasLinearization S (Subring.closure S) := by
  classical
  have h0 := linearizable_of_mem hz
  have hs {x y : R} (hx : Linearizable S x) (hy : Linearizable S y) :
      Linearizable S (x - y) := by
    simpa using Linearizable.sub_mul hz ho hx hy (linearizable_of_mem ho)
  let L : Subring R := {
    carrier := {x | Linearizable S x}
    zero_mem' := h0
    one_mem' := linearizable_of_mem ho
    add_mem' := fun hx hy => by simpa using hs hx (hs h0 hy)
    neg_mem' := fun hx => by simpa using hs h0 hx
    mul_mem' := fun hx hy => by
      simpa using hs h0 (Linearizable.sub_mul hz ho h0 hx hy) }
  have hl : Subring.closure S ≤ L := Subring.closure_le.mpr fun _ => linearizable_of_mem
  intro m n A ha
  have hw (s : Finset (Fin m × Fin n)) :
      ∃ V : Set R, S ⊆ V ∧ HasLinearization S V ∧ ∀ j ∈ s, A j.1 j.2 ∈ V := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨S, Set.Subset.rfl, ?_, by simp⟩
      exact fun i j X hx => ⟨i, j, 0, X, hx, fun r => by simp⟩
    | @insert j s _ ih =>
      obtain ⟨U, hu, hU, hm⟩ := ih
      have hj : Linearizable S (A j.1 j.2) := hl (ha _ _)
      obtain ⟨V, hv, hV, hp⟩ := hj U hu hU
      refine ⟨V, hu.trans hv, hV, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hv (hm k hk)
  obtain ⟨V, _, hV, hm⟩ := hw Finset.univ
  exact hV m n A fun i j => hm (i, j) (Finset.mem_univ _)

variable {T : Type*} [Ring T] (f g : T →+* R) (p q : SylvesterRank R)

theorem le_of_fromRows
    (h : ∀ (m n : ℕ) (A B : Mat T m n),
      p.rankOf (fromRows (A.map f) (B.map g)) ≤ q.rankOf (fromRows (A.map f) (B.map g))) :
    p.LeOn q (Subring.closure ((f.range : Set R) ∪ g.range)) := by
  classical
  intro m n M hm
  obtain ⟨a, b, k, X, hx, he⟩ :=
    closure_linearization (S := (f.range : Set R) ∪ g.range)
      (Or.inl f.range.zero_mem) (Or.inl f.range.one_mem) m n M hm
  have hh (i : Fin a) (j : Fin b) : ∃ x y, X i j = f x - g y := by
    rcases hx i j with ⟨x, h'⟩ | ⟨y, h'⟩
    · exact ⟨x, 0, by simp [h']⟩
    · exact ⟨0, -y, by simp [h']⟩
  choose A B hab using hh
  let L := (Matrix.of A).map f
  let N := (Matrix.of B).map g
  have hl : L - N = X := Matrix.ext fun i j => (hab i j).symm
  let Z := fromBlocks L (1 : Mat R a a) N (1 : Mat R a a)
  have hc : p.rankOf Z ≤ q.rankOf Z := by
    let e := (Fintype.equivFin (Fin b ⊕ Fin a)).symm
    let C := fromCols (Matrix.of A) (1 : Mat T a a)
    let D := fromCols (Matrix.of B) (1 : Mat T a a)
    have hh' : fromRows ((C.submatrix id e).map f) ((D.submatrix id e).map g) =
        Z.submatrix (Equiv.refl _) e := by
      have ht : fromRows (C.map f) (D.map g) = Z := by
        ext (i | i) (j | j) <;> simp [Z, L, N, C, D, Matrix.one_apply]
      rw [← ht]
      ext (i | i) j <;> rfl
    have hu := h _ _ (C.submatrix id e) (D.submatrix id e)
    rwa [hh', rankOf_submatrix_equiv, rankOf_submatrix_equiv] at hu
  have hr (r : SylvesterRank R) : r.rankOf Z = r.rank M + k + a := by
    unfold Z
    rw [rankOf_schur _ _ _ _ _ 1 (Matrix.one_mul _) (Matrix.one_mul _),
      Matrix.one_mul, Matrix.one_mul, hl, rankOf_fin, he, Fintype.card_fin]
  rw [hr p, hr q] at hc
  linarith

end B0194.SylvesterRank
