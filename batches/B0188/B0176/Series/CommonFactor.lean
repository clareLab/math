module

public import B0176.Series.FieldKernel

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u w

variable {K : Type u} [Field K] {X : Type w} {a b r : ℕ}

def LeftFactor (A : Mat (Series K X) a b) (P : Mat (Series K X) a r) : Prop :=
  ∃ Q : Mat (Series K X) r b, A = P * Q

theorem LeftFactor.trans {l : ℕ} {A : Mat (Series K X) a b}
    {P : Mat (Series K X) a r} {U : Mat (Series K X) a l}
    (h : LeftFactor A P) (h' : LeftFactor P U) : LeftFactor A U := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨D, rfl⟩ := h'
  exact ⟨D * Q, Matrix.mul_assoc _ _ _⟩

theorem exists_leftFactor {A : Mat (Series K X) a b} (hr : innerRank A = r) :
    ∃ P : Mat (Series K X) a r, LeftFactor A P := by
  subst r
  obtain ⟨P, Q, h, -⟩ := exists_eq_mul_injective A
  exact ⟨P, Q, h⟩

theorem exists_common_leftFactor {A : Mat (Series K X) a b} {P Q : Mat (Series K X) a r}
    (hr : innerRank A = r) (hp : LeftFactor A P) (hq : LeftFactor A Q) :
    ∃ U : Mat (Series K X) a r, LeftFactor P U ∧ LeftFactor Q U := by
  obtain ⟨B, hB⟩ := hp
  obtain ⟨D, hD⟩ := hq
  let M : Mat (Series K X) a (r + r) := Matrix.of fun i => Fin.append (P i) (Q i)
  let N : Mat (Series K X) (r + r) b := Matrix.of fun i t =>
    Fin.append (fun j => B j t) (fun j => -D j t) i
  have hMN : M * N = 0 := by
    refine Matrix.ext fun i t => ?_
    have he := congrFun (congrFun (hB.symm.trans hD) i) t
    simp only [Matrix.mul_apply] at he
    simp only [Matrix.mul_apply, M, N, Matrix.of_apply, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right, mul_neg, Finset.sum_neg_distrib, he, add_neg_cancel,
      Matrix.zero_apply]
  have hle : innerRank A ≤ innerRank N := by
    obtain ⟨U, V, hUV, -⟩ := exists_eq_mul_injective N
    have he : B = U.submatrix (Fin.castAdd r) id * V := by
      refine Matrix.ext fun i j => ?_
      have he := congrFun (congrFun hUV (Fin.castAdd r i)) j
      simpa [N, Matrix.mul_apply] using he
    exact innerRank_le_of_eq_mul (P * U.submatrix (Fin.castAdd r) id) V
      (by rw [Matrix.mul_assoc, ← he, hB])
  have hle' : innerRank A ≤ innerRank M := by
    obtain ⟨U, V, hUV, -⟩ := exists_eq_mul_injective M
    have he : P = U * V.submatrix id (Fin.castAdd r) := by
      refine Matrix.ext fun i j => ?_
      have he := congrFun (congrFun hUV i) (Fin.castAdd r j)
      simpa [M, Matrix.mul_apply] using he
    exact innerRank_le_of_eq_mul U (V.submatrix id (Fin.castAdd r) * B)
      (by rw [← Matrix.mul_assoc, ← he, hB])
  have hsum := isSylvesterDomain.2 M N hMN
  obtain ⟨U, V, hUV⟩ := exists_leftFactor (show innerRank M = r by omega)
  refine ⟨U, ⟨V.submatrix id (Fin.castAdd r), ?_⟩, ⟨V.submatrix id (Fin.natAdd r), ?_⟩⟩
  · refine Matrix.ext fun i j => ?_
    have he := congrFun (congrFun hUV i) (Fin.castAdd r j)
    simpa [M, Matrix.mul_apply] using he
  · refine Matrix.ext fun i j => ?_
    have he := congrFun (congrFun hUV i) (Fin.natAdd r j)
    simpa only [M, Matrix.mul_apply, Matrix.of_apply, Fin.append_right, Matrix.submatrix_apply,
      id_eq] using he

def InColumnSpace (P : Mat (Series K X) a r) (y : Fin a → Series K X) : Prop :=
  ∃ f, y = P *ᵥ f

def InFactor (A : Mat (Series K X) a b) (r : ℕ) (y : Fin a → Series K X) : Prop :=
  ∃ P : Mat (Series K X) a r, LeftFactor A P ∧ InColumnSpace P y

theorem InColumnSpace.trans {l : ℕ} {P : Mat (Series K X) a r} {U : Mat (Series K X) a l}
    {y : Fin a → Series K X} (h : InColumnSpace P y) (h' : LeftFactor P U) :
    InColumnSpace U y := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨D, rfl⟩ := h'
  exact ⟨D *ᵥ f, (Matrix.mulVec_mulVec _ _ _).symm⟩

theorem exists_leftFactor_family {A : Mat (Series K X) a b} (hr : innerRank A = r)
    {l : ℕ} (y : Fin l → Fin a → Series K X) (hy : ∀ i, InFactor A r (y i)) :
    ∃ P : Mat (Series K X) a r, LeftFactor A P ∧ ∀ i, InColumnSpace P (y i) := by
  induction l with
  | zero =>
    obtain ⟨P, hp⟩ := exists_leftFactor hr
    exact ⟨P, hp, fun i => Fin.elim0 i⟩
  | succ l ih =>
    obtain ⟨P, hp, hP⟩ := ih (fun i => y i.succ) (fun i => hy i.succ)
    obtain ⟨Q, hq, hQ⟩ := hy 0
    obtain ⟨U, hu, hu'⟩ := exists_common_leftFactor hr hp hq
    refine ⟨U, hp.trans hu, fun i => ?_⟩
    exact Fin.cases (hQ.trans hu') (fun j => (hP j).trans hu) i

end B0176.Series
