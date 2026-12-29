module

public import B0188.ProP.ColumnCoordinates

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Module LinearMap Matrix

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] {H : Type w} [Group H]
  {a b : ℕ} (f : C →* H) (hs : Function.Surjective f)

include hs in
theorem mapDomainAlgHom_onto (k : Type u) [Field k] :
    Function.Surjective (mapDomainAlgHom k k f) := by
  intro y
  choose r hr using hs
  refine ⟨∑ h ∈ y.coeff.support, y.coeff h • single (r h) 1, ?_⟩
  rw [map_sum]
  simp only [map_smul, mapDomainAlgHom_apply, mapDomain_single, hr]
  exact (eq_sum_smul_single y).symm

include hs in
theorem map_matrixColumns (A : Mat (MonoidAlgebra k C) a b) :
    (range (matrixColumns A)).map (quotientColumns f k a) =
      range (matrixColumns (A.map (mapDomainAlgHom k k f))) := by
  have he (x : Fin b → MonoidAlgebra k C) :
      quotientColumns f k a (matrixColumns A x) =
        matrixColumns (A.map (mapDomainAlgHom k k f)) (quotientColumns f k b x) := by
    funext i
    change mapDomainAlgHom k k f (matrixColumns A x i) = _
    simp only [matrixColumns_apply, map_sum, map_mul, Matrix.map_apply]
    rfl
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (he x).symm⟩
  · rintro _ ⟨x, rfl⟩
    choose y hy using fun j => mapDomainAlgHom_onto f hs k (x j)
    have h : quotientColumns f k b y = x := funext hy
    exact ⟨_, mem_range_self (matrixColumns A) y, by rw [he, h]⟩

include hs in
theorem map_columnAction (y : Fin a → MonoidAlgebra k C) :
    (range (columnAction y)).map (quotientColumns f k a) =
      range (columnAction (quotientColumns f k a y)) := by
  have he (v : MonoidAlgebra k C) :
      quotientColumns f k a (columnAction y v) =
        columnAction (quotientColumns f k a y) (mapDomainAlgHom k k f v) :=
    funext fun i => map_mul (mapDomainAlgHom k k f) (y i) v
  apply le_antisymm
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, (he v).symm⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := mapDomainAlgHom_onto f hs k x
    exact ⟨_, mem_range_self (columnAction y) v, he v⟩

def adjoinColumn {S : Type*} (A : Mat S a b) (y : Fin a → S) : Mat S a (b + 1) :=
  Matrix.of fun i => Fin.cons (y i) (A i)

theorem matrixColumns_adjoinColumn (A : Mat (MonoidAlgebra k C) a b)
    (y : Fin a → MonoidAlgebra k C) :
    range (matrixColumns (adjoinColumn A y)) =
      range (matrixColumns A) ⊔ range (columnAction y) := by
  have he (x : Fin (b + 1) → MonoidAlgebra k C) :
      matrixColumns (adjoinColumn A y) x = matrixColumns A (Fin.tail x) + columnAction y (x 0) := by
    funext i
    rw [matrixColumns_apply, Fin.sum_univ_succ, Pi.add_apply, matrixColumns_apply, add_comm]
    simp only [adjoinColumn, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rfl
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [he]
    exact Submodule.mem_sup.mpr ⟨_, mem_range_self _ _, _, mem_range_self _ _, rfl⟩
  · intro z hz
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨Fin.cons v x, by rw [he, Fin.tail_cons, Fin.cons_zero]⟩

include hs in
theorem rank_cyclic_column_le [Fintype C] [Fintype H] {p : ℕ} [Fact p.Prime] [CharP k p]
    (g : C) (hk : f.ker ≤ Subgroup.zpowers g)
    (hc : g ∈ Subgroup.center C) {s n m : ℕ} (hg : g ^ (p ^ m) = 1) (hm : s + n + 1 = p ^ m)
    (hd : Fintype.card C = p ^ m * Fintype.card H)
    (A : Mat (MonoidAlgebra k C) a b) (y : Fin a → MonoidAlgebra k C)
    (T : Submodule k ((Fin a → MonoidAlgebra k C) ⧸ range (matrixColumns A)))
    (ht : ∀ v, (range (matrixColumns A)).mkQ (fun i => y i * ((single g 1 - 1) ^ s * v)) ∈ T) :
    let B := A.map (mapDomainAlgHom k k f)
    (n + 1) * (regularMatrix (adjoinColumn B (quotientColumns f k a y))).rank +
      s * (regularMatrix B).rank ≤ finrank k T + (regularMatrix A).rank := by
  have h := finrank_cyclic_column_le f g hs hk hc hg hm hd _ (mul_mem_matrixColumns A) y T ht
  rw [Submodule.map_sup, map_matrixColumns f hs, map_columnAction f hs,
    ← matrixColumns_adjoinColumn, finrank_matrixColumns, finrank_matrixColumns,
    finrank_matrixColumns] at h
  exact h

end B0188
