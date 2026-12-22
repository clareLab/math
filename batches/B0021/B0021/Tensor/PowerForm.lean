module

public import B0021.Tensor.Rows

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

def powerLayout (D : ℕ) {N m : ℕ} (π : Equiv.Perm (Fin 4)) (p : Fin N → Graph)
    (f : Fin m → Fin N) : Fin m × (Fin 6 × Fin D) → Option (Fin 6) :=
  fun r => (graphLayout D (p (f r.1)) r.2).map (edgeMap π)

def powerForm (s D m : ℕ) {N : ℕ} (π : Equiv.Perm (Fin 4)) (p : Fin N → Graph) :
    Tensor ((Fin m → Fin N) × (Fin m × (Fin 6 × Fin D) → LocalIndex s)) ℕ :=
  directSum fun f => rowTensor s (powerLayout D π p f)

private theorem tensorPower_graphFamilyTensor (K : Type*) [CommSemiring K] (s D m : ℕ) [NeZero s]
    {N : ℕ} (π : Equiv.Perm (Fin 4)) (p : Fin N → Graph) :
    tensorPower (relabel π (castTensor K (graphFamilyTensor s D p))) m =
      castTensor K (reindex (piProdEquiv (Fin N) (Fin 6 × Fin D → LocalIndex s) m)
        (directSum fun f : Fin m → Fin N =>
          reindex (Equiv.curry (Fin m) (Fin 6 × Fin D) (LocalIndex s))
            (rowTensor s (powerLayout D π p f)))) := by
  rw [← castTensor_relabel, ← castTensor_tensorPower]
  congr 1
  unfold graphFamilyTensor
  rw [relabel_directSum, tensorPower_directSum]
  simp_rw [relabel_rowTensor, kronFamily_rowTensor]
  rfl

theorem restricts_powerForm (K : Type*) [CommSemiring K] (s D m : ℕ) [NeZero s] {N : ℕ}
    (π : Equiv.Perm (Fin 4)) (p : Fin N → Graph) :
    Restricts (tensorPower (relabel π (castTensor K (graphFamilyTensor s D p))) m)
      (castTensor K (powerForm s D m π p)) := by
  rw [tensorPower_graphFamilyTensor]
  refine restricts_cast K (restricts_trans (restricts_of_reindex _ _) ?_)
  exact restricts_directSum_embed (Equiv.refl _).toEmbedding fun f => restricts_of_reindex _ _

theorem restricts_of_powerForm (K : Type*) [CommSemiring K] (s D m : ℕ) [NeZero s] {N : ℕ}
    (π : Equiv.Perm (Fin 4)) (p : Fin N → Graph) :
    Restricts (castTensor K (powerForm s D m π p))
      (tensorPower (relabel π (castTensor K (graphFamilyTensor s D p))) m) := by
  rw [tensorPower_graphFamilyTensor]
  refine restricts_cast K (restricts_trans ?_ (restricts_reindex _ _))
  exact restricts_directSum_embed (Equiv.refl _).toEmbedding fun f => restricts_reindex _ _

private theorem count_powerLayout_eq (D : ℕ) {N m : ℕ} (π : Equiv.Perm (Fin 4))
    (p : Fin N → Graph) (f : Fin m → Fin N) (t : Option (Fin 6)) :
    #{r | powerLayout D π p f r = t} =
      ∑ j, #{r | (graphLayout D (p (f j)) r).map (edgeMap π) = t} :=
  count_prod (fun j r => (graphLayout D (p (f j)) r).map (edgeMap π)) t

theorem count_powerLayout (D : ℕ) {N m : ℕ} (π : Equiv.Perm (Fin 4)) (p : Fin N → Graph)
    (hp : ∀ k e, p k e ≤ D) (f : Fin m → Fin N) (e : Fin 6) :
    #{r | powerLayout D π p f r = some e} = ∑ j, mapGraph π (p (f j)) e := by
  rw [count_powerLayout_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [count_map_edgeMap, count_graphLayout D _ (hp (f j))]
  rfl

theorem count_none_powerLayout (D : ℕ) {N m : ℕ} (π : Equiv.Perm (Fin 4)) (p : Fin N → Graph)
    (hp : ∀ k e, p k e ≤ D) (f : Fin m → Fin N) :
    #{r | powerLayout D π p f r = none} + ∑ j, ∑ e, p (f j) e = m * (6 * D) := by
  have h : ∀ j, #{r | (graphLayout D (p (f j)) r).map (edgeMap π) = none} =
      #{r | graphLayout D (p (f j)) r = none} := fun j =>
    congrArg Finset.card (Finset.filter_congr fun r _ => by simp)
  rw [count_powerLayout_eq, Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ => count_none_graphLayout D (p (f j)) (hp (f j))]
  simp

theorem degree_powerLayout (D : ℕ) {N m : ℕ} (π : Equiv.Perm (Fin 4)) (p : Fin N → Graph)
    (hp : ∀ k e, p k e ≤ D) (f : Fin m → Fin N) (v : Fin 4) :
    degree (powerLayout D π p f) v = ∑ j, degrees (p (f j)) (π.symm v) := by
  refine (degree_prod (fun j r => (graphLayout D (p (f j)) r).map (edgeMap π)) v).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [degree_map_edgeMap, degree_graphLayout D _ (hp (f j))]

end

end B0021
