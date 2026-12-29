module

public import B0189.Spectrum.Composition

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H : Graph} {ι κ : Type}

def sumEquiv (G H : Graph) :
    Fin (disjointUnion G H).n ≃ Fin G.n ⊕ Fin H.n :=
  (Fintype.equivFin (Fin G.n ⊕ Fin H.n)).symm

theorem classical_of_relations (e : Fin G.n ≃ ι) (f : Fin H.n ≃ κ)
    (R : ι → ι → Prop) (T : κ → κ → Prop)
    (hr : ∀ i j, G.rel i j ↔ R (e i) (e j)) (ht : ∀ i j, H.rel i j ↔ T (f i) (f j))
    (p : ι → κ) (hp : ∀ i j, T (p i) (p j) → R i j) : ClassicalCohomomorphism G H := by
  refine ⟨fun i => f.symm (p (e i)), fun i j hij he => hij ((hr _ _).mpr (hp _ _ ?_))⟩
  simpa using (ht _ _).mp he

theorem quantum_of_relations [Fintype κ] [DecidableEq κ] (e : Fin G.n ≃ ι) (f : Fin H.n ≃ κ)
    (R : ι → ι → Prop) (T : κ → κ → Prop)
    (hr : ∀ i j, G.rel i j ↔ R (e i) (e j)) (ht : ∀ i j, H.rel i j ↔ T (f i) (f j))
    {d : ℕ} (hd : 0 < d) (P : ι → κ → Matrix (Fin d) (Fin d) ℂ)
    (hs : ∀ i, ∑ y, P i y = 1)
    (hp : ∀ i y z, P i y * P i z = if y = z then P i y else 0)
    (ho : ∀ i j y z, ¬ R i j → T y z → P i y * P j z = 0)
    (hP : ∀ i y, IsSelfAdjoint (P i y)) : QuantumCohomomorphism G H := by
  refine ⟨d, hd, fun i y => P (e i) (f y), ⟨fun i => (f.sum_comp _).trans (hs _),
    fun i y z => ?_, fun i j y z hij hyz =>
      ho _ _ _ _ (mt (hr i j).mpr hij) ((ht y z).mp hyz)⟩, fun _ _ => hP _ _⟩
  simp only [hp, f.injective.eq_iff]

def productRelation (G K : Graph) (i j : Fin G.n × Fin K.n) :=
  G.rel i.1 j.1 ∧ K.rel i.2 j.2

theorem classical_product (K : Graph) (h : ClassicalCohomomorphism G H) :
    ClassicalCohomomorphism (strongProduct G K) (strongProduct H K) := by
  obtain ⟨p, hp⟩ := h
  refine classical_of_relations (productEquiv G K) (productEquiv H K)
    (productRelation G K) (productRelation H K) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (Prod.map p id) (fun i j he => ⟨?_, he.2⟩)
  exact Classical.byContradiction fun hn => hp _ _ hn he.1

theorem classical_sum (K : Graph) (h : ClassicalCohomomorphism G H) :
    ClassicalCohomomorphism (disjointUnion G K) (disjointUnion H K) := by
  obtain ⟨p, hp⟩ := h
  refine classical_of_relations (sumEquiv G K) (sumEquiv H K)
    (sumRel G K) (sumRel H K) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (Sum.map p id) ?_
  intro i j
  cases i <;> cases j <;> simp only [Sum.map_inl, Sum.map_inr, id_eq, sumRel]
  · exact fun he => Classical.byContradiction fun hn => hp _ _ hn he
  all_goals exact id

theorem quantum_product (K : Graph) (h : QuantumCohomomorphism G H) :
    QuantumCohomomorphism (strongProduct G K) (strongProduct H K) := by
  obtain ⟨d, hd, P, ⟨hs, hp, ho⟩, hP⟩ := h
  refine quantum_of_relations (productEquiv G K) (productEquiv H K)
    (productRelation G K) (productRelation H K) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    hd (fun i y => if i.2 = y.2 then P i.1 y.1 else 0) ?_ ?_ ?_ ?_
  · intro i
    rw [Fintype.sum_prod_type]
    simp [hs]
  · rintro ⟨i, a⟩ ⟨y, b⟩ ⟨z, c⟩
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c <;> simp [hac, hp]
    · simp [hab]
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨y, c⟩ ⟨z, e⟩ hij hyz
    dsimp only [productRelation] at *
    split_ifs with hac hbe
    · subst c e
      exact ho i j y z (fun he => hij ⟨he, hyz.2⟩) hyz.1
    all_goals simp
  · intro i y
    split
    · exact hP _ _
    · exact IsSelfAdjoint.zero _

end B0189

end
