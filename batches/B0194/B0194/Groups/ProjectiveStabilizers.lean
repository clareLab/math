module

public import B0194.Groups.ProjectiveCoefficients

@[expose] public noncomputable section

namespace B0194

universe u

namespace ProjectiveGeneralLinearGroupTwo

variable {k : Type u} [Field k] {L : Subgroup (ProjectiveGeneralLinearGroupTwo k)}

theorem finite_stabilizers_of_bounds {R : Subring k}
    (f : L → Matrix.GeneralLinearGroup (Fin 2) k) (hf : ∀ a, projection k (f a) = a.val)
    (hr : ∀ a, f a ∈ entriesSubgroup R)
    {n : ℕ} (w : Fin n → k → ℤ)
    (hs : ∀ b : Fin n → ℤ, {z : k | z ∈ R ∧ ∀ i, w i z ≤ b i}.Finite)
    (ht : ∀ i, ∃ T : TreeAction L, ∀ v, ∃ b : ℤ, ∀ a ∈ T.stab v,
      ∀ p q r t, w i (conjugationEntry (f a) p q r t) ≤ b) :
    HasFiniteStabilizerImages (MonoidHom.id L) := by
  classical
  choose T hT using ht
  refine ⟨n, T, ?_⟩
  intro M hm
  choose v hv using hm
  choose b hb using fun i => hT i (v i)
  rw [Subgroup.map_id]
  refine finite_of_conjugation_entries f hf M (hs b) ?_
  intro a ha p q r t
  exact ⟨R.mul_mem ((hr a).1 p r) ((hr a).2 t q),
    fun i => hb i a (hv i ha) p q r t⟩

def HasBoundedConjugationActions (k : Type u) [Field k] : Prop :=
  ∀ s : Set k, s.Finite → ∃ (n : ℕ) (w : Fin n → k → ℤ),
    (∀ b : Fin n → ℤ, {z : k | z ∈ Subring.closure s ∧ ∀ i, w i z ≤ b i}.Finite) ∧
    ∀ (L : Subgroup (ProjectiveGeneralLinearGroupTwo k))
      (f : L → Matrix.GeneralLinearGroup (Fin 2) k), (∀ a, projection k (f a) = a.val) →
      (∀ a, f a ∈ entriesSubgroup (Subring.closure s)) →
      ∀ i, ∃ T : TreeAction L, ∀ v, ∃ b : ℤ, ∀ a ∈ T.stab v,
        ∀ p q r t, w i (conjugationEntry (f a) p q r t) ≤ b

theorem finite_stabilizers (h : HasBoundedConjugationActions k) (hl : L.FG) :
    HasFiniteStabilizerImages (MonoidHom.id L) := by
  obtain ⟨s, hs, f, hf, he⟩ := exists_lifts hl
  obtain ⟨_, w, hw, ht⟩ := h s hs
  exact finite_stabilizers_of_bounds f hf he w hw (ht L f hf he)

theorem of_finite_closure
    (hk : ∀ s : Set k, s.Finite → (Subring.closure s : Set k).Finite) :
    HasBoundedConjugationActions k := by
  intro s hs
  refine ⟨0, Fin.elim0, fun _ => (hk s hs).subset fun _ h => h.1, ?_⟩
  exact fun _ _ _ _ i => i.elim0

end ProjectiveGeneralLinearGroupTwo

open ProjectiveGeneralLinearGroupTwo

variable {ι κ : Type} [Fintype ι] [Fintype κ] (k : ι → Type u) (k' : κ → Type u)
  [∀ i, Field (k i)] [∀ j, Field (k' j)]

theorem classQ_of_bounded_conjugation (ha : ∀ i, HasBoundedConjugationActions (k i))
    (hb : ∀ j, HasBoundedConjugationActions (k' j))
    (H : Subgroup (((i : ι) → Matrix.GeneralLinearGroup (Fin 2) (k i)) ×
      ((j : κ) → ProjectiveGeneralLinearGroupTwo (k' j)))) (ht : IsTorsionFree H) :
    ClassQ H :=
  classQ_of_projective_products (fun i => Matrix.GeneralLinearGroup (Fin 2) (k i))
    (fun j => ProjectiveGeneralLinearGroupTwo (k' j))
    (fun i _ => finite_stabilizers (ha i)) (fun j _ => finite_stabilizers (hb j)) H ht

theorem classQ_of_finite_subring_closures
    (ha : ∀ i, ∀ s : Set (k i), s.Finite → (Subring.closure s : Set (k i)).Finite)
    (hb : ∀ j, ∀ s : Set (k' j), s.Finite → (Subring.closure s : Set (k' j)).Finite)
    (H : Subgroup (((i : ι) → Matrix.GeneralLinearGroup (Fin 2) (k i)) ×
      ((j : κ) → ProjectiveGeneralLinearGroupTwo (k' j)))) (ht : IsTorsionFree H) :
    ClassQ H :=
  classQ_of_bounded_conjugation k k' (fun i => of_finite_closure (ha i))
    (fun j => of_finite_closure (hb j)) H ht

end B0194
