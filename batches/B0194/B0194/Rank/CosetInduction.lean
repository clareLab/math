module

public import B0194.Rank.FiniteIndexRestriction
public import B0194.Rank.EquivariantSelection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace Matrix
open scoped Classical

universe u

variable {G : Type u} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x)
  (P : Finset (G ⧸ H)) (hp : ∀ x, x ∈ P)
  {ι : Type u} [Fintype ι]

def cosetMatrix (ι : Type u) : Matrix (P × ι) ι (MonoidAlgebra ℂ G) :=
  fun p j => if j = p.2 then MonoidAlgebra.single (c p.1)⁻¹ 1 else 0

theorem cosetMatrix_apply (x : L2 (ι × G)) (g : G) :
    homRestrict H.subtype_injective (P × ι)
      (rightTranslate g (convolveCLM (cosetMatrix c P ι) x)) =
        cosetRestrict c hc P ι (rightTranslate g x) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨⟨a, j⟩, h⟩ := p
  rw [homRestrict_apply, rightTranslate_apply, convolveCLM_apply, cosetRestrict_apply,
    rightTranslate_apply, convolve_eq_sum_lmul]
  simp [cosetMatrix, lmul_ite_single, mul_assoc]

theorem cosetSpace_comap (X : InvariantSubspace ι G) :
    comapInv (convolveCLM (cosetMatrix c P ι)) (convolveCLM_commutes _)
      (induced H.subtype_injective (cosetSpace c hc P hp X)) = X := by
  apply Subtype.ext
  ext x
  change (∀ g, cosetExtend c hc P ι (homRestrict H.subtype_injective (P × ι)
    (rightTranslate g (convolveCLM (cosetMatrix c P ι) x))) ∈ X.1) ↔ _
  simp only [cosetMatrix_apply c hc, cosetExtend_cosetRestrict c hc P hp]
  exact ⟨fun h => by simpa only [rightTranslate_one] using h 1, fun h g => X.2.2 g x h⟩

theorem ppClosure_cosetSpace_iff (X : InvariantSubspace ι G) :
    PPClosure (cosetSpace c hc P hp X) ↔ PPClosure X := by
  refine ⟨fun h => ?_, fun h => h.coset c hc P hp⟩
  have he := (h.induce H.subtype_injective).comap (cosetMatrix c P ι)
  rwa [cosetSpace_comap] at he

omit [Fintype ι]

theorem cosetSpace_inf (X Y : InvariantSubspace ι G) :
    cosetSpace c hc P hp (X ⊓ Y) = cosetSpace c hc P hp X ⊓ cosetSpace c hc P hp Y := by
  apply Subtype.ext
  rw [val_inf]
  change (X ⊓ Y).1.comap (cosetExtend c hc P ι).toLinearMap = _
  rw [val_inf]
  rfl

theorem cosetSpace_le_iff (X Y : InvariantSubspace ι G) :
    cosetSpace c hc P hp X ≤ cosetSpace c hc P hp Y ↔ X ≤ Y := by
  constructor
  · intro h x hx
    have hh : cosetExtend c hc P ι (cosetRestrict c hc P ι x) ∈ X.1 →
        cosetExtend c hc P ι (cosetRestrict c hc P ι x) ∈ Y.1 := fun hv => h hv
    rw [cosetExtend_cosetRestrict c hc P hp] at hh
    exact hh hx
  · intro h x hx
    exact h hx

theorem exists_cosetSpace_of_invariant (Z : InvariantSubspace (P × ι) H)
    (hz : ∀ g : G, ∀ y ∈ Z.1, cosetRestrict c hc P ι
      (rightTranslate g (cosetExtend c hc P ι y)) ∈ Z.1) :
    ∃ X : InvariantSubspace ι G, cosetSpace c hc P hp X = Z := by
  let X : InvariantSubspace ι G :=
    ⟨Z.1.comap (cosetRestrict c hc P ι).toLinearMap,
      Z.2.1.preimage (cosetRestrict c hc P ι).continuous, fun g x hx => by
        have h := hz g (cosetRestrict c hc P ι x) hx
        rwa [cosetExtend_cosetRestrict c hc P hp] at h⟩
  refine ⟨X, Subtype.ext ?_⟩
  ext y
  change cosetRestrict c hc P ι (cosetExtend c hc P ι y) ∈ Z.1 ↔ _
  rw [cosetRestrict_cosetExtend]

end B0194
