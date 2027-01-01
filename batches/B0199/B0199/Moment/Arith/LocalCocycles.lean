module

public import B0199.Moment.Arith.LocalHoms

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open scoped Classical Pointwise

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

omit [Fact p.Prime] [NumberField F] in
theorem exists_embeddingAbove (w : InfinitePlace F) :
    ∃ j : L →+* ℂ, embeddingAbove L w = some j := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  let j₀ : L →ₐ[F] ℂ := IsAlgClosed.lift
  have hj : (j₀ : L →+* ℂ).comp (algebraMap F L) = w.embedding :=
    RingHom.ext fun x => j₀.commutes x
  have hex : ∃ ι : Option (L →+* ℂ), ∃ j, ι = some j ∧
      InfinitePlace.mk (j.comp (algebraMap F L)) = w :=
    ⟨some (j₀ : L →+* ℂ), j₀, rfl, by rw [hj]; exact InfinitePlace.mk_embedding w⟩
  obtain ⟨j, hj1, -⟩ := Classical.epsilon_spec hex
  exact ⟨j, hj1⟩

omit [Fact p.Prime] [NumberField F] [IsAlgClosure F L] in
theorem finite_infiniteDecomposition (j : L →+* ℂ) :
    Finite (infiniteDecomposition (F := F) L j) := by
  let t : infiniteDecomposition (F := F) L j → Bool := fun g =>
    decide (j.comp (g.1 : L →+* L) = j)
  refine Finite.of_injective t fun g₁ g₂ h => ?_
  have key : ∀ g : infiniteDecomposition (F := F) L j, j.comp (g.1 : L →+* L) = j ∨
      ComplexEmbedding.conjugate (j.comp (g.1 : L →+* L)) = j := by
    intro g
    have hg : ∀ x, ‖j (g.1 x)‖ = ‖j x‖ := g.2
    refine InfinitePlace.mk_eq_iff.mp (InfinitePlace.ext _ _ fun x => ?_)
    rw [InfinitePlace.apply, InfinitePlace.apply]
    exact hg x
  have happ : ∀ g : infiniteDecomposition (F := F) L j, ∀ x,
      (j.comp (g.1 : L →+* L)) x = j (g.1 x) := fun _ _ => rfl
  have h' : (j.comp (g₁.1 : L →+* L) = j ↔ j.comp (g₂.1 : L →+* L) = j) :=
    decide_eq_decide.mp h
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply j.injective
  rcases key g₁ with h1 | h1
  · rw [← happ, ← happ, h1, h'.mp h1]
  · rcases key g₂ with h2 | h2
    · rw [← happ, ← happ, h2, h'.mpr h2]
    · have e : starRingEnd ℂ (j (g₁.1 x)) = starRingEnd ℂ (j (g₂.1 x)) :=
        congrArg (fun φ : L →+* ℂ => φ x) (h1.trans h2.symm)
      exact (starRingEnd ℂ).injective e

omit [Fact p.Prime] in
theorem finite_decomposition_inr (w : InfinitePlace F) : Finite (decomposition L (.inr w)) := by
  obtain ⟨j, hj⟩ := exists_embeddingAbove (L := L) w
  have e : decomposition L (.inr w) = infiniteDecomposition L j := by
    show (embeddingAbove L w).elim ⊤ (infiniteDecomposition L) = _
    rw [hj]
    rfl
  rw [e]
  exact finite_infiniteDecomposition j

theorem exists_root_mem_sup (E : IntermediateField F L) :
    ∃ ζ : L, IsPrimitiveRoot ζ p ∧ ζ ∈ E ⊔ muField p F L := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  exact ⟨ζ, hζ, (le_sup_right : muField p F L ≤ E ⊔ muField p F L)
    (subset_adjoin F _ hζ.pow_eq_one)⟩

theorem decompositionHoms_finite (hin : CoreInputs p) (q : PrimeIdeal F) :
    {ψ : decomposition L (.inl q) →* Multiplicative (ZMod p) | IsLocallyConstant ψ}.Finite := by
  set D := decomposition L (.inl q) with hD
  set E := muField p F L with hE
  have hE': E ⊔ muField p F L = E := sup_idem _
  obtain ⟨ζ, hζ, hζE⟩ := exists_root_mem_sup (p := p) E
  rw [hE'] at hζE
  have := finiteIndex_fixingSubgroup E
  have hN := additiveHoms_decomposition_finite hin q E ⟨ζ, hζ, hζE⟩
  set N1 := E.fixingSubgroup.subgroupOf D with hN1
  have hfin : (additiveHoms D (ZMod p)).Finite := by
    refine finite_of_cosets N1 _ (hN.subset ?_) (fun _ a b => a + b) fun z hz r g _ => hz.2 r g
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz.1.comp_continuous continuous_subtype_val, fun g h => hz.2 g.1 h.1⟩
  refine Set.Finite.of_finite_image (f := fun ψ g => Multiplicative.toAdd (ψ g))
    (hfin.subset ?_) ?_
  · rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨hψ.comp Multiplicative.toAdd, fun g h => ?_⟩
    show Multiplicative.toAdd (ψ (g * h)) = Multiplicative.toAdd (ψ g) + Multiplicative.toAdd (ψ h)
    rw [map_mul, toAdd_mul]
  · intro ψ _ ψ' _ h
    exact MonoidHom.ext fun g => congrArg Multiplicative.ofAdd (congrFun h g)

theorem localCocycles_finite_inl (hin : CoreInputs p) (q : PrimeIdeal F) (M : Type)
    [AddCommGroup M] [Finite M] (ρ : decomposition L (.inl q) →* AddMonoid.End M)
    (Z : AddMonoid.End M) (hM : ∃ k : ℕ, Nat.card M = p ^ k)
    (hρ : ∀ x : M, IsLocallyConstant fun g => ρ g x)
    (ψ : decomposition L (.inl q) →* Multiplicative (ZMod p)) (hψ : IsLocallyConstant ψ) :
    {z : decomposition L (.inl q) → M | IsLocallyConstant z ∧
      ∀ g h, z (g * h) = z g + (Z ^ (Multiplicative.toAdd (ψ g)).val * ρ g) (z h)}.Finite := by
  obtain ⟨k, hk⟩ := hM
  let A : decomposition L (.inl q) → AddMonoid.End M := fun g =>
    Z ^ (Multiplicative.toAdd (ψ g)).val * ρ g
  have hA1 : A 1 = 1 := by simp [A]
  set U : Set (decomposition L (.inl q)) := {g | ∀ x, A g x = x} with hU
  have hUo : IsOpen U := by
    have e : U = ⋂ x : M, {g | A g x = x} := by
      ext g
      simp only [hU, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine isOpen_iInter_of_finite fun x => ?_
    exact (hψ.comp₂ (hρ x) fun a b => (Z ^ (Multiplicative.toAdd a).val) b).isOpen_fiber x
  obtain ⟨t, ht, htU⟩ := isOpen_induced_iff.mp hUo
  have h1t : (1 : Gal(L/F)) ∈ t := by
    have h1 : (1 : decomposition L (.inl q)) ∈ U := fun x => by rw [hA1]; rfl
    rw [← htU] at h1
    exact h1
  obtain ⟨E, hE, hEt⟩ := (krullTopology_mem_nhds_one_iff F L t).mp (ht.mem_nhds h1t)
  have : FiniteDimensional F E := hE
  obtain ⟨ζ, hζ, hζE⟩ := exists_root_mem_sup (p := p) E
  set E' := E ⊔ muField p F L with hE'
  have := finiteIndex_fixingSubgroup E'
  set N1 := E'.fixingSubgroup.subgroupOf (decomposition L (.inl q)) with hN1
  have hN1U : ∀ n : N1, (n : decomposition L (.inl q)) ∈ U := by
    intro n
    have hn : (n : decomposition L (.inl q)).1 ∈ E'.fixingSubgroup := n.2
    have hnE : (n : decomposition L (.inl q)).1 ∈ E.fixingSubgroup :=
      fixingSubgroup_antitone (le_sup_left : E ≤ E') hn
    have hnt : (n : decomposition L (.inl q)).1 ∈ t := hEt hnE
    rw [← htU]
    exact hnt
  have hhom := additiveHoms_finite N1 (additiveHoms_decomposition_finite hin q E' ⟨ζ, hζ, hζE⟩)
    k M hk
  refine finite_of_cosets N1 _ (hhom.subset ?_) (fun r a b => a + A r b)
    fun z hz r g _ => hz.2 r g
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨hz.1.comp_continuous continuous_subtype_val, fun g h => ?_⟩
  show z (g.1 * h.1) = z g.1 + z h.1
  rw [hz.2]
  congr 1
  exact hN1U g (z h.1)

theorem localCocycles_bound (hin : CoreInputs p) (v : Place F) (M : Type) [AddCommGroup M]
    [Finite M] (ρ : decomposition L v →* AddMonoid.End M) (Z : AddMonoid.End M)
    (hM : ∃ k : ℕ, Nat.card M = p ^ k) (hρ : ∀ x : M, IsLocallyConstant fun g => ρ g x) :
    ∃ N : ℕ, ∀ ψ : decomposition L v →* Multiplicative (ZMod p), IsLocallyConstant ψ →
      {z : decomposition L v → M | IsLocallyConstant z ∧
        ∀ g h, z (g * h) = z g + (Z ^ (Multiplicative.toAdd (ψ g)).val * ρ g) (z h)}.encard ≤
        N := by
  rcases v with q | w
  · have hΨ := decompositionHoms_finite (L := L) hin q
    refine ⟨hΨ.toFinset.sup fun ψ => {z : decomposition L (.inl q) → M | IsLocallyConstant z ∧
        ∀ g h, z (g * h) = z g + (Z ^ (Multiplicative.toAdd (ψ g)).val * ρ g) (z h)}.ncard,
      fun ψ hψ => ?_⟩
    rw [← (localCocycles_finite_inl hin q M ρ Z hM hρ ψ hψ).cast_ncard_eq]
    exact_mod_cast Finset.le_sup (f := fun ψ => {z : decomposition L (.inl q) → M |
      IsLocallyConstant z ∧
        ∀ g h, z (g * h) = z g + (Z ^ (Multiplicative.toAdd (ψ g)).val * ρ g) (z h)}.ncard)
      (hΨ.mem_toFinset.mpr hψ)
  · have : Finite (decomposition L (.inr w)) := finite_decomposition_inr w
    refine ⟨Nat.card (decomposition L (.inr w) → M), fun ψ _ => ?_⟩
    rw [← (Set.toFinite _).cast_ncard_eq]
    exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (Set.ncard_univ _)

theorem localCocycleFiniteness : LocalCocycleFiniteness := by
  intro D v M _ _ ρ Z hM hρ _ _
  exact localCocycles_bound D.inputs v M ρ Z hM hρ

end B0199.Moment.Arith
