module

public import B0096.Construction.QuotientGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0096

noncomputable section

open Pointwise

theorem index_iInf_dvd {G : Type*} [Group G] {ι : Type*} [Fintype ι] (K : ι → Subgroup G)
    [∀ i, (K i).Normal] : (⨅ i, K i).index ∣ ∏ i, (K i).index := by
  let Ψ : G →* ∀ i, G ⧸ K i := MonoidHom.pi fun i => QuotientGroup.mk' (K i)
  have hker : Ψ.ker = ⨅ i, K i := by
    ext g
    simp only [Ψ, MonoidHom.mem_ker, Subgroup.mem_iInf, funext_iff, MonoidHom.pi_apply,
      Pi.one_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rw [← hker, Subgroup.index_ker]
  refine (Subgroup.card_subgroup_dvd_card Ψ.range).trans ?_
  rw [Nat.card_pi]
  simp only [Subgroup.index_eq_card, dvd_refl]

theorem card_semidirectProduct {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) :
    Nat.card (N ⋊[φ] H) = Nat.card N * Nat.card H := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ⟨fun x => (x.left, x.right), fun y => ⟨y.1, y.2⟩, fun _ => rfl,
    fun _ => rfl⟩

theorem exists_pow_of_dvd_prod {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, ∃ e, f i = p ^ e) {m : ℕ} (hm : m ∣ ∏ i ∈ s, f i) : ∃ e, m = p ^ e := by
  choose! e he using hf
  rw [Finset.prod_congr rfl he, Finset.prod_pow_eq_pow_sum] at hm
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 hm
  exact ⟨k, hk⟩

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (hL : IsInvariant (FreeGroup (Fin r)) L)

local notation "𝒜" => RightAngledArtinGroup (subdivisionGraph L)

theorem faceSmul_injective (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)
    (s : L.faces) : Function.Injective fun γ : FreeGroup (Fin r) => faceSmul hL γ s := by
  intro γ δ h
  have h' : (δ⁻¹ * γ) • s.1 = s.1 := by
    have e := congrArg (fun t : L.faces => δ⁻¹ • t.1) h
    simp only [faceSmul] at e
    rw [mul_smul, e, inv_smul_smul]
  have := eq_one_of_smul_finset_eq hfree (L.isRelLowerSet_faces.prop_of_mem s.2) h'
  rw [inv_mul_eq_one] at this
  exact this.symm

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem finite_setOf_adj (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) (s : L.faces) :
    {t : L.faces | t = s ∨ (subdivisionGraph L).Adj s t}.Finite := by
  obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces s.2).1
  have h1 : {t : L.faces | t.1 ∈ s.1.powerset}.Finite :=
    (s.1.powerset.finite_toSet.preimage Subtype.val_injective.injOn).subset fun _ ht => ht
  have h2 : {t : L.faces | v ∈ t.1}.Finite :=
    ((hloc v).preimage Subtype.val_injective.injOn).subset fun t ht => ⟨t.2, ht⟩
  refine (h1.union h2).subset ?_
  rintro t (rfl | h | h)
  · exact Or.inl (Finset.mem_powerset.2 le_rfl)
  · exact Or.inr (h.subset hv)
  · exact Or.inl (Finset.mem_powerset.2 h.subset)

theorem finite_setOf_faceSmul (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) (U : Finset L.faces) :
    {γ : FreeGroup (Fin r) | ∃ s ∈ U, ∃ t ∈ U,
      faceSmul hL γ t = s ∨ (subdivisionGraph L).Adj s (faceSmul hL γ t)}.Finite := by
  refine (Set.Finite.biUnion (s := (U : Set L.faces)) (t := fun s => ⋃ t ∈ (U : Set L.faces),
    (fun γ => faceSmul hL γ t) ⁻¹' {u | u = s ∨ (subdivisionGraph L).Adj s u}) U.finite_toSet
    fun s _ => Set.Finite.biUnion (s := (U : Set L.faces)) (t := fun t =>
      (fun γ => faceSmul hL γ t) ⁻¹' {u | u = s ∨ (subdivisionGraph L).Adj s u})
      U.finite_toSet fun t _ =>
        (finite_setOf_adj hloc s).preimage (faceSmul_injective hL hfree t).injOn).subset ?_
  rintro γ ⟨s, hs, t, ht, h⟩
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
  exact ⟨s, hs, t, ht, h⟩

theorem exists_finset_quotientGraphMap_ne_one
    (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) {a : 𝒜} (ha : a ≠ 1) :
    ∃ B : Finset (FreeGroup (Fin r)), ∀ Λ : Subgroup (FreeGroup (Fin r)),
      (∀ γ ∈ B, γ ∈ Λ → γ = 1) → quotientGraphMap hL Λ a ≠ 1 := by
  classical
  obtain ⟨U, a', rfl⟩ := RightAngledArtinGroup.exists_finset_mem_range a
  refine ⟨(finite_setOf_faceSmul hL hfree hloc U).toFinset, fun Λ hΛ => ?_⟩
  have hB : ∀ γ ∈ Λ, ∀ s ∈ U, ∀ t ∈ U,
      (faceSmul hL γ t = s ∨ (subdivisionGraph L).Adj s (faceSmul hL γ t)) → γ = 1 :=
    fun γ hγ s hs t ht h => hΛ γ ((Set.Finite.mem_toFinset _).2 ⟨s, hs, t, ht, h⟩) hγ
  have hinj : ∀ s ∈ U, ∀ t ∈ U,
      (Quotient.mk (faceSetoid hL Λ) t) = Quotient.mk _ s → t = s := by
    intro s hs t ht e
    obtain ⟨γ, hγ, e'⟩ := Quotient.exact e
    rw [← e', hB γ hγ s hs t ht (Or.inl e'), faceSmul_one]
  have hadj : ∀ s ∈ U, ∀ t ∈ U, (quotientGraph hL Λ).Adj (Quotient.mk _ s) (Quotient.mk _ t) →
      (subdivisionGraph L).Adj s t := by
    rintro s hs t ht ⟨-, s', t', e1, e2, h⟩
    obtain ⟨γ, hγ, rfl⟩ := Quotient.exact e1.symm
    obtain ⟨δ, hδ, rfl⟩ := Quotient.exact e2.symm
    have h' := (adj_faceSmul_iff hL γ⁻¹ _ _).2 h
    rw [← faceSmul_mul, ← faceSmul_mul, inv_mul_cancel, faceSmul_one] at h'
    have := hB (γ⁻¹ * δ) (Λ.mul_mem (Λ.inv_mem hγ) hδ) s hs t ht (Or.inr h')
    rwa [this, faceSmul_one] at h'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : RightAngledArtinGroup (quotientGraph hL Λ) →*
      RightAngledArtinGroup ((subdivisionGraph L).induce (U : Set L.faces)),
      ∀ x, ρ (PresentedGroup.of x) = if h : ∃ s : (U : Set L.faces),
        Quotient.mk (faceSetoid hL Λ) s.1 = x then PresentedGroup.of h.choose else 1 := by
    refine ⟨RightAngledArtinGroup.lift (fun x => if h : ∃ s : (U : Set L.faces),
      Quotient.mk (faceSetoid hL Λ) s.1 = x then PresentedGroup.of h.choose else 1) ?_,
      fun x => RightAngledArtinGroup.lift_of _ _ x⟩
    intro x y hxy
    by_cases hx : ∃ s : (U : Set L.faces), Quotient.mk (faceSetoid hL Λ) s.1 = x
    · by_cases hy : ∃ s : (U : Set L.faces), Quotient.mk (faceSetoid hL Λ) s.1 = y
      · rw [dite_eq_left hx, dite_eq_left hy]
        apply RightAngledArtinGroup.commute_of
        rw [← hx.choose_spec, ← hy.choose_spec] at hxy
        exact hadj _ hx.choose.2 _ hy.choose.2 hxy
      · rw [dite_eq_right hy]
        exact Commute.one_right _
    · rw [dite_eq_right hx]
      exact Commute.one_left _
  have hρq : ρ.comp ((quotientGraphMap hL Λ).comp
      (RightAngledArtinGroup.inclusion (U : Set L.faces))) = MonoidHom.id _ := by
    refine RightAngledArtinGroup.hom_ext fun u => ?_
    have hu : ∃ s : (U : Set L.faces), Quotient.mk (faceSetoid hL Λ) s.1 = Quotient.mk _ u.1 :=
      ⟨u, rfl⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, RightAngledArtinGroup.inclusion_of,
      quotientGraphMap_of, hρ, dite_eq_left hu, MonoidHom.id_apply]
    exact congrArg PresentedGroup.of (Subtype.ext (hinj _ u.2 _ hu.choose.2 hu.choose_spec))
  intro h1
  have h2 := DFunLike.congr_fun hρq a'
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1, map_one, MonoidHom.id_apply] at h2
  exact ha (by rw [← h2, map_one])

variable (Λ : Subgroup (FreeGroup (Fin r))) [Λ.Normal]

def quotientMulAut : FreeGroup (Fin r) →* MulAut (RightAngledArtinGroup (quotientGraph hL Λ)) where
  toFun γ :=
    { toFun := quotientAut hL Λ γ
      invFun := quotientAut hL Λ γ⁻¹
      left_inv := fun a => by
        rw [← quotientAut_mul, inv_mul_cancel, quotientAut_of_mem hL Λ Λ.one_mem]
      right_inv := fun a => by
        rw [← quotientAut_mul, mul_inv_cancel, quotientAut_of_mem hL Λ Λ.one_mem]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun a => quotientAut_of_mem hL Λ Λ.one_mem a
  map_mul' γ δ := MulEquiv.ext fun a => quotientAut_mul hL Λ γ δ a

theorem quotientMulAut_apply (γ : FreeGroup (Fin r))
    (a : RightAngledArtinGroup (quotientGraph hL Λ)) :
    quotientMulAut hL Λ γ a = quotientAut hL Λ γ a :=
  rfl

variable (N : Subgroup (RightAngledArtinGroup (quotientGraph hL Λ))) [N.Normal]
  (hN : ∀ (γ : FreeGroup (Fin r)) (a : RightAngledArtinGroup (quotientGraph hL Λ)), a ∈ N →
    quotientAut hL Λ γ a ∈ N)

omit [N.Normal] in
include hN in
theorem map_quotientMulAut (γ : FreeGroup (Fin r)) :
    N.map (quotientMulAut hL Λ γ : RightAngledArtinGroup (quotientGraph hL Λ) →*
      RightAngledArtinGroup (quotientGraph hL Λ)) = N := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun a ha => hN γ a ha) fun a ha => ?_
  refine ⟨quotientAut hL Λ γ⁻¹ a, hN γ⁻¹ a ha, ?_⟩
  change quotientAut hL Λ γ (quotientAut hL Λ γ⁻¹ a) = a
  rw [← quotientAut_mul, mul_inv_cancel, quotientAut_of_mem hL Λ Λ.one_mem]

def quotientMulAutMod : FreeGroup (Fin r) →*
    MulAut (RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) where
  toFun γ := QuotientGroup.congr N N (quotientMulAut hL Λ γ) (map_quotientMulAut hL Λ N hN γ)
  map_one' := MulEquiv.ext fun x => QuotientGroup.induction_on x fun a => by
    simp only [QuotientGroup.congr_mk, map_one, MulAut.one_apply]
  map_mul' γ δ := MulEquiv.ext fun x => QuotientGroup.induction_on x fun a => by
    simp only [QuotientGroup.congr_mk, map_mul, MulAut.mul_apply]

theorem quotientMulAutMod_mk (γ : FreeGroup (Fin r))
    (a : RightAngledArtinGroup (quotientGraph hL Λ)) :
    quotientMulAutMod hL Λ N hN γ (a : RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) =
      (quotientAut hL Λ γ a : RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) :=
  QuotientGroup.congr_mk _ _ _ (map_quotientMulAut hL Λ N hN γ) a

def quotientAction : FreeGroup (Fin r) ⧸ Λ →*
    MulAut (RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) :=
  QuotientGroup.lift Λ (quotientMulAutMod hL Λ N hN) fun γ hγ => by
    rw [MonoidHom.mem_ker]
    refine MulEquiv.ext fun x => QuotientGroup.induction_on x fun a => ?_
    simp only [quotientMulAutMod_mk, quotientAut_of_mem hL Λ hγ, MulAut.one_apply]

theorem quotientAction_mk (γ : FreeGroup (Fin r))
    (a : RightAngledArtinGroup (quotientGraph hL Λ)) :
    quotientAction hL Λ N hN (γ : FreeGroup (Fin r) ⧸ Λ)
      (a : RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) =
      (quotientAut hL Λ γ a : RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) := by
  rw [quotientAction, QuotientGroup.lift_mk, quotientMulAutMod_mk]

variable (Γ' : Subgroup (FreeGroup (Fin r)))

def chainHom : SemidirectGroup hL Γ' →*
    (RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) ⋊[quotientAction hL Λ N hN]
      (FreeGroup (Fin r) ⧸ Λ) :=
  SemidirectProduct.map ((QuotientGroup.mk' N).comp (quotientGraphMap hL Λ))
    ((QuotientGroup.mk' Λ).comp Γ'.subtype) fun γ => by
      refine MonoidHom.ext fun a => ?_
      change ((quotientGraphMap hL Λ (artinAction L hL γ a) :
          RightAngledArtinGroup (quotientGraph hL Λ)) : _ ⧸ N) =
        quotientAction hL Λ N hN ((γ : FreeGroup (Fin r)) : FreeGroup (Fin r) ⧸ Λ)
          (quotientGraphMap hL Λ a : RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N)
      rw [quotientAction_mk, quotientAut_quotientGraphMap]

theorem chainHom_left (g : SemidirectGroup hL Γ') :
    (chainHom hL Λ N hN Γ' g).left =
      (quotientGraphMap hL Λ g.left : RightAngledArtinGroup (quotientGraph hL Λ) ⧸ N) :=
  rfl

theorem chainHom_right (g : SemidirectGroup hL Γ') :
    (chainHom hL Λ N hN Γ' g).right = ((g.right : FreeGroup (Fin r)) : FreeGroup (Fin r) ⧸ Λ) :=
  rfl

theorem mem_ker_chainHom {g : SemidirectGroup hL Γ'} :
    g ∈ (chainHom hL Λ N hN Γ').ker ↔
      quotientGraphMap hL Λ g.left ∈ N ∧ (g.right : FreeGroup (Fin r)) ∈ Λ := by
  rw [MonoidHom.mem_ker, SemidirectProduct.ext_iff, chainHom_left, chainHom_right,
    SemidirectProduct.one_left, SemidirectProduct.one_right, QuotientGroup.eq_one_iff,
    QuotientGroup.eq_one_iff]

theorem index_ker_chainHom :
    (chainHom hL Λ N hN Γ').ker.index ∣ N.index * Λ.index := by
  rw [Subgroup.index_ker, Subgroup.index_eq_card N, Subgroup.index_eq_card Λ,
    ← card_semidirectProduct (quotientAction hL Λ N hN)]
  exact Subgroup.card_subgroup_dvd_card _

theorem exists_invariant_normal (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) [Λ.FiniteIndex] (p : ℕ) [Fact p.Prime]
    (X : Finset (RightAngledArtinGroup (quotientGraph hL Λ))) (hX : 1 ∉ X) :
    ∃ N : Subgroup (RightAngledArtinGroup (quotientGraph hL Λ)), N.Normal ∧
      (∃ e, N.index = p ^ e) ∧ (∀ x ∈ X, x ∉ N) ∧
      ∀ (γ : FreeGroup (Fin r)) a, a ∈ N → quotientAut hL Λ γ a ∈ N := by
  classical
  have := finite_faceQuotient hL Λ horb hloc
  have := Fintype.ofFinite (FaceQuotient hL Λ)
  have hH : ∀ x : X, ∃ H : Subgroup (RightAngledArtinGroup (quotientGraph hL Λ)),
      H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧ x.1 ∉ H := fun x =>
    exists_normal_pPower_not_mem (quotientGraph hL Λ) p (fun h => hX (h ▸ x.2))
  choose H hHn hHe hHx using hH
  have := Fintype.ofFinite (FreeGroup (Fin r) ⧸ Λ)
  let K : (FreeGroup (Fin r) ⧸ Λ) × X → Subgroup (RightAngledArtinGroup (quotientGraph hL Λ)) :=
    fun i => (H i.2).comap (quotientAut hL Λ i.1.out)
  have hKn : ∀ i, (K i).Normal := fun i => by
    have := hHn i.2
    exact Subgroup.normal_comap _
  have hmem : ∀ a, a ∈ ⨅ i, K i ↔ ∀ γ : FreeGroup (Fin r), ∀ x : X,
      quotientAut hL Λ γ a ∈ H x := by
    intro a
    rw [Subgroup.mem_iInf]
    constructor
    · intro h γ x
      obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Λ γ
      have := h ((γ : FreeGroup (Fin r) ⧸ Λ), x)
      simp only [K, Subgroup.mem_comap, hδ, quotientAut_mul,
        quotientAut_of_mem hL Λ δ.2] at this
      exact this
    · intro h i
      exact h _ _
  refine ⟨⨅ i, K i, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a ha g => (hmem _).2 fun γ x => by
      rw [map_mul, map_mul, map_inv]
      exact (hHn x).conj_mem _ ((hmem a).1 ha γ x) _⟩
  · refine exists_pow_of_dvd_prod (Fact.out) Finset.univ _ (fun i _ => ?_) (index_iInf_dvd K)
    obtain ⟨e, he⟩ := hHe i.2
    refine ⟨e, ?_⟩
    rw [← he]
    refine (H i.2).index_comap_of_surjective fun a => ⟨quotientAut hL Λ i.1.out⁻¹ a, ?_⟩
    rw [← quotientAut_mul, mul_inv_cancel, quotientAut_of_mem hL Λ Λ.one_mem]
  · intro x hx h
    have := (hmem x).1 h 1 ⟨x, hx⟩
    rw [quotientAut_of_mem hL Λ Λ.one_mem] at this
    exact hHx ⟨x, hx⟩ this
  · intro γ a ha
    refine (hmem _).2 fun δ x => ?_
    rw [← quotientAut_mul]
    exact (hmem a).1 ha _ x

omit [DecidableEq V] in
theorem countable_of_finite_orbits
    (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V)) : Countable V := by
  have hs : Function.Surjective fun x : FreeGroup (Fin r) ×
      MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V => x.1 • x.2.out := fun v =>
    ⟨(orbitCoordinate (Γ := FreeGroup (Fin r)) v, Quotient.mk _ v), orbitCoordinate_smul_out v⟩
  exact hs.countable

theorem exists_residualChain (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)
    (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite) (Λ : ℕ → Subgroup (FreeGroup (Fin r)))
    (hΛ : IsResidualChain Λ) (p : ℕ) [Fact p.Prime] :
    ∃ c : ℕ → Subgroup (SemidirectGroup hL Γ'), IsResidualChain c ∧
      (∀ j, (c j).comap SemidirectProduct.inr = (Λ j).subgroupOf Γ') ∧
      ((∀ j, ∃ e, (Λ j).index = p ^ e) → ∀ j, ∃ e, (c j).index = p ^ e) := by
  classical
  have := countable_of_finite_orbits horb
  obtain ⟨enum, henum⟩ := exists_surjective_nat 𝒜
  have hK : ∀ j, ∃ K : Subgroup (SemidirectGroup hL Γ'), K.Normal ∧ K.FiniteIndex ∧
      ((∀ i, ∃ e, (Λ i).index = p ^ e) → ∃ e, K.index = p ^ e) ∧
      (∀ γ : Γ', SemidirectProduct.inr γ ∈ K ↔ (γ : FreeGroup (Fin r)) ∈ Λ j) ∧
      ∀ g ∈ K, (g.right : FreeGroup (Fin r)) ∈ Λ j ∧ ∀ m ≤ j,
        quotientGraphMap hL (Λ j) g.left = quotientGraphMap hL (Λ j) (enum m) →
          quotientGraphMap hL (Λ j) (enum m) = 1 := by
    intro j
    have := hΛ.1 j
    have := hΛ.2.1 j
    obtain ⟨N, hNn, ⟨eN, heN⟩, hNX, hNinv⟩ := exists_invariant_normal hL (Λ j) horb hloc p
      (((Finset.range (j + 1)).image fun m => quotientGraphMap hL (Λ j) (enum m)).erase 1)
      (Finset.notMem_erase 1 _)
    have hdvd := index_ker_chainHom hL (Λ j) N hNinv Γ'
    refine ⟨(chainHom hL (Λ j) N hNinv Γ').ker, inferInstance, ⟨fun h0 => ?_⟩, fun hp => ?_,
      fun γ => ?_, fun g hg => ?_⟩
    · rw [h0, zero_dvd_iff, heN] at hdvd
      exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
        (Subgroup.FiniteIndex.index_ne_zero) hdvd
    · obtain ⟨eΛ, heΛ⟩ := hp j
      rw [heN, heΛ, ← pow_add] at hdvd
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
      exact ⟨k, hk⟩
    · rw [mem_ker_chainHom, SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one]
      exact ⟨fun h => h.2, fun h => ⟨N.one_mem, h⟩⟩
    · rw [mem_ker_chainHom] at hg
      refine ⟨hg.2, fun m hm heq => ?_⟩
      by_contra hne
      exact hNX _ (Finset.mem_erase.2 ⟨hne, Finset.mem_image.2
        ⟨m, Finset.mem_range.2 (by omega), rfl⟩⟩) (heq ▸ hg.1)
  choose K hKn hKf hKp hKinr hKmem using hK
  have hall : ∀ g, g ∈ ⨅ j, ⨅ i : Fin (j + 1), K i → ∀ i, g ∈ K i := fun g hg i =>
    Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg i) ⟨i, Nat.lt_succ_self i⟩
  refine ⟨fun j => ⨅ i : Fin (j + 1), K i, ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩, fun j => ?_,
    fun hp j => ?_⟩
  · exact ⟨fun a ha g => Subgroup.mem_iInf.2 fun i =>
      (hKn i).conj_mem _ (Subgroup.mem_iInf.1 ha i) g⟩
  · exact Subgroup.finiteIndex_iInf fun i => hKf i
  · intro j j' hjj'
    exact le_iInf fun i => iInf_le (fun i' : Fin (j' + 1) => K i')
      ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
  · refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
    have hr : (g.right : FreeGroup (Fin r)) = 1 := by
      have h1 : (g.right : FreeGroup (Fin r)) ∈ ⨅ i, Λ i :=
        Subgroup.mem_iInf.2 fun i => (hKmem i g (hall g hg i)).1
      rwa [hΛ.2.2.2, Subgroup.mem_bot] at h1
    have hl : g.left = 1 := by
      by_contra hne
      obtain ⟨m, hm⟩ := henum g.left
      obtain ⟨B, hB⟩ := exists_finset_quotientGraphMap_ne_one hL hfree hloc hne
      have hev : ∀ᶠ j in Filter.atTop, ∀ γ ∈ B, γ ∈ Λ j → γ = 1 := by
        refine (Filter.eventually_all_finset B).2 fun γ _ => ?_
        by_cases hγ : γ = 1
        · exact Filter.Eventually.of_forall fun _ _ => hγ
        · have h1 : γ ∉ ⨅ i, Λ i := by
            rw [hΛ.2.2.2, Subgroup.mem_bot]
            exact hγ
          obtain ⟨i₀, hi₀⟩ : ∃ i₀, γ ∉ Λ i₀ :=
            not_forall.1 fun hc => h1 (Subgroup.mem_iInf.2 hc)
          exact Filter.eventually_atTop.2 ⟨i₀, fun j hj hγj => absurd (hΛ.2.2.1 hj hγj) hi₀⟩
      obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 hev
      have hq := hB (Λ (max j₀ m)) (hj₀ _ (le_max_left _ _))
      have h2 := (hKmem (max j₀ m) g (hall g hg _)).2 m (le_max_right _ _) (by rw [hm])
      rw [hm] at h2
      exact hq h2
    exact SemidirectProduct.ext hl (Subtype.ext hr)
  · ext γ
    rw [Subgroup.mem_comap, Subgroup.mem_iInf, Subgroup.mem_subgroupOf]
    exact ⟨fun h => (hKinr j γ).1 (h ⟨j, Nat.lt_succ_self j⟩),
      fun h i => (hKinr i γ).2 (hΛ.2.2.1 (Nat.le_of_lt_succ i.2) h)⟩
  · have : ∀ i : Fin (j + 1), (K i).Normal := fun i => hKn i
    exact exists_pow_of_dvd_prod Fact.out Finset.univ (fun i : Fin (j + 1) => (K i).index)
      (fun i _ => hKp i hp) (index_iInf_dvd fun i : Fin (j + 1) => K i)

end

end B0096
