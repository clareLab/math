module

public import B0199.Moment.Arith.PowerClassCount
public import B0199.Moment.Arith.UnramifiedCharacters

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open scoped Classical

theorem cocycle_one_eq_zero {G U : Type} [Group G] [AddCommGroup U] [DistribMulAction G U]
    (z : G → U) (hz : ∀ g h, z (g * h) = z g + g • z h) : z 1 = 0 := by
  have h := hz 1 1
  rw [one_mul, one_smul] at h
  exact left_eq_add.mp h

theorem cocycle_conj_eq_zero {G U : Type} [Group G] [AddCommGroup U] [DistribMulAction G U]
    (z : G → U) (hz : ∀ g h, z (g * h) = z g + g • z h) (w h : G) (hw : z w = 0)
    (htw : ∀ x : U, w • x = x) : z (h * w * h⁻¹) = 0 := by
  rw [hz, hz, hw, smul_zero, add_zero, mul_smul, htw, ← hz, mul_inv_cancel,
    cocycle_one_eq_zero z hz]

theorem cocycleCountP : CocycleCountP := by
  intro p _ F L _ _ _ _ _ S K hfd hgal hμ hram U _ _ _ _ htriv
  have : FiniteDimensional F K := hfd
  have : IsGalois F K := hgal
  have : NumberField K := NumberField.of_module_finite F K
  have hpos := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  have hKL : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  obtain ⟨ζL, hζL⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  have hμK : ∃ ζ : K, IsPrimitiveRoot ζ p :=
    ⟨⟨ζL, hμ ζL hζL.pow_eq_one⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap K L)
      hζL (algebraMap K L).injective⟩
  set N := K.fixingSubgroup with hN
  have : Finite (Gal(L/F) ⧸ N) := Subgroup.quotient_finite_of_isOpen N K.fixingSubgroup_isOpen
  have : Fintype (Gal(L/F) ⧸ N) := Fintype.ofFinite _
  have : Fintype U := Fintype.ofFinite U
  have : Module.Finite (ZMod p) U := Module.Finite.of_finite
  set d := Module.finrank (ZMod p) U
  let bU := Module.finBasis (ZMod p) U
  let Φ : Gal(L/K) → Gal(L/F) := fun σ => σ.restrictScalars F
  have hΦN : ∀ σ, Φ σ ∈ N := fun σ => (K.fixingSubgroupEquiv.symm σ).2
  have hΦc : Continuous Φ := continuous_restrictScalars K
  set c₀ := (powerClassSet p K ∅).ncard with hc₀
  set m := Fintype.card (Gal(L/F) ⧸ N) with hm
  set e := Module.finrank F K with he
  let A : ℕ := Fintype.card U ^ m * c₀ ^ d * p ^ (e * d * S.card)
  let B : ℕ := p ^ (e * d)
  refine ⟨A + B, fun t => ?_⟩
  set TK := B0198.Moment.Arith.primesAbove K (S ∪ t) with hTK
  set V := {ψ : PChar p K L | ∀ Q : PrimeIdeal K, Q ∉ TK →
    ∀ g ∈ (primeAbove L Q).inertia Gal(L/K), ψ.1 g = 1} with hV
  have hVle : V.encard ≤ ((c₀ * p ^ TK.card : ℕ) : ℕ∞) :=
    (encard_unramified_le hμK TK).trans (by exact_mod_cast ncard_powerClassSet_le TK)
  have hVfin : V.Finite := Set.finite_of_encard_le_coe hVle
  have hVn : V.ncard ≤ c₀ * p ^ TK.card := by
    have h := hVfin.cast_ncard_eq ▸ hVle
    exact_mod_cast h
  set Z := {z : Gal(L/F) → U | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + g • z h) ∧
      ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
        ∀ g ∈ (primeAbove L q).inertia Gal(L/F), z g = 0} with hZ
  let Ψ : (Gal(L/F) → U) → (Gal(L/F) ⧸ N → U) × (Fin d → Gal(L/K) → Multiplicative (ZMod p)) :=
    fun z => (fun c => z c.out, fun i σ => Multiplicative.ofAdd (bU.coord i (z (Φ σ))))
  set Vf := (hVfin.image fun ψ : PChar p K L => (ψ.1 : Gal(L/K) → Multiplicative (ZMod p))).toFinset
    with hVf
  set W := (Finset.univ : Finset (Gal(L/F) ⧸ N → U)) ×ˢ Fintype.piFinset fun _ : Fin d => Vf
    with hW
  have hzN : ∀ z ∈ Z, ∀ σ τ : Gal(L/K), z (Φ (σ * τ)) = z (Φ σ) + z (Φ τ) := by
    intro z hz σ τ
    rw [show Φ (σ * τ) = Φ σ * Φ τ from rfl, hz.2.1, htriv _ (hΦN σ)]
  have hmaps : ∀ z ∈ Z, Ψ z ∈ (W : Set _) := by
    intro z hz
    rw [Finset.mem_coe, hW, Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    let φi : Gal(L/K) →* Multiplicative (ZMod p) :=
      { toFun := fun σ => Multiplicative.ofAdd (bU.coord i (z (Φ σ)))
        map_one' := by
          show Multiplicative.ofAdd (bU.coord i (z 1)) = 1
          rw [cocycle_one_eq_zero z hz.2.1, map_zero, ofAdd_zero]
        map_mul' := fun σ τ => by
          rw [hzN z hz σ τ, map_add, ofAdd_add] }
    let ψ : PChar p K L :=
      ⟨φi, (hz.1.comp_continuous hΦc).comp fun u => Multiplicative.ofAdd (bU.coord i u)⟩
    have hψV : ψ ∈ V := by
      intro Q hQ g hg
      show Multiplicative.ofAdd (bU.coord i (z (Φ g))) = 1
      set q := B0198.Moment.Arith.primeBelow K Q with hq
      have hqst : q ∉ S ∪ t := fun h => hQ ((B0198.Moment.Arith.mem_primesAbove K _ Q).mpr h)
      have hqS : q ∉ S := fun h => hqst (Finset.mem_union_left _ h)
      have hqt : q ∉ t := fun h => hqst (Finset.mem_union_right _ h)
      obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) Q
      have : (primeAbove L Q).LiesOver q.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
      obtain ⟨hP₀, hlies₀⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
      obtain ⟨h, hh⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy F L q
        (primeAbove L q) (primeAbove L Q) hP₀ hlies₀ hP inferInstance
      have hgI : Φ g ∈ (primeAbove L Q).inertia Gal(L/F) := by
        rw [Ideal.mem_inertia] at hg ⊢
        exact fun x => hg x
      rw [← hh] at hgI
      have hw := inv_mul_mul_mem_inertia _ h (Φ g) hgI
      have hw0 := hz.2.2 q hqS hqt _ hw
      have hwN := hram q hqS hw
      have e := cocycle_conj_eq_zero z hz.2.1 _ h hw0 (htriv _ hwN)
      rw [show h * (h⁻¹ * Φ g * h) * h⁻¹ = Φ g by group] at e
      rw [e, map_zero, ofAdd_zero]
    rw [hVf, Set.Finite.mem_toFinset]
    exact ⟨ψ, hψV, rfl⟩
  have hinj : Set.InjOn Ψ Z := by
    intro z₁ hz₁ z₂ hz₂ he
    simp only [Ψ, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have hNeq : ∀ n ∈ N, z₁ n = z₂ n := by
      intro n hn
      have hn' : Φ (K.fixingSubgroupEquiv ⟨n, hn⟩) = n := AlgEquiv.ext fun x => rfl
      rw [← hn']
      rw [bU.ext_elem_iff]
      intro i
      have := congrFun (congrFun h2 i) (K.fixingSubgroupEquiv ⟨n, hn⟩)
      simpa only [Module.Basis.coord_apply, EmbeddingLike.apply_eq_iff_eq] using this
    funext g
    set c : Gal(L/F) ⧸ N := QuotientGroup.mk g with hcdef
    have hn : c.out⁻¹ * g ∈ N := QuotientGroup.eq.mp ((QuotientGroup.out_eq' c).trans hcdef)
    have hc : z₁ c.out = z₂ c.out := congrFun h1 c
    have hg : g = c.out * (c.out⁻¹ * g) := by group
    rw [hg, hz₁.2.1, hz₂.2.1, hc, hNeq _ hn]
  have hle := Set.encard_le_encard_of_injOn (f := Ψ) (t := (W : Set _))
    (fun z hz => hmaps z hz) hinj
  rw [Set.encard_coe_eq_coe_finsetCard] at hle
  have hWcard : W.card ≤ Fintype.card U ^ m * (c₀ * p ^ TK.card) ^ d := by
    rw [hW, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ d)
    rw [hVf, ← Set.ncard_eq_toFinset_card _ (hVfin.image _)]
    exact (Set.ncard_image_le hVfin).trans hVn
  have hTKc : TK.card ≤ e * (S.card + t.card) :=
    (B0198.Moment.Arith.card_primesAbove_le K (S ∪ t)).trans
      (Nat.mul_le_mul_left _ (Finset.card_union_le S t))
  have hp1 : 1 ≤ p := hpos
  have hfin : Fintype.card U ^ m * (c₀ * p ^ TK.card) ^ d ≤ A * B ^ t.card := by
    have h3 : (c₀ * p ^ TK.card) ^ d ≤ c₀ ^ d * (p ^ (e * d * S.card) * p ^ (e * d * t.card)) := by
      rw [mul_pow, ← pow_add, ← pow_mul]
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos ?_)
      calc TK.card * d ≤ e * (S.card + t.card) * d := Nat.mul_le_mul_right d hTKc
        _ = e * d * S.card + e * d * t.card := by ring
    calc Fintype.card U ^ m * (c₀ * p ^ TK.card) ^ d
        ≤ Fintype.card U ^ m * (c₀ ^ d * (p ^ (e * d * S.card) * p ^ (e * d * t.card))) :=
          Nat.mul_le_mul_left _ h3
      _ = A * B ^ t.card := by
          simp only [A, B]
          rw [← pow_mul]
          ring
  have hAB : A * B ^ t.card ≤ (A + B) ^ (1 + t.card) := by
    rw [pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.le_add_right A B) (Nat.pow_le_pow_left (Nat.le_add_left B A) _)
  calc Z.encard ≤ (W.card : ℕ∞) := hle
    _ ≤ ((A + B) ^ (1 + t.card) : ℕ) := by exact_mod_cast hWcard.trans (hfin.trans hAB)
    _ = ((A + B : ℕ) : ℕ∞) ^ (1 + t.card) := Nat.cast_pow _ _

end B0199.Moment.Arith
