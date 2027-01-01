module

public import B0198.RamifiedCharacters.Core.LowColumns

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem inertiaLabel_reduce {d : LowDatum D} {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    {p : PrimeIdeal D.F} (h : residueMap D d.lattice 3 1 (c (selTau D.L p)) = 0) :
    inertiaLabel d 2 (fun g => residueMap D d.lattice 3 2 (c g)) p = inertiaLabel d 3 c p := by
  obtain ⟨z, hz⟩ := exists_toResidue 3 (c (selTau D.L p))
  rw [hz, residueMap_toResidue (by norm_num), toResidue_eq_zero_iff, mem_scaled_iff] at h
  obtain ⟨t, ht, et⟩ := h
  have hw : c (selTau D.L p) = toResidue D d.lattice 3 (2 • ⟨t, ht⟩) := by
    rw [hz]
    congr 1
    apply Subtype.ext
    rw [et, AddSubgroup.coe_nsmul, pow_one, two_smul ℚ_[2], two_nsmul]
  obtain ⟨y₃, e₃, f₃⟩ := Classical.epsilon_spec (p := fun s => ∃ y : Lat D d.lattice,
    c (selTau D.L p) = toResidue D d.lattice 3 (2 • y) ∧ s = toResidue D d.lattice 1 y)
    ⟨_, ⟨t, ht⟩, hw, rfl⟩
  have l₃ : inertiaLabel d 3 c p = toResidue D d.lattice 1 y₃ := f₃
  have r₃ : residueMap D d.lattice 3 2 (c (selTau D.L p)) = toResidue D d.lattice 2 (2 • y₃) := by
    rw [e₃, residueMap_toResidue (by norm_num)]
  obtain ⟨y₂, e₂, f₂⟩ := Classical.epsilon_spec (p := fun s => ∃ y : Lat D d.lattice,
    residueMap D d.lattice 3 2 (c (selTau D.L p)) = toResidue D d.lattice 2 (2 • y) ∧
      s = toResidue D d.lattice 1 y) ⟨_, y₃, r₃, rfl⟩
  have l₂ : inertiaLabel d 2 (fun g => residueMap D d.lattice 3 2 (c g)) p =
      toResidue D d.lattice 1 y₂ := f₂
  rw [l₂, l₃]
  apply scaleResidue_injective 1 1
  rw [scaleResidue_toResidue, scaleResidue_toResidue]
  exact e₂.symm.trans r₃

theorem largePrime_conditions (hS : D.S ⊆ enlargedSet D) {X : ℕ} {a : SquareClass D.F}
    {p : PrimeIdeal D.F} (hp : p ∈ largePrimes D X a) :
    p ∉ D.S ∧ (2 : 𝓞 D.F) ∉ p.asIdeal ∧ ¬ Even (ord p (Quotient.out a)) := by
  have hpS : p ∉ D.S := fun h => hp.1.1 (hS h)
  exact ⟨hpS, fun h => hpS (D.dyadic p h), hp.1.2⟩

theorem isFull_reduce (hS : D.S ⊆ enlargedSet D) {d : LowDatum D} {X : ℕ}
    {a : SquareClass D.F} {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    (hcol : ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g) (h : IsFull d 3 X a c) :
    IsFull d 2 X a (fun g => residueMap D d.lattice 3 2 (c g)) := by
  have hlabel : ∀ p ∈ largePrimes D X a,
      inertiaLabel d 2 (fun g => residueMap D d.lattice 3 2 (c g)) p = inertiaLabel d 3 c p := by
    intro p hp
    obtain ⟨hpS, odd, hodd⟩ := largePrime_conditions hS hp
    exact inertiaLabel_reduce (by rw [hcol]; exact column_selTau d a hpS odd hodd)
  unfold IsFull at h ⊢
  rw [← h]
  congr 1
  ext m
  constructor
  · rintro ⟨p, hp, g, e⟩
    exact ⟨p, hp, g, by rw [e, hlabel p hp]⟩
  · rintro ⟨p, hp, g, e⟩
    exact ⟨p, hp, g, by rw [e, hlabel p hp]⟩

theorem scaleResidue_add_three {T : Set (Space D.n)} (x x' : Residue D T 1) :
    (scaleResidue D T 1 2 (x + x') : Residue D T 3) =
      (scaleResidue D T 1 2 x : Residue D T 3) + scaleResidue D T 1 2 x' :=
  scaleResidue_add 1 2 x x'

theorem scaleResidue_twistedAction_three {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (a : SquareClass D.F) (g : Gal(D.L/D.F)) (x : Residue D T 1) :
    (scaleResidue D T 1 2 (twistedAction D T 1 a g x) : Residue D T 3) =
      twistedAction D T 3 a g (scaleResidue D T 1 2 x) :=
  scaleResidue_twistedAction hT 1 2 a g x

theorem scaleResidue_toResidue_three {T : Set (Space D.n)} (y : Lat D T) :
    (scaleResidue D T 1 2 (toResidue D T 1 y) : Residue D T 3) = toResidue D T 3 (2 ^ 2 • y) :=
  scaleResidue_toResidue 1 2 y

theorem difference_mem_representatives (d : LowDatum D) (a : SquareClass D.F)
    {c c' : Gal(D.L/D.F) → Residue D d.lattice 3} (hc : c ∈ representatives d 3 a)
    (hc' : c' ∈ representatives d 3 a)
    (hred : ∀ g, residueMap D d.lattice 3 2 (c g) = residueMap D d.lattice 3 2 (c' g)) :
    (fun g => Function.invFun (scaleResidue D d.lattice 1 2) (c g - c' g)) ∈
      representatives d 1 a := by
  have hT := lattice_stable d
  have hs : ∀ g, (scaleResidue D d.lattice 1 2
      (Function.invFun (scaleResidue D d.lattice 1 2) (c g - c' g)) : Residue D d.lattice 3) =
      c g - c' g := fun g => by
    apply Function.invFun_eq
    refine mem_range_scaleResidue 1 2 ?_
    show residueMap D d.lattice 3 2 (c g - c' g) = 0
    rw [residueMap_sub (by norm_num), hred g, sub_self]
  obtain ⟨hloc, hcoc, hall⟩ := hc
  obtain ⟨hloc', hcoc', hall'⟩ := hc'
  refine ⟨(hloc.comp₂ hloc' fun x y => x - y).comp
      (Function.invFun (scaleResidue D d.lattice 1 2)),
    fun g h => scaleResidue_injective 1 2 ?_, fun v => ?_⟩
  · beta_reduce
    rw [hs, scaleResidue_add_three, scaleResidue_twistedAction_three hT, hs, hs, hcoc, hcoc',
      twistedAction_sub hT]
    abel
  · obtain ⟨u, hold, hnew, hu, hx⟩ := hall v
    obtain ⟨u', hold', hnew', hu', hx'⟩ := hall' v
    have hdiv : ∀ g, ∃ t ∈ Lat D d.lattice, u.1 g - u'.1 g = (2 : ℚ_[2]) ^ 2 • t := by
      intro g
      have e := hred g.1
      rw [show c g.1 = _ from hx g, show c' g.1 = _ from hx' g, residueMap_toResidue (by norm_num),
        residueMap_toResidue (by norm_num), toResidue_eq_iff, mem_scaled_iff] at e
      obtain ⟨t, ht, et⟩ := e
      refine ⟨-t, neg_mem ht, ?_⟩
      rw [smul_neg, ← et, neg_sub]
    choose t ht et using hdiv
    have h4 : ((2 : ℚ_[2]) ^ 2) ≠ 0 := pow_ne_zero 2 two_ne_zero
    have hval : ∀ g, (((2 : ℚ_[2]) ^ 2)⁻¹ • (u - u')).1 g = t g := fun g => by
      show ((2 : ℚ_[2]) ^ 2)⁻¹ • (u.1 g - u'.1 g) = t g
      rw [et g, inv_smul_smul₀ h4]
    refine ⟨((2 : ℚ_[2]) ^ 2)⁻¹ • (u - u'), fun h => ?_, fun h => ?_,
      fun g => by rw [hval]; exact ht g, fun g => ?_⟩
    · rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub]
      exact Submodule.smul_mem _ _ (sub_mem (hold h) (hold' h))
    · rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub, hnew h, hnew' h, sub_zero,
        smul_zero]
    · apply scaleResidue_injective 1 2
      beta_reduce
      rw [hs, scaleResidue_toResidue_three, show c g.1 = _ from hx g,
        show c' g.1 = _ from hx' g, ← toResidue_sub]
      congr 1
      apply Subtype.ext
      rw [coe_two_pow_nsmul]
      show u.1 g - u'.1 g = (2 : ℚ_[2]) ^ 2 • (((2 : ℚ_[2]) ^ 2)⁻¹ • (u - u')).1 g
      rw [hval, et g]

theorem full_lift_count (hS : D.S ⊆ enlargedSet D) (d : LowDatum D) (X : ℕ)
    (a : SquareClass D.F) :
    {c | c ∈ representatives d 3 a ∧ IsFull d 3 X a c ∧
      ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g}.ncard ≤
      fullCount d X a * allowedCount d a := by
  classical
  set C3 := {c | c ∈ representatives d 3 a ∧ IsFull d 3 X a c ∧
    ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g}
  set FC := {θ | θ ∈ representatives d 2 a ∧
    (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) ∧ IsFull d 2 X a θ}
  have hbase : ∀ c ∈ C3,
      Classical.epsilon (fun c' => c' ∈ C3 ∧ ∀ g, residueMap D d.lattice 3 2 (c' g) =
        residueMap D d.lattice 3 2 (c g)) ∈ C3 ∧
      ∀ g, residueMap D d.lattice 3 2 (Classical.epsilon (fun c' => c' ∈ C3 ∧
        ∀ g, residueMap D d.lattice 3 2 (c' g) = residueMap D d.lattice 3 2 (c g)) g) =
        residueMap D d.lattice 3 2 (c g) := fun c hc =>
    Classical.epsilon_spec (p := fun c' => c' ∈ C3 ∧ ∀ g, residueMap D d.lattice 3 2 (c' g) =
      residueMap D d.lattice 3 2 (c g)) ⟨c, hc, fun _ => rfl⟩
  let base : (Gal(D.L/D.F) → Residue D d.lattice 3) → Gal(D.L/D.F) → Residue D d.lattice 3 :=
    fun c => Classical.epsilon (fun c' => c' ∈ C3 ∧ ∀ g, residueMap D d.lattice 3 2 (c' g) =
      residueMap D d.lattice 3 2 (c g))
  have hbase' : ∀ c c' : Gal(D.L/D.F) → Residue D d.lattice 3,
      (∀ g, residueMap D d.lattice 3 2 (c g) = residueMap D d.lattice 3 2 (c' g)) →
      base c = base c' := by
    intro c c' h
    show Classical.epsilon _ = Classical.epsilon _
    congr 1
    funext c''
    simp only [h]
  let Φ : (Gal(D.L/D.F) → Residue D d.lattice 3) →
      (Gal(D.L/D.F) → Residue D d.lattice 2) × (Gal(D.L/D.F) → Residue D d.lattice 1) :=
    fun c => (fun g => residueMap D d.lattice 3 2 (c g),
      fun g => Function.invFun (scaleResidue D d.lattice 1 2) (c g - base c g))
  have hs : ∀ c ∈ C3, ∀ g, (scaleResidue D d.lattice 1 2
      (Function.invFun (scaleResidue D d.lattice 1 2) (c g - base c g)) : Residue D d.lattice 3) =
      c g - base c g := by
    intro c hc g
    apply Function.invFun_eq
    refine mem_range_scaleResidue 1 2 ?_
    show residueMap D d.lattice 3 2 (c g - base c g) = 0
    rw [residueMap_sub (by norm_num)]
    exact sub_eq_zero.2 ((hbase c hc).2 g).symm
  have hmaps : ∀ c ∈ C3, Φ c ∈ FC ×ˢ representatives d 1 a := by
    intro c hc
    refine ⟨⟨reduce_mem_representatives d (by norm_num) a hc.1, fun g => ?_,
      isFull_reduce hS hc.2.2 hc.2.1⟩,
      difference_mem_representatives d a hc.1 (hbase c hc).1.1 fun g => ((hbase c hc).2 g).symm⟩
    show residueMap D d.lattice 2 1 (residueMap D d.lattice 3 2 (c g)) = d.column g
    rw [residueMap_residueMap _ (by norm_num) (by norm_num), hc.2.2 g]
  have hinj : Set.InjOn Φ C3 := by
    intro c hc c' hc' h
    have h1 : ∀ g, residueMap D d.lattice 3 2 (c g) = residueMap D d.lattice 3 2 (c' g) :=
      fun g => congrFun (congrArg Prod.fst h) g
    have hb := hbase' c c' h1
    funext g
    have e1 := hs c hc g
    have e2 := hs c' hc' g
    have h3 : Function.invFun (scaleResidue D d.lattice 1 2) (c g - base c g) =
        Function.invFun (scaleResidue D d.lattice 1 2) (c' g - base c' g) :=
      congrFun (congrArg Prod.snd h) g
    rw [h3, e2, hb] at e1
    exact (sub_left_injective e1).symm
  have hfin : (FC ×ˢ representatives d 1 a).Finite :=
    (show FC.Finite from (representatives_finite d 2 a).subset fun θ h => h.1).prod
      (representatives_finite d 1 a)
  calc C3.ncard ≤ (FC ×ˢ representatives d 1 a).ncard :=
        Set.ncard_le_ncard_of_injOn Φ hmaps hinj hfin
    _ = fullCount d X a * allowedCount d a := Set.ncard_prod

theorem liftSet_fibre_ncard (hS : D.S ⊆ enlargedSet D) (d : LowDatum D) (R j X : ℕ)
    (a : sample (Set.univ : Set (SquareClass D.F)) X) :
    {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet d R j X}.ncard ≤ R ^ 2 := by
  rcases Set.eq_empty_or_nonempty {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet d R j X} with
    he | ⟨c₀, hc₀⟩
  · rw [he, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨-, -, hfR, haR, -, -, -⟩ := hc₀
  have hfin3 : {c | c ∈ representatives d 3 a.1 ∧ IsFull d 3 X a.1 c ∧
      ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g}.Finite :=
    (representatives_finite d 3 a.1).subset fun c hc => hc.1
  have hsub : Subtype.val '' {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet d R j X} ⊆
      {c | c ∈ representatives d 3 a.1 ∧ IsFull d 3 X a.1 c ∧
        ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g} := by
    rintro _ ⟨c, ⟨-, -, -, -, hfull, hcol, -⟩, rfl⟩
    exact ⟨c.2, hfull, hcol⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ((Set.ncard_le_ncard hsub hfin3).trans (full_lift_count hS d X a.1)).trans ?_
  rw [sq]
  exact Nat.mul_le_mul hfR haR

theorem sample_finite {F : Type} [Field F] [NumberField F]
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (X : ℕ) :
    (sample (Set.univ : Set (SquareClass F)) X).Finite :=
  (hfin F X).subset fun _ ha => ha.2

theorem liftCarrier_finite (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (d : LowDatum D) (X : ℕ) : Finite (liftCarrier d X) := by
  have : Finite (sample (Set.univ : Set (SquareClass D.F)) X) :=
    (sample_finite hfin X).to_subtype
  have : ∀ a : sample (Set.univ : Set (SquareClass D.F)) X,
      Finite (representatives d 3 a.1) := fun a => (representatives_finite d 3 a.1).to_subtype
  infer_instance

theorem liftSet_finite (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (d : LowDatum D) (R j X : ℕ) : (liftSet d R j X).Finite := by
  have := liftCarrier_finite hfin d X
  exact Set.toFinite _

theorem liftSet_ncard (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hS : D.S ⊆ enlargedSet D) (d : LowDatum D) (R j X : ℕ) :
    (liftSet d R j X).ncard ≤ R ^ 2 * Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) := by
  classical
  have := liftCarrier_finite hfin d X
  have : Finite (sample (Set.univ : Set (SquareClass D.F)) X) :=
    (sample_finite hfin X).to_subtype
  have := Fintype.ofFinite (sample (Set.univ : Set (SquareClass D.F)) X)
  set s := (liftSet_finite hfin d R j X).toFinset
  have key : ∀ a ∈ s.image Sigma.fst, (s.filter fun x => x.1 = a).card ≤ R ^ 2 := by
    intro a _
    have : Finite (representatives d 3 a.1) := (representatives_finite d 3 a.1).to_subtype
    have hsub : ((s.filter fun x => x.1 = a : Finset (liftCarrier d X)) : Set (liftCarrier d X)) ⊆
        Sigma.mk a '' {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet d R j X} := by
      intro x hx
      rw [Finset.coe_filter] at hx
      obtain ⟨hxs, rfl⟩ := hx
      exact ⟨x.2, show (⟨x.1, x.2⟩ : liftCarrier d X) ∈ liftSet d R j X from
        (Set.Finite.mem_toFinset (liftSet_finite hfin d R j X)).1 hxs, rfl⟩
    rw [← Set.ncard_coe_finset]
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))).trans (liftSet_fibre_ncard hS d R j X a)
  rw [Set.ncard_eq_toFinset_card _ (liftSet_finite hfin d R j X)]
  refine (Finset.card_le_mul_card_image s (R ^ 2) key).trans ?_
  rw [Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)

theorem liftSet_bounds (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (D : Datum) (hS : D.S ⊆ enlargedSet D) (d : LowDatum D) :
    (∀ R j X, (liftSet d R j X).Finite) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ X, ((liftSet d R 8 X).ncard : ℝ) ≤
      R ^ 2 * Nat.card (sample (Set.univ : Set (SquareClass D.F)) X)) ∧
    (∀ R j X, 3 ≤ j → liftSet d R (j + 3) X ⊆ liftSet d R j X) ∧
    ∀ R j X (a : sample (Set.univ : Set (SquareClass D.F)) X),
      ({c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet d R j X}.ncard : ℝ) ≤ R ^ 2 :=
  ⟨liftSet_finite hfin d, fun R _ X => by exact_mod_cast liftSet_ncard hfin hS d R 8 X,
    fun R _ X hj => liftSet_subset d R hj X,
    fun R j X a => by exact_mod_cast liftSet_fibre_ncard hS d R j X a⟩

end B0198.Moment
