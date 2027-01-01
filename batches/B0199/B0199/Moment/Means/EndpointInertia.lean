module

public import B0199.Moment.Means.KummerTransfer
public import B0199.Moment.Means.ClassPair

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology
open scoped Pointwise

variable {D : Datum} {M : Type} [AddCommGroup M]

instance primeAbove_isPrime (q : PrimeIdeal D.F) : (primeAbove D.L q).IsPrime :=
  (B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q).1

instance primeAbove_liesOver (q : PrimeIdeal D.F) : (primeAbove D.L q).LiesOver q.asIdeal :=
  (B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q).2

theorem smul_liesOver (P : Ideal (𝓞 D.L)) (q : PrimeIdeal D.F) [P.LiesOver q.asIdeal]
    (σ : Gal(D.L/D.F)) : (σ • P).LiesOver q.asIdeal := by
  refine ⟨Ideal.ext fun x => ?_⟩
  change x ∈ q.asIdeal ↔ algebraMap (𝓞 D.F) (𝓞 D.L) x ∈ σ • P
  have e : σ⁻¹ • algebraMap (𝓞 D.F) (𝓞 D.L) x = algebraMap (𝓞 D.F) (𝓞 D.L) x :=
    RingOfIntegers.ext (by
      change σ⁻¹ (algebraMap D.F D.L (x : D.F)) = algebraMap D.F D.L (x : D.F)
      exact AlgEquiv.commutes _ _)
  rw [Ideal.mem_of_liesOver P q.asIdeal, Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]

theorem conj_mem_inertia_smul {P : Ideal (𝓞 D.L)} {g : Gal(D.L/D.F)}
    (hg : g ∈ P.inertia Gal(D.L/D.F)) (σ : Gal(D.L/D.F)) :
    σ⁻¹ * g * σ ∈ (σ⁻¹ • P).inertia Gal(D.L/D.F) := by
  rw [Ideal.mem_inertia] at hg ⊢
  intro y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, smul_sub, mul_smul, mul_smul,
    smul_inv_smul]
  exact hg (σ • y)

theorem fixing_of_restrict (T : IntermediateField D.F D.L) [IsGalois D.F T] {g : Gal(D.L/D.F)}
    (h : AlgEquiv.restrictNormalHom T g = 1) : g ∈ T.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have e := AlgEquiv.restrictNormalHom_apply T g ⟨y, hy⟩
  rw [h] at e
  exact e.symm

variable (T : IntermediateField D.F D.L) [NumberField T]

def primeBelow (P : Ideal (𝓞 D.L)) [P.IsPrime]
    (q : PrimeIdeal D.F) [P.LiesOver q.asIdeal] : PrimeIdeal T where
  asIdeal := P.under (𝓞 T)
  isPrime := inferInstance
  ne_bot := by
    intro h
    have hl : (P.under (𝓞 T)).LiesOver q.asIdeal := Ideal.LiesOver.tower_bot P _ _
    apply q.ne_bot
    rw [hl.over, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)

instance primeBelow_liesOver (P : Ideal (𝓞 D.L)) [P.IsPrime] (q : PrimeIdeal D.F)
    [P.LiesOver q.asIdeal] : P.LiesOver (primeBelow T P q).asIdeal :=
  inferInstanceAs (P.LiesOver (P.under (𝓞 T)))

instance primeBelow_liesOver_base (P : Ideal (𝓞 D.L)) [P.IsPrime] (q : PrimeIdeal D.F)
    [P.LiesOver q.asIdeal] : (primeBelow T P q).asIdeal.LiesOver q.asIdeal :=
  Ideal.LiesOver.tower_bot P _ _

theorem prime_not_mem_of_liesOver {q : PrimeIdeal D.F} (w : PrimeIdeal T)
    [w.asIdeal.LiesOver q.asIdeal] (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) :
    (D.p : 𝓞 T) ∉ w.asIdeal := by
  intro h
  apply hq
  rw [Ideal.mem_of_liesOver w.asIdeal q.asIdeal, map_natCast]
  exact h

variable [Fintype (Gal(D.L/D.F) ⧸ T.fixingSubgroup)]
  {r : Gal(D.L/D.F) ⧸ T.fixingSubgroup → Gal(D.L/D.F)} {act : Gal(D.L/D.F) → M → M} (z : M)

theorem kummerTransfer_inertia_zero (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
    (hact : IsDistribAction act) [T.fixingSubgroup.Normal] (a : Tˣ) {q : PrimeIdeal D.F}
    (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hqT : (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ T.fixingSubgroup)
    (hord : ∀ w : PrimeIdeal T, w.asIdeal.LiesOver q.asIdeal → (D.p : ℤ) ∣ ord w a)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    kummerTransfer T r act (algebraMap T D.L a.val) z g = 0 := by
  refine kummerTransfer_eq_zero T z hact fun c => ?_
  rw [cosetFactor_of_normal (hqT hg)]
  set σ := r c
  have hPσ : (σ⁻¹ • primeAbove D.L q).IsPrime := Ideal.IsPrime.smul σ⁻¹
  have hlσ : (σ⁻¹ • primeAbove D.L q).LiesOver q.asIdeal := smul_liesOver _ q σ⁻¹
  have hmem : σ⁻¹ * g * σ ∈ T.fixingSubgroup := by
    have := ‹T.fixingSubgroup.Normal›.conj_mem g (hqT hg) σ⁻¹
    rwa [inv_inv] at this
  exact kummerValue_unramified hζ T (primeBelow T (σ⁻¹ • primeAbove D.L q) q)
    (σ⁻¹ • primeAbove D.L q) hPσ inferInstance
    (prime_not_mem_of_liesOver T _ hq) a (hord _ inferInstance) hmem (conj_mem_inertia_smul hg σ)

theorem kummerTransfer_tame (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
    (hζT : (zetaL D : D.L) ∈ T) (hact : IsDistribAction act) [IsGalois D.F T]
    [T.fixingSubgroup.Normal]
    (hr : IsTransversal T.fixingSubgroup r) (htriv : ∀ h ∈ T.fixingSubgroup, ∀ X, act h X = X)
    (a : Tˣ) {q : PrimeIdeal D.F} (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) {τ : Gal(D.L/D.F)}
    (hτ : IsNormalisedTame D.p D.F D.L (zetaL D) q τ) (hτT : τ ∈ T.fixingSubgroup)
    (hsplit : ∀ σ : Gal(T/D.F), σ • (primeBelow T (primeAbove D.L q) q).asIdeal =
      (primeBelow T (primeAbove D.L q) q).asIdeal → σ = 1)
    (π : D.Fˣ) (hπ : ord q π = 1)
    (hone : (ord (primeBelow T (primeAbove D.L q) q) a : ZMod D.p) = 1)
    (hother : ∀ w : PrimeIdeal T, w.asIdeal.LiesOver q.asIdeal →
      w ≠ primeBelow T (primeAbove D.L q) q → (D.p : ℤ) ∣ ord w a) :
    kummerTransfer T r act (algebraMap T D.L a.val) z τ = z := by
  have : Fact (1 < D.p) := ⟨(Fact.out : D.p.Prime).one_lt⟩
  have hx : algebraMap T D.L a.val ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  rw [kummerTransfer_single T z hζ hζT hx a.val.2 hact hr htriv hτT]
  · rw [kummerValue_tame hζ T hζT q (primeBelow T (primeAbove D.L q) q) inferInstance hsplit
      (prime_not_mem_of_liesOver T _ hq) hτ hτT π hπ a, hone, ZMod.val_one, one_smul]
  · intro c hc
    set σ := r c
    have hPσ : (σ⁻¹ • primeAbove D.L q).IsPrime := Ideal.IsPrime.smul σ⁻¹
    have hlσ : (σ⁻¹ • primeAbove D.L q).LiesOver q.asIdeal := smul_liesOver _ q σ⁻¹
    have hmem : σ⁻¹ * τ * σ ∈ T.fixingSubgroup := by
      have := ‹T.fixingSubgroup.Normal›.conj_mem τ hτT σ⁻¹
      rwa [inv_inv] at this
    refine kummerValue_unramified hζ T (primeBelow T (σ⁻¹ • primeAbove D.L q) q)
      (σ⁻¹ • primeAbove D.L q) hPσ inferInstance
      (prime_not_mem_of_liesOver T _ hq) a (hother _ inferInstance fun he => hc ?_) hmem
      (conj_mem_inertia_smul hτ.1 σ)
    have hlies : (σ⁻¹ • primeAbove D.L q).LiesOver
        (primeBelow T (primeAbove D.L q) q).asIdeal := by
      rw [← he]
      infer_instance
    have h1 := B0198.RamifiedCharacters.split_prime_restriction T _ (primeAbove D.L q) hsplit σ
      hlies
    have h2 := fixing_of_restrict T h1
    rw [← hr c, QuotientGroup.eq_one_iff]
    exact h2

end B0199.Moment.Means
