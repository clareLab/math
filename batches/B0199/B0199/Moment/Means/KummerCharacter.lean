module

public import B0199.Moment.Means.PrefixKernel
public import B0199.Moment.Means.UnramifiedRoots
public import B0198.RamifiedCharacters.Arithmetic.FixedSquareRoots
public import B0199.Moment.Means.SplitRamification
import Mathlib.Tactic.Group

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology
open scoped Pointwise

variable {D : Datum}

theorem isLocallyConstant_of_subgroup {X : Type} {f : Gal(D.L/D.F) → X}
    (U : Subgroup Gal(D.L/D.F)) (hU : IsOpen (U : Set Gal(D.L/D.F)))
    (hf : ∀ g, ∀ k ∈ U, f (g * k) = f g) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  have hV : IsOpen {g : Gal(D.L/D.F) | g₀⁻¹ * g ∈ U} :=
    hU.preimage (continuous_const.mul continuous_id)
  have hg₀ : g₀ ∈ {g : Gal(D.L/D.F) | g₀⁻¹ * g ∈ U} := by
    show g₀⁻¹ * g₀ ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem
  filter_upwards [hV.mem_nhds hg₀] with g hg
  calc f g = f (g₀ * (g₀⁻¹ * g)) := by rw [mul_inv_cancel_left]
    _ = f g₀ := hf g₀ _ hg

theorem ord_mul_unit {K : Type} [Field K] [NumberField K] (q : PrimeIdeal K) (x y : Kˣ) :
    ord q (x * y) = ord q x + ord q y := by
  unfold ord
  rw [map_mul, toAdd_mul, neg_add]

theorem ord_pow_unit {K : Type} [Field K] [NumberField K] (q : PrimeIdeal K) (x : Kˣ) (n : ℕ) :
    ord q (x ^ n) = n * ord q x := by
  unfold ord
  rw [map_pow, toAdd_pow, nsmul_eq_mul, mul_neg]

variable (D) in
def kummerRoot (x : D.L) : D.L := Classical.epsilon fun y : D.L => y ^ D.p = x

theorem kummerRoot_pow (x : D.L) : kummerRoot D x ^ D.p = x := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  exact Classical.epsilon_spec (IsAlgClosed.exists_pow_nat_eq x (Fact.out : D.p.Prime).pos)

theorem kummerRoot_ne_zero {x : D.L} (hx : x ≠ 0) : kummerRoot D x ≠ 0 := by
  intro h
  apply hx
  rw [← kummerRoot_pow x, h, zero_pow (Fact.out : D.p.Prime).ne_zero]

def kummerValue (x : D.L) (g : Gal(D.L/D.F)) : ZMod D.p :=
  Classical.epsilon fun k : ZMod D.p =>
    g (kummerRoot D x) = (zetaL D : D.L) ^ k.val * kummerRoot D x

theorem kummerValue_congr {x : D.L} {g g' : Gal(D.L/D.F)}
    (h : g (kummerRoot D x) = g' (kummerRoot D x)) : kummerValue x g = kummerValue x g' := by
  unfold kummerValue
  rw [h]

theorem isLocallyConstant_kummerValue (x : D.L) :
    IsLocallyConstant (kummerValue (D := D) x) := by
  have hint : IsIntegral D.F (kummerRoot D x) := Algebra.IsIntegral.isIntegral _
  have : FiniteDimensional D.F (IntermediateField.adjoin D.F {kummerRoot D x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  refine isLocallyConstant_of_subgroup _
    (IntermediateField.adjoin D.F {kummerRoot D x}).fixingSubgroup_isOpen fun g k hk => ?_
  apply kummerValue_congr
  rw [AlgEquiv.mul_apply]
  congr 1
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hk _
    (IntermediateField.mem_adjoin_simple_self D.F _)

section Roots

variable (hζ : IsPrimitiveRoot (zetaL D : D.L) D.p)
include hζ

theorem zeta_pow_val_inj {a b : ZMod D.p}
    (h : (zetaL D : D.L) ^ a.val = (zetaL D : D.L) ^ b.val) : a = b := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

theorem zeta_pow_mod (n : ℕ) : (zetaL D : D.L) ^ (n % D.p) = (zetaL D : D.L) ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n D.p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem zeta_pow_val_add (a b : ZMod D.p) :
    (zetaL D : D.L) ^ (a + b).val = (zetaL D : D.L) ^ a.val * (zetaL D : D.L) ^ b.val := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  rw [ZMod.val_add, zeta_pow_mod hζ, pow_add]

theorem zeta_pow_natCast (n : ℕ) :
    (zetaL D : D.L) ^ (n : ZMod D.p).val = (zetaL D : D.L) ^ n := by
  rw [ZMod.val_natCast, zeta_pow_mod hζ]

theorem kummerValue_spec {x : D.L} (hx : x ≠ 0) {g : Gal(D.L/D.F)} (hgx : g x = x) :
    g (kummerRoot D x) = (zetaL D : D.L) ^ (kummerValue x g).val * kummerRoot D x := by
  have hy := kummerRoot_ne_zero (D := D) hx
  have h1 : (g (kummerRoot D x) / kummerRoot D x) ^ D.p = 1 := by
    rw [div_pow, ← map_pow, kummerRoot_pow, hgx, div_self hx]
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine Classical.epsilon_spec (p := fun k : ZMod D.p =>
    g (kummerRoot D x) = (zetaL D : D.L) ^ k.val * kummerRoot D x) ⟨(i : ZMod D.p), ?_⟩
  rw [zeta_pow_natCast hζ, e, div_mul_cancel₀ _ hy]

theorem kummerValue_eq {x : D.L} (hx : x ≠ 0) {g : Gal(D.L/D.F)} (hgx : g x = x)
    {a : ZMod D.p} (h : g (kummerRoot D x) = (zetaL D : D.L) ^ a.val * kummerRoot D x) :
    kummerValue x g = a := by
  apply zeta_pow_val_inj hζ
  have e := (kummerValue_spec hζ hx hgx).symm.trans h
  exact mul_right_cancel₀ (kummerRoot_ne_zero hx) e

theorem kummerValue_mul {x : D.L} (hx : x ≠ 0) {g h : Gal(D.L/D.F)}
    (hgz : g (zetaL D : D.L) = zetaL D) (hgx : g x = x) (hhx : h x = x) :
    kummerValue x (g * h) = kummerValue x g + kummerValue x h := by
  have hghx : (g * h) x = x := by rw [AlgEquiv.mul_apply, hhx, hgx]
  apply kummerValue_eq hζ hx hghx
  rw [AlgEquiv.mul_apply, kummerValue_spec hζ hx hhx, map_mul, map_pow, hgz,
    kummerValue_spec hζ hx hgx, zeta_pow_val_add hζ]
  ring

theorem kummerValue_one {x : D.L} (hx : x ≠ 0) : kummerValue x (1 : Gal(D.L/D.F)) = 0 := by
  apply kummerValue_eq hζ hx rfl
  rw [ZMod.val_zero, pow_zero, one_mul]
  rfl

theorem kummerValue_mul_left {x x' : D.L} (hx : x ≠ 0) (hx' : x' ≠ 0) {g : Gal(D.L/D.F)}
    (hgz : g (zetaL D : D.L) = zetaL D) (hgx : g x = x) (hgx' : g x' = x') :
    kummerValue (x * x') g = kummerValue x g + kummerValue x' g := by
  have hxx : x * x' ≠ 0 := mul_ne_zero hx hx'
  have hgxx : g (x * x') = x * x' := by rw [map_mul, hgx, hgx']
  let y := kummerRoot D x * kummerRoot D x'
  have hy : y ^ D.p = x * x' := by rw [mul_pow, kummerRoot_pow, kummerRoot_pow]
  have hr : (kummerRoot D (x * x') / y) ^ D.p = 1 := by
    rw [div_pow, kummerRoot_pow, hy, div_self hxx]
  obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one hr
  have hy0 : y ≠ 0 := mul_ne_zero (kummerRoot_ne_zero hx) (kummerRoot_ne_zero hx')
  have ey : kummerRoot D (x * x') = (zetaL D : D.L) ^ i * y := by rw [e, div_mul_cancel₀ _ hy0]
  apply kummerValue_eq hζ hxx hgxx
  rw [ey, map_mul, map_pow, hgz, map_mul, kummerValue_spec hζ hx hgx,
    kummerValue_spec hζ hx' hgx', zeta_pow_val_add hζ]
  ring

theorem kummerValue_pow {x : D.L} (hx : x ≠ 0) {g : Gal(D.L/D.F)}
    (hgz : g (zetaL D : D.L) = zetaL D) (hgx : g x = x) (n : ℕ) :
    kummerValue (x ^ n) g = n * kummerValue x g := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    apply kummerValue_eq hζ one_ne_zero (map_one g)
    rw [ZMod.val_zero, pow_zero, one_mul]
    have hr : kummerRoot D (1 : D.L) ^ D.p = 1 := kummerRoot_pow 1
    obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one hr
    rw [← e, map_pow, hgz]
  | succ n ih =>
    rw [pow_succ, kummerValue_mul_left hζ (pow_ne_zero _ hx) hx hgz (by rw [map_pow, hgx]) hgx,
      ih, Nat.cast_succ]
    ring

theorem kummerValue_unramified (T : IntermediateField D.F D.L) [NumberField T]
    (w : PrimeIdeal T) (P : Ideal (𝓞 D.L)) (hP : P.IsPrime) (hlies : P.LiesOver w.asIdeal)
    (hpw : (D.p : 𝓞 T) ∉ w.asIdeal) (a : Tˣ) (ha : (D.p : ℤ) ∣ ord w a)
    {g : Gal(D.L/D.F)} (hgT : g ∈ T.fixingSubgroup) (hg : g ∈ P.inertia Gal(D.L/D.F)) :
    kummerValue (algebraMap T D.L a.val) g = 0 := by
  have hx : algebraMap T D.L a.val ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hgx : g (algebraMap T D.L a.val) = algebraMap T D.L a.val :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hgT _ a.val.2
  apply kummerValue_eq hζ hx hgx
  rw [ZMod.val_zero, pow_zero, one_mul]
  have hin : T.fixingSubgroupEquiv ⟨g, hgT⟩ ∈ P.inertia Gal(D.L/T) := by
    rw [Ideal.mem_inertia] at hg ⊢
    intro y
    have e : T.fixingSubgroupEquiv ⟨g, hgT⟩ • y = g • y := RingOfIntegers.ext rfl
    rw [e]
    exact hg y
  exact unramified_root D.p (Fact.out : D.p.Prime).one_lt w P hpw hP hlies (zetaL D) hζ a ha
    (kummerRoot D _) (kummerRoot_pow _) _ hin

theorem kummerValue_tame (T : IntermediateField D.F D.L) [NumberField T] [IsGalois D.F T]
    (hζT : (zetaL D : D.L) ∈ T) (q : PrimeIdeal D.F) (w : PrimeIdeal T)
    [w.asIdeal.LiesOver q.asIdeal] (hPw : (primeAbove D.L q).LiesOver w.asIdeal)
    (hsplit : ∀ σ : Gal(T/D.F), σ • w.asIdeal = w.asIdeal → σ = 1)
    (hpw : (D.p : 𝓞 T) ∉ w.asIdeal) {τ : Gal(D.L/D.F)}
    (hτ : IsNormalisedTame D.p D.F D.L (zetaL D) q τ) (hτT : τ ∈ T.fixingSubgroup)
    (π : D.Fˣ) (hπ : ord q π = 1) (x : Tˣ) :
    kummerValue (algebraMap T D.L x.val) τ = (ord w x : ZMod D.p) := by
  have hp := (Fact.out : D.p.Prime)
  have : Fact (1 < D.p) := ⟨hp.one_lt⟩
  obtain ⟨hP, -⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hfix : ∀ y : T, τ (algebraMap T D.L y) = algebraMap T D.L y := fun y =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτT _ y.2
  have hτz : τ (zetaL D : D.L) = zetaL D :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτT _ hζT
  let πT : Tˣ := Units.map (algebraMap D.F T : D.F →* T) π
  have hπT : ord w πT = 1 := by
    have e := B0198.RamifiedCharacters.ord_extension q w π
    rw [split_ramification_index T q w hsplit, hπ] at e
    have h' : πT = Units.mk0 (algebraMap D.F T π.val) ((map_ne_zero _).mpr π.ne_zero) :=
      Units.ext rfl
    rw [h', e]
    norm_num
  have hψπ : kummerValue (algebraMap T D.L πT.val) τ = 1 := by
    have hx : algebraMap T D.L πT.val ≠ 0 := (map_ne_zero _).mpr πT.ne_zero
    apply kummerValue_eq hζ hx (hfix _)
    rw [ZMod.val_one, pow_one]
    refine hτ.2 π _ hπ ?_
    rw [kummerRoot_pow]
    exact (IsScalarTower.algebraMap_apply D.F T D.L π.val).symm
  have hp0 : (0 : ℤ) < D.p := by exact_mod_cast hp.pos
  set n := ord w x with hn
  let m : ℕ := ((-n) % (D.p : ℤ)).toNat
  have hm : (m : ℤ) = (-n) % (D.p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  let u : Tˣ := x * πT ^ m
  have hu : (D.p : ℤ) ∣ ord w u := by
    rw [ord_mul_unit, ord_pow_unit, hπT, ← hn, mul_one, hm, Int.emod_def]
    exact ⟨-((-n) / D.p), by ring⟩
  have h0 := kummerValue_unramified hζ T w _ hP hPw hpw u hu hτT hτ.1
  have hx : algebraMap T D.L x.val ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  have hπx : algebraMap T D.L πT.val ≠ 0 := (map_ne_zero _).mpr πT.ne_zero
  have e : algebraMap T D.L u.val = algebraMap T D.L x.val * (algebraMap T D.L πT.val) ^ m := by
    simp only [u, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  rw [e, kummerValue_mul_left hζ hx (pow_ne_zero _ hπx) hτz (hfix _)
    (by rw [map_pow, hfix]), kummerValue_pow hζ hπx hτz (hfix _), hψπ, mul_one] at h0
  have hmz : (m : ZMod D.p) = ((-n : ℤ) : ZMod D.p) := by
    rw [← Int.cast_natCast, hm, ZMod.intCast_mod]
  rw [hmz, Int.cast_neg] at h0
  exact (eq_neg_iff_add_eq_zero.mpr h0).trans (neg_neg _)

end Roots

end B0199.Moment.Means
