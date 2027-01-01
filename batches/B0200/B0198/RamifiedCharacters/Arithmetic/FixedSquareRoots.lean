module

public import B0198.RamifiedCharacters.Arithmetic.UnramifiedSquareRoot
import B0198.RamifiedCharacters.Arithmetic.RamificationDivisibility
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField WithZero

theorem fixes_adjoin {F L : Type} [Field F] [Field L] [Algebra F L]
    (g : Gal(L/F)) (x : L) (hx : g x = x) : g ∈ F⟮x⟯.fixingSubgroup := by
  have sub : Subgroup.zpowers g ≤ MulAction.stabilizer Gal(L/F) x :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hx)
  have inc : F⟮x⟯ ≤ fixedField (Subgroup.zpowers g) :=
    adjoin_simple_le_iff.mpr ((mem_fixedField_iff _ _).mpr fun _ h =>
      MulAction.mem_stabilizer_iff.mp (sub h))
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy =>
    (mem_fixedField_iff _ _).mp (inc hy) _ (Subgroup.mem_zpowers _)

theorem ord_extension {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (p : PrimeIdeal F) (q : PrimeIdeal K) [q.asIdeal.LiesOver p.asIdeal]
    (u : Fˣ) :
    ord q (Units.mk0 (algebraMap F K u.val) ((map_ne_zero _).mpr u.ne_zero)) =
      q.asIdeal.ramificationIdx (𝓞 F) * ord p u := by
  let d := Units.mk0 (algebraMap F K u.val) ((map_ne_zero _).mpr u.ne_zero)
  have e := p.valuation_liesOver K q (K := F) u.val
  change p.valuation F u.val ^ q.asIdeal.ramificationIdx (𝓞 F) = q.valuation K d.val at e
  rw [ord_valuation, ord_valuation, ← exp_nsmul, exp_inj, Int.nsmul_eq_mul,
    mul_neg, neg_inj] at e
  exact e.symm

theorem fixed_square_roots : Statements.FixedSquareRoots := by
  intro F L _ _ _ _ _ p P odd prime lies u hu g hg roots z hz
  by_cases nz : z = 0
  · rw [nz, map_zero]
  let K := F⟮z ^ 2⟯
  have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : NumberField K := NumberField.of_module_finite F K
  let q : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have hq : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P q.asIdeal _
  let d := Units.mk0 (algebraMap F K u.val) ((map_ne_zero _).mpr u.ne_zero)
  have nd : ord q d ≠ 0 := by
    rw [show ord q d = _ from ord_extension p q u]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr (Ideal.ramificationIdx_pos (𝓞 F) q.asIdeal).ne') hu
  let n := (ord q d).natAbs
  obtain ⟨y, hy, gy⟩ := roots n
  let t := K.fixingSubgroupEquiv ⟨g, fixes_adjoin g _ hz⟩
  let E := K⟮y⟯
  have : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : NumberField E := NumberField.of_module_finite K E
  let w : PrimeIdeal E := ⟨P.under (𝓞 E), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
  have hw : w.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.tower_bot P w.asIdeal _
  have even : 2 ∣ w.asIdeal.ramificationIdx (𝓞 K) := by
    by_contra h
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left n
    have dv := (ramification_divisibility K E q w hw _ (by positivity) d
      ⟨⟨y, mem_adjoin_simple_self K y⟩, Subtype.ext hy⟩).2 hc
    have bound := Int.natAbs_dvd_natAbs.mpr dv
    rw [Int.natAbs_natCast] at bound
    exact n.lt_two_pow_self.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nd) bound)
  let a := Units.mk0 (⟨z ^ 2, mem_adjoin_simple_self F _⟩ : K)
    (fun e => pow_ne_zero 2 nz (congrArg Subtype.val e))
  let b := Units.mk0 (algebraMap K E a.val) ((map_ne_zero _).mpr a.ne_zero)
  have hb : (2 : ℤ) ∣ ord w b := by
    rw [show ord w b = _ from ord_extension q w a]
    exact dvd_mul_of_dvd_left (by exact_mod_cast even) _
  have ow : (2 : 𝓞 E) ∉ w.asIdeal := by
    rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
    rwa [Ideal.mem_of_liesOver P w.asIdeal, map_ofNat]
  exact unramified_square_root E L w P ow prime ⟨rfl⟩ b hb z rfl
    (E.fixingSubgroupEquiv ⟨t, fixes_adjoin t y gy⟩) hg

end B0198.RamifiedCharacters
