module

public import B0199.Moment.Local.UnitPairing
public import B0199.Moment.Local.SUnitIndex
public import B0198.Arithmetic.Mertens
public import B0198.Arithmetic.SplitReciprocals
public import B0198.Arithmetic.PrimeSplitting
public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy
public import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Polynomial IntermediateField
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L]

section Frobenius

theorem kummer_vanishes_on_decomposition (hμ : RootsFixed p K L) {u : Kˣ} {𝔓 : PrimeIdeal K}
    (hp𝔓 : (p : 𝓞 K) ∉ 𝔓.asIdeal) (hu : ord 𝔓 u = 0) (φ : Gal(L/K))
    (hφ : IsFrobenius L 𝔓 (primeAbove L 𝔓) φ) (hφu : kummerCocycle p K L u.val φ = 0) :
    ∀ σ ∈ decomposition L (.inl 𝔓), kummerCocycle p K L u.val σ = 0 := by
  intro σ hσ
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) 𝔓
  obtain ⟨r, hr⟩ := exists_root (p := p) (L := L) u.val
  obtain ⟨s, hs, t, ht, rfl⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius K L 𝔓
    (primeAbove L 𝔓) over.1 over.2 φ hφ σ).mp (MulAction.mem_stabilizer_iff.mp hσ)
  have hsr : kummerCocycle p K L u.val s = 0 :=
    kummerCocycle_unramified hμ hp𝔓 hu _ over.1 over.2 hs
  have hφr : φ ∈ MulAction.stabilizer Gal(L/K) r :=
    (kummerCocycle_eq_zero_iff hμ u.ne_zero φ hr).mp hφu
  have hle : (Subgroup.zpowers φ).topologicalClosure ≤ MulAction.stabilizer Gal(L/K) r :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hφr)
      (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral r))
  have htr : kummerCocycle p K L u.val t = 0 :=
    (kummerCocycle_eq_zero_iff hμ u.ne_zero t hr).mpr (MulAction.mem_stabilizer_iff.mp (hle ht))
  rw [kummerCocycle_mul_right hμ u.ne_zero, hsr, htr, add_zero]

end Frobenius

section Splitting

def kummerField (p : ℕ) (L : Type) [Field L] [Algebra K L] (u : K) : IntermediateField K L :=
  IntermediateField.adjoin K ((X ^ p - C u).rootSet L)

omit [Fact p.Prime] [NumberField K] in
theorem kummerField_splitting (u : K) :
    IsSplittingField K (kummerField p L u) (X ^ p - C u) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

omit [NumberField K] in
theorem root_mem_kummerField {u : K} {r : L} (hr : r ^ p = algebraMap K L u) :
    r ∈ kummerField p L u := by
  apply IntermediateField.subset_adjoin
  rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (Fact.out : p.Prime).pos u), aeval_def, eval₂_sub,
    eval₂_X_pow, eval₂_C, hr, sub_self]

omit [NumberField K] in
theorem kummerCocycle_pow_apply (hμ : RootsFixed p K L) {π : K} (hπ : π ≠ 0) (σ : Gal(L/K))
    (n : ℕ) : kummerCocycle p K L π (σ ^ n) = n • kummerCocycle p K L π σ := by
  induction n with
  | zero =>
    have e := kummerCocycle_mul_right hμ hπ (1 : Gal(L/K)) 1
    rw [mul_one] at e
    rw [pow_zero, zero_nsmul]
    exact left_eq_add.mp e
  | succ n ih => rw [pow_succ, kummerCocycle_mul_right hμ hπ, ih, succ_nsmul]

theorem kummer_surjective [NeZero p] (hμ : RootsFixed p K L) {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p)
    {u : Kˣ} (hnot : ∀ b : K, b ^ p ≠ u.val) (i : ZMod p) :
    ∃ σ : Gal(L/K), rootLog hζ (kummerCocycle p K L u.val σ) = i := by
  have : IsGalois K L := {}
  obtain ⟨r, hr⟩ := exists_root (p := p) (L := L) u.val
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Gal(L/K), kummerCocycle p K L u.val σ₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hfix : ∀ σ : Gal(L/K), σ r = r := fun σ =>
      (kummerCocycle_eq_zero_iff hμ u.ne_zero σ hr).mp (h σ)
    obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).mpr hfix
    apply hnot b
    apply (algebraMap K L).injective
    rw [map_pow, hb, hr]
  set a := rootLog hζ (kummerCocycle p K L u.val σ₀)
  have ha : a ≠ 0 := fun h => hσ₀ ((rootLog hζ).map_eq_zero_iff.mp h)
  refine ⟨σ₀ ^ (i * a⁻¹).val, ?_⟩
  rw [kummerCocycle_pow_apply hμ u.ne_zero, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val,
    mul_assoc, inv_mul_cancel₀ ha, mul_one]

omit [IsAlgClosure K L] in
theorem liesOver_smul (σ : Gal(L/K)) (P : Ideal (𝓞 L)) (𝔓 : PrimeIdeal K)
    (h : P.LiesOver 𝔓.asIdeal) : (σ • P).LiesOver 𝔓.asIdeal := by
  constructor
  ext x
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have fix : σ⁻¹ • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x :=
    RingOfIntegers.ext (σ⁻¹.commutes x.val)
  rw [fix]
  exact Ideal.mem_of_liesOver P 𝔓.asIdeal x

theorem splitsCompletely_of_decomposition [NeZero p] (hμ : RootsFixed p K L) {ζ : Lˣ}
    (hζ : IsPrimitiveRoot ζ p) {u : Kˣ} (hnot : ∀ b : K, b ^ p ≠ u.val)
    (E : IntermediateField K L) [NumberField E] [FiniteDimensional K E] [IsGalois K E]
    (hfin : Module.finrank K E = p) {r : L} (hr : r ^ p = algebraMap K L u.val) (hrE : r ∈ E)
    {𝔓 : PrimeIdeal K}
    (hD : ∀ σ ∈ decomposition L (.inl 𝔓), kummerCocycle p K L u.val σ = 0) :
    splitsCompletely E 𝔓 := by
  classical
  have : IsAlgClosure E L :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) E⟩
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) 𝔓
  have hP : (primeAbove L 𝔓).IsPrime := over.1
  choose σ hσ using kummer_surjective hμ hζ hnot
  have hunder (i : ZMod p) :
      ((σ i • primeAbove L 𝔓).under (𝓞 E)).IsPrime ∧
        ((σ i • primeAbove L 𝔓).under (𝓞 E)).LiesOver 𝔓.asIdeal := by
    have := hP.smul (σ i)
    have := liesOver_smul (σ i) _ 𝔓 over.2
    have : (σ i • primeAbove L 𝔓).LiesOver ((σ i • primeAbove L 𝔓).under (𝓞 E)) := ⟨rfl⟩
    exact ⟨Ideal.IsPrime.under _ _,
      Ideal.LiesOver.tower_bot (σ i • primeAbove L 𝔓) ((σ i • primeAbove L 𝔓).under (𝓞 E)) _⟩
  let Q (i : ZMod p) : PrimeIdeal E :=
    ⟨(σ i • primeAbove L 𝔓).under (𝓞 E), (hunder i).1,
      have := (hunder i).2
      Ideal.ne_bot_of_liesOver_of_ne_bot 𝔓.ne_bot _⟩
  have hQP (i : ZMod p) : (σ i • primeAbove L 𝔓).LiesOver (Q i).asIdeal := ⟨rfl⟩
  have hQ𝔓 (i : ZMod p) : (Q i).asIdeal.LiesOver 𝔓.asIdeal := (hunder i).2
  have hmem (i : ZMod p) : Q i ∈ primesAbove E 𝔓 :=
    (mem_primesAbove 𝔓 (Q i)).mpr ((primeBelow_eq_iff 𝔓 (Q i)).mpr ⟨(Q i).isPrime, hQ𝔓 i⟩)
  have hinj : Function.Injective Q := by
    intro i j hij
    have hPi := hP.smul (σ i)
    have hPj := hP.smul (σ j)
    have hlj : (σ j • primeAbove L 𝔓).LiesOver (Q i).asIdeal := by rw [hij]; exact hQP j
    obtain ⟨τ, hτ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy E L (Q i)
      (σ i • primeAbove L 𝔓) (σ j • primeAbove L 𝔓) hPi (hQP i) hPj hlj
    let τK : Gal(L/K) := τ.restrictScalars K
    have hτK : τK • (σ i • primeAbove L 𝔓) = σ j • primeAbove L 𝔓 := hτ
    have hstab : (σ j)⁻¹ * τK * σ i ∈ decomposition L (.inl 𝔓) := by
      change (σ j)⁻¹ * τK * σ i ∈ MulAction.stabilizer Gal(L/K) (primeAbove L 𝔓)
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hτK, inv_smul_smul]
    have hτr : kummerCocycle p K L u.val τK = 0 := by
      apply (kummerCocycle_eq_zero_iff hμ u.ne_zero τK hr).mpr
      change τ (algebraMap E L ⟨r, hrE⟩) = algebraMap E L ⟨r, hrE⟩
      exact τ.commutes _
    have h0 := hD _ hstab
    rw [kummerCocycle_mul_right hμ u.ne_zero, kummerCocycle_mul_right hμ u.ne_zero, hτr,
      add_zero] at h0
    have hinv : kummerCocycle p K L u.val (σ j)⁻¹ = -kummerCocycle p K L u.val (σ j) := by
      have e := kummerCocycle_mul_right hμ u.ne_zero (σ j)⁻¹ (σ j)
      rw [inv_mul_cancel] at e
      have e1 := kummerCocycle_mul_right hμ u.ne_zero (1 : Gal(L/K)) 1
      rw [mul_one, left_eq_add] at e1
      rw [e1] at e
      exact eq_neg_of_add_eq_zero_left e.symm
    rw [hinv, neg_add_eq_zero] at h0
    rw [← hσ i, ← hσ j, h0]
  have hcard : p ≤ (primesAbove E 𝔓).card := by
    have h := Finset.card_le_card_of_injOn Q (s := Finset.univ) (t := primesAbove E 𝔓)
      (fun i _ => hmem i) hinj.injOn
    rwa [Finset.card_univ, ZMod.card] at h
  have hle := primesAbove_card_le K E 𝔓
  rw [hfin] at hle
  change (𝔓.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E
  rw [← primesAbove_card, hfin]
  omega

theorem false_of_split (E : Type) [Field E] [NumberField E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (h2 : 2 ≤ Module.finrank K E) (S : Finset (PrimeIdeal K))
    (hsplit : ∀ 𝔓, 𝔓 ∉ S → splitsCompletely E 𝔓) : False := by
  classical
  obtain ⟨C, hC, hm⟩ := mertens K
  obtain ⟨C', hC', hs⟩ := splitReciprocals K E
  set B := ∑ s ∈ S, (primeNorm s)⁻¹
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ => (inv_pos.mpr (primeNorm_pos s)).le
  have key (Y : ℝ) : reciprocalSum (K := K) (fun _ => True) Y ≤
      reciprocalSum (K := K) (splitsCompletely E) Y + B := by
    unfold reciprocalSum
    rw [Finset.filter_true, ← Finset.sum_filter_add_sum_filter_not (primesUpTo K Y)
      (splitsCompletely E)]
    gcongr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      by_contra hn
      exact (Finset.mem_filter.mp hq).2 (hsplit q hn)
    · intro s _ _
      exact (inv_pos.mpr (primeNorm_pos s)).le
  have hd : (2 : ℝ) ≤ (Module.finrank K E : ℝ) := by exact_mod_cast h2
  set d : ℝ := (Module.finrank K E : ℝ)
  set T : ℝ := 2 * (C + C' + B) + 2
  set Y : ℝ := Real.exp (Real.exp T)
  have hT : 2 ≤ T := by linarith
  have hY : 3 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Real.exp T := by
      have := Real.add_one_le_exp T
      linarith
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have hlog : Real.log (Real.log Y) = T := by rw [Real.log_exp, Real.log_exp]
  have e1 := hm Y hY
  have e2 := hs Y hY
  rw [hlog, abs_le] at e1 e2
  have e3 := key Y
  have hdiv : T / d ≤ T / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hd
  linarith [e1.1, e2.2]

end Splitting

end B0199.Moment.Local
