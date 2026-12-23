module

public import B0075.Gowers.Phase
public import B0075.Rank.RankBound
public import B0075.Tensor.AnalyticRank
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

namespace B0075

open Finset Module
open scoped BigOperators ComplexConjugate

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem norm_gowersNormPow_sq_le (s : ℕ) (f : G → ℂ) :
    ‖gowersNormPow s f‖ ^ 2 ≤ ‖gowersNormPow (s + 1) f‖ := by
  have h1 : gowersNormPow s f = 𝔼 h : Fin s → G, 𝔼 x, cubeProduct (fun _ => f) x h := by
    rw [gowersNormPow, gowersInner, Finset.expect_comm]
  have h2 : ‖gowersNormPow (s + 1) f‖ =
      𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖ ^ 2 := by
    rw [gowersNormPow_succ_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
  rw [h1, h2]
  calc ‖𝔼 h : Fin s → G, 𝔼 x, cubeProduct (fun _ => f) x h‖ ^ 2 ≤
        (𝔼 h : Fin s → G, ‖𝔼 x, cubeProduct (fun _ => f) x h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℝ)) 2
    _ ≤ _ := sq_expect_le_expect_sq _

theorem norm_gowersNormPow_pow_le (s t : ℕ) (f : G → ℂ) :
    ‖gowersNormPow s f‖ ^ (2 ^ t) ≤ ‖gowersNormPow (s + t) f‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc ‖gowersNormPow s f‖ ^ 2 ^ (t + 1) = (‖gowersNormPow s f‖ ^ 2 ^ t) ^ 2 := by
          rw [pow_succ, pow_mul]
      _ ≤ ‖gowersNormPow (s + t) f‖ ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ ≤ ‖gowersNormPow (s + t + 1) f‖ := norm_gowersNormPow_sq_le _ f
      _ = _ := by rw [add_assoc]

omit [Fintype G] in
theorem cubeProduct_toCircle {s : ℕ} (P : G → UnitAddCircle) (x : G) (h : Fin s → G) :
    cubeProduct (fun _ y => (AddCircle.toCircle (P y) : ℂ)) x h =
      AddCircle.toCircle (((-1 : ℤ) ^ s) • cubeDiff P h x) := by
  simp only [cubeProduct, conjPow_toCircle]
  rw [← coe_toCircle_sum, sum_cube_eq_cubeDiff]

theorem gowersNormPow_toCircle {s : ℕ} (P : G → UnitAddCircle) (T : (Fin s → G) → UnitAddCircle)
    (hT : ∀ h x, cubeDiff P h x = T h) :
    gowersNormPow s (fun y => (AddCircle.toCircle (P y) : ℂ)) =
      𝔼 h : Fin s → G, (AddCircle.toCircle (((-1 : ℤ) ^ s) • T h) : ℂ) := by
  rw [gowersNormPow, gowersInner, Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ => ?_
  simp only [cubeProduct_toCircle, hT]
  exact Finset.expect_const univ_nonempty _

theorem zsmul_neg_one_pow_eq_zero {s : ℕ} {θ : UnitAddCircle} (h : ((-1 : ℤ) ^ s) • θ = 0) :
    θ = 0 := by
  have h2 : ((-1 : ℤ) ^ s * (-1 : ℤ) ^ s) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← one_zsmul θ, ← h2, mul_zsmul, h, zsmul_zero]

theorem gowersNormPow_eq_card {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] {d : ℕ}
    (P : G → UnitAddCircle) (T : (Fin (d + 1) → G) →ₘₗ[ZMod p] ZMod p)
    (hT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h)) :
    gowersNormPow (d + 1) (fun y => (AddCircle.toCircle (P y) : ℂ)) =
      ((#(univ.filter fun h' : Fin d → G => ∀ y, T (Fin.snoc h' y) = 0) : ℂ) /
        (Fintype.card G ^ d : ℂ)) := by
  classical
  rw [gowersNormPow_toCircle P _ hT]
  let e : (Fin (d + 1) → G) ≃ (Fin d → G) × G :=
    { toFun := fun h => (Fin.init h, h (Fin.last d))
      invFun := fun q => Fin.snoc q.1 q.2
      left_inv := fun h => Fin.snoc_init_self h
      right_inv := fun q => by simp }
  rw [← Fintype.expect_equiv e.symm (fun q => (AddCircle.toCircle (((-1 : ℤ) ^ (d + 1)) •
    ZMod.toAddCircle (T (e.symm q))) : ℂ)) _ (fun _ => rfl), expect_prod_type]
  have hinner : ∀ h' : Fin d → G, 𝔼 y : G, (AddCircle.toCircle (((-1 : ℤ) ^ (d + 1)) •
      ZMod.toAddCircle (T (e.symm (h', y)))) : ℂ) =
        if ∀ y, T (Fin.snoc h' y) = 0 then 1 else 0 := by
    intro h'
    have hsnoc : ∀ y y', T (Fin.snoc h' (y + y')) = T (Fin.snoc h' y) + T (Fin.snoc h' y') := by
      intro y y'
      have h1 := T.map_update_add (Fin.snoc h' 0) (Fin.last d) y y'
      simpa only [Fin.update_snoc_last] using h1
    let ψ : AddChar G ℂ :=
      { toFun := fun y => (AddCircle.toCircle (((-1 : ℤ) ^ (d + 1)) •
          ZMod.toAddCircle (T (Fin.snoc h' y))) : ℂ)
        map_zero_eq_one' := by
          have h0 : T (Fin.snoc h' 0) = 0 := by
            have := hsnoc 0 0
            rw [add_zero] at this
            simpa using this
          simp only [h0, map_zero, smul_zero]
          exact coe_toCircle_zero
        map_add_eq_mul' := fun y y' => by
          simp only [hsnoc, map_add, smul_add]
          exact coe_toCircle_add _ _ }
    have hψ : ∀ y, ψ y = (AddCircle.toCircle (((-1 : ℤ) ^ (d + 1)) •
        ZMod.toAddCircle (T (e.symm (h', y)))) : ℂ) := fun y => rfl
    simp only [← hψ]
    split_ifs with hz
    · have h1 : ∀ y, ψ y = 1 := fun y => by
        show (AddCircle.toCircle (((-1 : ℤ) ^ (d + 1)) •
          ZMod.toAddCircle (T (Fin.snoc h' y))) : ℂ) = 1
        rw [hz y, map_zero, smul_zero]
        exact coe_toCircle_zero
      simp only [h1]
      exact Finset.expect_const univ_nonempty _
    · push Not at hz
      obtain ⟨y₀, hy₀⟩ := hz
      have hne : ψ ≠ 0 := by
        intro h1
        have h2 : ψ y₀ = 1 := by rw [h1]; rfl
        change (AddCircle.toCircle (((-1 : ℤ) ^ (d + 1)) •
          ZMod.toAddCircle (T (Fin.snoc h' y₀))) : ℂ) = 1 at h2
        rw [← coe_toCircle_zero] at h2
        have h3 := AddCircle.injective_toCircle one_ne_zero (Subtype.ext h2)
        exact hy₀ (ZMod.toAddCircle_eq_zero.1 (zsmul_neg_one_pow_eq_zero h3))
      rw [Finset.expect_eq_sum_div_card, AddChar.sum_eq_zero_iff_ne_zero.2 hne, zero_div]
  simp only [hinner]
  rw [Finset.expect_eq_sum_div_card, sum_boole, card_univ, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

theorem exists_inverse (p : ℕ) [hp : Fact p.Prime] (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ S : ℕ, ∀ (n : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle), IsNonclassicalPoly (d + 1) P →
      τ ≤ ‖gowersNormPow (d + 1) (fun y => (AddCircle.toCircle (P y) : ℂ))‖ →
        ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
          (F : (Fin m → UnitAddCircle) → UnitAddCircle),
          m ≤ S ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 1 / τ < (p : ℝ) ^ r :=
    pow_unbounded_of_one_lt _ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨C, hC⟩ := partitionRankLE_of_analyticRank d p r
  obtain ⟨C', hC'⟩ := nonclassicalPolynomialRank d
  refine ⟨C' * (1 + C) ^ C', fun n P hP hτP => ?_⟩
  classical
  have hml := isMultilinearOn_topForm (p := p) hP (Nat.succ_pos d)
  let T : (Fin (d + 1) → Fin n → ZMod p) →ₘₗ[ZMod p] ZMod p :=
    { toFun := topForm p P (d + 1)
      map_update_add' := fun h i a b => by
        convert hml.map_add h i (mem_univ i) a b
      map_update_smul' := fun h i c a => by
        rw [smul_eq_mul]
        convert hml.map_smul h i (mem_univ i) c a }
  have hT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h) := fun h x =>
    (toAddCircle_topForm hP (Nat.succ_pos d) h x).symm
  have hcount := gowersNormPow_eq_card P T hT
  set Z := univ.filter fun h' : Fin d → Fin n → ZMod p => ∀ y, T (Fin.snoc h' y) = 0
  have hV : (Fintype.card (Fin n → ZMod p) : ℝ) ^ d = (p : ℝ) ^ (n * d) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [pow_mul]
  have hVpos : (0 : ℝ) < (p : ℝ) ^ (n * d) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have h1 : τ * (p : ℝ) ^ (n * d) ≤ Z.card := by
    rw [hcount, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast, hV] at hτP
    rwa [le_div_iff₀ hVpos] at hτP
  have h2 : (p : ℝ) ^ (n * d) ≤ (p : ℝ) ^ r * Z.card := by
    have h3 : 1 ≤ τ * (p : ℝ) ^ r := by
      rw [div_lt_iff₀ hτ] at hr
      linarith
    nlinarith
  have hZ : Nat.card {h : Fin d → Fin n → ZMod p //
      ∀ y, T (Fin.snoc (α := fun _ => Fin n → ZMod p) h y) = 0} = Z.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hrank := hC (ZMod p) (ZMod.card p) n T (by
    rw [hZ]
    exact_mod_cast h2)
  obtain ⟨m, Q, F, hm, hQ, hPQ⟩ := hC' p n C P (⇑T) hP hrank hT
  exact ⟨m, Q, F, hm, hQ, hPQ⟩

theorem isNonclassicalPoly_zero_const {V A : Type*} [AddCommGroup V] [AddCommGroup A]
    {f : V → A} (hf : IsNonclassicalPoly 0 f) (x : V) : f x = f 0 := by
  have h := hf (fun _ => x) 0
  rw [cubeDiff_eq_mixedDiff, mixedDiff_single, zero_add] at h
  exact sub_eq_zero.1 h

theorem exists_zmod_of_isNonclassicalPoly {p : ℕ} [hp : Fact p.Prime] {n D : ℕ}
    {Q : (Fin n → ZMod p) → UnitAddCircle} (hQ : IsNonclassicalPoly D Q) (h0 : Q 0 = 0)
    {E : ℕ} (hE : D ≤ E) : ∃ Q' : (Fin n → ZMod p) → ZMod (p ^ E),
      IsNonclassicalPoly D Q' ∧ ∀ x, Q x = ZMod.toAddCircle (Q' x) := by
  have hstep : ∀ j, IsNonclassicalPoly (D - j * (p - 1)) (fun x => p ^ j • Q x) := by
    intro j
    induction j with
    | zero => simpa using hQ
    | succ j ih =>
      have h := ih.nsmul_prime (p := p)
      have e1 : D - j * (p - 1) - (p - 1) = D - (j + 1) * (p - 1) := by
        rw [Nat.sub_sub, add_mul, one_mul]
      rw [e1] at h
      convert h using 2 with x
      rw [pow_succ', mul_smul]
  have hD : D - D * (p - 1) = 0 := by
    have : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    have : D ≤ D * (p - 1) := Nat.le_mul_of_pos_right D this
    omega
  have hc := hstep D
  rw [hD] at hc
  have htor : ∀ x, p ^ E • Q x = 0 := by
    intro x
    have h1 := isNonclassicalPoly_zero_const hc x
    simp only [h0, smul_zero] at h1
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hE
    rw [pow_add, mul_comm, mul_smul, h1, smul_zero]
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  choose Q' hQ' using fun x => exists_toAddCircle (p := p ^ E) (htor x)
  refine ⟨Q', fun h x => ?_, fun x => (hQ' x).symm⟩
  apply ZMod.toAddCircle_injective (p ^ E)
  have hQeq : Q = fun y => ZMod.toAddCircle (Q' y) := funext fun y => (hQ' y).symm
  have h1 : cubeDiff Q h x = ZMod.toAddCircle (cubeDiff Q' h x) := by
    rw [hQeq, cubeDiff_eq_mixedDiff, cubeDiff_eq_mixedDiff, mixedDiff_comp_hom]
  rw [map_zero, ← h1, hQ h x]

end

end B0075
