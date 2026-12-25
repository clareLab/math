module

public import SelbergOrthogonality.Prescription.UnitCircle
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped ComplexConjugate

namespace Selberg.Prescription

def circlePoint (u : ℝ) (positive : Bool) : ℂ :=
  ⟨u, if positive then Real.sqrt (1 - u ^ 2) else -Real.sqrt (1 - u ^ 2)⟩

theorem norm_circlePoint {u : ℝ} (hu : |u| < 1) (positive : Bool) :
    ‖circlePoint u positive‖ = 1 := by
  have hu' := abs_lt.mp hu
  have hp := mul_nonneg (show 0 ≤ 1 - u by linarith) (show 0 ≤ 1 + u by linarith)
  have hpos : 0 ≤ 1 - u^2 := by nlinarith
  have he : ‖circlePoint u positive‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    cases positive <;> simp [circlePoint] <;> nlinarith [Real.sq_sqrt hpos]
  nlinarith [norm_nonneg (circlePoint u positive)]

theorem circlePoint_opposite (u : ℝ) :
    circlePoint u false + circlePoint u true = ((2 * u : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [circlePoint, two_mul]

def polarMean (d : ℕ) (a : ℝ) : ℝ :=
  (a-(d%2:ℕ))/(2*(d/2:ℕ))

def polarNode (d : ℕ) (a : ℝ) (j : Fin (d/2)) : ℝ :=
  polarMean d a + (1 - |polarMean d a|) *
    (2 * (j.val : ℝ) - (d/2:ℕ) + 1)/(2*(d/2:ℕ))

def polarParams (d : ℕ) (a : ℝ) (ξ : ℂ) (i : (Fin (d/2) × Bool) ⊕ Fin (d%2)) : ℂ :=
  ξ * Sum.elim (fun j => circlePoint (polarNode d a j.1) j.2) (fun _ => 1) i

theorem polarParams_data {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha₀ : 0 ≤ a) (ha : a < d)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    Function.Injective (polarParams d a ξ) ∧
      (∀ i, ‖polarParams d a ξ i‖ = 1) ∧
      ∑ i, polarParams d a ξ i = ξ * (a:ℂ) := by
  let b := d / 2
  let r := d % 2
  have hd' : b * 2 + r = d := by dsimp [b, r]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hr : r ≤ 1 := by dsimp [r]; omega
  have hbr : (b : ℝ) * 2 + r = d := by exact_mod_cast hd'
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  let u := polarMean d a
  have hu : |u| < 1 := by
    rw [abs_lt]
    constructor
    · dsimp [u, polarMean, b, r]
      apply (lt_div_iff₀ (by positivity)).mpr
      have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
      linarith [ha₀]
    · dsimp [u, polarMean, b, r]
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith
  let δ := 1 - |u|
  let v (j : Fin b) := polarNode d a j
  have hvformula (j : Fin b) : v j = u + δ * ((2 : ℝ) * j.val - b + 1) / (2 * b) := rfl
  have hδ : 0 < δ := sub_pos.mpr hu
  have hv (j : Fin b) : |v j| < 1 := by
    have hj₀ : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hj₁ : (j.val : ℝ) < b := by exact_mod_cast j.isLt
    have hf : |((2 : ℝ) * j.val - b + 1) / (2 * b)| < 1 := by
      rw [abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      have hp : (j.val : ℝ) + 1 ≤ b := by exact_mod_cast j.isLt
      constructor <;> linarith
    have hm := mul_lt_mul_of_pos_left hf hδ
    calc
      |v j| ≤ |u| + δ * |((2 : ℝ) * j.val - b + 1) / (2 * b)| := by
        simpa [hvformula, mul_div_assoc, abs_mul, abs_of_pos hδ] using
          (abs_add_le u (δ * (((2 : ℝ) * j.val - b + 1) / (2 * b))))
      _ < 1 := by dsimp [δ] at hm; linarith
  have hv_inj : Function.Injective v := by
    intro j k hjk
    have hs : δ * (2 * (j.val : ℝ) - b + 1) = δ * (2 * (k.val : ℝ) - b + 1) := by
      have h : δ * (2 * (j.val : ℝ) - b + 1) / (2 * b) =
          δ * (2 * (k.val : ℝ) - b + 1) / (2 * b) := add_left_cancel (by simpa only [hvformula] using hjk)
      exact (div_left_inj' (by positivity : (2 : ℝ) * b ≠ 0)).mp h
    have h := mul_left_cancel₀ hδ.ne' hs
    apply Fin.ext
    exact_mod_cast (show (j.val : ℝ) = k.val by linarith)
  let α : (Fin b × Bool) ⊕ Fin r → ℂ :=
    Sum.elim (fun jt => circlePoint (v jt.1) jt.2) (fun _ => 1)
  have hi (j : Fin b) : 0 < Real.sqrt (1 - v j ^ 2) := by
    have h := abs_lt.mp (hv j)
    have hp := mul_pos (show 0 < 1 - v j by linarith) (show 0 < 1 + v j by linarith)
    exact Real.sqrt_pos.2 (by nlinarith)
  have hαnorm (a : (Fin b × Bool) ⊕ Fin r) : ‖α a‖ = 1 := by
    cases a with
    | inl jt => exact norm_circlePoint (hv jt.1) jt.2
    | inr j => exact norm_one
  have hαinj : Function.Injective α := by
    intro x y hxy
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hxy' : circlePoint (v x.1) x.2 = circlePoint (v y.1) y.2 := hxy
        have hreal : v x.1 = v y.1 := congrArg Complex.re hxy'
        have hf := hv_inj hreal
        have him := congrArg Complex.im hxy'
        have hbool : x.2 = y.2 := by
          simp only [circlePoint, hf] at him
          have hpos := hi y.1
          cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy] at him ⊢ <;> linarith
        exact congrArg Sum.inl (Prod.ext hf hbool)
      | inr y =>
        have hh : v x.1 = 1 := congrArg Complex.re hxy
        linarith [(abs_lt.mp (hv x.1)).2]
    | inr x =>
      cases y with
      | inl y =>
        have hh : v y.1 = 1 := congrArg Complex.re hxy.symm
        linarith [(abs_lt.mp (hv y.1)).2]
      | inr y =>
        congr 1
        apply Fin.ext
        omega
  have hsum_val : (∑ j : Fin b, (j.val : ℝ)) * 2 = (b : ℝ) * (b - 1) := by
    have h := sum_range_id_mul_two b
    rw [← Fin.sum_univ_eq_sum_range] at h
    have hc := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast [show 1 ≤ b by omega] at hc
    exact hc
  have hsum_v : ∑ j : Fin b, v j = b * u := by
    have ht : (∑ j : Fin b, (2 * (j.val : ℝ) - b + 1)) = 0 := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    have hzero : (∑ j : Fin b, δ * (2 * (j.val : ℝ) - b + 1) / (2 * b)) = 0 := by
      rw [← sum_div, ← mul_sum, ht, mul_zero, zero_div]
    simp_rw [hvformula]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hzero, add_zero]
  have hsum : ∑ a, α a = (a : ℂ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hp (x : Fin b) : (∑ j : Bool, α (Sum.inl (x, j))) = ((2 * v x : ℝ) : ℂ) := by
      rw [Fintype.sum_bool]
      simpa only [α, Sum.elim_inl, add_comm] using circlePoint_opposite (v x)
    simp only [hp, α, Sum.elim_inr, ← Complex.ofReal_sum, ← mul_sum, hsum_v, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_add]
    apply Complex.ofReal_injective.eq_iff.mpr
    have he : 2 * (b : ℝ) * u = a - r := by
      change 2 * (b : ℝ) * ((a - r) / (2 * b)) = a - r
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) * b ≠ 0)]
    linarith only [he]
  have hξ₀ : ξ ≠ 0 := by intro h; simp [h] at hξ
  have he (i : (Fin b × Bool) ⊕ Fin r) :
      polarParams d a ξ i = ξ * α i := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [he] at hij
    exact hαinj (mul_left_cancel₀ hξ₀ hij)
  · intro i
    rw [he, norm_mul, hξ, hαnorm, one_mul]
  · simp_rw [he]
    rw [← mul_sum, hsum]

def polarDen (d : ℕ) (a : ℝ) (ξ : ℂ) : ℂ[X] :=
  ∏ i, (1 - C (polarParams d a ξ i) * X)

def polarQuadratic (a : ℝ) (ξ : ℂ) : ℂ[X] :=
  1 - C (2 * ξ * (a:ℂ)) * X + C (ξ^2) * X^2

theorem polarDen_eq_quadratics {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha : a < d) (ξ : ℂ) :
    polarDen d a ξ =
      (∏ j : Fin (d/2), polarQuadratic (polarNode d a j) ξ) *
        ∏ _j : Fin (d%2), (1 - C ξ * X) := by
  obtain ⟨_,hn,_⟩ := polarParams_data hd ha₀ ha (ξ := 1) (by simp)
  unfold polarDen
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · apply prod_congr rfl
    intro j _
    let u := polarNode d a j
    let g := circlePoint u true
    let g' := circlePoint u false
    have hg : ‖g‖ = 1 := by simpa [polarParams, g, u] using hn (Sum.inl (j,true))
    have hpair : g + g' = (2:ℂ)*(u:ℂ) := by
      simpa [g, g', add_comm, Complex.ofReal_mul] using circlePoint_opposite u
    have hg' : g' = starRingEnd ℂ g := by
      apply Complex.ext <;> simp [g,g',circlePoint]
    have hprod : g*g' = 1 := by
      rw [hg', Complex.mul_conj, Complex.normSq_eq_norm_sq, hg]
      norm_num
    rw [Fintype.prod_bool]
    change (1-C (ξ*g)*X)*(1-C (ξ*g')*X) = polarQuadratic u ξ
    have hsum : C (ξ*g) + C (ξ*g') = C (2*ξ*(u:ℂ)) := by
      rw [← map_add, ← mul_add, hpair]
      congr 1
      ring
    have hprod' : C (ξ*g) * C (ξ*g') = C (ξ^2) := by
      rw [← C_mul, show ξ*g*(ξ*g') = ξ^2*(g*g') by ring, hprod, mul_one]
    calc
      _ = 1-(C (ξ*g)+C (ξ*g'))*X + (C (ξ*g)*C (ξ*g'))*X^2 := by ring
      _ = _ := by rw [hsum,hprod']; rfl
  · simp [polarParams]

theorem polarNode_abs_le {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha₀ : 0 ≤ a) (ha : a < d)
    (j : Fin (d/2)) : |polarNode d a j| ≤ 1 := by
  obtain ⟨_,hn,_⟩ := polarParams_data hd ha₀ ha (ξ := 1) (by simp)
  have h := Complex.abs_re_le_norm (polarParams d a 1 (Sum.inl (j,true)))
  rw [hn] at h
  simpa [polarParams,circlePoint] using h

theorem polarNode_lipschitz {d : ℕ} (hd : 2 ≤ d) (a a' : ℝ)
    (j : Fin (d/2)) : |polarNode d a j-polarNode d a' j| ≤ |a-a'| := by
  let b := d/2
  let u := polarMean d a
  let u' := polarMean d a'
  let w : ℝ := (2*(j.val:ℝ)-b+1)/(2*b)
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by dsimp [b]; omega)
  have hj : (j.val:ℝ)+1 ≤ b := by exact_mod_cast j.isLt
  have hj0 : 0 ≤ (j.val:ℝ) := Nat.cast_nonneg _
  have hw : |w| ≤ 1 := by
    rw [abs_le]
    constructor
    · dsimp [w]
      apply (le_div_iff₀ (by positivity : 0 < 2*(b:ℝ))).mpr
      linarith
    · dsimp [w]
      apply (div_le_iff₀ (by positivity : 0 < 2*(b:ℝ))).mpr
      linarith
  have hdiff : 2*|u-u'| ≤ |a-a'| := by
    unfold u u' polarMean
    have hb' : (0:ℝ) < 2*((d/2:ℕ):ℝ) := by
      dsimp [b] at hb
      linarith
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div,
      abs_of_nonneg hb'.le, ← mul_div_assoc]
    apply (div_le_iff₀ hb').mpr
    have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg (a-a'))
    dsimp [b] at hh
    nlinarith
  have he : polarNode d a j-polarNode d a' j =
      (u-u')+(|u'|-|u|)*w := by
    unfold polarNode u u' w b
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]
    have hh := mul_le_of_le_one_right (abs_nonneg (|u'|-|u|)) hw
    have hh' := abs_abs_sub_abs_le_abs_sub u' u
    rw [abs_sub_comm u' u] at hh'
    linarith [hh.trans hh'])

theorem prodLinear_data {ι : Type*} [Fintype ι] (a : ι → ℂ) {T : ℂ}
    (hinj : Function.Injective a) (hnorm : ∀ i, ‖a i‖ = 1) (hsum : ∑ i, a i = T) :
    let P : ℂ[X] := ∏ i, (1 - C (a i) * X)
    P.natDegree = Fintype.card ι ∧ P.coeff 0 = 1 ∧ P.coeff 1 = -T ∧
      P.roots.Nodup ∧ ∀ z, P.IsRoot z → ‖z‖ = 1 := by
  classical
  let f (i : ι) : ℂ[X] := 1 - C (a i) * X
  let P : ℂ[X] := ∏ i, f i
  have hf₀ (i : ι) : (f i).coeff 0 = 1 := by simp [f]
  have h₀ : P.coeff 0 = 1 := by
    change (∏ i, f i).coeff 0 = 1
    rw [coeff_zero_prod]
    simp [hf₀]
  have h₁' (s : Finset ι) : (∏ i ∈ s, f i).coeff 1 = -∑ i ∈ s, a i := by
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert i s hi ih =>
      rw [prod_insert hi, mul_coeff_one, ih, coeff_zero_prod, sum_insert hi]
      simp [hf₀, f, Polynomial.coeff_one]
  have h₁ : P.coeff 1 = -T := (h₁' univ).trans (congrArg Neg.neg hsum)
  have ha (i : ι) : a i ≠ 0 := by
    intro he
    simpa [he] using hnorm i
  have hfroot (i : ι) : (f i).roots = { (a i)⁻¹ } := by
    have he : f i = C (-(a i)) * (X - C (a i)⁻¹) := by
      change 1 - C (a i) * X = _
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (ha i), map_neg, map_neg, map_one]
      ring
    rw [he, roots_C_mul _ (neg_ne_zero.mpr (ha i)), roots_X_sub_C]
  have hnz : P ≠ 0 := by
    intro he
    simp [he] at h₀
  have hroots : P.roots = (univ : Finset ι).val.map (fun i => (a i)⁻¹) := by
    rw [show P.roots = (univ : Finset ι).val.bind (fun i => (f i).roots) from
      roots_prod f univ hnz]
    simp only [hfroot, Multiset.bind_singleton]
  refine ⟨?_, h₀, h₁, ?_, ?_⟩
  · rw [(IsAlgClosed.splits P).natDegree_eq_card_roots, hroots, Multiset.card_map]
    simp
  · rw [hroots]
    apply (Multiset.nodup_map_iff_of_injective
      (f := fun i : ι => (a i)⁻¹) (fun _ _ hh => hinj (inv_injective hh))).2
    exact univ.nodup
  · intro z hz
    have hm : z ∈ P.roots := (mem_roots hnz).mpr hz
    rw [hroots] at hm
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hm
    rw [norm_inv, hnorm i, inv_one]

def CoeffLe (D : ℕ) (P : ℂ[X]) (B : ℝ) : Prop := ∀ k ≤ D, ‖P.coeff k‖ ≤ B

theorem CoeffLe.nonneg {D : ℕ} {P : ℂ[X]} {B : ℝ} (h : CoeffLe D P B) : 0 ≤ B :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

theorem CoeffLe.mono {D : ℕ} {P : ℂ[X]} {a b : ℝ} (h : CoeffLe D P a) (hab : a ≤ b) :
    CoeffLe D P b := fun k hk => (h k hk).trans hab

theorem CoeffLe.add {D : ℕ} {P Q : ℂ[X]} {a b : ℝ} (hP : CoeffLe D P a) (hQ : CoeffLe D Q b) :
    CoeffLe D (P + Q) (a + b) := fun k hk => by
  rw [coeff_add]
  exact (norm_add_le _ _).trans (add_le_add (hP k hk) (hQ k hk))

theorem CoeffLe.mul {D : ℕ} {P Q : ℂ[X]} {a b : ℝ} (hP : CoeffLe D P a) (hQ : CoeffLe D Q b) :
    CoeffLe D (P * Q) ((D + 1) * (a * b)) := fun k hk => by
  rw [coeff_mul]
  have ha := hP.nonneg
  have hb := hQ.nonneg
  calc ‖∑ x ∈ antidiagonal k, P.coeff x.1 * Q.coeff x.2‖
      ≤ ∑ x ∈ antidiagonal k, ‖P.coeff x.1 * Q.coeff x.2‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ antidiagonal k, a * b := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := mem_antidiagonal.mp hx
        rw [norm_mul]
        exact mul_le_mul (hP _ (by omega)) (hQ _ (by omega)) (norm_nonneg _) ha
    _ = (k + 1) * (a * b) := by
        rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (D + 1) * (a * b) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg ha hb)
        have : (k : ℝ) ≤ D := by exact_mod_cast hk
        linarith

theorem CoeffLe.prod {ι : Type*} {D : ℕ} {M : ℝ} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, CoeffLe D (f i) M) :
    CoeffLe D (∏ i ∈ s, f i) (((D + 1) * M) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [prod_empty, card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ]
    have h1 := (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))
    exact h1.mono (le_of_eq (by ring))

theorem CoeffLe.prod_sub_prod {ι : Type*} {D : ℕ} {M δ : ℝ} (hM : 1 ≤ M) (s : Finset ι)
    (f g : ι → ℂ[X]) (hf : ∀ i ∈ s, CoeffLe D (f i) M) (hg : ∀ i ∈ s, CoeffLe D (g i) M)
    (hfg : ∀ i ∈ s, CoeffLe D (f i - g i) δ) :
    CoeffLe D (∏ i ∈ s, f i - ∏ i ∈ s, g i) (s.card * ((D + 1) * M) ^ s.card * δ) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k hk; simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hg i (mem_insert_of_mem hi))
      (fun i hi => hfg i (mem_insert_of_mem hi))
    have hG := CoeffLe.prod s g (fun i hi => hg i (mem_insert_of_mem hi))
    have hδ : 0 ≤ δ := (hfg a (mem_insert_self a s)).nonneg
    have e : ∏ i ∈ insert a s, f i - ∏ i ∈ insert a s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by
      rw [prod_insert ha, prod_insert ha]; ring
    rw [e, card_insert_of_notMem ha]
    have h := ((hf a (mem_insert_self a s)).mul ih').add ((hfg a (mem_insert_self a s)).mul hG)
    refine h.mono ?_
    have hc1 : (D : ℝ) + 1 ≤ (D + 1) * M := le_mul_of_one_le_right (by positivity) hM
    have hcp : (0 : ℝ) ≤ (((D : ℝ) + 1) * M) ^ s.card := pow_nonneg (by positivity) _
    have key := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hδ hcp)
    push_cast
    rw [pow_succ]
    nlinarith [key]

theorem polarQuadratic_coeff (u : ℝ) (ξ : ℂ) (k : ℕ) :
    (polarQuadratic u ξ).coeff k =
      if k = 0 then 1 else if k = 1 then -(2 * ξ * u) else if k = 2 then ξ ^ 2 else 0 := by
  simp only [polarQuadratic, coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases k with _ | _ | _ | k <;> simp

theorem linear_coeff (ξ : ℂ) (k : ℕ) :
    (1 - C ξ * X : ℂ[X]).coeff k = if k = 0 then 1 else if k = 1 then -ξ else 0 := by
  simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
  rcases k with _ | _ | k <;> simp

theorem polarQuadratic_coeffLe (D : ℕ) {u : ℝ} (hu : |u| ≤ 1) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    CoeffLe D (polarQuadratic u ξ) 2 := by
  intro k _
  rw [polarQuadratic_coeff]
  split_ifs
  · norm_num
  · rw [norm_neg, norm_mul, norm_mul, hξ, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith
  · rw [norm_pow, hξ]; norm_num
  · norm_num

theorem linear_coeffLe (D : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) : CoeffLe D (1 - C ξ * X) 2 := by
  intro k _
  rw [linear_coeff]
  split_ifs
  · norm_num
  · rw [norm_neg, hξ]; norm_num
  · norm_num

theorem polarQuadratic_sub_coeffLe (D : ℕ) {u u' : ℝ} (hu' : |u'| ≤ 1) {ξ ξ' : ℂ}
    (hξ : ‖ξ‖ = 1) (hξ' : ‖ξ'‖ = 1) :
    CoeffLe D (polarQuadratic u ξ - polarQuadratic u' ξ') (2 * |u - u'| + 2 * ‖ξ - ξ'‖) := by
  intro k _
  rw [coeff_sub, polarQuadratic_coeff, polarQuadratic_coeff]
  have h0 : 0 ≤ |u - u'| := abs_nonneg _
  have h1 : 0 ≤ ‖ξ - ξ'‖ := norm_nonneg _
  split_ifs
  · simp; positivity
  · have e : -(2 * ξ * (u : ℂ)) - -(2 * ξ' * (u' : ℂ)) =
        -2 * (ξ * ((u - u' : ℝ) : ℂ) + (ξ - ξ') * (u' : ℂ)) := by push_cast; ring
    rw [e, norm_mul]
    have hn : ‖ξ * ((u - u' : ℝ) : ℂ) + (ξ - ξ') * (u' : ℂ)‖ ≤ |u - u'| + ‖ξ - ξ'‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hξ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, one_mul]
      have := mul_le_mul_of_nonneg_left hu' h1
      linarith
    have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    linarith
  · have e : ξ ^ 2 - ξ' ^ 2 = (ξ - ξ') * (ξ + ξ') := by ring
    rw [e, norm_mul]
    have h3 : ‖ξ + ξ'‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hξ, hξ']; norm_num)
    have := mul_le_mul_of_nonneg_left h3 h1
    linarith
  · simp; positivity

theorem linear_sub_coeffLe (D : ℕ) (ξ ξ' : ℂ) (c : ℝ) (hc : 0 ≤ c) :
    CoeffLe D ((1 - C ξ * X) - (1 - C ξ' * X)) (c + 2 * ‖ξ - ξ'‖) := by
  intro k _
  rw [coeff_sub, linear_coeff, linear_coeff]
  have h1 : 0 ≤ ‖ξ - ξ'‖ := norm_nonneg _
  split_ifs
  · simp; positivity
  · rw [show -ξ - -ξ' = -(ξ - ξ') by ring, norm_neg]; linarith
  · simp; positivity

def polarPoly (d : ℕ) (z : ℂ) : ℂ[X] := polarDen d ‖z‖ (z / ‖z‖)

theorem norm_unitDir {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]

theorem unitDir_mul {z : ℂ} (hz : z ≠ 0) : z / (‖z‖ : ℂ) * (‖z‖ : ℂ) = z :=
  div_mul_cancel₀ z (by exact_mod_cast norm_ne_zero_iff.mpr hz)

theorem unitDir_lipschitz {z z' : ℂ} (hz : 1 / 2 ≤ ‖z‖) (hz' : 1 / 2 ≤ ‖z'‖) :
    ‖z / (‖z‖ : ℂ) - z' / (‖z'‖ : ℂ)‖ ≤ 4 * ‖z - z'‖ := by
  have hr : 0 < ‖z‖ := by linarith
  have hr' : 0 < ‖z'‖ := by linarith
  have hrc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrc' : (‖z'‖ : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have e : z / (‖z‖ : ℂ) - z' / (‖z'‖ : ℂ) =
      ((z - z') + z' / (‖z'‖ : ℂ) * ((‖z'‖ - ‖z‖ : ℝ) : ℂ)) / (‖z‖ : ℂ) := by
    field_simp
    push_cast
    ring
  have hdir : ‖z' / (‖z'‖ : ℂ)‖ = 1 := norm_unitDir (by intro h; rw [h, norm_zero] at hz'; linarith)
  rw [e, norm_div, Complex.norm_real, norm_norm, div_le_iff₀ hr]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hdir, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |‖z'‖ - ‖z‖| ≤ ‖z - z'‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le z z'
  have h2 : 0 ≤ ‖z - z'‖ := norm_nonneg _
  nlinarith

theorem polarPoly_factor {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : z ≠ 0) (hzd : ‖z‖ < d) :
    ∃ α : Fin d → ℂ, Function.Injective α ∧ (∀ j, ‖α j‖ = 1) ∧ ∑ j, α j = z ∧
      polarPoly d z = ∏ j, (1 - C (α j) * X) := by
  obtain ⟨hinj, hn, hs⟩ := polarParams_data hd (norm_nonneg z) hzd (norm_unitDir hz)
  let e : (Fin (d / 2) × Bool) ⊕ Fin (d % 2) ≃ Fin d := Fintype.equivFinOfCardEq (by simp; omega)
  refine ⟨fun j => polarParams d ‖z‖ (z / ‖z‖) (e.symm j), hinj.comp e.symm.injective,
    fun j => hn _, ?_, ?_⟩
  · rw [e.symm.sum_comp (fun i => polarParams d ‖z‖ (z / ‖z‖) i), hs, unitDir_mul hz]
  · rw [polarPoly, polarDen]
    exact (e.symm.prod_comp (fun i => 1 - C (polarParams d ‖z‖ (z / ‖z‖) i) * X)).symm

theorem polarPoly_data {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : z ≠ 0) (hzd : ‖z‖ < d) :
    (polarPoly d z).natDegree = d ∧ UnitPoly (polarPoly d z) ∧ (polarPoly d z).coeff 1 = -z ∧
      (polarPoly d z).roots.Nodup := by
  obtain ⟨α, hinj, hn, hs, he⟩ := polarPoly_factor hd hz hzd
  obtain ⟨h1, h2, h3, h4, h5⟩ := prodLinear_data α hinj hn hs
  rw [he]
  simp only [Fintype.card_fin] at h1
  exact ⟨h1, ⟨h2, h5⟩, h3, h4⟩

theorem polarPoly_sign {d : ℕ} (z : ℂ) {e : ℂ} (he : e = 1 ∨ e = -1) :
    (polarPoly d z).comp (C e * X) = polarPoly d (e * z) := by
  have hn : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  have h1 : ‖e * z‖ = ‖z‖ := by rw [norm_mul, hn, one_mul]
  rw [polarPoly, polarPoly, polarDen, polarDen, h1, Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, polarParams]
  rw [← mul_assoc, ← C_mul, mul_div_assoc]
  congr 3
  ring

theorem polarPoly_conj {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hzd : ‖z‖ < d) :
    (polarPoly d z).map (starRingEnd ℂ) = polarPoly d (conj z) := by
  have h1 : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  rw [polarPoly, polarPoly, h1, polarDen_eq_quadratics hd (norm_nonneg z) hzd,
    polarDen_eq_quadratics hd (norm_nonneg z) hzd, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_prod]
  have hdir : conj (z / (‖z‖ : ℂ)) = conj z / (‖z‖ : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    simp only [polarQuadratic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, map_C, map_X, Polynomial.map_pow, map_mul, map_pow, Complex.conj_ofReal,
      map_ofNat, Polynomial.map_ofNat, hdir]
  · apply Finset.prod_congr rfl
    intro j _
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X, hdir]

def polarLip (d : ℕ) : ℝ := d * (2 * (d + 1)) ^ d * 10

theorem polarPoly_lipschitz {d : ℕ} (hd : 2 ≤ d) {z z' : ℂ} (hz : 1 / 2 ≤ ‖z‖) (hzd : ‖z‖ < d)
    (hz' : 1 / 2 ≤ ‖z'‖) (hzd' : ‖z'‖ < d) (k : ℕ) :
    ‖(polarPoly d z).coeff k - (polarPoly d z').coeff k‖ ≤ polarLip d * ‖z - z'‖ := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hz0' : z' ≠ 0 := by intro h; rw [h, norm_zero] at hz'; linarith
  have h2 : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hL : 0 ≤ polarLip d * ‖z - z'‖ := by unfold polarLip; positivity
  by_cases hk : d < k
  · have hd1 := (polarPoly_data hd hz0 hzd).1
    have hd2 := (polarPoly_data hd hz0' hzd').1
    rw [coeff_eq_zero_of_natDegree_lt (by rw [hd1]; exact hk),
      coeff_eq_zero_of_natDegree_lt (by rw [hd2]; exact hk), sub_zero, norm_zero]
    exact hL
  rw [not_lt] at hk
  let F : ℝ → ℂ → (Fin (d / 2) ⊕ Fin (d % 2)) → ℂ[X] := fun a ξ =>
    Sum.elim (fun j => polarQuadratic (polarNode d a j) ξ) (fun _ => 1 - C ξ * X)
  have hF (a : ℝ) (ha₀ : 0 ≤ a) (ha : a < d) (ξ : ℂ) : polarDen d a ξ = ∏ i, F a ξ i := by
    rw [polarDen_eq_quadratics hd ha₀ ha, Fintype.prod_sum_type]
    rfl
  have hξ := norm_unitDir hz0
  have hξ' := norm_unitDir hz0'
  set a := ‖z‖
  set a' := ‖z'‖
  set ξ := z / (a : ℂ)
  set ξ' := z' / (a' : ℂ)
  have hM (b : ℝ) (hb₀ : 0 ≤ b) (hb : b < d) (η : ℂ) (hη : ‖η‖ = 1) :
      ∀ i ∈ (univ : Finset (Fin (d / 2) ⊕ Fin (d % 2))), CoeffLe d (F b η i) 2 := by
    intro i _
    cases i with
    | inl j => exact polarQuadratic_coeffLe d (polarNode_abs_le hd hb₀ hb j) hη
    | inr j => exact linear_coeffLe d hη
  have hδ : ∀ i ∈ (univ : Finset (Fin (d / 2) ⊕ Fin (d % 2))),
      CoeffLe d (F a ξ i - F a' ξ' i) (2 * |a - a'| + 2 * ‖ξ - ξ'‖) := by
    intro i _
    cases i with
    | inl j =>
      exact (polarQuadratic_sub_coeffLe d (polarNode_abs_le hd (norm_nonneg _) hzd' j) hξ hξ').mono
        (by have := polarNode_lipschitz hd a a' j; linarith)
    | inr j => exact linear_sub_coeffLe d ξ ξ' _ (by positivity)
  have hP := CoeffLe.prod_sub_prod (D := d) (by norm_num : (1 : ℝ) ≤ 2) univ (F a ξ) (F a' ξ')
    (hM a (norm_nonneg _) hzd ξ hξ) (hM a' (norm_nonneg _) hzd' ξ' hξ') hδ
  have hk' := hP k hk
  rw [coeff_sub, ← hF a (norm_nonneg _) hzd, ← hF a' (norm_nonneg _) hzd'] at hk'
  refine hk'.trans ?_
  have hcard : (univ : Finset (Fin (d / 2) ⊕ Fin (d % 2))).card ≤ d := by
    rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have ha : |a - a'| ≤ ‖z - z'‖ := abs_norm_sub_norm_le z z'
  have hdir := unitDir_lipschitz hz hz'
  have hδle : 2 * |a - a'| + 2 * ‖ξ - ξ'‖ ≤ 10 * ‖z - z'‖ := by linarith
  have hc : (1 : ℝ) ≤ (d + 1) * 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hcard' : ((univ : Finset (Fin (d / 2) ⊕ Fin (d % 2))).card : ℝ) ≤ d := by exact_mod_cast hcard
  have hpow : ((d + 1 : ℝ) * 2) ^ (univ : Finset (Fin (d / 2) ⊕ Fin (d % 2))).card ≤
      ((d + 1 : ℝ) * 2) ^ d := pow_le_pow_right₀ hc hcard
  have hδ0 : 0 ≤ 2 * |a - a'| + 2 * ‖ξ - ξ'‖ := by positivity
  unfold polarLip
  calc ((univ : Finset (Fin (d / 2) ⊕ Fin (d % 2))).card : ℝ) * ((d + 1 : ℝ) * 2) ^
        (univ : Finset (Fin (d / 2) ⊕ Fin (d % 2))).card * (2 * |a - a'| + 2 * ‖ξ - ξ'‖)
      ≤ d * ((d + 1 : ℝ) * 2) ^ d * (10 * ‖z - z'‖) := by
        gcongr
    _ = d * (2 * (d + 1)) ^ d * 10 * ‖z - z'‖ := by ring

end Selberg.Prescription
