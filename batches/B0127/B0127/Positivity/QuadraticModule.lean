module

public import B0127.Positivity.Polynomial
public import B0127.Positivity.Separation
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0127

open MonoidAlgebra FreeStarAlgebra
open scoped ComplexOrder

variable {W : Type}

def IsGenerator (ρs : Set (FreeStarAlgebra W)) (tr : Bool) (x : FreeStarAlgebra W) : Prop :=
  (∃ b : Poly W, x = star b.val * b.val) ∨
    (∃ (u : ℕ) (s s' : List W), ∃ ρ ∈ ρs, x = Complex.I ^ u • (word s * ρ * word s') +
      star (Complex.I ^ u • (word s * ρ * word s'))) ∨
    (tr = true ∧ ∃ (u : ℕ) (s s' : List W),
      x = Complex.I ^ u • (word s * word s' - word s' * word s) +
        star (Complex.I ^ u • (word s * word s' - word s' * word s)))

def quadraticModule (S : Subfield ℝ) (ρs : Set (FreeStarAlgebra W)) (tr : Bool) :
    Set (FreeStarAlgebra W) :=
  {x | ∃ l : List (ℝ × FreeStarAlgebra W), (∀ q ∈ l, q.1 ∈ S ∧ 0 ≤ q.1 ∧ IsGenerator ρs tr q.2) ∧
    x = (l.map fun q => (q.1 : ℂ) • q.2).sum}

noncomputable def ratSubfield : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem ratCast_mem_ratSubfield (q : ℚ) : (q : ℝ) ∈ ratSubfield :=
  RingHom.mem_fieldRange_self (Rat.castHom ℝ) q

theorem IsGenerator.isSelfAdjoint {ρs : Set (FreeStarAlgebra W)} {tr : Bool}
    {x : FreeStarAlgebra W} (h : IsGenerator ρs tr x) : IsSelfAdjoint x := by
  rcases h with ⟨b, rfl⟩ | ⟨u, s, s', ρ, -, rfl⟩ | ⟨-, u, s, s', rfl⟩
  · exact IsSelfAdjoint.star_mul_self _
  · exact IsSelfAdjoint.add_star_self _
  · exact IsSelfAdjoint.add_star_self _

namespace quadraticModule

variable {S : Subfield ℝ} {ρs : Set (FreeStarAlgebra W)} {tr : Bool}

theorem zero_mem : (0 : FreeStarAlgebra W) ∈ quadraticModule S ρs tr :=
  ⟨[], by simp, rfl⟩

theorem add_mem {x y : FreeStarAlgebra W} (hx : x ∈ quadraticModule S ρs tr)
    (hy : y ∈ quadraticModule S ρs tr) : x + y ∈ quadraticModule S ρs tr := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨l', hl', rfl⟩ := hy
  exact ⟨l ++ l', fun q hq => (List.mem_append.mp hq).elim (hl q) (hl' q), by simp⟩

theorem smul_mem {x : FreeStarAlgebra W} (hx : x ∈ quadraticModule S ρs tr) {r : ℝ}
    (hrS : r ∈ S) (hr : 0 ≤ r) : (r : ℂ) • x ∈ quadraticModule S ρs tr := by
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨l.map fun q => (r * q.1, q.2), fun q hq => ?_, ?_⟩
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    obtain ⟨h1, h2, h3⟩ := hl q' hq'
    exact ⟨S.mul_mem hrS h1, mul_nonneg hr h2, h3⟩
  · clear hl
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, ih, Complex.ofReal_mul, mul_smul]

theorem generator_mem {x : FreeStarAlgebra W} (h : IsGenerator ρs tr x) :
    x ∈ quadraticModule S ρs tr := by
  refine ⟨[(1, x)], fun q hq => ?_, by simp⟩
  rw [List.mem_singleton.mp hq]
  exact ⟨S.one_mem, zero_le_one, h⟩

theorem mono {T : Subfield ℝ} (hST : S ≤ T) :
    quadraticModule S ρs tr ⊆ quadraticModule T ρs tr := by
  rintro x ⟨l, hl, rfl⟩
  exact ⟨l, fun q hq => ⟨hST (hl q hq).1, (hl q hq).2⟩, rfl⟩

theorem sum_mem {ι : Type*} (F : Finset ι) (f : ι → FreeStarAlgebra W)
    (h : ∀ i ∈ F, f i ∈ quadraticModule S ρs tr) :
    ∑ i ∈ F, f i ∈ quadraticModule S ρs tr :=
  Finset.sum_induction _ (· ∈ quadraticModule S ρs tr) (fun _ _ => add_mem) zero_mem h

theorem isSelfAdjoint {x : FreeStarAlgebra W} (hx : x ∈ quadraticModule S ρs tr) :
    IsSelfAdjoint x := by
  obtain ⟨l, hl, rfl⟩ := hx
  induction l with
  | nil => exact IsSelfAdjoint.zero _
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons]
    refine IsSelfAdjoint.add ?_ (ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
    exact (show IsSelfAdjoint (q.1 : ℂ) from Complex.conj_ofReal q.1).smul
      (hl q List.mem_cons_self).2.2.isSelfAdjoint

theorem one_mem : (1 : FreeStarAlgebra W) ∈ quadraticModule S ρs tr :=
  generator_mem (Or.inl ⟨Poly.one, by rw [Poly.val_one, star_one, one_mul]⟩)

variable (hidem : ∀ w, gen w * gen w - gen w ∈ ρs)
include hidem

theorem one_sub_star_word_mul_word_mem (s : List W) :
    1 - star (word s) * word s ∈ quadraticModule S ρs tr := by
  induction s with
  | nil =>
    rw [word_nil, star_one, one_mul, sub_self]
    exact zero_mem
  | cons g v ih =>
    let b : Poly W := [(0, v), (2, g :: v)]
    have hb : b.val = word v - gen g * word v := by
      simp only [b, Poly.val_cons, Poly.val_nil, word_cons, pow_zero, one_smul, Complex.I_sq,
        neg_one_smul, add_zero, sub_eq_add_neg]
    let z : FreeStarAlgebra W := star (word v) * (gen g * gen g - gen g) * word v
    have hz : star z = z := by
      simp only [z, star_mul, star_sub, star_gen, star_star, mul_assoc]
    have hrel : Complex.I ^ 2 • (word v.reverse * (gen g * gen g - gen g) * word v) +
        star (Complex.I ^ 2 • (word v.reverse * (gen g * gen g - gen g) * word v)) =
          -(z + z) := by
      rw [← star_word, Complex.I_sq, neg_one_smul, star_neg, hz]
      simp only [z]
      abel
    have key : 1 - star (word (g :: v)) * word (g :: v) = (1 - star (word v) * word v) +
        (star b.val * b.val + (Complex.I ^ 2 • (word v.reverse * (gen g * gen g - gen g) *
          word v) + star (Complex.I ^ 2 • (word v.reverse * (gen g * gen g - gen g) *
            word v)))) := by
      rw [hrel, hb, word_cons, star_sub, star_mul, star_gen]
      simp only [z]
      noncomm_ring
    rw [key]
    refine add_mem ih (add_mem (generator_mem (Or.inl ⟨b, rfl⟩)) (generator_mem ?_))
    exact Or.inr (Or.inl ⟨2, v.reverse, v, _, hidem g, rfl⟩)

theorem two_add_mem (s : List W) (u : ℕ) :
    (2 : ℂ) • (1 : FreeStarAlgebra W) + (Complex.I ^ u • word s + star (Complex.I ^ u • word s)) ∈
      quadraticModule S ρs tr := by
  let b : Poly W := [(0, []), (u, s)]
  have hb : b.val = 1 + Complex.I ^ u • word s := by
    simp only [b, Poly.val_cons, Poly.val_nil, word_nil, pow_zero, one_smul, add_zero]
  have hc : star (Complex.I ^ u) * Complex.I ^ u = 1 := by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
      one_pow]
  have e : star b.val * b.val = 1 + Complex.I ^ u • word s + star (Complex.I ^ u • word s) +
      star (word s) * word s := by
    rw [hb, star_add, star_one, star_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      smul_mul_smul_comm, hc, one_smul]
    abel
  have key : (2 : ℂ) • (1 : FreeStarAlgebra W) +
      (Complex.I ^ u • word s + star (Complex.I ^ u • word s)) =
        star b.val * b.val + (1 - star (word s) * word s) := by
    rw [e]
    module
  rw [key]
  exact add_mem (generator_mem (Or.inl ⟨b, rfl⟩)) (one_sub_star_word_mul_word_mem hidem s)

theorem smul_two_add_mem (s : List W) (k : ℕ) {a : ℝ} (ha : a ∈ S) :
    ((2 * |a| : ℝ) : ℂ) • (1 : FreeStarAlgebra W) +
      (a : ℂ) • (Complex.I ^ k • word s + star (Complex.I ^ k • word s)) ∈
        quadraticModule S ρs tr := by
  rcases le_or_gt 0 a with h | h
  · have e : ((2 * |a| : ℝ) : ℂ) • (1 : FreeStarAlgebra W) +
        (a : ℂ) • (Complex.I ^ k • word s + star (Complex.I ^ k • word s)) =
          (a : ℂ) • ((2 : ℂ) • (1 : FreeStarAlgebra W) + (Complex.I ^ k • word s +
            star (Complex.I ^ k • word s))) := by
      rw [abs_of_nonneg h]
      push_cast
      module
    rw [e]
    exact smul_mem (two_add_mem hidem s k) ha h
  · have hY : Complex.I ^ (k + 2) • word s + star (Complex.I ^ (k + 2) • word s) =
        -(Complex.I ^ k • word s + star (Complex.I ^ k • word s)) := by
      rw [pow_add, Complex.I_sq, mul_neg_one, neg_smul, star_neg, neg_add]
    have e : ((2 * |a| : ℝ) : ℂ) • (1 : FreeStarAlgebra W) +
        (a : ℂ) • (Complex.I ^ k • word s + star (Complex.I ^ k • word s)) =
          ((-a : ℝ) : ℂ) • ((2 : ℂ) • (1 : FreeStarAlgebra W) + (Complex.I ^ (k + 2) • word s +
            star (Complex.I ^ (k + 2) • word s))) := by
      rw [hY, abs_of_neg h]
      push_cast
      module
    rw [e]
    exact smul_mem (two_add_mem hidem s (k + 2)) (S.neg_mem ha) (by linarith)

theorem coefficient_mem (s : List W) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    ((2 * (|a| + |b|) : ℝ) : ℂ) • (1 : FreeStarAlgebra W) +
      (((a : ℂ) + b * Complex.I) • word s + star (((a : ℂ) + b * Complex.I) • word s)) ∈
        quadraticModule S ρs tr := by
  have hcs : star ((a : ℂ) + b * Complex.I) = (a : ℂ) - b * Complex.I := by
    simp [Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  have e : ((2 * (|a| + |b|) : ℝ) : ℂ) • (1 : FreeStarAlgebra W) +
      (((a : ℂ) + b * Complex.I) • word s + star (((a : ℂ) + b * Complex.I) • word s)) =
        (((2 * |a| : ℝ) : ℂ) • (1 : FreeStarAlgebra W) +
          (a : ℂ) • (Complex.I ^ 0 • word s + star (Complex.I ^ 0 • word s))) +
        (((2 * |b| : ℝ) : ℂ) • (1 : FreeStarAlgebra W) +
          (b : ℂ) • (Complex.I ^ 1 • word s + star (Complex.I ^ 1 • word s))) := by
    rw [star_smul, hcs, pow_zero, pow_one, one_smul, star_smul, Complex.star_def, Complex.conj_I]
    push_cast
    module
  rw [e]
  exact add_mem (smul_two_add_mem hidem s 0 ha) (smul_two_add_mem hidem s 1 hb)

end quadraticModule

noncomputable def l1Norm (x : FreeStarAlgebra W) : ℝ := x.coeff.sum fun _ c => |c.re| + |c.im|

def CoeffIn (S : Subfield ℝ) (x : FreeStarAlgebra W) : Prop :=
  ∀ m, (x.coeff m).re ∈ S ∧ (x.coeff m).im ∈ S

theorem l1Norm_nonneg (x : FreeStarAlgebra W) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem l1Norm_eq_sum (x : FreeStarAlgebra W) {F : Finset (FreeMonoid W)}
    (hF : x.coeff.support ⊆ F) : l1Norm x = ∑ m ∈ F, (|(x.coeff m).re| + |(x.coeff m).im|) :=
  Finsupp.sum_of_support_subset _ hF _ fun _ _ => by simp

theorem l1Norm_add_le (x y : FreeStarAlgebra W) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  classical
  have h1 : x.coeff.support ⊆ x.coeff.support ∪ y.coeff.support := Finset.subset_union_left
  have h2 : y.coeff.support ⊆ x.coeff.support ∪ y.coeff.support := Finset.subset_union_right
  have h3 : (x + y).coeff.support ⊆ x.coeff.support ∪ y.coeff.support := by
    rw [coeff_add]
    exact Finsupp.support_add
  rw [l1Norm_eq_sum x h1, l1Norm_eq_sum y h2, l1Norm_eq_sum _ h3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [coeff_add, Finsupp.add_apply, Complex.add_re, Complex.add_im]
  linarith [abs_add_le (x.coeff m).re (y.coeff m).re, abs_add_le (x.coeff m).im (y.coeff m).im]

theorem l1Norm_smul (r : ℝ) (x : FreeStarAlgebra W) :
    l1Norm ((r : ℂ) • x) = |r| * l1Norm x := by
  have h : ((r : ℂ) • x).coeff.support ⊆ x.coeff.support := by
    rw [coeff_smul]
    exact Finsupp.support_smul
  rw [l1Norm_eq_sum _ h, l1Norm_eq_sum x subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul,
    abs_mul, mul_add]

theorem l1Norm_neg (x : FreeStarAlgebra W) : l1Norm (-x) = l1Norm x := by
  rw [← neg_one_smul ℂ x, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, l1Norm_smul, abs_neg, abs_one,
    one_mul]

theorem l1Norm_sub_le (x y : FreeStarAlgebra W) : l1Norm (x - y) ≤ l1Norm x + l1Norm y := by
  rw [sub_eq_add_neg, ← l1Norm_neg y]
  exact l1Norm_add_le _ _

theorem l1Norm_mem {S : Subfield ℝ} {x : FreeStarAlgebra W} (hx : CoeffIn S x) :
    l1Norm x ∈ S := by
  refine S.sum_mem fun m _ => S.add_mem ?_ ?_
  · rcases abs_choice (x.coeff m).re with h | h <;> rw [h]
    · exact (hx m).1
    · exact S.neg_mem (hx m).1
  · rcases abs_choice (x.coeff m).im with h | h <;> rw [h]
    · exact (hx m).2
    · exact S.neg_mem (hx m).2

theorem eq_sum_smul_word (x : FreeStarAlgebra W) :
    x = ∑ m ∈ x.coeff.support, x.coeff m • word (FreeMonoid.toList m) := by
  conv_lhs => rw [← sum_coeff_single x]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← single_eq_smul_word, FreeMonoid.ofList_toList]

namespace quadraticModule

variable {S : Subfield ℝ} {ρs : Set (FreeStarAlgebra W)} {tr : Bool}
  (hidem : ∀ w, gen w * gen w - gen w ∈ ρs)
include hidem

theorem l1Norm_add_mem {x : FreeStarAlgebra W} (hx : CoeffIn S x) :
    ((2 * l1Norm x : ℝ) : ℂ) • (1 : FreeStarAlgebra W) + (x + star x) ∈
      quadraticModule S ρs tr := by
  have e : ((2 * l1Norm x : ℝ) : ℂ) • (1 : FreeStarAlgebra W) + (x + star x) =
      ∑ m ∈ x.coeff.support, (((2 * (|(x.coeff m).re| + |(x.coeff m).im|) : ℝ) : ℂ) •
        (1 : FreeStarAlgebra W) + (x.coeff m • word (FreeMonoid.toList m) +
          star (x.coeff m • word (FreeMonoid.toList m)))) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← star_sum, ← eq_sum_smul_word,
      ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum]
    rfl
  rw [e]
  refine sum_mem _ _ fun m _ => ?_
  have h := coefficient_mem (tr := tr) hidem (FreeMonoid.toList m) (hx m).1 (hx m).2
  rwa [Complex.re_add_im] at h

theorem l1Norm_sub_mem {x : FreeStarAlgebra W} (hx : CoeffIn S x) :
    ((2 * l1Norm x : ℝ) : ℂ) • (1 : FreeStarAlgebra W) - (x + star x) ∈
      quadraticModule S ρs tr := by
  have hx' : CoeffIn S (-x) := fun m => by
    rw [coeff_neg, Finsupp.neg_apply, Complex.neg_re, Complex.neg_im]
    exact ⟨S.neg_mem (hx m).1, S.neg_mem (hx m).2⟩
  have h := l1Norm_add_mem (tr := tr) hidem hx'
  rw [l1Norm_neg, star_neg, ← neg_add, ← sub_eq_add_neg] at h
  exact h

omit hidem in
theorem two_mem_subfield (T : Subfield ℝ) : (2 : ℝ) ∈ T := by
  rw [← one_add_one_eq_two]
  exact T.add_mem T.one_mem T.one_mem

theorem l1Norm_sub_mem_of_isSelfAdjoint {x : FreeStarAlgebra W} (hx : CoeffIn S x)
    (hsa : IsSelfAdjoint x) :
    ((l1Norm x : ℝ) : ℂ) • (1 : FreeStarAlgebra W) - x ∈ quadraticModule S ρs tr := by
  have h := smul_mem (l1Norm_sub_mem (tr := tr) hidem hx) (S.inv_mem (two_mem_subfield S))
    (by norm_num)
  convert h using 1
  rw [hsa.star_eq]
  push_cast
  module

theorem l1Norm_add_mem_of_isSelfAdjoint {x : FreeStarAlgebra W} (hx : CoeffIn S x)
    (hsa : IsSelfAdjoint x) :
    ((l1Norm x : ℝ) : ℂ) • (1 : FreeStarAlgebra W) + x ∈ quadraticModule S ρs tr := by
  have h := smul_mem (l1Norm_add_mem (tr := tr) hidem hx) (S.inv_mem (two_mem_subfield S))
    (by norm_num)
  convert h using 1
  rw [hsa.star_eq]
  push_cast
  module

omit hidem in
theorem nonneg_of_mem (χ : FreeStarAlgebra W →⋆ₐ[ℂ] ℂ) (hχ : ∀ ρ ∈ ρs, χ ρ = 0)
    {x : FreeStarAlgebra W} (hx : x ∈ quadraticModule S ρs tr) : 0 ≤ χ x := by
  obtain ⟨l, hl, rfl⟩ := hx
  rw [map_list_sum, List.map_map]
  refine List.sum_nonneg fun z hz => ?_
  obtain ⟨⟨t, y⟩, hq, rfl⟩ := List.mem_map.mp hz
  obtain ⟨-, hq0, hgen⟩ := hl _ hq
  simp only [Function.comp_apply, map_smul, smul_eq_mul]
  refine mul_nonneg (Complex.zero_le_real.mpr hq0) ?_
  rcases hgen with ⟨b, rfl⟩ | ⟨u, s, s', ρ, hρ, rfl⟩ | ⟨-, u, s, s', rfl⟩
  · rw [map_mul, map_star]
    exact star_mul_self_nonneg _
  · rw [map_add, map_star, map_smul, map_mul, map_mul, hχ ρ hρ]
    simp
  · rw [map_add, map_star, map_smul, map_sub, map_mul, map_mul, mul_comm (χ (word s)),
      sub_self]
    simp

theorem archimedean (χ : FreeStarAlgebra W →⋆ₐ[ℂ] ℂ) (hχ : ∀ ρ ∈ ρs, χ ρ = 0) :
    ArchimedeanCone (quadraticModule ⊤ ρs tr) := by
  refine ⟨fun c hc => isSelfAdjoint hc, zero_mem, one_mem, fun a ha b hb => add_mem ha hb,
    fun r hr a ha => smul_mem ha (Subfield.mem_top r) hr, fun h hh => ?_, fun r hr => ?_⟩
  · exact ⟨l1Norm h, l1Norm_sub_mem_of_isSelfAdjoint hidem (fun m => ⟨Subfield.mem_top _,
      Subfield.mem_top _⟩) hh⟩
  · have h := nonneg_of_mem χ hχ hr
    rw [map_smul, map_one, smul_eq_mul, mul_one] at h
    exact_mod_cast h

end quadraticModule

end B0127
