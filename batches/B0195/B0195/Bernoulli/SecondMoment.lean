module

public import B0135.Entropy.Counting
public import B0135.Entropy.Patterns
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0195

open Finset B0135

theorem ncard_eq_on_injective {V K B : Type*} [Fintype V] [Fintype K] [Fintype B]
    (e : K → V) (he : Function.Injective e) (d : K → B) :
    {χ : V → B | ∀ k, χ (e k) = d k}.ncard * Fintype.card B ^ Fintype.card K =
      Fintype.card B ^ Fintype.card V := by
  classical
  set S : V → Set B := fun x => if h : ∃ k, e k = x then {d h.choose} else Set.univ with hSdef
  have hset : {χ : V → B | ∀ k, χ (e k) = d k} = Set.pi Set.univ S := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, hSdef]
    constructor
    · intro hχ x
      split_ifs with h
      · rw [Set.mem_singleton_iff]
        have h3 := hχ h.choose
        rwa [h.choose_spec] at h3
      · trivial
    · intro hχ k
      have h : ∃ k', e k' = e k := ⟨k, rfl⟩
      have h2 := hχ (e k)
      rw [dite_eq_left h, Set.mem_singleton_iff] at h2
      rw [h2, he h.choose_spec]
  have hS : ∀ x, (S x).ncard = if ∃ k, e k = x then 1 else Fintype.card B := by
    intro x
    simp only [hSdef]
    split_ifs with h
    · exact Set.ncard_singleton _
    · rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have himg : (univ.filter fun x => ∃ k, e k = x) = univ.image e := by
    ext x
    simp
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => ∃ k, e k = x)
  rw [himg, card_image_of_injective _ he, card_univ, card_univ] at hcard
  rw [hset, ncard_univ_pi, Finset.prod_congr rfl fun x _ => hS x, prod_ite, prod_const_one,
    one_mul, prod_const, ← pow_add, ← hcard, add_comm]

theorem sum_sq_sum_sub_le {V Ω : Type*} [Fintype Ω] [DecidableEq V] (U : Finset V)
    (X : V → Ω → ℝ) (p : ℝ) (T : V → Finset V) (M : ℝ)
    (hX : ∀ v ω, 0 ≤ X v ω ∧ X v ω ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1)
    (h1 : ∀ v, ∑ ω, X v ω = Fintype.card Ω * p)
    (h2 : ∀ v v', v' ∉ T v → ∑ ω, X v ω * X v' ω = Fintype.card Ω * p ^ 2)
    (hT : ∀ v, ((T v).card : ℝ) ≤ M) :
    ∑ ω, (∑ v ∈ U, (X v ω - p)) ^ 2 ≤ U.card * M * Fintype.card Ω := by
  have hexp : ∑ ω, (∑ v ∈ U, (X v ω - p)) ^ 2 =
      ∑ v ∈ U, ∑ v' ∈ U, ∑ ω, (X v ω - p) * (X v' ω - p) := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
  have hF : ∀ v v', ∑ ω, (X v ω - p) * (X v' ω - p) ≤
      if v' ∈ T v then (Fintype.card Ω : ℝ) else 0 := by
    intro v v'
    split_ifs with hv'
    · calc ∑ ω, (X v ω - p) * (X v' ω - p) ≤ ∑ _ω : Ω, (1 : ℝ) := sum_le_sum fun ω _ => by
            have a := hX v ω
            have b := hX v' ω
            have e1 : |X v ω - p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
            have e2 : |X v' ω - p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
            calc (X v ω - p) * (X v' ω - p) ≤ |(X v ω - p) * (X v' ω - p)| := le_abs_self _
              _ = |X v ω - p| * |X v' ω - p| := abs_mul _ _
              _ ≤ 1 * 1 := mul_le_mul e1 e2 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = Fintype.card Ω := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    · have e : ∀ ω, (X v ω - p) * (X v' ω - p) =
          X v ω * X v' ω - p * X v ω - p * X v' ω + p ^ 2 := fun ω => by ring
      simp_rw [e]
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        h2 v v' hv', h1, h1, sum_const, card_univ, nsmul_eq_mul]
      exact le_of_eq (by ring)
  rw [hexp]
  calc ∑ v ∈ U, ∑ v' ∈ U, ∑ ω, (X v ω - p) * (X v' ω - p)
      ≤ ∑ v ∈ U, ∑ v' ∈ U, (if v' ∈ T v then (Fintype.card Ω : ℝ) else 0) :=
        sum_le_sum fun v _ => sum_le_sum fun v' _ => hF v v'
    _ ≤ ∑ _v ∈ U, M * Fintype.card Ω := sum_le_sum fun v _ => by
        rw [sum_ite_mem]
        calc ∑ v' ∈ U ∩ T v, (Fintype.card Ω : ℝ) = (U ∩ T v).card * Fintype.card Ω := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (T v).card * Fintype.card Ω := mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_le_card inter_subset_right) (Nat.cast_nonneg _)
          _ ≤ M * Fintype.card Ω := mul_le_mul_of_nonneg_right (hT v) (Nat.cast_nonneg _)
    _ = U.card * M * Fintype.card Ω := by rw [sum_const, nsmul_eq_mul, mul_assoc]

theorem card_mul_sq_le_sum_sq {Ω : Type*} [Fintype Ω] (D : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun ω => t ≤ |D ω|).card : ℝ) * t ^ 2 ≤ ∑ ω, D ω ^ 2 := by
  classical
  calc ((univ.filter fun ω => t ≤ |D ω|).card : ℝ) * t ^ 2
      = ∑ _ω ∈ univ.filter fun ω => t ≤ |D ω|, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ univ.filter fun ω => t ≤ |D ω|, D ω ^ 2 := sum_le_sum fun ω hω => by
        rw [mem_filter] at hω
        rw [← sq_abs (D ω)]
        exact pow_le_pow_left₀ ht hω.2 2
    _ ≤ ∑ ω, D ω ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun ω _ _ => sq_nonneg _

section Windows

variable {Γ V B : Type*} [Group Γ] [MulAction Γ V] [Fintype V] [DecidableEq V] [Fintype B]
  [DecidableEq B] [Nonempty B]

theorem sum_window_indicator (W : Finset Γ) {v : V}
    (hinj : Set.InjOn (fun w : Γ => w⁻¹ • v) (W : Set Γ)) (c : W → B) :
    ∑ χ : V → B, (if ∀ w : W, χ ((w : Γ)⁻¹ • v) = c w then (1 : ℝ) else 0) =
      (Fintype.card B : ℝ) ^ Fintype.card V * ((Fintype.card B : ℝ)⁻¹) ^ W.card := by
  classical
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  have h := ncard_eq_on_injective (fun w : W => (w : Γ)⁻¹ • v)
    (fun a b hab => Subtype.ext (hinj a.2 b.2 hab)) c
  rw [Fintype.card_coe] at h
  rw [← natCast_card_filter, ← ncard_setOf_eq_card_filter, inv_pow, ← div_eq_mul_inv,
    eq_div_iff (by positivity)]
  exact_mod_cast h

theorem sum_window_indicator_mul (W : Finset Γ) {v v' : V}
    (hinj : Set.InjOn (fun w : Γ => w⁻¹ • v) (W : Set Γ))
    (hinj' : Set.InjOn (fun w : Γ => w⁻¹ • v') (W : Set Γ))
    (hdisj : ∀ w ∈ W, ∀ w' ∈ W, w⁻¹ • v ≠ w'⁻¹ • v') (c : W → B) :
    ∑ χ : V → B, (if ∀ w : W, χ ((w : Γ)⁻¹ • v) = c w then (1 : ℝ) else 0) *
      (if ∀ w : W, χ ((w : Γ)⁻¹ • v') = c w then (1 : ℝ) else 0) =
      (Fintype.card B : ℝ) ^ Fintype.card V * (((Fintype.card B : ℝ)⁻¹) ^ W.card) ^ 2 := by
  classical
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  have he : Function.Injective (Sum.elim (fun w : W => (w : Γ)⁻¹ • v)
      (fun w : W => (w : Γ)⁻¹ • v')) :=
    Function.Injective.sumElim (fun a b hab => Subtype.ext (hinj a.2 b.2 hab))
      (fun a b hab => Subtype.ext (hinj' a.2 b.2 hab)) (fun a b => hdisj a a.2 b b.2)
  have h := ncard_eq_on_injective _ he (Sum.elim c c)
  rw [Fintype.card_sum, Fintype.card_coe] at h
  have hpt : ∀ χ : V → B, (if ∀ w : W, χ ((w : Γ)⁻¹ • v) = c w then (1 : ℝ) else 0) *
      (if ∀ w : W, χ ((w : Γ)⁻¹ • v') = c w then (1 : ℝ) else 0) =
      if ∀ k, χ (Sum.elim (fun w : W => (w : Γ)⁻¹ • v) (fun w : W => (w : Γ)⁻¹ • v') k) =
        Sum.elim c c k then 1 else 0 := by
    intro χ
    rw [ite_zero_mul_ite_zero, mul_one]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  simp_rw [hpt]
  rw [← natCast_card_filter, ← ncard_setOf_eq_card_filter, ← pow_mul, inv_pow,
    ← div_eq_mul_inv, eq_div_iff (by positivity), mul_two]
  exact_mod_cast h

theorem card_large_deviation_le (W : Finset Γ)
    (hinj : ∀ v : V, Set.InjOn (fun w : Γ => w⁻¹ • v) (W : Set Γ)) (c : W → B) (U : Finset V)
    {t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun χ : V → B => t ≤ |∑ v ∈ U, ((if ∀ w : W, χ ((w : Γ)⁻¹ • v) = c w
      then (1 : ℝ) else 0) - ((Fintype.card B : ℝ)⁻¹) ^ W.card)|).card : ℝ) * t ^ 2 ≤
      U.card * W.card ^ 2 * (Fintype.card B : ℝ) ^ Fintype.card V := by
  classical
  have hB1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hcardΩ : (Fintype.card (V → B) : ℝ) = (Fintype.card B : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_fun]
    push_cast
    rfl
  refine (card_mul_sq_le_sum_sq _ ht).trans ?_
  rw [← hcardΩ]
  refine sum_sq_sum_sub_le U _ _ (fun v => (W ×ˢ W).image fun q => q.2 • q.1⁻¹ • v)
    ((W.card : ℝ) ^ 2) (fun v χ => by split_ifs <;> norm_num)
    ⟨by positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hB1)⟩
    (fun v => by rw [hcardΩ]; exact sum_window_indicator W (hinj v) c)
    (fun v v' hv' => by
      rw [hcardΩ]
      refine sum_window_indicator_mul W (hinj v) (hinj v') (fun w hw w' hw' heq => hv' ?_) c
      refine mem_image.2 ⟨(w, w'), mem_product.2 ⟨hw, hw'⟩, ?_⟩
      show w' • w⁻¹ • v = v'
      rw [heq, smul_inv_smul])
    (fun v => ?_)
  calc (((W ×ˢ W).image fun q => q.2 • q.1⁻¹ • v).card : ℝ) ≤ (W ×ˢ W).card := by
        exact_mod_cast card_image_le
    _ = (W.card : ℝ) ^ 2 := by rw [card_product]; push_cast; ring

end Windows

end B0195
