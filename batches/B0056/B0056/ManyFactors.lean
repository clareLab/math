module

public import B0056.Gowers.Dual
public import B0056.Gowers.Product
public import B0056.TwoFactor
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

def piFinSuccAddEquiv {n : ℕ} (A : Fin (n + 1) → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i, A i) ≃+ A 0 × (∀ i : Fin n, A i.succ) :=
  { (Fin.consEquiv A).symm with map_add' := fun _ _ => rfl }

theorem piFinSuccAddEquiv_symm_apply {n : ℕ} (A : Fin (n + 1) → Type*)
    [∀ i, AddCommGroup (A i)] (z : A 0 × (∀ i : Fin n, A i.succ)) :
    (piFinSuccAddEquiv A).symm z = Fin.cons z.1 z.2 := rfl

theorem eq_zero_of_nsmul_eq_zero_of_coprime {X : Type*} [AddCommGroup X] (p q : ℕ)
    (hpq : Nat.Coprime p q) (x : X) (hp : p • x = 0) (hq : q • x = 0) : x = 0 := by
  have h1 : addOrderOf x ∣ Nat.gcd p q :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hp) (addOrderOf_dvd_of_nsmul_eq_zero hq)
  rw [hpq.gcd_eq_one, Nat.dvd_one] at h1
  have h2 := addOrderOf_nsmul_eq_zero x
  rwa [h1, one_nsmul] at h2

theorem exists_product_correlation (s : ℕ) (hs : 2 ≤ s) : ∀ (n : ℕ) (A : Fin n → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)] (m : Fin n → ℕ),
    Pairwise (fun i j => Nat.Coprime (m i) (m j)) → (∀ i, ∀ a : A i, m i • a = 0) →
    ∀ D : (∀ i, A i) → ℂ, (∀ x, ‖D x‖ ≤ 1) →
    (∀ v : (∀ i, A i) → ℂ, ‖𝔼 x, v x * D x‖ ^ 2 ^ s ≤ ‖gowersAvg s v‖) →
    ∀ ψ : (∀ i, A i) → ℂ, (∀ x, ‖ψ x‖ ≤ 1) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ‖𝔼 x, ψ x * D x‖ →
      ∃ u : ∀ i, A i → ℂ, (∀ i a, ‖u i a‖ ≤ 1) ∧
        ε ^ (∏ i, 2 ^ (s + 1) * (40 * largeFiberExponent (m i) + 5) ^ (s - 2)) ≤
          ‖𝔼 x, D x * ∏ i, u i (x i)‖ := by
  intro n
  induction n with
  | zero =>
    intro A _ _ m _ _ D _ _ ψ hψ ε _ hε
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    have hu : ∀ f : (∀ i : Fin 0, A i) → ℂ, 𝔼 x, f x = f default := by
      intro f
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Fintype.card_unique,
        Nat.cast_one, div_one]
    rw [hu] at hε
    rw [hu]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_one, mul_one]
    refine hε.trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ _)
  | succ n ih =>
    intro A _ _ m hcop hA D hD hdual ψ hψ ε hε0 hε
    classical
    set e := piFinSuccAddEquiv A with he
    set Dt : A 0 × (∀ i : Fin n, A i.succ) → ℂ := fun z => D (e.symm z) with hDt
    have hDt1 : ∀ z, ‖Dt z‖ ≤ 1 := fun z => hD _
    have htrans : ∀ φ : A 0 × (∀ i : Fin n, A i.succ) → ℂ,
        𝔼 z, φ z * Dt z = 𝔼 x, φ (e x) * D x := by
      intro φ
      rw [← expect_comp_addEquiv e]
      simp only [hDt, AddEquiv.symm_apply_apply]
    have hdualt : ∀ w : A 0 × (∀ i : Fin n, A i.succ) → ℂ,
        ‖𝔼 z, w z * Dt z‖ ^ 2 ^ s ≤ ‖gowersAvg s w‖ := by
      intro w
      rw [htrans, ← gowersAvg_comp_addEquiv e s w]
      exact hdual _
    have hε2 : ε ^ 2 ≤ 𝔼 x, ‖D x‖ ^ 2 := by
      have h1 : ε ≤ 𝔼 x, ‖D x‖ := by
        refine hε.trans ((RCLike.norm_expect_le (K := ℝ)).trans
          (Finset.expect_le_expect fun x _ => ?_))
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ _)
      calc ε ^ 2 ≤ (𝔼 x, ‖D x‖) ^ 2 := pow_le_pow_left₀ hε0 h1 2
        _ ≤ _ := sq_expect_le_expect_sq _
    have hGA : ε ^ 2 ^ (s + 1) ≤ (gowersAvg s Dt).re := by
      have h1 := hdual (fun x => conj (D x))
      have h2 : 𝔼 x, conj (D x) * D x = ((𝔼 x, ‖D x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_expect]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h2, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _), gowersAvg_conj,
        Complex.norm_conj, ← gowersAvg_comp_addEquiv e.symm s D] at h1
      rw [← norm_gowersAvg (by omega)]
      calc ε ^ 2 ^ (s + 1) = (ε ^ 2) ^ 2 ^ s := by rw [← pow_mul, pow_succ']
        _ ≤ (𝔼 x, ‖D x‖ ^ 2) ^ 2 ^ s := pow_le_pow_left₀ (sq_nonneg _) hε2 _
        _ ≤ _ := h1
    have hB : Function.Injective (fun b : ∀ i : Fin n, A i.succ => m 0 • b) := by
      intro b b' h
      have h1 : m 0 • (b - b') = 0 := by
        simp only at h
        rw [smul_sub, h, sub_self]
      funext i
      have h2 : m 0 • (b - b') i = 0 := congrFun h1 i
      have h3 := eq_zero_of_nsmul_eq_zero_of_coprime (m 0) (m i.succ)
        (hcop (Fin.succ_ne_zero i).symm) _ h2 (hA i.succ _)
      exact sub_eq_zero.1 h3
    obtain ⟨u₀, v, hu₀, hv, huv⟩ := exists_cut_of_gowersAvg (m 0) (hA 0) hB s hs Dt hDt1
    set ε₁ := ‖𝔼 z : A 0 × (∀ i : Fin n, A i.succ), Dt z * u₀ z.1 * v z.2‖ with hε₁
    have hε₁0 : 0 ≤ ε₁ := norm_nonneg _
    have hε₁b : ε ^ (2 ^ (s + 1) * (40 * largeFiberExponent (m 0) + 5) ^ (s - 2)) ≤ ε₁ := by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg hε0 _) hGA _).trans huv
    set D' : (∀ i : Fin n, A i.succ) → ℂ := fun y => 𝔼 a, u₀ a * Dt (a, y) with hD'
    have hD'1 : ∀ y, ‖D' y‖ ≤ 1 := fun y =>
      norm_expect_le_one _ fun a => norm_mul_le_one (hu₀ a) (hDt1 _)
    have hD'e : ∀ w : (∀ i : Fin n, A i.succ) → ℂ,
        𝔼 y, w y * D' y = 𝔼 z : A 0 × (∀ i : Fin n, A i.succ), (u₀ z.1 * w z.2) * Dt z := by
      intro w
      rw [expect_prod_type, Finset.expect_comm]
      refine Finset.expect_congr rfl fun y _ => ?_
      rw [hD', Finset.mul_expect]
      refine Finset.expect_congr rfl fun a _ => ?_
      ring
    have hdual' : ∀ w : (∀ i : Fin n, A i.succ) → ℂ,
        ‖𝔼 y, w y * D' y‖ ^ 2 ^ s ≤ ‖gowersAvg s w‖ := by
      intro w
      rw [hD'e]
      refine (hdualt _).trans ?_
      rw [gowersAvg_tensor, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_gowersAvg_le_one u₀ hu₀)
    have hvD : ε₁ ≤ ‖𝔼 y, v y * D' y‖ := by
      rw [hD'e, hε₁]
      refine le_of_eq (congrArg _ (Finset.expect_congr rfl fun z _ => ?_))
      ring
    obtain ⟨u', hu', hu'b⟩ := ih (fun i => A i.succ) (fun i => m i.succ)
      (fun i j hij => hcop (fun h => hij (Fin.succ_injective _ h))) (fun i a => hA i.succ a)
      D' hD'1 hdual' v hv ε₁ hε₁0 hvD
    refine ⟨Fin.cons u₀ u', fun i => Fin.cases hu₀ hu' i, ?_⟩
    rw [Fin.prod_univ_succ, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg hε0 _) hε₁b _).trans (hu'b.trans (le_of_eq ?_))
    congr 1
    rw [← expect_comp_addEquiv e.symm, expect_prod_type, Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ => ?_
    simp only [hD']
    rw [Finset.expect_mul]
    refine Finset.expect_congr rfl fun a _ => ?_
    simp only [he, piFinSuccAddEquiv_symm_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, hDt]
    ring

theorem exists_pow_le_norm_gowersInner_prod {n s : ℕ} (hs : 2 ≤ s) (m : Fin n → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (A : Fin n → Type)
    [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)] (hA : ∀ i, ∀ a : A i, m i • a = 0)
    (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hε0 : ε ≤ ‖gowersInner s (fun _ => f)‖) (S : Finset (Fin s → Bool))
    (hS : (fun _ => false) ∉ S) :
    ∃ u : (Fin s → Bool) → ∀ i, A i → ℂ, (∀ ω i a, ‖u ω i a‖ ≤ 1) ∧
      ε ^ (∏ i, 2 ^ (s + 1) * (40 * largeFiberExponent (m i) + 5) ^ (s - 2)) ^ #S ≤
        ‖gowersInner s (fun ω => if ω ∈ S then (fun x => ∏ i, u ω i (x i)) else f)‖ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ _ => 1, fun _ _ _ => by simp, ?_⟩
    simpa using hε0
  | @insert ω' S hω' ih =>
    have hS' : (fun _ => false) ∉ S := fun h => hS (mem_insert_of_mem h)
    obtain ⟨u, hu, hIP⟩ := ih hS'
    have hFb : ∀ ω x, ‖(if ω ∈ S then (fun x => ∏ i, u ω i (x i)) else f) x‖ ≤ 1 := by
      intro ω x
      split_ifs
      · exact norm_prod_le_one _ _ fun i _ => hu ω i _
      · exact hf x
    obtain ⟨u', hu', hu'b⟩ := exists_product_correlation s hs n A m hcop hA
      (dualFunction s (fun ω => if ω ∈ S then (fun x => ∏ i, u ω i (x i)) else f) ω')
      (norm_dualFunction_le s _ ω' fun ω _ x => hFb ω x)
      (norm_expect_mul_dualFunction_le s (by omega) _ ω' fun ω _ x => hFb ω x)
      (fun y => conjPow #{i | ω' i}
        ((if ω' ∈ S then (fun x => ∏ i, u ω' i (x i)) else f) y))
      (fun y => by rw [norm_conjPow]; exact hFb _ _)
      ‖gowersInner s (fun ω => if ω ∈ S then (fun x => ∏ i, u ω i (x i)) else f)‖
      (norm_nonneg _) (le_of_eq (by rw [gowersInner_eq_dualFunction s _ ω']))
    refine ⟨Function.update u ω' (fun i a => conjPow #{j | ω' j} (u' i a)), ?_, ?_⟩
    · intro ω i a
      by_cases h : ω = ω'
      · subst h
        rw [Function.update_self, norm_conjPow]
        exact hu' i a
      · rw [Function.update_of_ne h]
        exact hu ω i a
    · have hfam : (fun ω => if ω ∈ insert ω' S then (fun x => ∏ i,
          Function.update u ω' (fun i a => conjPow #{j | ω' j} (u' i a)) ω i (x i)) else f) =
          Function.update (fun ω => if ω ∈ S then (fun x => ∏ i, u ω i (x i)) else f) ω'
            (fun x => conjPow #{j | ω' j} (∏ i, u' i (x i))) := by
        funext ω x
        by_cases h : ω = ω'
        · subst h
          simp only [mem_insert_self, ite_true, Function.update_self, conjPow_prod]
        · simp only [Function.update_of_ne h, mem_insert, h, false_or]
      rw [hfam, gowersInner_eq_dualFunction s _ ω', dualFunction_update]
      simp only [Function.update_self, conjPow_conjPow]
      rw [card_insert_of_notMem hω', pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (pow_nonneg hε _) hIP _).trans (hu'b.trans (le_of_eq ?_))
      congr 1
      exact Finset.expect_congr rfl fun x _ => mul_comm _ _

end

end B0056
