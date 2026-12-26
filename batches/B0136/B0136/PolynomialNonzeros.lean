module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0136

open MvPolynomial Finset

theorem card_filter_fin_cons {m : ℕ} (P : (Fin (m + 1) → ZMod 2) → Prop) [DecidablePred P] :
    #{a | P a} = #{s : Fin m → ZMod 2 | P (Fin.cons 0 s)} +
      #{s : Fin m → ZMod 2 | P (Fin.cons 1 s)} := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp, Fintype.sum_prod_type]
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]
  rfl

theorem pow_le_pow_mul_card_eval_ne_zero :
    ∀ (m d : ℕ) (f : MvPolynomial (Fin m) (ZMod 2)), f.totalDegree ≤ d →
      (∃ a, eval a f ≠ 0) → 2 ^ m ≤ 2 ^ d * #{a | eval a f ≠ 0}
  | 0, d, f, _, ⟨a, ha⟩ => by
    have h1 : 1 ≤ #{a : Fin 0 → ZMod 2 | eval a f ≠ 0} :=
      Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    have := Nat.mul_le_mul (Nat.one_le_two_pow (n := d)) h1
    simpa using this
  | m + 1, d, f, hf, ⟨a, ha⟩ => by
    obtain ⟨F, hF⟩ : ∃ F, F = finSuccEquiv (ZMod 2) m f := ⟨_, rfl⟩
    obtain ⟨f₀, hf₀⟩ : ∃ g, g = F.coeff 0 := ⟨_, rfl⟩
    obtain ⟨h₁, hh₁⟩ : ∃ g, g = ∑ i ∈ F.support.erase 0, F.coeff i := ⟨_, rfl⟩
    have key : Polynomial.eval 1 F = f₀ + h₁ := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      simp only [one_pow, mul_one]
      rw [hf₀, hh₁]
      by_cases h0 : (0 : ℕ) ∈ F.support
      · rw [Finset.add_sum_erase _ _ h0]
      · rw [Polynomial.notMem_support_iff.1 h0, zero_add, Finset.erase_eq_of_notMem h0]
    have hev0 : ∀ s, eval (Fin.cons 0 s : Fin (m + 1) → ZMod 2) f = eval s f₀ := by
      intro s
      rw [eval_eq_eval_mv_eval', ← hF, Polynomial.eval_zero_map,
        ← Polynomial.coeff_zero_eq_eval_zero, hf₀]
    have hev1 : ∀ s, eval (Fin.cons 1 s : Fin (m + 1) → ZMod 2) f = eval s (f₀ + h₁) := by
      intro s
      rw [eval_eq_eval_mv_eval', ← hF, Polynomial.eval_one_map, key]
    have hd0 : f₀.totalDegree ≤ d := by
      by_cases h0 : f₀ = 0
      · rw [h0, totalDegree_zero]
        exact Nat.zero_le _
      · have := totalDegree_coeff_finSuccEquiv_add_le f 0 (by rw [← hF, ← hf₀]; exact h0)
        rw [← hF, ← hf₀] at this
        omega
    have hd1' : ∀ i ∈ F.support.erase 0, (F.coeff i).totalDegree + 1 ≤ d := by
      intro i hi
      have hi0 := Finset.ne_of_mem_erase hi
      have hne := Polynomial.mem_support_iff.1 (Finset.mem_of_mem_erase hi)
      have := totalDegree_coeff_finSuccEquiv_add_le f i (by rw [← hF]; exact hne)
      rw [← hF] at this
      omega
    have hd1 : h₁ ≠ 0 → h₁.totalDegree + 1 ≤ d := by
      intro hne
      obtain ⟨i, hi⟩ : (F.support.erase 0).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        apply hne
        rw [hh₁, he, Finset.sum_empty]
      have hi' := hd1' i hi
      have : h₁.totalDegree ≤ d - 1 := by
        rw [hh₁]
        exact totalDegree_finsetSum_le fun j hj => by have := hd1' j hj; omega
      omega
    have hd01 : (f₀ + h₁).totalDegree ≤ d := by
      refine (totalDegree_add _ _).trans (max_le hd0 ?_)
      by_cases h0 : h₁ = 0
      · rw [h0, totalDegree_zero]
        exact Nat.zero_le _
      · have := hd1 h0
        omega
    rw [card_filter_fin_cons]
    simp only [hev0, hev1]
    have hcase : (∃ s, eval s f₀ ≠ 0) ∨ (∃ s, eval s (f₀ + h₁) ≠ 0) := by
      have h2 : a 0 = 0 ∨ a 0 = 1 := by
        generalize a 0 = y
        revert y
        decide
      rcases h2 with h2 | h2
      · left
        refine ⟨Fin.tail a, ?_⟩
        have e : eval a f = eval (Fin.tail a) f₀ := by
          rw [← hev0, ← h2, Fin.cons_self_tail]
        rw [← e]
        exact ha
      · right
        refine ⟨Fin.tail a, ?_⟩
        have e : eval a f = eval (Fin.tail a) (f₀ + h₁) := by
          rw [← hev1, ← h2, Fin.cons_self_tail]
        rw [← e]
        exact ha
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    by_cases A0 : ∃ s, eval s f₀ ≠ 0
    · by_cases A1 : ∃ s, eval s (f₀ + h₁) ≠ 0
      · have I0 := pow_le_pow_mul_card_eval_ne_zero m d f₀ hd0 A0
        have I1 := pow_le_pow_mul_card_eval_ne_zero m d (f₀ + h₁) hd01 A1
        rw [hpow, mul_add]
        exact Nat.add_le_add I0 I1
      · simp only [not_exists, not_not] at A1
        obtain ⟨s₀, hs₀⟩ := A0
        have hne : ∃ s, eval s h₁ ≠ 0 := by
          refine ⟨s₀, fun h => hs₀ ?_⟩
          have := A1 s₀
          rw [map_add, h, add_zero] at this
          exact this
        have hh0 : h₁ ≠ 0 := by
          rintro rfl
          obtain ⟨s, hs⟩ := hne
          exact hs (map_zero _)
        have I := pow_le_pow_mul_card_eval_ne_zero m _ h₁ le_rfl hne
        have hdeg := hd1 hh0
        have hset : (#{s : Fin m → ZMod 2 | eval s f₀ ≠ 0}) = #{s | eval s h₁ ≠ 0} := by
          congr 1
          refine Finset.filter_congr fun s _ => ?_
          have := A1 s
          rw [map_add] at this
          rw [eq_neg_of_add_eq_zero_left this, neg_ne_zero]
        rw [hset]
        have hp : 2 ^ (h₁.totalDegree + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hdeg
        rw [pow_succ] at hp
        calc 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
          _ ≤ 2 ^ h₁.totalDegree * #{s | eval s h₁ ≠ 0} * 2 := Nat.mul_le_mul_right _ I
          _ = 2 ^ h₁.totalDegree * 2 * #{s | eval s h₁ ≠ 0} := by ring
          _ ≤ 2 ^ d * #{s | eval s h₁ ≠ 0} := Nat.mul_le_mul_right _ hp
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · simp only [not_exists, not_not] at A0
      have A1 : ∃ s, eval s (f₀ + h₁) ≠ 0 := hcase.resolve_left fun ⟨s, hs⟩ => hs (A0 s)
      obtain ⟨s₁, hs₁⟩ := A1
      have hne : ∃ s, eval s h₁ ≠ 0 := by
        refine ⟨s₁, fun h => hs₁ ?_⟩
        rw [map_add, h, A0 s₁, add_zero]
      have hh0 : h₁ ≠ 0 := by
        rintro rfl
        obtain ⟨s, hs⟩ := hne
        exact hs (map_zero _)
      have I := pow_le_pow_mul_card_eval_ne_zero m _ h₁ le_rfl hne
      have hdeg := hd1 hh0
      have hset : (#{s : Fin m → ZMod 2 | eval s (f₀ + h₁) ≠ 0}) = #{s | eval s h₁ ≠ 0} := by
        congr 1
        refine Finset.filter_congr fun s _ => ?_
        rw [map_add, A0 s, zero_add]
      rw [hset]
      have hp : 2 ^ (h₁.totalDegree + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hdeg
      rw [pow_succ] at hp
      calc 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
        _ ≤ 2 ^ h₁.totalDegree * #{s | eval s h₁ ≠ 0} * 2 := Nat.mul_le_mul_right _ I
        _ = 2 ^ h₁.totalDegree * 2 * #{s | eval s h₁ ≠ 0} := by ring
        _ ≤ 2 ^ d * #{s | eval s h₁ ≠ 0} := Nat.mul_le_mul_right _ hp
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem pow_le_pow_mul_card_eval_ne_zero_of_fintype {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (f : MvPolynomial σ (ZMod 2)) (hf : f.totalDegree ≤ d) (h : ∃ a, eval a f ≠ 0) :
    2 ^ Fintype.card σ ≤ 2 ^ d * #{a | eval a f ≠ 0} := by
  set e := Fintype.equivFin σ
  have hd : (rename e f).totalDegree ≤ d := (totalDegree_rename_le _ _).trans hf
  have hne : ∃ a, eval a (rename e f) ≠ 0 := by
    obtain ⟨a, ha⟩ := h
    refine ⟨a ∘ e.symm, ?_⟩
    rw [eval_rename]
    convert ha
    ext x
    simp
  have I := pow_le_pow_mul_card_eval_ne_zero _ d _ hd hne
  have hcard : #{a : Fin (Fintype.card σ) → ZMod 2 | eval a (rename e f) ≠ 0} =
      #{a : σ → ZMod 2 | eval a f ≠ 0} := by
    simp only [eval_rename]
    refine Finset.card_bij (fun a _ => a ∘ e) (fun a ha => by simpa using ha)
      (fun a _ b _ hab => ?_) (fun b hb => ⟨b ∘ e.symm, by simpa [Function.comp_def] using hb,
        by ext x; simp⟩)
    funext y
    simpa using congrFun hab (e.symm y)
  rw [← hcard]
  exact I

end B0136
