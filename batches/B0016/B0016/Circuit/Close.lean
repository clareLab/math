module

public import B0016.Circuit.Ops

@[expose] public section

namespace B0016

open B0016.Statements Real

theorem closeS_out_length (k : ℕ) (C : Sampler) :
    (closeS k C).out.length = k + C.out.length := by
  simp [closeS]

theorem prob_closeS (A : Approximator) (k : ℕ) (C : Sampler) (σ y : Word) (hσ : σ.length = k) :
    prob A (closeS k C) (σ ++ y) = prob A (fixS σ C) y / 2 ^ k := by
  subst hσ
  have e : prob A (closeS σ.length C) (σ ++ y) =
      expect A (List.replicate σ.length Instr.coin ++ C.instrs.drop σ.length) []
        (fun w => if (List.range σ.length ++ C.out).map (bitAt w) = σ ++ y then 1 else 0) :=
    rfl
  rw [e, expect_coins, prob_fixS]
  congr 1
  rw [← sum_ofFn_ite σ.length σ rfl (expect A (C.instrs.drop σ.length) σ
    fun w => if C.out.map (bitAt w) = y then 1 else 0)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [List.nil_append]
  have hτ : (List.ofFn τ).length = σ.length := List.length_ofFn
  split_ifs with h
  · rw [h]
    apply expect_congr_append
    intro v
    rw [List.map_append, map_range_bitAt σ v σ.length rfl]
    by_cases hY : C.out.map (bitAt (σ ++ v)) = y <;> simp [hY]
  · refine (expect_congr_append A _ _ _ (fun _ => 0) fun v => ?_).trans (expect_const A _ _ 0)
    rw [List.map_append, map_range_bitAt (List.ofFn τ) v σ.length hτ, ite_eq_right]
    intro e'
    exact h (List.append_inj e' hτ).1

theorem tv_closeS (A : Approximator) (k : ℕ) (C D : Sampler) :
    tv A (closeS k C) (closeS k D) =
      (∑ σ : Fin k → Bool, tv A (fixS (List.ofFn σ) C) (fixS (List.ofFn σ) D)) / 2 ^ k := by
  by_cases h : C.out.length = D.out.length
  · have h' : (closeS k C).out.length = (closeS k D).out.length := by
      rw [closeS_out_length, closeS_out_length, h]
    rw [tv_eq_of_length A _ _ h', closeS_out_length, sum_words_add, sum_words]
    have hs : ∀ τ : Fin k → Bool,
        ∑ y ∈ words C.out.length, |prob A (closeS k C) (List.ofFn τ ++ y) -
          prob A (closeS k D) (List.ofFn τ ++ y)| =
        (∑ y ∈ words C.out.length,
          |prob A (fixS (List.ofFn τ) C) y - prob A (fixS (List.ofFn τ) D) y|) / 2 ^ k := by
      intro τ
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [prob_closeS A k C _ y List.length_ofFn, prob_closeS A k D _ y List.length_ofFn,
        ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    have ht : ∀ τ : Fin k → Bool, tv A (fixS (List.ofFn τ) C) (fixS (List.ofFn τ) D) =
        (∑ y ∈ words C.out.length,
          |prob A (fixS (List.ofFn τ) C) y - prob A (fixS (List.ofFn τ) D) y|) / 2 :=
      fun τ => tv_eq_of_length A _ _ h
    rw [Finset.sum_congr rfl fun τ _ => hs τ, Finset.sum_congr rfl fun τ _ => ht τ,
      ← Finset.sum_div, ← Finset.sum_div]
    ring
  · have h' : (closeS k C).out.length ≠ (closeS k D).out.length := by
      rw [closeS_out_length, closeS_out_length]
      omega
    rw [tv_of_length_ne A _ _ h',
      Finset.sum_congr rfl fun σ _ => tv_of_length_ne A (fixS (List.ofFn σ) C)
        (fixS (List.ofFn σ) D) h, sum_fin_const]
    field_simp

end B0016
