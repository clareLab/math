module

public import B0198.RamifiedCharacters.Algebra.SignInterpolation

public section

namespace B0198.RamifiedCharacters

variable {I L V M : Type} [DecidableEq I] [AddCommGroup L] [AddCommGroup V] [AddCommGroup M]

theorem alternating_twist_evaluation (π : L →+ V) (c : Finset I → L)
    (l : List I) (t : Finset I) :
    alternatingSum (twist l (π ∘ signEvaluation 0 c)) t =
      (2 ^ t.card : ℕ) • π (coefficientTranslation l c t) := by
  induction l generalizing t with
  | nil =>
    have e : alternatingSum (π ∘ signEvaluation 0 c) t =
        π (alternatingSum (signEvaluation 0 c) t) := by
      simp only [alternatingSum, Function.comp_apply, map_sum, map_zsmul]
    change alternatingSum (π ∘ signEvaluation 0 c) t = _
    rw [e]
    unfold signEvaluation
    rw [alternating_involution, Nat.zero_add, map_nsmul, coefficientTranslation]
  | cons i l ih =>
    by_cases hi : i ∈ t
    · have h := alternating_change (π ∘ signEvaluation 0 c) l (Finset.notMem_erase i t)
      rw [Finset.insert_erase hi] at h
      rw [h, ih, ih, ← mul_smul, ← pow_succ', Finset.card_erase_add_one hi,
        coefficientTranslation, ite_eq_left hi, map_sub, smul_sub]
    rw [alternating_unchanged _ _ hi, ih, coefficientTranslation, ite_eq_right hi]

theorem coefficient_translation_map (σ : L →+ M) (l : List I) (c : Finset I → L)
    (t : Finset I) :
    σ (coefficientTranslation l c t) = coefficientTranslation l (σ ∘ c) t := by
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i ∈ t <;> simp only [coefficientTranslation, hi, ite_true, ite_false, map_sub, ih]

theorem crossed_sign_reduction : Statements.CrossedSignReduction := by
  intro I G L V M _ _ _ _ _ π σ ι k inj hι ρ τ equiv s l c v cross g h t ht hk
  have eq : alternatingSum (v (g * h)) t =
      alternatingSum (v g) t + ρ g (alternatingSum (twist (l g) (v h)) t) := by
    simp only [alternatingSum, map_sum, map_zsmul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [cross g h u ((Finset.mem_powerset.mp hu).trans ht), smul_add]
  have base (a : G) : alternatingSum (v a) t = (2 ^ t.card : ℕ) • π (c a t) :=
    alternating_twist_evaluation π (c a) [] t
  rw [base, base, show v h = π ∘ signEvaluation 0 (c h) from rfl,
    alternating_twist_evaluation, map_nsmul, ← smul_add] at eq
  have e := congrArg (fun x : V => (2 ^ (k - t.card) : ℕ) • x) eq
  simp only [← mul_smul, ← pow_add, Nat.sub_add_cancel hk] at e
  apply inj
  rw [map_add, equiv, ← coefficient_translation_map, hι, hι, hι, e, smul_add, map_nsmul]

end B0198.RamifiedCharacters
