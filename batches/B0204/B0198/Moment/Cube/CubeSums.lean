module

public import B0198.Moment.Cube.MixedDifferences

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

variable {ι M : Type} [DecidableEq ι] [AddCommGroup M]

theorem mixedDifference_sign_of_face (N : ℕ) (s : ι → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∀ (L : List ι), L.Nodup → ∀ (σ : (ι → Bool) → ℤ),
    (∀ i ∈ L, ∀ ε, σ (Function.update ε i true) = s i * σ (Function.update ε i false)) →
    ∀ (c : (ι → Bool) → M) (a : ℕ),
    (∀ J : List ι, J.Sublist L → J.length < L.length → ∀ ε, (∃ j ∈ L, j ∉ J ∧ ε j = false) →
      mixedDifference c J ε ∈ powerMultiples M (min (J.length + a) N)) →
    ∀ ε, mixedDifference (fun ε => σ ε • c ε) L ε -
      σ (updateTrue L ε) • mixedDifference c L ε ∈ powerMultiples M (min (L.length + a) N)
  | [], _, σ, _, c, a, _, ε => by
    simp only [mixedDifference, updateTrue, sub_self]
    exact zero_mem _
  | i :: L, hnd, σ, hσ, c, a, hc, ε => by
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hnd
    let σ' : (ι → Bool) → ℤ := fun ε => σ (Function.update ε i false)
    have hσ' : ∀ j ∈ L, ∀ ε, σ' (Function.update ε j true) =
        s j * σ' (Function.update ε j false) := by
      intro j hj ε
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      show σ (Function.update (Function.update ε j true) i false) =
        s j * σ (Function.update (Function.update ε j false) i false)
      rw [Function.update_comm (β := fun _ => Bool) hji true false,
        Function.update_comm (β := fun _ => Bool) hji false false,
        hσ j (List.mem_cons_of_mem _ hj)]
    let c₀ : (ι → Bool) → M := fun ε => c (Function.update ε i false)
    let d : (ι → Bool) → M := fun ε => c (Function.update ε i true) - c₀ ε
    have e1 : mixedDifference (fun ε => σ ε • c ε) (i :: L) ε =
        s i • mixedDifference (fun ε => σ' ε • d ε) L ε +
          (s i - 1) • mixedDifference (fun ε => σ' ε • c₀ ε) L ε := by
      simp only [σ', d, c₀]
      rw [mixedDifference_cons _ hi]
      have h1 : ∀ ε, σ (Function.update ε i true) • c (Function.update ε i true) =
          s i • (σ (Function.update ε i false) •
            (c (Function.update ε i true) - c (Function.update ε i false))) +
          s i • (σ (Function.update ε i false) • c (Function.update ε i false)) := by
        intro ε
        rw [hσ i List.mem_cons_self ε, mul_smul, ← smul_add, ← smul_add, sub_add_cancel]
      rw [mixedDifference_congr h1, mixedDifference_add, mixedDifference_zsmul,
        mixedDifference_zsmul, sub_smul, one_smul]
      abel
    have e2 : σ (updateTrue (i :: L) ε) • mixedDifference c (i :: L) ε =
        s i • (σ' (updateTrue L ε) • mixedDifference d L ε) := by
      simp only [σ', d, c₀]
      rw [mixedDifference_cons _ hi, mixedDifference_sub]
      simp only [updateTrue]
      rw [updateTrue_update L hi, hσ i List.mem_cons_self, mul_smul]
    have hd : ∀ J : List ι, J.Sublist L → J.length < L.length → ∀ ε,
        (∃ j ∈ L, j ∉ J ∧ ε j = false) →
        mixedDifference d J ε ∈ powerMultiples M (min (J.length + (a + 1)) N) := by
      intro J hJ hJl ε ⟨j, hjL, hjJ, hjε⟩
      have hiJ : i ∉ J := fun h => hi (hJ.subset h)
      have hji : j ≠ i := fun e => hi (e ▸ hjL)
      have h := hc (i :: J) (hJ.cons_cons i) (by simp only [List.length_cons]; omega) ε
        ⟨j, List.mem_cons_of_mem _ hjL, fun h' => (List.mem_cons.mp h').elim hji hjJ, hjε⟩
      rw [mixedDifference_cons _ hiJ, ← mixedDifference_sub] at h
      rwa [List.length_cons, Nat.add_right_comm, Nat.add_assoc] at h
    have hc₀ : ∀ J : List ι, J.Sublist L → J.length < L.length → ∀ ε,
        (∃ j ∈ L, j ∉ J ∧ ε j = false) →
        mixedDifference c₀ J ε ∈ powerMultiples M (min (J.length + a) N) := by
      intro J hJ hJl ε _
      have hiJ : i ∉ J := fun h => hi (hJ.subset h)
      show mixedDifference (fun ε => c (Function.update ε i false)) J ε ∈ _
      rw [mixedDifference_update c J hiJ]
      exact hc J (hJ.trans (List.sublist_cons_self i L))
        (by simp only [List.length_cons]; omega) _
        ⟨i, List.mem_cons_self, hiJ, Function.update_self (β := fun _ => Bool) i false ε⟩
    have hA := mixedDifference_sign_of_face N s hs L hL σ' hσ' d (a + 1) hd ε
    have hB := mixedDifference_sign_of_face N s hs L hL σ' hσ' c₀ a hc₀ ε
    have hB' : mixedDifference c₀ L ε ∈ powerMultiples M (min (L.length + a) N) := by
      show mixedDifference (fun ε => c (Function.update ε i false)) L ε ∈ _
      rw [mixedDifference_update c L hi]
      exact hc L (List.sublist_cons_self i L) (by simp only [List.length_cons]; omega) _
        ⟨i, List.mem_cons_self, hi, Function.update_self (β := fun _ => Bool) i false ε⟩
    have hB'' : mixedDifference (fun ε => σ' ε • c₀ ε) L ε ∈
        powerMultiples M (min (L.length + a) N) := by
      have := add_mem hB (zsmul_mem hB' (σ' (updateTrue L ε)))
      rwa [sub_add_cancel] at this
    rw [e1, e2, add_sub_right_comm, ← smul_sub]
    refine add_mem (zsmul_mem ?_ _) ?_
    · rwa [List.length_cons, Nat.add_right_comm, Nat.add_assoc]
    · refine powerMultiples_antitone ?_ (sign_sub_one_smul_mem (hs i) hB'')
      simp only [List.length_cons]
      omega

def falseCount (L : List ι) (ε : ι → Bool) : ℕ := (L.filter fun i => !ε i).length

theorem mixedDifference_eq_sum [Fintype ι] (c : (ι → Bool) → M) :
    ∀ (L : List ι), L.Nodup → ∀ ε₀ : ι → Bool,
      mixedDifference c L ε₀ = ∑ ε ∈ Finset.univ.filter (fun ε => ∀ i, i ∉ L → ε i = ε₀ i),
        (-1 : ℤ) ^ falseCount L ε • c ε
  | [], _, ε₀ => by
    rw [Finset.sum_eq_single_of_mem ε₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun _ _ => rfl⟩)]
    · simp [mixedDifference, falseCount]
    · intro ε hε hne
      exact absurd (funext fun i => (Finset.mem_filter.mp hε).2 i (by simp)) hne
  | i :: L, hnd, ε₀ => by
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hnd
    rw [mixedDifference, mixedDifference_eq_sum c L hL, mixedDifference_eq_sum c L hL]
    conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not _ fun ε => ε i = true]
    have hcount : ∀ ε, falseCount (i :: L) ε = (if ε i then 0 else 1) + falseCount L ε := by
      intro ε
      unfold falseCount
      rw [List.filter_cons]
      cases ε i <;> simp [Nat.add_comm]
    have hset : ∀ b : Bool, (Finset.univ.filter fun ε : ι → Bool =>
        ∀ j, j ∉ i :: L → ε j = ε₀ j).filter (fun ε => (ε i = true) = (b = true)) =
        Finset.univ.filter fun ε : ι → Bool => ∀ j, j ∉ L → ε j = Function.update ε₀ i b j := by
      intro b
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun ε _ => ?_
      constructor
      · rintro ⟨h1, h2⟩ j hj
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
          cases b <;> cases hε : ε j <;> simp_all
        · rw [Function.update_of_ne hji]
          exact h1 j fun h => (List.mem_cons.mp h).elim hji hj
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hji : j ≠ i := fun e => hj (e ▸ List.mem_cons_self)
          rw [h j fun h' => hj (List.mem_cons_of_mem _ h'), Function.update_of_ne hji]
        · rw [h i hi, Function.update_self]
    have h1 := hset true
    have h0 := hset false
    simp only [eq_iff_iff, iff_true, Bool.false_eq_true, iff_false] at h1 h0
    rw [h1, h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun ε hε => ?_
      have hεi : ε i = true := by
        have := (Finset.mem_filter.mp hε).2 i hi
        rwa [Function.update_self] at this
      rw [hcount, ite_eq_left hεi, zero_add]
    · refine Finset.sum_congr rfl fun ε hε => ?_
      have hεi : ε i = false := by
        have := (Finset.mem_filter.mp hε).2 i hi
        rwa [Function.update_self] at this
      rw [hcount, ite_eq_right (by simp [hεi]), pow_add, pow_one, neg_one_mul, neg_smul]

end B0198.Moment.Cube
