module

public import B0116.Information.Refinement
public import B0116.Information.TruncatedLaw

@[expose] public section

namespace B0116

open MeasureTheory Finset Real

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

def lawPair {A B : Type*} (X : Ω → A) (Y : Ω → B) (r : A × B) : ℝ :=
  μ.real {ω | X ω = r.1 ∧ Y ω = r.2}

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure μ] in
theorem lawPair_nonneg {A B : Type*} (X : Ω → A) (Y : Ω → B) (r : A × B) :
    0 ≤ lawPair μ X Y r :=
  measureReal_nonneg

theorem measureReal_biUnion_eq {ι : Type*} (s : Finset ι) (S : ι → Set Ω)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j)) :
    μ.real (⋃ i ∈ s, S i) = ∑ i ∈ s, μ.real (S i) :=
  measureReal_biUnion_finset (fun i hi j hj hij => hd i hi j hj hij)
    fun i _ => (Set.toFinite _).measurableSet

variable {A A' B C : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype C] [DecidableEq A]
  [DecidableEq C]

omit [Fintype A] [Fintype C] [DecidableEq A] in
theorem lawPair_comp_snd (X : Ω → A) (Y : Ω → B) (h : B → C) (a : A) (c : C) :
    lawPair μ X (fun ω => h (Y ω)) (a, c) =
      ∑ b ∈ univ.filter (fun b => h b = c), lawPair μ X Y (a, b) := by
  have hd : ∀ b ∈ univ.filter (fun b => h b = c), ∀ b' ∈ univ.filter (fun b => h b = c),
      b ≠ b' → Disjoint {ω | X ω = a ∧ Y ω = b} {ω | X ω = a ∧ Y ω = b'} :=
    fun b _ b' _ hbb' => Set.disjoint_left.2 fun ω h1 h2 => hbb' (h1.2.symm.trans h2.2)
  have e := measureReal_biUnion_eq μ (univ.filter fun b => h b = c)
    (fun b => {ω | X ω = a ∧ Y ω = b}) hd
  show μ.real {ω | X ω = a ∧ h (Y ω) = c} = ∑ b ∈ univ.filter (fun b => h b = c),
    μ.real {ω | X ω = a ∧ Y ω = b}
  rw [← e]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Y ω, h2, h1, rfl⟩, fun ⟨b, hb, h1, h2⟩ => ⟨h1, h2 ▸ hb⟩⟩

omit [Fintype A] [Fintype C] [DecidableEq C] in
theorem lawPair_comp_fst (X' : Ω → A') (f : A' → A) (Y : Ω → C) (a : A) (c : C) :
    lawPair μ (fun ω => f (X' ω)) Y (a, c) =
      ∑ a' ∈ univ.filter (fun a' => f a' = a), lawPair μ X' Y (a', c) := by
  have hd : ∀ b ∈ univ.filter (fun a' => f a' = a), ∀ b' ∈ univ.filter (fun a' => f a' = a),
      b ≠ b' → Disjoint {ω | X' ω = b ∧ Y ω = c} {ω | X' ω = b' ∧ Y ω = c} :=
    fun b _ b' _ hbb' => Set.disjoint_left.2 fun ω h1 h2 => hbb' (h1.1.symm.trans h2.1)
  have e := measureReal_biUnion_eq μ (univ.filter fun a' => f a' = a)
    (fun b => {ω | X' ω = b ∧ Y ω = c}) hd
  show μ.real {ω | f (X' ω) = a ∧ Y ω = c} = ∑ a' ∈ univ.filter (fun a' => f a' = a),
    μ.real {ω | X' ω = a' ∧ Y ω = c}
  rw [← e]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
  exact ⟨fun ⟨h1, h2⟩ => ⟨X' ω, h1, rfl, h2⟩, fun ⟨b, hb, h1, h2⟩ => ⟨h1 ▸ hb, h2⟩⟩

theorem condEntropy_lawPair_le (X' : Ω → A') (f : A' → A) (Y : Ω → B) (h : B → C) :
    condEntropy (lawPair μ X' fun ω => h (Y ω)) ≤
      condEntropy (lawPair μ (fun ω => f (X' ω)) Y) := by
  have h1 : condEntropy (lawPair μ (fun ω => f (X' ω)) fun ω => h (Y ω)) ≤
      condEntropy (lawPair μ (fun ω => f (X' ω)) Y) := by
    unfold condEntropy
    refine sum_le_sum fun a _ => ?_
    have e : (fun c => lawPair μ (fun ω => f (X' ω)) (fun ω => h (Y ω)) (a, c)) =
        fun c => ∑ b ∈ univ.filter (fun b => h b = c), lawPair μ (fun ω => f (X' ω)) Y (a, b) :=
      funext fun c => lawPair_comp_snd μ _ Y h a c
    rw [e]
    exact entropyGap_comp_le h fun b => lawPair_nonneg μ _ _ _
  have h2 : condEntropy (lawPair μ X' fun ω => h (Y ω)) ≤
      condEntropy (lawPair μ (fun ω => f (X' ω)) fun ω => h (Y ω)) := by
    unfold condEntropy
    rw [← sum_fiberwise univ f fun a' => entropyGap univ fun c =>
      lawPair μ X' (fun ω => h (Y ω)) (a', c)]
    refine sum_le_sum fun a _ => ?_
    have e : (fun c => lawPair μ (fun ω => f (X' ω)) (fun ω => h (Y ω)) (a, c)) =
        fun c => ∑ a' ∈ univ.filter (fun a' => f a' = a),
          lawPair μ X' (fun ω => h (Y ω)) (a', c) :=
      funext fun c => lawPair_comp_fst μ X' f _ a c
    rw [e]
    exact entropyGap_sum_le _ _ _ fun a' _ c _ => lawPair_nonneg μ _ _ _
  exact h2.trans h1

omit [DecidableEq A] in
theorem condEntropy_ge_of_rows {ν : A × B → ℝ} (hν : ∀ r, 0 ≤ ν r) (good : Finset A) {κ : ℝ}
    (hκ : 0 < κ) (hrow : ∀ a ∈ good, ∀ b, ν (a, b) ≤ κ * ∑ b', ν (a, b')) :
    Real.log (1 / κ) * ∑ a ∈ good, ∑ b, ν (a, b) ≤ condEntropy ν := by
  unfold condEntropy
  calc Real.log (1 / κ) * ∑ a ∈ good, ∑ b, ν (a, b)
      = ∑ a ∈ good, (∑ b, ν (a, b)) * Real.log (1 / κ) := by rw [mul_sum]; ring_nf
    _ ≤ ∑ a ∈ good, entropyGap univ (fun b => ν (a, b)) := by
        refine sum_le_sum fun a ha => ?_
        set U := ∑ b, ν (a, b) with hU
        have hU0 : 0 ≤ U := sum_nonneg fun b _ => hν _
        rcases hU0.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
          exact entropyGap_nonneg fun b _ => hν _
        · have h := entropyGap_ge_mul_log univ (fun b _ => hν (a, b)) (mul_pos hκ h0)
            fun b _ => hrow a ha b
          rw [← hU] at h
          have e : U / (κ * U) = 1 / κ := by field_simp
          rw [e] at h
          exact h
    _ ≤ ∑ a, entropyGap univ (fun b => ν (a, b)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
          entropyGap_nonneg fun b _ => hν _

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsFiniteMeasure μ] in
theorem truncLaw_eq_lawPair (P Q : Ω → ℕ) (n : ℕ) :
    truncLaw μ P Q n = lawPair μ (fun ω => truncate n (P ω)) fun ω => truncate n (Q ω) := by
  funext r
  unfold truncLaw lawPair
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, truncPair, Set.mem_ofPred_eq, Prod.ext_iff]

end

end B0116
