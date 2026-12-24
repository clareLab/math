module

public import B0105.Multilinear.Connectivity

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

theorem regularityExponent_mono {k r r' : ℕ} (h : r ≤ r') :
    regularityExponent k r ≤ regularityExponent k r' := by
  unfold regularityExponent
  nlinarith

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [Fintype V]

omit [Fintype K] [Fintype ι] [AddCommGroup V] [Fintype V] in
theorem piecewise_eq_of_slice {S : Finset ι} {w x₀ : ι → V} (hw : ∀ i ∉ S, w i = x₀ i) :
    S.piecewise w x₀ = w := by
  funext i
  by_cases hi : i ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hi]
  · rw [piecewise_eq_of_notMem _ _ _ hi, hw i hi]

omit [Fintype K] [Fintype V] in
theorem IsMultilinear.piecewise_slice {S J : Finset ι} {g : (ι → V) → K}
    (hg : IsMultilinear K J g) (x₀ : ι → V) :
    IsMultilinear K (J ∩ S) (fun w => g (S.piecewise w x₀)) := by
  have e : ∀ w : ι → V, S.piecewise w x₀ = (univ \ S).piecewise x₀ w := fun w => by
    funext i
    by_cases hi : i ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hi,
        piecewise_eq_of_notMem _ _ _ (fun h => (mem_sdiff.1 h).2 hi)]
    · rw [piecewise_eq_of_notMem _ _ _ hi,
        piecewise_eq_of_mem _ _ _ (mem_sdiff.2 ⟨mem_univ i, hi⟩)]
  have h := hg.piecewise (J := univ \ S) x₀
  simp only [← e] at h
  have hJ : J \ (univ \ S) = J ∩ S := by
    ext i
    simp only [mem_sdiff, mem_univ, true_and, not_not, mem_inter]
  rw [hJ] at h
  exact h

omit [Fintype K] [Fintype V] in
theorem part_piecewise_slice {S J : Finset ι} {g : (ι → V) → K} (hg : IsMultilinear K J g)
    (hJ : S ⊆ J → J = S) (x₀ x : ι → V) :
    part S (fun w => g (S.piecewise w x₀)) x = part S g x := by
  by_cases hSJ : S ⊆ J
  · have hJS := hJ hSJ
    subst hJS
    have e : (fun w => g (J.piecewise w x₀)) = g := funext fun w =>
      hg.1 _ _ fun i hi => piecewise_eq_of_mem _ _ _ hi
    rw [e]
  · obtain ⟨c, hcS, hcJ⟩ := not_subset.1 hSJ
    rw [part_eq_zero_of_dependsOn (hg.piecewise_slice x₀).1 hcS
        (fun h => hcJ (mem_inter.1 h).1),
      part_eq_zero_of_dependsOn hg.1 hcS hcJ]

variable {H : Type*} [AddCommGroup H] [Module K H]

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem IsMultilinear.apply_update_smul_self {J : Finset ι} {f : (ι → V) → H}
    (hf : IsMultilinear K J f) {c : ι} (hc : c ∈ J) (b : ι → V) (σ : K) :
    f (update b c (σ • b c)) = σ • f b := by
  rw [hf.update_smul hc, update_eq_self]

omit [Fintype K] [Fintype ι] [Fintype V] in
theorem IsMultilinear.apply_eq_add_update {J : Finset ι} {f : (ι → V) → H}
    (hf : IsMultilinear K J f) {c : ι} (hc : c ∈ J) (b : ι → V) (t : V) :
    f b = f (update b c t) + f (update b c (b c - t)) := by
  rw [← hf.update_add hc, add_sub_cancel, update_eq_self]

theorem eq_sum_of_uniform {S I : Finset ι} (hSI : S ⊆ I) {A : (ι → V) → H}
    (hA : IsMultilinear K I A) {s : ℕ} {ρ : Fin s → (ι → V) → K}
    (hρ : ∀ i, IsMultilinear K S (ρ i)) {α : Type*} [Fintype α] {g : α → (ι → V) → K}
    (hg : ∀ a, ∃ J, IsMultilinear K J (g a) ∧ (S ⊆ J → J = S)) {ζ : Type*}
    {δ : ζ → (ι → V) → K} (hδ : ∀ l w w', (∀ i ∉ S, w i = w' i) → δ l w = δ l w')
    (y : Fin s → ι → V) (hy : ∀ i i', ρ i' (y i) = if i = i' then 1 else 0)
    (hU : ∀ (i₀ : Fin s) (μ : {i : Fin s // i₀ < i} → K) (ν : α → K),
      ‖𝔼 x, addCharacter K (ρ i₀ x - (∑ i, μ i * ρ i x + ∑ a, ν a * part S (g a) x))‖ *
        ((Fintype.card K ^ regularityExponent S.card (s + Fintype.card α) : ℕ) : ℝ) ≤ 1)
    (hZ : ∀ x, (∀ i, ρ i x = 0) → (∀ a, g a x = 0) → (∀ l, δ l x = 0) → A x = 0)
    {x₀ : ι → V} (hδx : ∀ l, δ l x₀ = 0) (hVx : ∀ a i, g a (S.piecewise (y i) x₀) = 0) :
    ∀ n : ℕ, ∀ w, (∀ i ∉ S, w i = x₀ i) → (∀ a, g a w = 0) →
      (∀ i : Fin s, n ≤ i.val → ρ i w = 0) →
        A w = ∑ i, ρ i w • A (S.piecewise (y i) x₀) := by
  have hρy : ∀ i i', ρ i' (S.piecewise (y i) x₀) = if i = i' then 1 else 0 := fun i i' => by
    rw [← hy i i']
    exact (hρ i').1 _ _ fun j hj => piecewise_eq_of_mem _ _ _ hj
  intro n
  induction n with
  | zero =>
    intro w hw hgw hρw
    have hδw : ∀ l, δ l w = 0 := fun l => (hδ l w x₀ hw).trans (hδx l)
    rw [hZ w (fun i => hρw i (Nat.zero_le _)) hgw hδw]
    have h' : ∀ i, ρ i w = 0 := fun i => hρw i (Nat.zero_le _)
    simp [h']
  | succ n ih =>
    intro w hw hgw hρw
    by_cases hns : s ≤ n
    · exact ih w hw hgw fun i hi => absurd (i.2.trans_le hns) (by omega)
    push Not at hns
    set i₀ : Fin s := ⟨n, hns⟩ with hi₀
    by_cases h0 : ρ i₀ w = 0
    · refine ih w hw hgw fun i hi => ?_
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact hρw i h
      · have : i = i₀ := Fin.ext h.symm
        rw [this]
        exact h0
    let F : ({i : Fin s // i₀ < i} ⊕ α) → (ι → V) → K :=
      Sum.elim (fun i => ρ i.1) fun a w => g a (S.piecewise w x₀)
    have hF : ∀ k, ∃ J ⊆ S, IsMultilinear K J (F k) := by
      intro k
      rcases k with i | a
      · exact ⟨S, subset_rfl, hρ i.1⟩
      · obtain ⟨J, hJ, -⟩ := hg a
        exact ⟨J ∩ S, inter_subset_right, hJ.piecewise_slice x₀⟩
    have hcardκ : Fintype.card ({i : Fin s // i₀ < i} ⊕ α) ≤ s + Fintype.card α := by
      have h1 : Fintype.card {i : Fin s // i₀ < i} ≤ s := by
        simpa using Fintype.card_subtype_le (fun i : Fin s => i₀ < i)
      simp only [Fintype.card_sum]
      omega
    have hUF : ∀ μ : ({i : Fin s // i₀ < i} ⊕ α) → K,
        ‖𝔼 x, addCharacter K (ρ i₀ x - ∑ k, μ k * part S (F k) x)‖ *
        ((Fintype.card K ^ regularityExponent S.card
          (Fintype.card ({i : Fin s // i₀ < i} ⊕ α)) : ℕ) : ℝ) ≤ 1 := by
      intro μ
      have h1 := hU i₀ (fun i => μ (Sum.inl i)) (fun a => μ (Sum.inr a))
      have h2 : ∀ x, ∑ k, μ k * part S (F k) x = ∑ i, μ (Sum.inl i) * ρ i.1 x +
          ∑ a, μ (Sum.inr a) * part S (g a) x := fun x => by
        rw [Fintype.sum_sum_type]
        congr 1
        · refine sum_congr rfl fun i _ => ?_
          simp only [F, Sum.elim_inl]
          rw [part_self_of_isMultilinear (hρ i.1)]
        · refine sum_congr rfl fun a _ => ?_
          obtain ⟨J, hJ, hJS⟩ := hg a
          simp only [F, Sum.elim_inr]
          rw [part_piecewise_slice hJ hJS]
      simp only [h2]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h1
      have hq : 1 ≤ Fintype.card K := Fintype.card_pos
      exact_mod_cast Nat.pow_le_pow_right hq (regularityExponent_mono hcardκ)
    have hconn := isConnectedSet_of_uniform_fintype (hρ i₀) hF hUF x₀
    set R := {x | (∀ i ∉ S, x i = x₀ i) ∧ (∀ k, F k x = 0) ∧ ρ i₀ x ≠ 0} with hR
    have hmemR : ∀ v, v ∈ R ↔ (∀ i ∉ S, v i = x₀ i) ∧ (∀ a, g a v = 0) ∧
        (∀ i : Fin s, n < i.val → ρ i v = 0) ∧ ρ i₀ v ≠ 0 := by
      intro v
      simp only [hR, Set.mem_ofPred_eq, Sum.forall, F, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨hv1, ⟨hv2, hv3⟩, hv4⟩
        rw [piecewise_eq_of_slice hv1] at hv3
        exact ⟨hv1, hv3, fun i hi => hv2 ⟨i, hi⟩, hv4⟩
      · rintro ⟨hv1, hv3, hv2, hv4⟩
        rw [piecewise_eq_of_slice hv1]
        exact ⟨hv1, ⟨fun i => hv2 i.1 i.2, hv3⟩, hv4⟩
    have hŷ : S.piecewise (y i₀) x₀ ∈ R := by
      rw [hmemR]
      refine ⟨fun i hi => piecewise_eq_of_notMem _ _ _ hi, fun a => hVx a i₀,
        fun i hi => ?_, ?_⟩
      · rw [hρy, ite_eq_right_iff]
        intro h
        rw [← h] at hi
        exact absurd hi (lt_irrefl _)
      · rw [hρy]
        simp
    have hIdŷ : A (S.piecewise (y i₀) x₀) = ∑ i, ρ i (S.piecewise (y i₀) x₀) •
        A (S.piecewise (y i) x₀) := by
      simp only [hρy, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
    have hwR : w ∈ R := by
      rw [hmemR]
      exact ⟨hw, hgw, fun i hi => hρw i hi, h0⟩
    have hchain := hconn _ hŷ w hwR
    clear hwR h0 hρw hgw hw
    induction hchain with
    | refl => exact hIdŷ
    | @tail b c _ hbc hb =>
      obtain ⟨hbR, hcR, c₀, hc₀⟩ := hbc
      have hb' := (hmemR b).1 hbR
      have hc' := (hmemR c).1 hcR
      by_cases hc₀S : c₀ ∉ S
      · have hbc : b = c := funext fun j => by
          by_cases hj : j = c₀
          · rw [hj, hb'.1 c₀ hc₀S, hc'.1 c₀ hc₀S]
          · exact hc₀ j hj
        rw [← hbc]
        exact hb
      push Not at hc₀S
      set σ := ρ i₀ c / ρ i₀ b with hσ
      set u := update b c₀ (σ • b c₀) with hu
      set δ' := update c c₀ (c c₀ - σ • b c₀) with hδ'
      have hub : u = update c c₀ (σ • b c₀) := by
        funext j
        by_cases hj : j = c₀
        · rw [hj, hu, update_self, update_self]
        · rw [hu, update_of_ne hj, update_of_ne hj]
          exact hc₀ j hj
      have hscale : ∀ {J : Finset ι} {f : (ι → V) → K}, IsMultilinear K J f → c₀ ∈ J →
          f u = σ • f b := fun hf hcJ => hf.apply_update_smul_self hcJ b σ
      have hscaleA : A u = σ • A b := hA.apply_update_smul_self (hSI hc₀S) b σ
      have hsplit : ∀ {J : Finset ι} {f : (ι → V) → K}, IsMultilinear K J f → c₀ ∈ J →
          f c = f u + f δ' := fun hf hcJ => by
        rw [hf.apply_eq_add_update hcJ c (σ • b c₀), ← hub]
      have hsplitA : A c = A u + A δ' := by
        rw [hA.apply_eq_add_update (hSI hc₀S) c (σ • b c₀), ← hub]
      have hδ'mem : ∀ i ∉ S, δ' i = x₀ i := fun i hi => by
        rw [hδ', update_of_ne (fun h => hi (by rw [h]; exact hc₀S))]
        exact hc'.1 i hi
      have hρb : ρ i₀ b ≠ 0 := hb'.2.2.2
      have hzero_of : ∀ {J : Finset ι} {f : (ι → V) → K}, IsMultilinear K J f → f b = 0 →
          f c = 0 → f δ' = 0 := by
        intro J f hf hfb hfc
        by_cases hcJ : c₀ ∈ J
        · have h1 := hsplit hf hcJ
          rw [hscale hf hcJ, hfb, smul_zero, zero_add, hfc] at h1
          exact h1.symm
        · rw [hδ', hf.1.update_of_notMem hcJ]
          exact hfc
      have hIdδ : A δ' = ∑ i, ρ i δ' • A (S.piecewise (y i) x₀) := by
        refine ih δ' hδ'mem (fun a => ?_) fun i hi => ?_
        · obtain ⟨J, hJ, -⟩ := hg a
          exact hzero_of hJ (hb'.2.1 a) (hc'.2.1 a)
        · rcases Nat.lt_or_eq_of_le hi with h | h
          · exact hzero_of (hρ i) (hb'.2.2.1 i h) (hc'.2.2.1 i h)
          · have hii : i = i₀ := Fin.ext h.symm
            rw [hii]
            have h1 := hsplit (hρ i₀) hc₀S
            rw [hscale (hρ i₀) hc₀S, hσ, smul_eq_mul, div_mul_cancel₀ _ hρb] at h1
            linear_combination -h1
      have hIdu : A u = ∑ i, ρ i u • A (S.piecewise (y i) x₀) := by
        rw [hscaleA, hb, smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [hscale (hρ i) hc₀S, smul_smul, smul_eq_mul]
      rw [hsplitA, hIdu, hIdδ, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hsplit (hρ i) hc₀S, add_smul]

end

end B0105
