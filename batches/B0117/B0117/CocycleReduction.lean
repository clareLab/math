module

public import B0117.TwoBlockLabelling
public import B0117.InnerSymmetrisation

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

omit [AddCommGroup V] [Module K V] in
theorem sum_labelEval_comp_of {Λ : Type} [Fintype Λ] {g : Λ → Form K V}
    (hg : ∀ x, IsSymmetricOn univ (g x).2) (A : Labelling Λ d → K) (σ : Equiv.Perm (Fin d))
    (hA : ∀ L, A (L.permLabel σ) = A L) (h : Fin d → V) :
    ∑ L, A L * labelEval g L (h ∘ σ) = ∑ L, A L * labelEval g L h := by
  let e : Labelling Λ d ≃ Labelling Λ d :=
    ⟨fun L => L.permLabel σ, fun L => L.permLabel σ.symm, fun L => permLabel_symm σ L,
      fun L => by have := permLabel_symm σ.symm L; rwa [Equiv.symm_symm] at this⟩
  refine Fintype.sum_equiv e _ _ fun L => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [hA, labelEval_permLabel hg]

theorem decompOn_sum_labelEval {Λ : Type} [Fintype Λ] {g : Λ → Form K V}
    (hg : ∀ x, IsMultilinearOn univ (g x).2) (A : Labelling Λ d → K)
    (hA : ∀ L, (¬IsPartition univ L.supp ∨ L.supp.card < 2) → A L = 0) :
    DecompOn Set.univ univ (fun h => ∑ L, A L * labelEval g L h)
      ((Fintype.card Λ + 1) ^ (2 ^ d)) := by
  have hone : ∀ L : Labelling Λ d,
      DecompOn Set.univ univ (fun h => A L * labelEval g L h) 1 := by
    intro L
    by_cases hL : IsPartition univ L.supp ∧ 2 ≤ L.supp.card
    · let t : Term K V d := ⟨L.supp, fun B => fun h => (L B).elim 1 fun x => blockEval (g x).2 B h,
        A L⟩
      refine (decompOn_single (r := t) ⟨hL.1, fun B hB => ?_⟩ hL.2).congr fun h _ => ?_
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
        simp only [t, hx, Option.elim]
        exact blockEval_isMultilinearOn (hg x) B
      · simp only [t, Term.eval]
        rw [labelEval_eq]
    · have h0 : A L = 0 := hA L (by
        rw [not_and_or, not_le] at hL
        exact hL)
      exact (DecompOn.zero.mono (Nat.zero_le 1)).congr fun h _ => by rw [h0, zero_mul]
  have := DecompOn.sum (W := Set.univ) (B := univ) (N := 1) (univ : Finset (Labelling Λ d))
    (F := fun L h => A L * labelEval g L h) fun L _ => hone L
  refine this.mono ?_
  rw [card_univ, mul_one, Fintype.card_fun, Fintype.card_option, Fintype.card_finset,
    Fintype.card_fin]

theorem isMultilinearOn_twoBlockSum {m : ℕ} (σ : (Fin (m + 1) → V) →ₘₗ[K] K)
    (i j : Fin (2 * m + 2)) : IsMultilinearOn univ (twoBlockSum σ i j) := by
  refine (IsMultilinearOn.sum ((univ.powersetCard (m + 1)).filter fun J => i ∈ J ∧ j ∉ J)
    fun J hJ => ?_).congr fun h => rfl
  have hJ' : J.card = m + 1 := (mem_powersetCard.1 (mem_filter.1 hJ).1).2
  exact (twoBlockTerm_isValid σ hJ').1.isMultilinearOn.congr fun h => twoBlockTerm_eval σ hJ' h

theorem weight_of_isBalancedLabelling {m : ℕ} {Λ : Type} {L : Labelling Λ (2 * m + 2)}
    (hL : IsBalancedLabelling L) : weight L.supp = 2 * (2 * m + 3) ^ (m + 1) := by
  obtain ⟨J, hsupp, -, hcard⟩ := hL
  have h1 := card_add_card_compl J
  rw [Fintype.card_fin] at h1
  have hJ : J.card = m + 1 := by omega
  have hne : J ≠ Jᶜ := by
    intro h
    obtain ⟨i, hi⟩ : J.Nonempty := card_pos.1 (by omega)
    have := hi
    rw [h] at this
    exact mem_compl.1 this hi
  rw [hsupp]
  unfold weight
  rw [sum_pair hne, card_compl_half hJ, hJ]
  ring

theorem polyBounded_reduction_steps (d : ℕ) :
    PolyBounded (fun x => x + x * 2 ^ d * ((Nat.factorial d + 2) * 2 ^ (2 ^ d) *
      (3 * x + 1) ^ d * (3 * x))) ∧
    PolyBounded (fun x => ((d + 1) * (x * 2 ^ d) + 1) ^ (2 ^ d) + (d + 1) * (x * 2 ^ d)) := by
  have hx := PolyBounded.id
  refine ⟨hx.add ((hx.mul (PolyBounded.const (2 ^ d))).mul ((((PolyBounded.const
    ((Nat.factorial d + 2) * 2 ^ (2 ^ d))).mul ((((PolyBounded.const 3).mul hx).add
      (PolyBounded.const 1)).pow d))).mul ((PolyBounded.const 3).mul hx))), ?_⟩
  have hl := (PolyBounded.const (d + 1)).mul (hx.mul (PolyBounded.const (2 ^ d)))
  exact ((hl.add (PolyBounded.const 1)).pow (2 ^ d)).add hl

theorem cocycle_reduction {m : ℕ} {a b c : Fin (2 * m + 2)} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∀ j : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [CharP K 2] [AddCommGroup V]
      [Module K V] (T : (Fin (2 * m + 2) → V) → K), IsMultilinearOn univ T →
      IsCocycleForm a b c T → ∀ {ι : Type} [Fintype ι] (t : ι → Term K V (2 * m + 2)),
      IsExpansion Set.univ T j t →
      ∃ B : (Fin (2 * m + 2) → V) → K, IsMultilinearOn univ B ∧
        (∀ u : Equiv.Perm (Fin (2 * m + 2)), u a = a → ∀ h, B (h ∘ u) = B h) ∧
        DecompOn Set.univ univ B (polyBound C (Fintype.card ι)) ∧
        ∃ (ν : Type) (_ : Fintype ν) (w : ν → (Fin (m + 1) → V) →ₘₗ[K] K) (e : ν → K),
          Fintype.card ν ≤ polyBound C (Fintype.card ι) ∧
          (∀ i (π : Equiv.Perm (Fin (m + 1))) h, w i (h ∘ π) = w i h) ∧
          (j < 2 * (2 * m + 3) ^ (m + 1) → ∀ i, e i = 0) ∧
          ∀ h, T h = B h - B (h ∘ Equiv.swap a b) + ∑ i, e i * twoBlockSum (w i) a b h := by
  intro j
  induction j with
  | zero =>
    refine ⟨1, fun K V _ _ _ _ T _ _ ι _ t ht => ⟨fun _ => 0, IsMultilinearOn.zero,
      fun _ _ _ => rfl, DecompOn.zero.mono (Nat.zero_le _), Empty, inferInstance, Empty.elim,
      Empty.elim, by simp, fun i => i.elim, fun _ i => i.elim, fun h => ?_⟩⟩
    have hempty : IsEmpty ι := ⟨fun k => by
      have h1 := (ht.1 k).2.2
      have h2 := (ht.1 k).2.1
      obtain ⟨B, hB⟩ : (t k).P.Nonempty := card_pos.1 (by omega)
      have : 1 ≤ weight (t k).P := by
        unfold weight
        exact le_trans (Nat.one_le_pow _ _ (by omega))
          (Finset.single_le_sum (f := fun B : Finset (Fin (2 * m + 2)) =>
            (2 * m + 2 + 1) ^ B.card) (fun _ _ => Nat.zero_le _) hB)
      omega⟩
    rw [ht.2 h fun _ => Set.mem_univ _, Finset.univ_eq_empty, Finset.sum_empty]
    simp
  | succ j ih =>
    obtain ⟨C₁, h₁⟩ := inner_symmetrisation hab hac hbc (2 * m + 1) (by omega)
    obtain ⟨C₂, h₂⟩ := ih
    obtain ⟨⟨Cg1, hg1⟩, ⟨Cg2, hg2⟩⟩ := polyBounded_reduction_steps (2 * m + 2)
    set D₂ := Cg1 * (1 + C₁) ^ Cg1 + C₁ * Cg1
    set D₃ := C₂ * (1 + D₂) ^ C₂ + D₂ * C₂
    set D₄ := Cg2 * (1 + C₁) ^ Cg2 + C₁ * Cg2
    refine ⟨C₁ + D₄ + D₃, fun K V _ _ _ _ T hTm hT ι _ t ht => ?_⟩
    obtain ⟨B₁, hB₁m, hB₁i, hB₁d, κ₁, _, t₁, hκ₁, ht₁, hs₁⟩ := h₁ K V T hTm hT (j + 1) t ht
    have hT₁m : IsMultilinearOn univ fun h => T h - (B₁ h - B₁ (h ∘ Equiv.swap a b)) := by
      refine hTm.sub (hB₁m.sub ?_)
      have := hB₁m.comp_perm (Equiv.swap a b)
      rwa [map_univ_perm] at this
    have hT₁ : IsCocycleForm a b c fun h => T h - (B₁ h - B₁ (h ∘ Equiv.swap a b)) :=
      hT.sub (isCocycleForm_of_invariant hab hac hbc hB₁i)
    have hf : ∀ k, ∀ B ∈ (t₁ k).P, IsSymmetricOn B ((t₁ k).f B) := fun k B hB =>
      hs₁ B (by have := ((ht₁.1 k).1.part.nonempty B hB).card_pos; omega) k hB
    obtain ⟨Λ, _, g, A, E, κ₂, _, t₂, hΛ, hκ₂, hg, hAE0, hAinv, hE1, hE2, hE3, -, ht₂⟩ :=
      exists_cocycle_top_step hab hac hbc hT₁ j t₁ ht₁ hf
    obtain ⟨wE, cE, hwE, hcE0, hEsum⟩ := exists_twoBlockSum g hg hab E
      (fun L h => (hE1 L h).1) hE2 hE3
    let BA : (Fin (2 * m + 2) → V) → K := fun h => ∑ L, A L * labelEval g L h
    have hBAm : IsMultilinearOn univ BA :=
      sum_labelEval_isMultilinearOn (fun x => (hg x).1) A fun L hL => (hAE0 L (Or.inl hL)).1
    have hBAi : ∀ u : Equiv.Perm (Fin (2 * m + 2)), u a = a → ∀ h, BA (h ∘ u) = BA h :=
      fun u hu h => sum_labelEval_comp_of (fun x => (hg x).2) A u (fun L => hAinv u L hu) h
    let T₂ : (Fin (2 * m + 2) → V) → K := fun h => (T h - (B₁ h - B₁ (h ∘ Equiv.swap a b))) -
      (BA h - BA (h ∘ Equiv.swap a b)) - ∑ x, cE x * twoBlockSum (wE x) a b h
    have hT₂m : IsMultilinearOn univ T₂ := by
      refine (hT₁m.sub (hBAm.sub ?_)).sub (IsMultilinearOn.sum _ fun x _ =>
        (isMultilinearOn_twoBlockSum (wE x) a b).const_mul (cE x))
      have := hBAm.comp_perm (Equiv.swap a b)
      rwa [map_univ_perm] at this
    have hT₂ : IsCocycleForm a b c T₂ :=
      (hT₁.sub (isCocycleForm_of_invariant hab hac hbc hBAi)).sub (IsCocycleForm.sum _
        fun x _ => (isCocycleForm_twoBlockSum (hwE x) hab hac hbc).const_mul (cE x))
    have ht₂' : IsExpansion Set.univ T₂ j t₂ :=
      ⟨ht₂.1, fun h hh => by simp only [T₂]; rw [← hEsum h]; exact ht₂.2 h hh⟩
    obtain ⟨B₃, hB₃m, hB₃i, hB₃d, ν₃, _, w₃, e₃, hν₃, hw₃, he₃, hT₂eq⟩ :=
      h₂ K V T₂ hT₂m hT₂ t₂ ht₂'
    have hR₁ : Fintype.card κ₁ ≤ polyBound C₁ (Fintype.card ι) := hκ₁
    have hR₂ : Fintype.card κ₂ ≤ polyBound D₂ (Fintype.card ι) :=
      (hκ₂.trans (hg1 _)).trans (polyBound_comp hR₁)
    have hR₃ : polyBound C₂ (Fintype.card κ₂) ≤ polyBound D₃ (Fintype.card ι) :=
      polyBound_comp hR₂
    have hR₄ : ((Fintype.card Λ + 1) ^ (2 ^ (2 * m + 2)) + Fintype.card Λ) ≤
        polyBound D₄ (Fintype.card ι) := by
      refine le_trans ?_ ((hg2 _).trans (polyBound_comp hR₁))
      beta_reduce
      exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) hΛ
    refine ⟨fun h => B₁ h + BA h + B₃ h, (hB₁m.add hBAm).add hB₃m, fun u hu h => by
      show B₁ (h ∘ u) + BA (h ∘ u) + B₃ (h ∘ u) = B₁ h + BA h + B₃ h
      rw [hB₁i u hu, hBAi u hu, hB₃i u hu], ?_, Λ ⊕ ν₃, inferInstance, Sum.elim wE w₃,
      Sum.elim cE e₃, ?_, ?_, ?_, fun h => ?_⟩
    · have hBAd := decompOn_sum_labelEval (fun x => (hg x).1) A fun L hL => (hAE0 L hL).1
      refine ((hB₁d.add hBAd).add (hB₃d.mono le_rfl)).mono ?_
      have e1 := polyBound_add (polyBound_add (le_refl (polyBound C₁ (Fintype.card ι)))
        (show (Fintype.card Λ + 1) ^ (2 ^ (2 * m + 2)) ≤ polyBound D₄ (Fintype.card ι) by
          omega)) hR₃
      exact e1
    · rw [Fintype.card_sum]
      have e1 := polyBound_add (show Fintype.card Λ ≤ polyBound D₄ (Fintype.card ι) by omega)
        (hν₃.trans hR₃)
      exact e1.trans (polyBound_mono (by omega) le_rfl)
    · intro i π h
      rcases i with x | i
      · exact hwE x π h
      · exact hw₃ i π h
    · intro hj i
      have hE0 : ∀ L, E L = 0 := by
        intro L
        by_contra hL
        obtain ⟨hhalf, -, hw⟩ := hE1 L hL
        rw [weight_of_isBalancedLabelling hhalf] at hw
        omega
      rcases i with x | i
      · exact hcE0 hE0 x
      · exact he₃ (by omega) i
    · have := hT₂eq h
      simp only [T₂] at this
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      linear_combination this

end B0117
