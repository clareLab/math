module

public import B0117.CocycleReduction
public import B0117.TwoBlockPrimitive
public import B0117.PartialCocycleStep

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem decompOn_sum_labelEvalSdiff (S : Finset (Fin d)) {Λ : Type} [Fintype Λ]
    {g : Λ → Form K V} (π : Λ → ℕ) (hg : ∀ x, IsMultilinearOn univ (g x).2)
    (A : Labelling Λ d → K) (hA : ∀ L, (¬IsPartition univ L.supp ∨ L.supp.card < 2) → A L = 0) :
    DecompOn Set.univ univ (fun h => ∑ L, A L * labelEvalSdiff S g π L h)
      ((Fintype.card Λ + 1) ^ (2 ^ d)) := by
  have hone : ∀ L : Labelling Λ d,
      DecompOn Set.univ univ (fun h => A L * labelEvalSdiff S g π L h) 1 := by
    intro L
    by_cases hL : IsPartition univ L.supp ∧ 2 ≤ L.supp.card
    · let t : Term K V d := ⟨L.supp, fun B => fun h =>
        (L B).elim 1 fun x => blockEvalSdiff S (π x) (g x).2 B h, A L⟩
      refine (decompOn_single (r := t) ⟨hL.1, fun B hB => ?_⟩ hL.2).congr fun h _ => ?_
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
        simp only [t, hx, Option.elim]
        exact blockEvalSdiff_isMultilinearOn S (π x) (hg x) B
      · simp only [t, Term.eval]
        rw [labelEvalSdiff_eq]
    · have h0 : A L = 0 := hA L (by
        rw [not_and_or, not_le] at hL
        exact hL)
      exact (DecompOn.zero.mono (Nat.zero_le 1)).congr fun h _ => by rw [h0, zero_mul]
  have := DecompOn.sum (W := Set.univ) (B := univ) (N := 1) (univ : Finset (Labelling Λ d))
    (F := fun L h => A L * labelEvalSdiff S g π L h) fun L _ => hone L
  refine this.mono ?_
  rw [card_univ, mul_one, Fintype.card_fun, Fintype.card_option, Fintype.card_finset,
    Fintype.card_fin]

theorem polyBounded_partial_reduction_step (d : ℕ) :
    PolyBounded (fun x => ((d + 1) * (d + 1) * (x * 2 ^ d) + 1) ^ (2 ^ d) +
      (d + 1) * (d + 1) * (x * 2 ^ d)) := by
  have hl := ((PolyBounded.const (d + 1)).mul (PolyBounded.const (d + 1))).mul
    (PolyBounded.id.mul (PolyBounded.const (2 ^ d)))
  exact ((hl.add (PolyBounded.const 1)).pow (2 ^ d)).add hl

theorem partial_cocycle_reduction {S : Finset (Fin d)}
    (hS : IsUpperSet (S : Set (Fin d))) {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) :
    ∀ j : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
      ((2 : K) ≠ 0 ∨ Sᶜ.Nonempty) → ∀ (T : (Fin d → V) → K), IsMultilinearOn univ T →
      IsPartialCocycleForm S a b c T → ∀ {ι : Type} [Fintype ι] (t : ι → Term K V d),
      IsExpansion Set.univ T j t → (∀ k J, J ∈ (t k).P → ¬S ⊆ J) →
      ∃ B : (Fin d → V) → K, IsMultilinearOn univ B ∧
        (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
          ∀ h, B (h ∘ u) = B h) ∧
        DecompOn Set.univ univ B (polyBound C (Fintype.card ι)) ∧
        ∀ h, T h = B h - B (h ∘ Equiv.swap a b) := by
  intro j
  induction j with
  | zero =>
    refine ⟨1, fun K V _ _ _ _ T _ _ ι _ t ht _ => ⟨fun _ => 0, IsMultilinearOn.zero,
      fun _ _ _ _ => rfl, DecompOn.zero.mono (Nat.zero_le _), fun h => ?_⟩⟩
    have hempty : IsEmpty ι := ⟨fun k => by
      have h1 := (ht.1 k).2.2
      have h2 := (ht.1 k).2.1
      obtain ⟨B, hB⟩ : (t k).P.Nonempty := card_pos.1 (by omega)
      have : 1 ≤ weight (t k).P := by
        unfold weight
        exact le_trans (Nat.one_le_pow _ _ (by omega))
          (Finset.single_le_sum (f := fun B : Finset (Fin d) =>
            (d + 1) ^ B.card) (fun _ _ => Nat.zero_le _) hB)
      omega⟩
    rw [ht.2 h fun _ => Set.mem_univ _, Finset.univ_eq_empty, Finset.sum_empty]
    simp
  | succ j ih =>
    obtain ⟨C₁, h₁⟩ := partial_inner_symmetrisation hab hac hbc haS hbS hcS d
    obtain ⟨C₂, h₂⟩ := ih
    obtain ⟨⟨Cg1, hg1⟩, -⟩ := polyBounded_reduction_steps d
    obtain ⟨Cg2, hg2⟩ := polyBounded_partial_reduction_step d
    set D₂ := Cg1 * (1 + C₁) ^ Cg1 + C₁ * Cg1
    set D₃ := C₂ * (1 + D₂) ^ C₂ + D₂ * C₂
    set D₄ := Cg2 * (1 + C₁) ^ Cg2 + C₁ * Cg2
    refine ⟨C₁ + D₄ + D₄ + D₃, fun K V _ _ _ hK T hTm hT ι _ t ht hno => ?_⟩
    obtain ⟨B₁, hB₁m, hB₁i, hB₁d, κ₁, _, t₁, hκ₁, ht₁, hno₁, hs₁⟩ :=
      h₁ K V T hTm hT (j + 1) t ht hno
    have hT₁m : IsMultilinearOn univ fun h => T h - (B₁ h - B₁ (h ∘ Equiv.swap a b)) := by
      refine hTm.sub (hB₁m.sub ?_)
      have := hB₁m.comp_perm (Equiv.swap a b)
      rwa [map_univ_perm] at this
    have hT₁ : IsPartialCocycleForm S a b c fun h => T h - (B₁ h - B₁ (h ∘ Equiv.swap a b)) :=
      hT.sub (isPartialCocycleForm_of_invariant hab hac hbc haS hbS hcS hB₁i)
    have hf : ∀ k, ∀ B ∈ (t₁ k).P, IsSymmetricOn (B ∩ S) ((t₁ k).f B) := fun k B hB =>
      hs₁ B (by omega) k hB
    obtain ⟨Λ, _, g, π, A, E, κ₂, _, t₂, hΛ, hκ₂, hg, hAE0, hAinv, hEh, hEinv, -, hE2, hE3,
      hE4, hno₂, ht₂⟩ :=
      exists_partial_cocycle_top_step hS hab hac hbc haS hbS hcS hT₁ j t₁ ht₁ hf hno₁
    obtain ⟨Y, hYm, hYi, hYd, hYE⟩ := exists_primitive_of_twoBlock hS hab hac hbc haS hbS hcS hg
      E hK hE4 (fun L hL => ⟨(hEh L hL).1, (hEh L hL).2.1⟩) hEinv hE2 hE3
    let BA : (Fin d → V) → K := fun h => ∑ L, A L * labelEvalSdiff S g π L h
    have hBAm : IsMultilinearOn univ BA :=
      sum_labelEvalSdiff_isMultilinearOn S π (fun x => (hg x).1) A
        fun L hL => (hAE0 L (Or.inl hL)).1
    have hBAi : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
        ∀ h, BA (h ∘ u) = BA h := fun u huS hua h =>
      sum_labelEvalSdiff_comp_perm hS (fun x => (hg x).2) A huS
        (fun L _ => hAinv u huS L hua) (fun L hL => (hAE0 L (Or.inl hL)).1) h
    let T₂ : (Fin d → V) → K := fun h => (T h - (B₁ h - B₁ (h ∘ Equiv.swap a b))) -
      (BA h - BA (h ∘ Equiv.swap a b)) - (Y h - Y (h ∘ Equiv.swap a b))
    have hT₂m : IsMultilinearOn univ T₂ := by
      have h1 := hBAm.comp_perm (Equiv.swap a b)
      have h2 := hYm.comp_perm (Equiv.swap a b)
      rw [map_univ_perm] at h1 h2
      exact (hT₁m.sub (hBAm.sub h1)).sub (hYm.sub h2)
    have hT₂ : IsPartialCocycleForm S a b c T₂ :=
      (hT₁.sub (isPartialCocycleForm_of_invariant hab hac hbc haS hbS hcS hBAi)).sub
        (isPartialCocycleForm_of_invariant hab hac hbc haS hbS hcS hYi)
    have ht₂' : IsExpansion Set.univ T₂ j t₂ := ⟨ht₂.1, fun h hh => by
      have e := ht₂.2 h hh
      beta_reduce at e
      rw [hYE h] at e
      exact e⟩
    obtain ⟨B₃, hB₃m, hB₃i, hB₃d, hT₂eq⟩ := h₂ K V hK T₂ hT₂m hT₂ t₂ ht₂' hno₂
    have hR₁ : Fintype.card κ₁ ≤ polyBound C₁ (Fintype.card ι) := hκ₁
    have hR₂ : Fintype.card κ₂ ≤ polyBound D₂ (Fintype.card ι) :=
      (hκ₂.trans (hg1 _)).trans (polyBound_comp hR₁)
    have hR₃ : polyBound C₂ (Fintype.card κ₂) ≤ polyBound D₃ (Fintype.card ι) :=
      polyBound_comp hR₂
    have hR₄ : ((Fintype.card Λ + 1) ^ (2 ^ d) + Fintype.card Λ) ≤
        polyBound D₄ (Fintype.card ι) := by
      refine le_trans ?_ ((hg2 _).trans (polyBound_comp hR₁))
      beta_reduce
      exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) hΛ
    have hR₅ : (Fintype.card Λ + 1) ^ (2 ^ d) ≤ polyBound D₄ (Fintype.card ι) := by omega
    refine ⟨fun h => B₁ h + BA h + Y h + B₃ h, ((hB₁m.add hBAm).add hYm).add hB₃m,
      fun u huS hu h => by
        show B₁ (h ∘ u) + BA (h ∘ u) + Y (h ∘ u) + B₃ (h ∘ u) = B₁ h + BA h + Y h + B₃ h
        rw [hB₁i u huS hu, hBAi u huS hu, hYi u huS hu, hB₃i u huS hu], ?_, fun h => ?_⟩
    · have hBAd := decompOn_sum_labelEvalSdiff S π (fun x => (hg x).1) A
        fun L hL => (hAE0 L hL).1
      refine (((hB₁d.add hBAd).add hYd).add (hB₃d.mono le_rfl)).mono ?_
      exact polyBound_add (polyBound_add (polyBound_add
        (le_refl (polyBound C₁ (Fintype.card ι))) hR₅) hR₅) hR₃
    · have := hT₂eq h
      simp only [T₂] at this
      beta_reduce
      linear_combination this

end B0117
