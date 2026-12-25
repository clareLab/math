module

public import B0117.CocycleReduction
public import B0117.Obstruction

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling B0055.Statements

open scoped Classical

theorem cocycle_reduction_of_two_ne_zero {d : ℕ} {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∀ j : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V]
      [Module K V], (Odd d ∨ (2 : K) ≠ 0) → ∀ (T : (Fin d → V) → K), IsMultilinearOn univ T →
      IsCocycleForm a b c T → ∀ {ι : Type} [Fintype ι] (t : ι → Term K V d),
      IsExpansion Set.univ T j t →
      ∃ B : (Fin d → V) → K, IsMultilinearOn univ B ∧
        (∀ u : Equiv.Perm (Fin d), u a = a → ∀ h, B (h ∘ u) = B h) ∧
        DecompOn Set.univ univ B (polyBound C (Fintype.card ι)) ∧
        ∀ h, T h = B h - B (h ∘ Equiv.swap a b) := by
  intro j
  induction j with
  | zero =>
    refine ⟨1, fun K V _ _ _ _ T _ _ ι _ t ht => ⟨fun _ => 0, IsMultilinearOn.zero,
      fun _ _ _ => rfl, DecompOn.zero.mono (Nat.zero_le _), fun h => ?_⟩⟩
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
    obtain ⟨C₁, h₁⟩ := inner_symmetrisation hab hac hbc (d - 1) (by have := a.isLt; omega)
    obtain ⟨C₂, h₂⟩ := ih
    obtain ⟨⟨Cg1, hg1⟩, ⟨Cg2, hg2⟩⟩ := polyBounded_reduction_steps d
    set D₂ := Cg1 * (1 + C₁) ^ Cg1 + C₁ * Cg1
    set D₃ := C₂ * (1 + D₂) ^ C₂ + D₂ * C₂
    set D₄ := Cg2 * (1 + C₁) ^ Cg2 + C₁ * Cg2
    refine ⟨C₁ + D₄ + D₃, fun K V _ _ _ hK T hTm hT ι _ t ht => ?_⟩
    obtain ⟨B₁, hB₁m, hB₁i, hB₁d, κ₁, _, t₁, hκ₁, ht₁, hs₁⟩ := h₁ K V T hTm hT (j + 1) t ht
    have hT₁m : IsMultilinearOn univ fun h => T h - (B₁ h - B₁ (h ∘ Equiv.swap a b)) := by
      refine hTm.sub (hB₁m.sub ?_)
      have := hB₁m.comp_perm (Equiv.swap a b)
      rwa [map_univ_perm] at this
    have hT₁ : IsCocycleForm a b c fun h => T h - (B₁ h - B₁ (h ∘ Equiv.swap a b)) :=
      hT.sub (isCocycleForm_of_invariant hab hac hbc hB₁i)
    have hf : ∀ k, ∀ B ∈ (t₁ k).P, IsSymmetricOn B ((t₁ k).f B) := fun k B hB =>
      hs₁ B (by have := ((ht₁.1 k).1.part.nonempty B hB).card_pos; omega) k hB
    obtain ⟨Λ, _, g, A, E, κ₂, _, t₂, hΛ, hκ₂, hg, hAE0, hAinv, hE1, -, -, hE4, ht₂⟩ :=
      exists_cocycle_top_step hab hac hbc hT₁ j t₁ ht₁ hf
    have hE0 : ∀ L, E L = 0 := by
      rcases hK with hodd | hK
      · intro L
        by_contra hL
        obtain ⟨⟨J, -, -, hJ⟩, -, -⟩ := hE1 L hL
        have h1 := card_add_card_compl J
        rw [Fintype.card_fin] at h1
        obtain ⟨k, hk⟩ := hodd
        omega
      · exact hE4 hK
    let BA : (Fin d → V) → K := fun h => ∑ L, A L * labelEval g L h
    have hBAm : IsMultilinearOn univ BA :=
      sum_labelEval_isMultilinearOn (fun x => (hg x).1) A fun L hL => (hAE0 L (Or.inl hL)).1
    have hBAi : ∀ u : Equiv.Perm (Fin d), u a = a → ∀ h, BA (h ∘ u) = BA h :=
      fun u hu h => sum_labelEval_comp_of (fun x => (hg x).2) A u (fun L => hAinv u L hu) h
    let T₂ : (Fin d → V) → K := fun h => (T h - (B₁ h - B₁ (h ∘ Equiv.swap a b))) -
      (BA h - BA (h ∘ Equiv.swap a b))
    have hT₂m : IsMultilinearOn univ T₂ := by
      refine hT₁m.sub (hBAm.sub ?_)
      have := hBAm.comp_perm (Equiv.swap a b)
      rwa [map_univ_perm] at this
    have hT₂ : IsCocycleForm a b c T₂ :=
      hT₁.sub (isCocycleForm_of_invariant hab hac hbc hBAi)
    have ht₂' : IsExpansion Set.univ T₂ j t₂ := ⟨ht₂.1, fun h hh => by
      have e := ht₂.2 h hh
      simp only [hE0, zero_mul, Finset.sum_const_zero, sub_zero] at e
      exact e⟩
    obtain ⟨B₃, hB₃m, hB₃i, hB₃d, hT₂eq⟩ := h₂ K V hK T₂ hT₂m hT₂ t₂ ht₂'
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
    refine ⟨fun h => B₁ h + BA h + B₃ h, (hB₁m.add hBAm).add hB₃m, fun u hu h => by
      show B₁ (h ∘ u) + BA (h ∘ u) + B₃ (h ∘ u) = B₁ h + BA h + B₃ h
      rw [hB₁i u hu, hBAi u hu, hB₃i u hu], ?_, fun h => ?_⟩
    · have hBAd := decompOn_sum_labelEval (fun x => (hg x).1) A fun L hL => (hAE0 L hL).1
      refine ((hB₁d.add hBAd).add (hB₃d.mono le_rfl)).mono ?_
      exact polyBound_add (polyBound_add (le_refl (polyBound C₁ (Fintype.card ι)))
        (show (Fintype.card Λ + 1) ^ (2 ^ d) ≤ polyBound D₄ (Fintype.card ι) by omega)) hR₃
    · have := hT₂eq h
      simp only [T₂] at this
      beta_reduce
      linear_combination this

theorem exists_symmetric_of_swap {d : ℕ} {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
      (Odd d ∨ (2 : K) ≠ 0) → ∀ (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
      IsSymmetricOn (univ.erase a) ⇑α →
      PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
      ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn univ ⇑α' ∧
        PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  obtain ⟨C, hC⟩ := cocycle_reduction_of_two_ne_zero hab hac hbc (d * (d + 1) ^ d)
  refine ⟨C, fun K V _ _ _ hK α r hα hr => ?_⟩
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 := Fin.val_injective.ne hab
    omega
  have hαm : IsMultilinearOn univ ⇑α := isMultilinearOn_univ α
  have hαi : ∀ u : Equiv.Perm (Fin d), u a = a → ∀ h, α (h ∘ u) = α h := fun u hu h =>
    hα u (fun i hi => by
      have hia : i = a := by simpa using hi
      rw [hia, hu]) h
  have hTm : IsMultilinearOn univ fun h => α h - α (h ∘ Equiv.swap a b) := by
    refine hαm.sub ?_
    have := hαm.comp_perm (Equiv.swap a b)
    rwa [map_univ_perm] at this
  have hT := isCocycleForm_of_invariant hab hac hbc hαi
  obtain ⟨ι, _, t, hc, ht, hTe⟩ := decompOn_of_partitionRankLE hr Set.univ
  have hexp : IsExpansion Set.univ (fun h => α h - α (h ∘ Equiv.swap a b)) (d * (d + 1) ^ d) t :=
    ⟨fun k => ⟨(ht k).1, (ht k).2, weight_le (ht k).1.part⟩, hTe⟩
  obtain ⟨B, hBm, hBi, hBd, hTB⟩ := hC K V hK _ hTm hT t hexp
  have hSm : IsMultilinearOn univ fun h => α h - B h := hαm.sub hBm
  have hsym : ∀ (π : Equiv.Perm (Fin d)) h, α (h ∘ π) - B (h ∘ π) = α h - B h := by
    refine invariant_of_swap (f := fun h => α h - B h) hab (fun u hu h => ?_) (fun h => ?_)
    · show α (h ∘ u) - B (h ∘ u) = α h - B h
      rw [hαi u hu, hBi u hu]
    · have e := hTB h
      beta_reduce at e
      show α (h ∘ Equiv.swap a b) - B (h ∘ Equiv.swap a b) = α h - B h
      linear_combination (-1 : K) * e
  refine ⟨hSm.toMultilinearMapUniv, fun π _ h => hsym π h, ?_⟩
  refine partitionRankLE_of_decompOn hd ((hBd.congr fun h _ => ?_).mono
    (polyBound_mono le_rfl hc))
  rw [IsMultilinearOn.toMultilinearMapUniv_apply]
  ring

theorem exists_third {d : ℕ} (hd : 3 ≤ d) (a b : Fin d) : ∃ c : Fin d, a ≠ c ∧ b ≠ c := by
  by_contra hne
  push Not at hne
  have key : ∀ i : ℕ, (hi : i < d) → i = a.val ∨ i = b.val := fun i hi => by
    by_cases h : a = ⟨i, hi⟩
    · left; simp [h]
    · right; simp [hne _ h]
  have := key 0 (by omega)
  have := key 1 (by omega)
  have := key 2 (by omega)
  omega

theorem exists_symmetric_univ {d : ℕ} (hd : 3 ≤ d) : ∃ C : ℕ, ∀ (K V : Type) [Field K]
    [AddCommGroup V] [Module K V] (a b : Fin d) (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), a ≠ b →
    (Odd d ∨ (2 : K) ≠ 0) → IsSymmetricOn (univ.erase a) ⇑α →
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn univ ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  have hpair : ∀ p : Fin d × Fin d, ∃ C : ℕ, p.1 ≠ p.2 → ∀ (K V : Type) [Field K]
      [AddCommGroup V] [Module K V], (Odd d ∨ (2 : K) ≠ 0) →
      ∀ (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), IsSymmetricOn (univ.erase p.1) ⇑α →
      PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap p.1 p.2)) r →
      ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn univ ⇑α' ∧
        PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun h => absurd hp h⟩
    obtain ⟨c, hac, hbc⟩ := exists_third hd p.1 p.2
    obtain ⟨C, hC⟩ := exists_symmetric_of_swap hp hac hbc
    exact ⟨C, fun _ => hC⟩
  choose Cp hCp using hpair
  refine ⟨∑ p, Cp p, fun K V _ _ _ a b α r hab hK hα hr => ?_⟩
  obtain ⟨α', hα's, hα'r⟩ := hCp (a, b) hab K V hK α r hα hr
  refine ⟨α', hα's, partitionRankLE_mono (by omega) hα'r ?_⟩
  exact polyBound_mono (single_le_sum (f := Cp) (fun _ _ => Nat.zero_le _) (mem_univ (a, b)))
    le_rfl

end B0117
