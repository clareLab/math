module

public import B0117.Basic
public import B0117.OrbitCorrection

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

theorem symmetrise_sets {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}
    (W : Set V) {T : (Fin d → V) → K} (N w s : ℕ) (F : Finset (Finset (Fin d)))
    (hF : ∀ I ∈ F, I.card = s) (hSP : ∀ I ∈ F, HasSliceProperty W I T N) :
    ∀ {ι : Type} [Fintype ι] (t : ι → Term K V d), IsExpansion W T w t →
      (∀ J : Finset (Fin d), s < J.card → HasSymmetricBlock t J) →
      ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
        Fintype.card κ + 1 + N ≤ (Fintype.card ι + 1 + N) ^ (3 ^ F.card) ∧
        IsExpansion W T w t' ∧
        (∀ J : Finset (Fin d), s < J.card → HasSymmetricBlock t' J) ∧
        ∀ J ∈ F, HasSymmetricBlock t' J := by
  induction F using Finset.induction_on with
  | empty =>
    intro ι _ t ht hs
    exact ⟨ι, inferInstance, t, by simp, ht, hs, by simp⟩
  | insert I F hIF ih =>
    intro ι _ t ht hs
    obtain ⟨κ, _, t₁, hc₁, ht₁, hs₁, hF₁⟩ :=
      ih (fun J hJ => hF J (mem_insert_of_mem hJ)) (fun J hJ => hSP J (mem_insert_of_mem hJ))
        t ht hs
    have hIs : I.card = s := hF I (mem_insert_self I F)
    have hbound : ∀ m : ℕ, m + 1 + N ≤ (Fintype.card κ + 1 + N) ^ 3 →
        m + 1 + N ≤ (Fintype.card ι + 1 + N) ^ (3 ^ (insert I F).card) := by
      intro m hm
      rw [card_insert_of_notMem hIF, pow_succ, pow_mul]
      exact hm.trans (Nat.pow_le_pow_left hc₁ 3)
    have hself : Fintype.card κ + 1 + N ≤ (Fintype.card κ + 1 + N) ^ 3 :=
      Nat.le_self_pow (by norm_num) _
    by_cases hI : I.Nonempty ∧ I ≠ univ
    · obtain ⟨κ₂, _, t₂, hc₂, ht₂, hsI, hpres⟩ := symmetrise_block_slice W N w hI.1
        (hSP I (mem_insert_self I F)) t₁ ht₁
        (fun J hJ => hs₁ J (by rw [← hIs]; exact card_lt_card hJ))
      refine ⟨κ₂, inferInstance, t₂, hbound _ hc₂, ht₂,
        fun J hJ => hpres J (by omega) (fun h => by rw [h] at hJ; omega) (hs₁ J hJ), ?_⟩
      intro J hJ
      rcases mem_insert.1 hJ with rfl | hJ
      · exact hsI
      · exact hpres J (by rw [hF J (mem_insert_of_mem hJ), hIs])
          (fun h => hIF (h ▸ hJ)) (hF₁ J hJ)
    · refine ⟨κ, inferInstance, t₁, hbound _ hself, ht₁, hs₁, ?_⟩
      intro J hJ
      rcases mem_insert.1 hJ with rfl | hJ
      · rcases not_and_or.1 hI with hI | hI
        · rw [not_nonempty_iff_eq_empty] at hI
          subst hI
          exact hasSymmetricBlock_empty t₁ fun a => (ht₁.1 a).1
        · rw [not_not] at hI
          subst hI
          exact hasSymmetricBlock_univ t₁ fun a => ⟨(ht₁.1 a).1, (ht₁.1 a).2.1⟩
      · exact hF₁ J hJ

theorem polyBounded_inner_step (d : ℕ) : PolyBounded fun x =>
    (x + 2 * 2 ^ d * x ^ 3 + 1 + 2 * (3 * x * x + x + 2 * 2 ^ d * x)) ^ (3 ^ (2 ^ d)) +
      2 ^ d * x := by
  have h1 := (((PolyBounded.id.add ((PolyBounded.const (2 * 2 ^ d)).mul
    (PolyBounded.id.pow 3))).add (PolyBounded.const 1)).add ((PolyBounded.const 2).mul
    ((((PolyBounded.const 3).mul PolyBounded.id).mul PolyBounded.id).add PolyBounded.id |>.add
      ((PolyBounded.const (2 * 2 ^ d)).mul PolyBounded.id)))).pow (3 ^ (2 ^ d))
  exact h1.add ((PolyBounded.const (2 ^ d)).mul PolyBounded.id)

theorem inner_symmetrisation {d : ℕ} {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∀ n : ℕ, n < d → ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V]
      [Module K V] (T : (Fin d → V) → K), IsMultilinearOn univ T → IsCocycleForm a b c T →
      ∀ (w : ℕ) {ι : Type} [Fintype ι] (t : ι → Term K V d), IsExpansion Set.univ T w t →
      ∃ B : (Fin d → V) → K, IsMultilinearOn univ B ∧
        (∀ u : Equiv.Perm (Fin d), u a = a → ∀ h, B (h ∘ u) = B h) ∧
        DecompOn Set.univ univ B (polyBound C (Fintype.card ι)) ∧
        ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
          Fintype.card κ ≤ polyBound C (Fintype.card ι) ∧
          IsExpansion Set.univ (fun h => T h - (B h - B (h ∘ Equiv.swap a b))) w t' ∧
          ∀ J : Finset (Fin d), d - n ≤ J.card → HasSymmetricBlock t' J := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨1, fun K V _ _ _ T _ _ w ι _ t ht => ⟨fun _ => 0, IsMultilinearOn.zero,
      fun _ _ _ => rfl, DecompOn.zero.mono (Nat.zero_le _), ι, inferInstance, t,
      le_polyBound_one _, ⟨ht.1, fun h hh => by simp [ht.2 h hh]⟩, fun J hJ => ?_⟩⟩
    have hJ' : J = univ := eq_univ_of_card J (by have := card_le_of_fin J; simp; omega)
    subst hJ'
    exact hasSymmetricBlock_univ t fun k => ⟨(ht.1 k).1, (ht.1 k).2.1⟩
  | succ n ih =>
    intro hn
    obtain ⟨C₁, h₁⟩ := ih (by omega)
    obtain ⟨Cf, hCf⟩ := polyBounded_inner_step d
    refine ⟨C₁ + (Cf * (1 + C₁) ^ Cf + C₁ * Cf), fun K V _ _ _ T hTm hT w ι _ t ht => ?_⟩
    obtain ⟨B₁, hB₁m, hB₁i, hB₁d, κ₁, _, t₁, hκ₁, ht₁, hs₁⟩ := h₁ K V T hTm hT w t ht
    set T₁ : (Fin d → V) → K := fun h => T h - (B₁ h - B₁ (h ∘ Equiv.swap a b)) with hT₁def
    have hT₁m : IsMultilinearOn univ T₁ := by
      refine hTm.sub (hB₁m.sub ?_)
      have := hB₁m.comp_perm (Equiv.swap a b)
      rwa [map_univ_perm] at this
    have hT₁ : IsCocycleForm a b c T₁ :=
      hT.sub (isCocycleForm_of_invariant hab hac hbc hB₁i)
    set s := d - n - 1 with hs
    have hsym₁ : ∀ J : Finset (Fin d), s < J.card → HasSymmetricBlock t₁ J :=
      fun J hJ => hs₁ J (by omega)
    obtain ⟨B₂, hB₂m, hB₂i, hB₂d, κ₂, _, t₂, hκ₂, ht₂, hs₂, hSP₂⟩ :=
      exists_orbit_correction hab hac hbc hT₁m hT₁ (s := s) (by omega) (by omega) ht₁ hsym₁
    set N₂ := 2 * (3 * Fintype.card κ₁ * Fintype.card κ₁ + Fintype.card κ₁ +
      2 * 2 ^ d * Fintype.card κ₁)
    let F := (univ : Finset (Finset (Fin d))).filter fun J => J.card = s
    obtain ⟨κ₃, _, t₃, hκ₃, ht₃, hs₃, hF₃⟩ := symmetrise_sets Set.univ N₂ w s F
      (fun I hI => (mem_filter.1 hI).2) (fun I hI => hSP₂ I (mem_filter.1 hI).2) t₂ ht₂ hs₂
    have hFc : F.card ≤ 2 ^ d := by
      have := card_le_univ F
      rwa [Fintype.card_finset, Fintype.card_fin] at this
    have hR₁ : Fintype.card κ₁ ≤ polyBound C₁ (Fintype.card ι) := hκ₁
    have hf : Fintype.card κ₃ + 2 ^ d * Fintype.card κ₁ ≤
        polyBound Cf (Fintype.card κ₁) := by
      refine le_trans ?_ (hCf (Fintype.card κ₁))
      have e1 : Fintype.card κ₃ ≤ (Fintype.card κ₂ + 1 + N₂) ^ (3 ^ F.card) := by omega
      have e2 : (Fintype.card κ₂ + 1 + N₂) ^ (3 ^ F.card) ≤
          (Fintype.card κ₁ + 2 * 2 ^ d * Fintype.card κ₁ ^ 3 + 1 + N₂) ^ (3 ^ (2 ^ d)) :=
        (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hFc))
      have e3 := e1.trans e2
      simp only [N₂] at e3
      beta_reduce
      exact Nat.add_le_add_right e3 _
    have hcomp := polyBound_comp (C₂ := Cf) hR₁
    refine ⟨fun h => B₁ h + B₂ h, hB₁m.add hB₂m, fun u hu h => by
        show B₁ (h ∘ u) + B₂ (h ∘ u) = B₁ h + B₂ h
        rw [hB₁i u hu, hB₂i u hu], ?_, κ₃, inferInstance, t₃, ?_,
      ⟨ht₃.1, fun h hh => by rw [← ht₃.2 h hh]; simp only [T₁]; ring⟩, fun J hJ => ?_⟩
    · have h2 : 2 ^ d * Fintype.card κ₁ ≤ polyBound (Cf * (1 + C₁) ^ Cf + C₁ * Cf)
          (Fintype.card ι) := by omega
      exact (hB₁d.add hB₂d).mono (polyBound_add (le_refl (polyBound C₁ (Fintype.card ι))) h2)
    · have h3 : Fintype.card κ₃ ≤ polyBound (Cf * (1 + C₁) ^ Cf + C₁ * Cf)
          (Fintype.card ι) := by omega
      exact h3.trans (polyBound_mono (by omega) le_rfl)
    · by_cases hJs : J.card = s
      · exact hF₃ J (mem_filter.2 ⟨mem_univ _, hJs⟩)
      · exact hs₃ J (by omega)

end B0117
