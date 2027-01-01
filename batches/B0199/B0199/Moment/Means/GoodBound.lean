module

public import B0199.Moment.Means.SumConditions
public import B0199.Moment.Means.PhaseLimit
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

theorem norm_finsum_le_ncard {α : Type} {s : Set α} (hs : s.Finite) (f : α → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ᶠ i ∈ s, f i‖ ≤ s.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Set.ncard_eq_toFinset_card s hs]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ hs.toFinset, ‖f i‖ ≤ ∑ _i ∈ hs.toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => hf i (hs.mem_toFinset.mp hi)
    _ = hs.toFinset.card := by simp

variable {D : Datum}

theorem ncard_liftFibre_le (hFM : Main.FirstMomentBoundsP) (d : LowDatum D) (R j : ℕ) (H : ℝ)
    (χ : charSample D.p D.L (enlargedSet D) H) :
    (({i | i ∈ liftSet d R j H ∧ i.1 = χ} : Set (liftCarrier d H)).ncard : ℝ) ≤ (R : ℝ) ^ 2 := by
  have he : ({i | i ∈ liftSet d R j H ∧ i.1 = χ} : Set (liftCarrier d H)) =
      Sigma.mk χ '' {c | (⟨χ, c⟩ : liftCarrier d H) ∈ liftSet d R j H} := by
    ext ⟨χ', c⟩
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨c, h, rfl⟩
    · rintro ⟨c', h, he⟩
      cases he
      exact ⟨h, rfl⟩
  rw [he, Set.ncard_image_of_injective _ sigma_mk_injective]
  exact (hFM.1 D d).2.2.2.2 R j H χ

theorem ncard_liftSet_sdiff_le (hFM : Main.FirstMomentBoundsP) (d : LowDatum D) (R j : ℕ)
    (H : ℝ) (G : Set (PChar D.p D.F D.L))
    (hfin : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ G}.Finite) :
    ((liftSet d R j H \ {i | i.1.1 ∈ G}).ncard : ℝ) ≤
      (R : ℝ) ^ 2 * ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ G}.ncard : ℝ) := by
  classical
  have hs : (liftSet d R j H \ {i | i.1.1 ∈ G}).Finite :=
    ((hFM.1 D d).1 R j H).subset Set.sdiff_subset
  set t := hs.toFinset
  have hcard := Finset.card_le_mul_card_image t (R ^ 2)
    (f := fun i : liftCarrier d H => i.1.1) (fun b _ => by
      have hsub : (↑(t.filter fun a => a.1.1 = b) : Set (liftCarrier d H)) ⊆
          (⋃ χ : charSample D.p D.L (enlargedSet D) H,
            ⋃ (_ : χ.1 = b), {i | i ∈ liftSet d R j H ∧ i.1 = χ}) := by
        intro i hi
        rw [Finset.coe_filter] at hi
        obtain ⟨hit, hib⟩ := hi
        have hi' := hs.mem_toFinset.mp hit
        exact Set.mem_iUnion.mpr ⟨i.1, Set.mem_iUnion.mpr ⟨hib, hi'.1, rfl⟩⟩
      by_cases hb : ∃ χ : charSample D.p D.L (enlargedSet D) H, χ.1 = b
      · obtain ⟨χ, hχ⟩ := hb
        have hU : (⋃ χ' : charSample D.p D.L (enlargedSet D) H,
            ⋃ (_ : χ'.1 = b), {i | i ∈ liftSet d R j H ∧ i.1 = χ'}) =
            {i | i ∈ liftSet d R j H ∧ i.1 = χ} := by
          ext i
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
          constructor
          · rintro ⟨χ', hχ', hi, rfl⟩
            exact ⟨hi, Subtype.ext (hχ'.trans hχ.symm)⟩
          · rintro ⟨hi, rfl⟩
            exact ⟨_, hχ, hi, rfl⟩
        rw [hU] at hsub
        have hfin' : ({i | i ∈ liftSet d R j H ∧ i.1 = χ} : Set (liftCarrier d H)).Finite :=
          ((hFM.1 D d).1 R j H).subset fun i hi => hi.1
        have h1 := Set.ncard_le_ncard hsub hfin'
        rw [Set.ncard_coe_finset] at h1
        have h2 := ncard_liftFibre_le hFM d R j H χ
        have h3 : ((t.filter fun a => a.1.1 = b).card : ℝ) ≤ (R : ℝ) ^ 2 :=
          le_trans (by exact_mod_cast h1) h2
        exact_mod_cast h3
      · push Not at hb
        have hU : (⋃ χ' : charSample D.p D.L (enlargedSet D) H,
            ⋃ (_ : χ'.1 = b), {i | i ∈ liftSet d R j H ∧ i.1 = χ'}) = ∅ := by
          ext i
          simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
          exact fun χ' hχ' => absurd hχ' (hb χ')
        rw [hU, Set.subset_empty_iff, Finset.coe_eq_empty] at hsub
        rw [hsub]
        exact Nat.zero_le _)
  have himg : (↑(t.image fun i : liftCarrier d H => i.1.1) : Set (PChar D.p D.F D.L)) ⊆
      {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ G} := by
    intro χ hχ
    rw [Finset.coe_image] at hχ
    obtain ⟨i, hi, rfl⟩ := hχ
    have hi' := hs.mem_toFinset.mp hi
    exact ⟨i.1.2, hi'.2⟩
  have h4 := Set.ncard_le_ncard himg hfin
  rw [Set.ncard_coe_finset] at h4
  rw [Set.ncard_eq_toFinset_card _ hs]
  have h5 : (t.card : ℝ) ≤ (R ^ 2 : ℕ) * ((t.image fun i : liftCarrier d H => i.1.1).card : ℝ) := by
    exact_mod_cast hcard
  calc (t.card : ℝ) ≤ (R ^ 2 : ℕ) * ((t.image fun i : liftCarrier d H => i.1.1).card : ℝ) := h5
    _ ≤ (R : ℝ) ^ 2 *
        ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ G}.ncard : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h4) (by positivity)

theorem sc_pos (H : ℝ) (hH : 1 < H) : 0 < sc D H := by
  unfold sc scale
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hH) _)

theorem charSample_finite (hCF : Arith.CharacterFibres) (hES : Arith.EnlargedSetSpec)
    (D : Datum) (H : ℝ) : (charSample D.p D.L (enlargedSet D) H).Finite := by
  obtain ⟨_, _, _, hfin, _⟩ := hCF D.p D.F D.L (enlargedSet D) (hES D).2.1
  exact hfin H

theorem tendsto_of_good (hFM : Main.FirstMomentBoundsP) (hCF : Arith.CharacterFibres)
    (hES : Arith.EnlargedSetSpec) (d : LowDatum D) (R j m : ℕ) (hm : 3 ≤ m)
    (Φ : ∀ H, liftCarrier d H → ℂ) (hΦ : ∀ H i, ‖Φ H i‖ ≤ 1)
    (hgood : Tendsto (fun H => ‖∑ᶠ i ∈ liftSet d R j H ∩ {i | i.1.1 ∈ Good D m H}, Φ H i‖ /
      sc D H) atTop (𝓝 0)) :
    Tendsto (fun H => ‖∑ᶠ i ∈ liftSet d R j H, Φ H i‖ / sc D H) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := ((hFM.2 D).1 m hm).2 1
  have hbad : Tendsto (fun H : ℝ => (R : ℝ) ^ 2 * C * (Real.log (Real.log H))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp tendsto_loglog).const_mul ((R : ℝ) ^ 2 * C)
    rwa [mul_zero] at this
  have hsum := hgood.add hbad
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_gt_atTop 1] with H hH
    exact div_nonneg (norm_nonneg _) (sc_pos H hH).le
  · filter_upwards [hC, tendsto_loglog.eventually_gt_atTop 0, eventually_gt_atTop 1]
      with H hCH hb hH
    have hsc := sc_pos (D := D) H hH
    have hfin := ((hFM.1 D d).1 R j H)
    rw [← finsum_mem_inter_add_sdiff {i | i.1.1 ∈ Good D m H} hfin]
    have hbadset : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.Finite :=
      (charSample_finite hCF hES D H).subset fun χ hχ => hχ.1
    have h1 := norm_finsum_le_ncard
      (s := liftSet d R j H \ {i | i.1.1 ∈ Good D m H}) (hfin.subset Set.sdiff_subset) (Φ H)
      fun i _ => hΦ H i
    have h2 := ncard_liftSet_sdiff_le hFM d R j H (Good D m H) hbadset
    rw [pow_one] at hCH
    have h3 : ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) ≤
        C * sc D H / Real.log (Real.log H) := (le_div_iff₀ hb).mpr hCH
    have h4 : ‖∑ᶠ i ∈ liftSet d R j H \ {i | i.1.1 ∈ Good D m H}, Φ H i‖ / sc D H ≤
        (R : ℝ) ^ 2 * C * (Real.log (Real.log H))⁻¹ := by
      rw [div_le_iff₀ hsc]
      calc ‖∑ᶠ i ∈ liftSet d R j H \ {i | i.1.1 ∈ Good D m H}, Φ H i‖
          ≤ (R : ℝ) ^ 2 * (C * sc D H / Real.log (Real.log H)) :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
        _ = (R : ℝ) ^ 2 * C * (Real.log (Real.log H))⁻¹ * sc D H := by
            rw [div_eq_mul_inv]; ring
    calc ‖(∑ᶠ i ∈ liftSet d R j H ∩ {i | i.1.1 ∈ Good D m H}, Φ H i) +
          ∑ᶠ i ∈ liftSet d R j H \ {i | i.1.1 ∈ Good D m H}, Φ H i‖ / sc D H
        ≤ (‖∑ᶠ i ∈ liftSet d R j H ∩ {i | i.1.1 ∈ Good D m H}, Φ H i‖ +
          ‖∑ᶠ i ∈ liftSet d R j H \ {i | i.1.1 ∈ Good D m H}, Φ H i‖) / sc D H :=
          div_le_div_of_nonneg_right (norm_add_le _ _) hsc.le
      _ = _ := add_div _ _ _
      _ ≤ _ := add_le_add le_rfl h4

end B0199.Moment.Means
