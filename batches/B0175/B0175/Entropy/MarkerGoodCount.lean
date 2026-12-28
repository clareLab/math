module

public import B0175.Entropy.MarkerHalfGood
public import B0175.Entropy.MarkerBadEvent

@[expose] public section

namespace B0175

open MeasureTheory

section GoodCount

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [Countable Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  (hL : ∀ i κ, L i κ ≤ M) (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
  (hYc : ∀ i κ, IsClosed (Y i κ : Set (L i κ → Fin d → ZMod p)))
  (hY : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ Y i κ, (fun l => y (l₀ * l)) ∈ Y i κ)
  (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] (j J : ℕ)
  (C : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p))
  (hCinv : ∀ i κ, ∀ l₀ : L i κ, ∀ y ∈ C i κ, (fun l => y (l₀ * l)) ∈ C i κ)
  (hCper : ∀ i κ, ∀ y ∈ C i κ, ∀ m : L i κ, (m : Γ) ∈ N → ∀ l, y (m * l) = y l)
  {W : Finset Γ} (hpat : ∀ i (κ : classesBelow (p := p) J),
    (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (C i κ : Set _) =
      (fun y : L i κ → Fin d → ZMod p => fun f : offsetSet (L i κ) W => y f) ''
        (Y i κ : Set _))

open Classical in
include hL hψ hY hCinv hCper hpat in
theorem card_le_two_mul_card_good [Fintype (MarkerRandomness M N j L C J)] (hJ : J ≤ j)
    {δ : ℝ} (hδ : 0 < δ)
    (hψN : ∀ m : M, (m : Γ) ∈ N → psiResidue (p := p) ψ j m = 0)
    (hsepB : ∀ a ∈ windowBlocks M W, ∀ b ∈ windowBlocks M W, a ≠ b → a.out⁻¹ * b.out ∉ M ⊔ N)
    (hsepL : ∀ i (κ : classesBelow (p := p) J), ∀ a ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)),
      ∀ b ∈ W.image (fun w : Γ => (w : Γ ⧸ L i κ)), a ≠ b → a.out⁻¹ * b.out ∉ L i κ ⊔ N)
    [Fintype (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p))]
    (herr : 4 * (W.card : ℝ) / ((p : ℝ) ^ 2) ^ J ≤ δ)
    (hlines : 16 * (Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 *
      (W.card : ℝ) ^ 2 ≤ δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) :
    (Fintype.card (MarkerRandomness M N j L C J) : ℝ) ≤
      2 * ((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        markerMicrostate ψ N j L C J e ∈
          measureMicrostates (markerMeasure ψ L Y hYc) N W δ).card : ℝ) := by
  set R := patternImage M j J L Y W
  set G := patternFunction (p := p) (W := W) (Λ := Λ) (d := d) ψ j J with hG
  have hidx : N.index = Fintype.card (Γ ⧸ N) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  set n : ℝ := (Fintype.card (Γ ⧸ N) : ℝ) with hn_def
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hE : 0 < (Fintype.card (MarkerRandomness M N j L C J) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let pat : Γ ⧸ N → MarkerRandomness M N j L C J → (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) :=
    fun v e w => markerMicrostate ψ N j L C J e ((w : Γ)⁻¹ • v)
  have hpat_eq : ∀ v e, pat v e =
      G (microData M N j L C J (W := W) v e + microOffset ψ N j J v) :=
    fun v e => funext fun w => markerMicrostate_inv_smul ψ N j L C J hψN e v w
  have hmemR : ∀ v e, microData M N j L C J (W := W) v e + microOffset ψ N j J v ∈ R := by
    intro v e
    have himg := image_microData_eq_patternImage (Y := Y) N j J C hCinv hCper hpat hsepB
      hsepL v
    have hoff : microOffset ψ N j J v ∈
        Finset.univ.image (microData M N j L C J (W := W) v) := by
      rw [himg]
      exact microOffset_mem_patternImage ψ hY N j J v
    obtain ⟨e₀, -, he₀⟩ := Finset.mem_image.mp hoff
    rw [show R = patternImage M j J L Y W from rfl, ← himg, ← he₀, ← map_add]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hfilt : ∀ v (S : Finset (PatternData p M j Λ d J W)) (P : _ → Prop) [DecidablePred P],
      (∀ x, x ∈ S ↔ x ∈ R ∧ P x) →
      (Finset.univ.filter fun e => P (microData M N j L C J (W := W) v e +
        microOffset ψ N j J v)) = Finset.univ.filter fun e =>
          microData M N j L C J (W := W) v e + microOffset ψ N j J v ∈ S := by
    intro v S P _ hS
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS]
    exact ⟨fun h => ⟨hmemR v e, h⟩, fun h => h.2⟩
  have hRpos : (0 : ℝ) < R.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmemR 1 0⟩)
  let m : (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) → ℝ :=
    fun π => ((R.filter fun x => G x = π).card : ℝ) / R.card
  have hcount : ∀ v (S : Finset (PatternData p M j Λ d J W)), S ⊆ R →
      ((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
        microData M N j L C J (W := W) v e +
        microOffset ψ N j J v ∈ S).card : ℝ) / Fintype.card (MarkerRandomness M N j L C J) =
          (S.card : ℝ) / R.card := by
    intro v S hS
    have h := card_filter_pattern_mul_card ψ hY N j J C hCinv hCper hpat hψN hsepB hsepL v
      S hS
    rw [div_eq_div_iff hE.ne' hRpos.ne']
    linarith [h]
  have hcnt : ∀ v π, ((Finset.univ.filter fun e => pat v e = π).card : ℝ) /
      Fintype.card (MarkerRandomness M N j L C J) = m π := by
    intro v π
    have e1 : (Finset.univ.filter fun e => pat v e = π) = Finset.univ.filter fun e =>
        microData M N j L C J (W := W) v e + microOffset ψ N j J v ∈
          R.filter fun x => G x = π := by
      simp only [hpat_eq]
      exact hfilt v _ (fun x => G x = π) fun x => by simp only [Finset.mem_filter]
    rw [e1, hcount v _ (Finset.filter_subset _ _)]
  have hind : ∀ π v v', (v, v') ∉ overlapPairs M N W →
      ((Finset.univ.filter fun e => pat v e = π ∧ pat v' e = π).card : ℝ) *
        Fintype.card (MarkerRandomness M N j L C J) =
        (Finset.univ.filter fun e => pat v e = π).card *
          (Finset.univ.filter fun e => pat v' e = π).card := by
    intro π v v' hD
    have e1 : (Finset.univ.filter fun e => pat v e = π ∧ pat v' e = π) =
        Finset.univ.filter fun e =>
          microData M N j L C J (W := W) v e + microOffset ψ N j J v ∈
            (R.filter fun x => G x = π) ∧
          microData M N j L C J (W := W) v' e + microOffset ψ N j J v' ∈
            (R.filter fun x => G x = π) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpat_eq]
      exact ⟨fun h => ⟨⟨hmemR v e, h.1⟩, ⟨hmemR v' e, h.2⟩⟩, fun h => ⟨h.1.2, h.2.2⟩⟩
    have e2 : ∀ u, (Finset.univ.filter fun e => pat u e = π) = Finset.univ.filter fun e =>
        microData M N j L C J (W := W) u e + microOffset ψ N j J u ∈
          R.filter fun x => G x = π := by
      intro u
      simp only [hpat_eq]
      exact hfilt u _ (fun x => G x = π) fun x => by simp only [Finset.mem_filter]
    rw [e1, e2 v, e2 v']
    exact card_filter_pattern_pair_mul_card ψ hL hY N j J C hCinv hCper hpat hψN hsepB hsepL
      hD _ _
  have hsq : ∀ π, ∑ e : MarkerRandomness M N j L C J,
      (((Finset.univ.filter fun v => pat v e = π).card : ℝ) -
      n * m π) ^ 2 ≤ Fintype.card (MarkerRandomness M N j L C J) * (overlapPairs M N W).card := by
    intro π
    have h := sum_sq_count_sub_le_of_indep pat π (overlapPairs M N W)
      fun v v' hvv' => hind π v v' hvv'
    have e : ∑ v, ((Finset.univ.filter fun e => pat v e = π).card : ℝ) /
        Fintype.card (MarkerRandomness M N j L C J) =
        n * m π := by
      rw [Finset.sum_congr rfl fun v _ => hcnt v π, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rwa [e] at h
  have hdev := card_deviation_le_of_sum_sq
    (fun π e => ((Finset.univ.filter fun v => pat v e = π).card : ℝ)) m hn (half_pos hδ) hsq
  set bad := Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
    δ / 2 < ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
    |((Finset.univ.filter fun v => pat v e = π).card : ℝ) / n - m π| with hbad_def
  have hlinespos : (0 : ℝ) < Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) := by
    have : Finite (MulAction.orbitRel.Quotient M (Γ ⧸ N)) := Quotient.finite _
    have : Nonempty (MulAction.orbitRel.Quotient M (Γ ⧸ N)) := ⟨Quotient.mk _ 1⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hDl : ((overlapPairs M N W).card : ℝ) * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) ≤
      n ^ 2 * (W.card : ℝ) ^ 2 := by
    have h1 := card_overlapPairs_le (L := M) (N := N) W
    have h2 := card_orbits_mul_index (L := M) (N := N)
    have h1' : ((overlapPairs M N W).card : ℝ) ≤
        n * (W.card * (W.card * (N.subgroupOf M).index)) := by
      rw [hn_def]
      exact_mod_cast h1
    have h2' : (Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) : ℝ) *
        (N.subgroupOf M).index = n := by
      rw [hn_def, ← hidx]
      exact_mod_cast h2
    calc ((overlapPairs M N W).card : ℝ) * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))
        ≤ n * (W.card * (W.card * (N.subgroupOf M).index)) *
            Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) :=
          mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg _)
      _ = n * W.card ^ 2 * (Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) *
            (N.subgroupOf M).index) := by ring
      _ = n ^ 2 * (W.card : ℝ) ^ 2 := by rw [h2']; ring
  have hbad2 : (bad.card : ℝ) * 2 ≤ Fintype.card (MarkerRandomness M N j L C J) := by
    have h2 : (bad.card : ℝ) * (n * (δ / 2)) ^ 2 *
        Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) ≤
        (Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 *
          Fintype.card (MarkerRandomness M N j L C J) * (n ^ 2 * W.card ^ 2) := by
      calc _ ≤ (Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 *
            (Fintype.card (MarkerRandomness M N j L C J) * (overlapPairs M N W).card) *
              Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) :=
            mul_le_mul_of_nonneg_right hdev (Nat.cast_nonneg _)
        _ = (Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 *
            Fintype.card (MarkerRandomness M N j L C J) * (((overlapPairs M N W).card : ℝ) *
              Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hDl (by positivity)
    have hn2 : 0 < n ^ 2 := by positivity
    have h3 : (bad.card : ℝ) * (δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) ≤
        4 * ((Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 * W.card ^ 2) *
          Fintype.card (MarkerRandomness M N j L C J) := by
      refine le_of_mul_le_mul_right ?_ hn2
      calc (bad.card : ℝ) * (δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) * n ^ 2
          = 4 * ((bad.card : ℝ) * (n * (δ / 2)) ^ 2 *
              Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) := by ring
        _ ≤ 4 * ((Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 *
              Fintype.card (MarkerRandomness M N j L C J) * (n ^ 2 * W.card ^ 2)) := by linarith
        _ = _ := by ring
    have h4 : 4 * ((Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 *
        W.card ^ 2) * Fintype.card (MarkerRandomness M N j L C J) ≤
        δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) *
          Fintype.card (MarkerRandomness M N j L C J) / 4 := by
      calc _ = 16 * (Fintype.card (W → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) : ℝ) ^ 3 *
            (W.card : ℝ) ^ 2 * Fintype.card (MarkerRandomness M N j L C J) / 4 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlines hE.le)
            (by norm_num)
    have hX : 0 < δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) := by positivity
    have h5 : (bad.card : ℝ) * (δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) ≤
        (Fintype.card (MarkerRandomness M N j L C J) / 4) *
          (δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) := by
      have : δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N)) *
          Fintype.card (MarkerRandomness M N j L C J) / 4 =
          (Fintype.card (MarkerRandomness M N j L C J) / 4) *
            (δ ^ 2 * Nat.card (MulAction.orbitRel.Quotient M (Γ ⧸ N))) := by
        ring
      linarith
    have h6 := le_of_mul_le_mul_right h5 hX
    linarith
  have hcomp : ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
      |m π - ((markerMeasure ψ L Y hYc) {x | ∀ w : W, x w = π w}).toReal| ≤ δ / 2 := by
    have h1 := sum_abs_cylinder_sub_le ψ j J hYc hY hL hψ hJ (W := W)
    simp only [← hG] at h1
    have h2 : ((R.filter fun x => ¬ goodData ψ j J x).card : ℝ) / R.card ≤
        W.card / ((p : ℝ) ^ 2) ^ J := by
      rw [← hcount 1 _ (Finset.filter_subset _ _),
        ← hfilt 1 (R.filter fun x => ¬ goodData ψ j J x) (fun x => ¬ goodData ψ j J x)
          fun x => by simp only [Finset.mem_filter]]
      have h3 := card_filter_not_goodData_le ψ N j L C J hψN hJ (W := W) 1
      have hb : (0 : ℝ) < ((p : ℝ) ^ 2) ^ J := by
        have : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
        positivity
      rw [div_le_div_iff₀ hE hb]
      rw [le_div_iff₀ hb] at h3
      linarith
    have hb : (0 : ℝ) < ((p : ℝ) ^ 2) ^ J := by
      have : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      positivity
    have h4 : 2 * ((W.card : ℝ) / ((p : ℝ) ^ 2) ^ J) ≤ δ / 2 := by
      have : 4 * (W.card : ℝ) / ((p : ℝ) ^ 2) ^ J = 2 * (2 * ((W.card : ℝ) / ((p : ℝ) ^ 2) ^ J)) :=
        by ring
      linarith
    linarith
  have hgoodΩ : ∀ e ∉ bad, markerMicrostate ψ N j L C J e ∈
      measureMicrostates (markerMeasure ψ L Y hYc) N W δ := by
    intro e he
    have he' : ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
        |((Finset.univ.filter fun v => pat v e = π).card : ℝ) / n - m π| ≤ δ / 2 := by
      rw [hbad_def, Finset.mem_filter] at he
      push Not at he
      exact he (Finset.mem_univ _)
    show ∑ᶠ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
        |(Nat.card {v : Γ ⧸ N // ∀ w : W, markerMicrostate ψ N j L C J e ((w : Γ)⁻¹ • v) =
          π w} : ℝ) / N.index -
          ((markerMeasure ψ L Y hYc) {x | ∀ w : W, x w = π w}).toReal| ≤ δ
    rw [finsum_eq_sum_of_fintype]
    have e1 : ∀ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
        (Nat.card {v : Γ ⧸ N // ∀ w : W, markerMicrostate ψ N j L C J e ((w : Γ)⁻¹ • v) =
          π w} : ℝ) / N.index = ((Finset.univ.filter fun v => pat v e = π).card : ℝ) / n := by
      intro π
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hidx]
      congr 3
    simp only [e1]
    calc _ ≤ ∑ π : W → Fin (p ^ 2) × (Λ → Fin d → ZMod p),
          (|((Finset.univ.filter fun v => pat v e = π).card : ℝ) / n - m π| +
            |m π - ((markerMeasure ψ L Y hYc) {x | ∀ w : W, x w = π w}).toReal|) :=
          Finset.sum_le_sum fun π _ => abs_sub_le _ _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ δ / 2 + δ / 2 := add_le_add he' hcomp
      _ = δ := by ring
  have hu : (Finset.univ : Finset (MarkerRandomness M N j L C J)) ⊆
      (Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
      markerMicrostate ψ N j L C J e ∈ measureMicrostates (markerMeasure ψ L Y hYc) N W δ) ∪
        bad := by
    intro e _
    by_cases h : e ∈ bad
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgoodΩ e h⟩)
  have hc := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ] at hc
  have hc' : (Fintype.card (MarkerRandomness M N j L C J) : ℝ) ≤
      ((Finset.univ.filter fun e : MarkerRandomness M N j L C J =>
      markerMicrostate ψ N j L C J e ∈ measureMicrostates (markerMeasure ψ L Y hYc) N W δ).card :
        ℝ) + bad.card := by exact_mod_cast hc
  linarith

end GoodCount

end B0175
