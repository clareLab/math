module

public import B0079.Network.Recursion

@[expose] public section

namespace B0079

open B0073 Finset Module Subdivision

namespace Amplification

variable {N₀ : Network} {L : ℕ} {Nin : Network} {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  {g : Nin.S × Segment N₀ L → Q}

theorem flowBound_network (h₀ : HasPotentialProperty (baseEnds N₀) 6) {G : ℕ} (hG : 6 ≤ G)
    (hw : ∀ ws : List ((Nin.S × Segment N₀ L) × Bool), ws ≠ [] → FreeGroup.IsReduced ws →
      ws.length < G → FreeGroup.lift g (FreeGroup.mk ws) ≠ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hfb : FlowBound Nin ρ) (hk₀ : 0 < Fintype.card N₀.S) :
    FlowBound (network g) (Fintype.card (Segment N₀ L) * ρ /
      (Fintype.card N₀.S * (6 * ((L : ℝ) + 1) - 1)) +
      2 * Fintype.card (Segment N₀ L) / (Fintype.card N₀.S * ((G : ℝ) - 1))) := by
  intro X Y _ _ _ _ _ _ b M hM hb
  obtain ⟨S, hSd⟩ : ∃ S : Joint N₀ L Nin Q → X →ₗ[ℂ] Y, ∀ ω,
      S ω = M (.inl (.inr (ω, true))) - M (.inl (.inr (ω, false))) := ⟨_, fun _ => rfl⟩
  have hS : IsCirculation (gluingEnds g) S := by
    intro z
    rcases z with u | w
    · have h := sum_divergence_leftCopy M u
      rw [Finset.sum_eq_zero (fun v _ => hM v)] at h
      rw [divergence_eq_sum_ite]
      simp only [gluingEnds, reduceCtorEq, ite_false, Sum.inl.injEq, zero_sub,
        Finset.sum_neg_distrib, neg_eq_zero]
      rw [sum_prod_fst_eq (fun ω => S ω) u]
      simp only [hSd]
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
      simp only [neg_sub]
      exact h.symm
    · have h := sum_divergence_rightCopy M w
      rw [Finset.sum_eq_zero (fun v _ => hM v)] at h
      rw [divergence_eq_sum_ite]
      simp only [gluingEnds, reduceCtorEq, ite_false, Sum.inr.injEq, sub_zero]
      simp only [hSd]
      exact h.symm
  have hG' : (1 : ℝ) < G := by exact_mod_cast (by omega : 1 < G)
  have hpotW : HasPotentialProperty (gluingEnds g) G :=
    hasPotentialProperty_of_girth (by omega) (cycle_length_ge_of_words hw)
  have hb1 := grouped_inequality (Vg := Left Nin Q ⊕ Right N₀ L Q) (Seg := Joint N₀ L Nin Q)
    (Left := Unit) (Gr := Joint N₀ L Nin Q) hG' hpotW
    (fun _ ω => S ω) (fun _ => hS) (fun _ ω => ω) (fun _ => Function.injective_id)
    (fun u u' _ _ _ _ h => absurd (Subsingleton.elim u u') h)
  have hSrank : ∀ ω, finrank ℂ (LinearMap.range (S ω)) ≤ 2 * b := fun ω => by
    have h1 := hb (.inl (.inr (ω, true)))
    have h2 := hb (.inl (.inr (ω, false)))
    rw [hSd]
    exact (finrank_range_sub_le _ _).trans (by omega)
  have hgroupS : ∀ w, ncRank (fun p : {p : Unit × Joint N₀ L Nin Q // p.2 = w} => S p.1.2) ≤
      2 * b := fun w =>
    (ncRank_le_of_forall_eq _ (S w) (fun p => Or.inl (by rw [p.2]))).trans (hSrank w)
  have hνS : ncRank S ≤ ncRank (fun p : Unit × Joint N₀ L Nin Q => S p.2) :=
    ncRank_le_of_members (fun p : Unit × Joint N₀ L Nin Q => S p.2) S
      (fun ω => ⟨((), ω), Or.inl rfl⟩)
  have hSbound : ((G : ℝ) - 1) * ncRank S ≤ Fintype.card (Joint N₀ L Nin Q) * (2 * b) := by
    calc ((G : ℝ) - 1) * ncRank S ≤ ((G : ℝ) - 1) *
          ncRank (fun p : Unit × Joint N₀ L Nin Q => S p.2) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hνS) (by linarith)
      _ ≤ _ := hb1
      _ ≤ ∑ _w : Joint N₀ L Nin Q, ((2 * b : ℕ) : ℝ) :=
          Finset.sum_le_sum fun w _ => by exact_mod_cast hgroupS w
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          push_cast
          ring
  obtain ⟨U, hU⟩ := exists_ncRank_eq S
  obtain ⟨V, hV⟩ : ∃ V, V = imageSum S U := ⟨_, rfl⟩
  rw [← hV] at hU
  obtain ⟨Mb, hMbd⟩ : ∃ Mb : (network g).E ⊕ (network g).S → ↥U →ₗ[ℂ] Y ⧸ V,
      ∀ a, Mb a = V.mkQ ∘ₗ M a ∘ₗ U.subtype := ⟨_, fun _ => rfl⟩
  have hMb : IsCirculation (network g).augmentedEnds Mb := by
    have := hM.map (compHom V.mkQ U.subtype)
    convert this using 2 with a
    rw [hMbd]
    rfl
  have hMbr : ∀ a, finrank ℂ (LinearMap.range (Mb a)) ≤ b := fun a => by
    rw [hMbd]
    exact (finrank_range_comp_le _ _ _).trans (hb a)
  have hexit : ∀ ω, Mb (.inl (.inr (ω, false))) = Mb (.inl (.inr (ω, true))) := fun ω => by
    rw [hMbd, hMbd]
    ext x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have := apply_mem_imageSum S ω x.2
    rw [hSd, LinearMap.sub_apply, ← hV] at this
    rw [← neg_sub]
    exact V.neg_mem this
  have hd := ncRank_le_comp_add (fun s : (network g).S => M (.inr s)) U.subtype
    U.injective_subtype V.mkQ V.mkQ_surjective
  rw [Submodule.ker_mkQ] at hd
  have hMbS : (fun s : (network g).S => V.mkQ ∘ₗ M (.inr s) ∘ₗ U.subtype) =
      fun s => Mb (.inr s) := funext fun s => (hMbd _).symm
  rw [hMbS] at hd
  have hd' : ncRank (fun s : (network g).S => M (.inr s)) ≤
      ncRank (fun s : (network g).S => Mb (.inr s)) + ncRank S := by
    have h1 := Submodule.finrank_le U
    omega
  have he : ∀ w : Right N₀ L Q,
      (ncRank (fun ι : Nin.S => -Mb (.inl (.inr (rightJoint g w ι, true)))) : ℝ) ≤
        ρ * b * Fintype.card Nin.S := fun w => by
    obtain ⟨mR, hmR⟩ : ∃ mR : Nin.E ⊕ Nin.S → ↥U →ₗ[ℂ] Y ⧸ V,
        mR = Sum.elim (fun f => Mb (.inl (.inl (w, f))))
          (fun ι => -Mb (.inl (.inr (rightJoint g w ι, true)))) := ⟨_, rfl⟩
    have hc : IsCirculation Nin.augmentedEnds mR := by
      rw [hmR]
      exact isCirculation_rightCopy hMb hexit w
    have hr : ∀ a, finrank ℂ (LinearMap.range (mR a)) ≤ b := by
      intro a
      rw [hmR]
      rcases a with f | ι
      · exact hMbr _
      · show finrank ℂ (LinearMap.range (-Mb (.inl (.inr (rightJoint g w ι, true))))) ≤ b
        rw [LinearMap.range_neg]
        exact hMbr _
    have h := hfb (↥U) (Y ⧸ V) b mR hc hr
    have e : (fun ι => mR (.inr ι)) = fun ι => -Mb (.inl (.inr (rightJoint g w ι, true))) := by
      rw [hmR]
      rfl
    rw [e] at h
    exact h
  have hL6 : (1 : ℝ) < 6 * ((L : ℝ) + 1) := by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hgr := grouped_inequality (Vg := Vertex N₀ L) (Seg := Segment N₀ L)
    (Left := Left Nin Q) (Gr := Right N₀ L Q) hL6
    (hasPotentialProperty_gammaEnds N₀ L h₀) (fun u σ => Mb (.inl (.inr ((u, σ), true))))
    (fun u => isCirculation_gammaEnds hMb hexit u) (fun u σ => jointRight g (u, σ))
    (fun u σ σ' h => congrArg Prod.fst h)
    (fun u u' σ σ' τ τ' hu h1 h2 => by
      simp only [jointRight, Prod.mk.injEq] at h1 h2 ⊢
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      rw [eq_of_two_common_neighbours hw (by omega) hu h1 h2]
      exact ⟨rfl, rfl⟩)
  have hgw : ∀ w, ncRank (fun p : {p : Left Nin Q × Segment N₀ L //
      jointRight g (p.1, p.2) = w} => Mb (.inl (.inr ((p.1.1, p.1.2), true)))) ≤
      ncRank (fun ι : Nin.S => -Mb (.inl (.inr (rightJoint g w ι, true)))) := fun w =>
    ncRank_le_of_members _ _ (fun p => ⟨p.1.1.1, Or.inr (by
      rw [neg_neg]
      exact congrArg (fun ω => Mb (.inl (.inr (ω, true)))) (eq_rightJoint_of_jointRight p.2))⟩)
  have hh : ncRank (fun s : (network g).S => Mb (.inr s)) ≤
      ncRank (fun p : Left Nin Q × Segment N₀ L => Mb (.inl (.inr ((p.1, p.2), true)))) :=
    ncRank_le_of_members _ _ (fun s => ⟨(s.1, (.inr s.2, 0)),
      Or.inr (session_eq_neg_entry hMb s.1 s.2)⟩)
  have hD₁ : (0 : ℝ) < 6 * ((L : ℝ) + 1) - 1 := by linarith
  have hD₂ : (0 : ℝ) < (G : ℝ) - 1 := by linarith
  have hk₀' : (0 : ℝ) < Fintype.card N₀.S := by exact_mod_cast hk₀
  have hcS : (Fintype.card (network g).S : ℝ) =
      Fintype.card Nin.S * Fintype.card Q * Fintype.card N₀.S := by
    simp [Fintype.card_prod]
  have hcP : (Fintype.card (Joint N₀ L Nin Q) : ℝ) =
      Fintype.card Nin.S * Fintype.card Q * Fintype.card (Segment N₀ L) := by
    simp [Fintype.card_prod]
  have hcR : (Fintype.card (Right N₀ L Q) : ℝ) = Fintype.card (Segment N₀ L) * Fintype.card Q := by
    simp [Fintype.card_prod]
  have hsumw : ∑ w : Right N₀ L Q, (ncRank (fun p : {p : Left Nin Q × Segment N₀ L //
      jointRight g (p.1, p.2) = w} => Mb (.inl (.inr ((p.1.1, p.1.2), true)))) : ℝ) ≤
      Fintype.card (Right N₀ L Q) * (ρ * b * Fintype.card Nin.S) := by
    calc _ ≤ ∑ _w : Right N₀ L Q, ρ * b * Fintype.card Nin.S :=
          Finset.sum_le_sum fun w _ => (Nat.cast_le.2 (hgw w)).trans (he w)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGall : (ncRank (fun p : Left Nin Q × Segment N₀ L =>
      Mb (.inl (.inr ((p.1, p.2), true)))) : ℝ) ≤
      Fintype.card (Right N₀ L Q) * (ρ * b * Fintype.card Nin.S) / (6 * ((L : ℝ) + 1) - 1) := by
    rw [le_div_iff₀ hD₁]
    linarith [hgr.trans hsumw]
  have hSle : (ncRank S : ℝ) ≤ Fintype.card (Joint N₀ L Nin Q) * (2 * b) / ((G : ℝ) - 1) := by
    rw [le_div_iff₀ hD₂]
    linarith
  have key : (Fintype.card (Segment N₀ L) * ρ / (Fintype.card N₀.S * (6 * ((L : ℝ) + 1) - 1)) +
      2 * Fintype.card (Segment N₀ L) / (Fintype.card N₀.S * ((G : ℝ) - 1))) * b *
        Fintype.card (network g).S =
      Fintype.card (Right N₀ L Q) * (ρ * b * Fintype.card Nin.S) / (6 * ((L : ℝ) + 1) - 1) +
        Fintype.card (Joint N₀ L Nin Q) * (2 * b) / ((G : ℝ) - 1) := by
    rw [hcS, hcP, hcR]
    field_simp
  rw [key]
  have h1 : (ncRank (fun s : (network g).S => M (.inr s)) : ℝ) ≤
      ncRank (fun s : (network g).S => Mb (.inr s)) + ncRank S := by exact_mod_cast hd'
  have h2 : (ncRank (fun s : (network g).S => Mb (.inr s)) : ℝ) ≤
      ncRank (fun p : Left Nin Q × Segment N₀ L => Mb (.inl (.inr ((p.1, p.2), true)))) := by
    exact_mod_cast hh
  linarith

end Amplification

end B0079
