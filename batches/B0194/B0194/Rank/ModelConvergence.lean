module

public import B0194.Rank.ModelDescent

@[expose] public noncomputable section

namespace B0194

open Filter Topology Matrix MonoidAlgebra
open scoped Classical

variable {G Q I : Type*} [Group G] [Group Q] (q : G →* Q)
  (l : Filter I) (d : I → ℕ) (σ : ∀ i, G → Mat ℂ (d i) (d i))

theorem unitary_model_convergence (hd : ∀ i, 0 < d i) (ho : ∀ i, σ i 1 = 1)
    (hu : ∀ i g, σ i g ∈ unitaryGroup (Fin (d i)) ℂ)
    (hm : ∀ g u, Tendsto (fun i => ((σ i (g * u) - σ i g * σ i u).rank : ℝ) / d i) l (𝓝 0))
    (ht : ∀ g, Tendsto (fun i => (σ i g).trace / (d i : ℂ)) l
      (𝓝 (if q g = 1 then 1 else 0)))
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    (∀ a, a < vnRank (A.map (mapDomain q)) →
      ∀ᶠ i in l, a < ((modelMatrix (σ i) A).rank : ℝ) / d i) ∧
    ((∀ g, q g = 1 → Tendsto (fun i => ((σ i g - 1).rank : ℝ) / d i) l (𝓝 0)) →
      (IsAmenable q.range ∨ IsMaximalRank (tauFun ⊤ q.range)) →
      Tendsto (fun i => ((modelMatrix (σ i) A).rank : ℝ) / d i) l
        (𝓝 (vnRank (A.map (mapDomain q))))) := by
  have hs (ω : Ultrafilter I) (hw : (ω : Filter I) ≤ l) :
      UnitaryModel q.rangeRestrict ω d σ := by
    refine ⟨⟨hd, ho, fun g u => (hm g u).mono_left hw⟩, hu, fun g => ?_⟩
    have he : q.rangeRestrict g = 1 ↔ q g = 1 :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp only [he]
    exact (ht g).mono_left hw
  rw [← vnRank_rangeRestrict]
  constructor
  · intro a ha
    by_contra hn
    have hn' : ∃ ω : Ultrafilter I, (ω : Filter I) ≤ l ∧
        ∀ᶠ i in ω, ¬a < ((modelMatrix (σ i) A).rank : ℝ) / d i := by
      have hf : ∃ᶠ i in l, ¬a < ((modelMatrix (σ i) A).rank : ℝ) / d i := by
        simpa only [Filter.Frequently, not_not] using hn
      have hn := frequently_iff_neBot.mp hf
      obtain ⟨ω, hw⟩ := @Ultrafilter.exists_le I _ hn
      exact ⟨ω, hw.trans inf_le_left, le_principal_iff.mp (hw.trans inf_le_right)⟩
    obtain ⟨ω, hw, hω⟩ := hn'
    obtain ⟨r, hr, hlim⟩ := (hs ω hw).exists_rank q.rangeRestrict_surjective
    exact (ha.trans_le (hr _ _ A)).not_ge
      (le_of_tendsto (hlim _ _ A) (hω.mono fun _ hi => le_of_not_gt hi))
  · intro hk hq
    rw [Filter.tendsto_iff_ultrafilter]
    intro ω hw
    obtain ⟨s, hle, hlim⟩ := (hs ω hw).quotient_rank q.rangeRestrict_surjective
      (fun g hg => (hk g (congrArg Subtype.val hg)).mono_left hw)
    have hmax := maximal_vnRank (hq.elim (maximalRank_of_amenable ⊤) id)
    have ht' := hlim m n A
    rw [hmax s hle] at ht'
    exact ht'

end B0194
