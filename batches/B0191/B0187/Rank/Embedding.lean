module

public import B0187.Rank.Model

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

variable {k A : Type*} [Field k] [Ring A] {r : RankFunction A}
  {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

theorem comap_eq_of_model (hn : ∀ i, 0 < n i) (θ : A → MatrixSequence k n)
    (f : A →+* RankUltraproduct k n ω) (hf : ∀ x, f x = projection k n ω (θ x))
    (ht : ∀ a b (X : Matrix (Fin a) (Fin b) A),
      Tendsto (fun i => ((expandMatrix θ X i).rank : ℝ) / n i) ω (𝓝 (r a b X))) :
    RankFunction.comap f (quotientRank k n ω) = r := by
  rw [comap_quotientRank hn θ f hf]
  funext a b X
  exact tendsto_nhds_unique (tendsto_ultraRank hn X) (ht a b X)

theorem exists_ring_embedding (hf : r.IsFaithful) (h : IsMatrixRealizable k r) :
    ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (f : A →+* RankUltraproduct k n ω),
      (∀ i, 0 < n i) ∧ Function.Injective f ∧ RankFunction.comap f (quotientRank k n ω) = r := by
  obtain ⟨ω, n, θ, hn, ha, hm, h1, ht⟩ := h
  let f := modelRingHom ω θ ha hm h1
  have he := comap_eq_of_model hn θ f (fun _ => rfl) ht
  exact ⟨ω, n, f, hn, injective_of_comap_eq (isSylvesterRank_quotientRank hn) hf f he, he⟩

theorem exists_algebra_embedding [Algebra k A] (hf : r.IsFaithful) (h : IsAlgebraRealizable k r) :
    ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (f : A →ₐ[k] RankUltraproduct k n ω),
      (∀ i, 0 < n i) ∧ Function.Injective f ∧
        RankFunction.comap f.toRingHom (quotientRank k n ω) = r := by
  obtain ⟨ω, n, θ, hn, ha, hm, hs, h1, ht⟩ := h
  let g := modelRingHom ω θ ha hm h1
  have hg (c : k) : g (algebraMap k A c) = algebraMap k (RankUltraproduct k n ω) c := by
    have hc : projection k n ω (θ (c • 1) - c • θ 1) = 0 :=
      (projection_eq_zero_iff _).mpr (hs c 1)
    rw [map_sub, map_smul, sub_eq_zero] at hc
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact hc.trans (congrArg (c • ·) (map_one g))
  let f : A →ₐ[k] RankUltraproduct k n ω := { g with commutes' := hg }
  have he := comap_eq_of_model hn θ g (fun _ => rfl) ht
  exact ⟨ω, n, f, hn, injective_of_comap_eq (isSylvesterRank_quotientRank hn) hf g he, he⟩

end

end B0187
