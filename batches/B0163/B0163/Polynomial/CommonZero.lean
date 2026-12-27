module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace B0163

variable {σ ι k : Type*} [Finite σ] [Field k]

theorem exists_common_zero (T : ι → Set (MvPolynomial σ k))
    (h : ∀ S : Finset ι, ∃ p : σ → k, ∀ i ∈ S, ∀ q ∈ T i, MvPolynomial.eval p q = 0) :
    ∃ p : σ → k, ∀ i, ∀ q ∈ T i, MvPolynomial.eval p q = 0 := by
  classical
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (Ideal.span (⋃ i, T i))
  have hfin : ∀ g ∈ G, ∃ S : Finset ι, g ∈ Ideal.span (⋃ i ∈ S, T i) := by
    intro g hg
    have hgI : g ∈ Submodule.span (MvPolynomial σ k) (⋃ i, T i) := by
      have := Submodule.subset_span (R := MvPolynomial σ k) hg
      rw [hG] at this
      exact this
    obtain ⟨F, hF, hgF⟩ := Submodule.mem_span_finite_of_mem_span hgI
    have hidx : ∀ q ∈ F, ∃ i, q ∈ T i := fun q hq => Set.mem_iUnion.1 (hF hq)
    choose idx hidx using hidx
    refine ⟨F.attach.image fun q => idx q.1 q.2, Submodule.span_mono ?_ hgF⟩
    intro q hq
    exact Set.mem_biUnion
      (Finset.mem_image_of_mem (fun q : F => idx q.1 q.2) (Finset.mem_attach F ⟨q, hq⟩))
      (hidx q hq)
  choose! Sg hSg using hfin
  obtain ⟨p, hp⟩ := h (G.biUnion Sg)
  refine ⟨p, fun i q hq => ?_⟩
  have hle : Submodule.span (MvPolynomial σ k) (G : Set (MvPolynomial σ k)) ≤
      RingHom.ker (MvPolynomial.eval p) := by
    rw [Submodule.span_le]
    intro g hg
    have hle' : Ideal.span (⋃ i ∈ Sg g, T i) ≤ RingHom.ker (MvPolynomial.eval p) := by
      rw [Ideal.span_le]
      intro q hq
      simp only [Set.mem_iUnion] at hq
      obtain ⟨i, hi, hqi⟩ := hq
      exact hp i (Finset.mem_biUnion.2 ⟨g, hg, hi⟩) q hqi
    exact hle' (hSg g hg)
  rw [hG] at hle
  exact hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨i, hq⟩))

end B0163
