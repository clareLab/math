module

public import B0194.Rank.CyclicCommutation

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)

theorem cyclicInvariant_all
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant (p.comap φ) χ)
    (H : Subgroup G) (ψ : H →* Multiplicative ℤ) : CyclicInvariant (p.comap φ) ψ := by
  intro C _ _ b T m n A l s e f
  let ρ := φ.comp (mapDomainRingHom E H.subtype)
  have he : p.rank ((groupMatrix A T).map ρ) =
      (p.amplification C).rank ((groupMatrix A T).map (cyclicHom φ ψ b)) := by
    refine rank_eq_of_common_cyclicInvariant p (p.amplification C) ρ
      (cyclicHom φ ψ b) hz hu (p.amplification_matrix_faithful hz)
      (p.amplification_matrix_isUnit hu) ?_ _
    intro K hn hg
    have hn' : K.map H.subtype ≠ ⊥ := by
      intro he
      apply hn
      rw [eq_bot_iff]
      intro x hx
      have hh : x.val ∈ K.map H.subtype := ⟨x, hx, rfl⟩
      rw [he, Subgroup.mem_bot] at hh
      exact Subtype.ext hh
    obtain ⟨χ, hs, hh⟩ := hc _ hn' (Subgroup.FG.map_hom hg H.subtype)
    exact ⟨_, hs.comp (subgroupEquivMap K).surjective, hh.restrict φ p, hh.cyclicHom φ p ψ b⟩
  rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, cyclicExpansion_eq_flatten,
    p.rank_submatrix_eq_rankOf, subgroupSum_eq]
  change _ = (Fintype.card C : ℝ) * p.rank ((groupMatrix A T).map ρ)
  rw [he]
  simp only [SylvesterRank.amplification]
  rw [← mul_div_assoc, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

end B0194
