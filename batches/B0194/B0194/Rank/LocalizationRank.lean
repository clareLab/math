module

public import B0194.Rank.LocalizationImage
public import B0194.Rank.IndicableApproximation

@[expose] public noncomputable section

namespace B0194.MatrixLocalization

open SylvesterRank

variable {R D : Type*} [Ring R] [DivisionRing D] (φ : R →+* D)
  (hc : Subfield.closure (Set.range φ) = ⊤)
  (hm : IsMaximalRank (fun m n (A : Mat R m n) => (rowRank (A.map φ) : ℝ)))

include hc hm in
theorem rank_eq (p : SylvesterRank (Localization φ)) (m n : ℕ)
    (A : Mat (Localization φ) m n) :
    p.rank A = rowRank (A.map (canonical φ)) := by
  let i := inclusion φ
  have he : ∀ a b (B : Mat R a b), p.rank (B.map i) = rowRank (B.map φ) :=
    hm (p.comap i) (fun _ _ => le_rank_of_invertible φ _ fun n B h =>
      p.rank_of_isUnit _ (inverts φ n B h))
  obtain ⟨U, _, f, q, hq, hz, hu⟩ := p.exists_realization
  have hr (a b) (B : Mat R a b) : q.rank (B.map (f.comp i)) = rowRank (B.map φ) :=
    (hq a b (B.map i)).trans (he a b B)
  obtain ⟨g, hg, _⟩ := divisionRank_extension φ (f.comp i) hc q
    (fun x hx => congrArg (fun M => M 0 0) (hz 1 1 (Matrix.of fun _ _ => x) hx))
    (fun x hx => isUnit_of_scalar_matrix _ (hu 1 _ (by rwa [Nat.cast_one]))) hr
  have hf : g.comp (canonical φ) = f := by
    apply hom_ext
    rw [RingHom.comp_assoc, canonical_comp]
    exact hg
  rw [← hq, ← hf]
  exact (q.comap g).rank_eq_rowRank (A.map (canonical φ))

include hc hm in
theorem unique_rank :
    ∀ p q : SylvesterRank (Localization φ), p = q := by
  intro p q
  have he : ∀ m n (A : Mat (Localization φ) m n), p.rank A = q.rank A :=
    fun m n A => (rank_eq φ hc hm p m n A).trans (rank_eq φ hc hm q m n A).symm
  cases p
  cases q
  congr
  exact funext fun _ => funext fun _ => funext (he _ _)

theorem scalarRank_comap_eq_zero (x : R) :
    ((divisionRank D).comap φ).scalarRank x = 0 ↔ φ x = 0 :=
  (divisionRank D).scalarRank_eq_zero_iff (φ x)

include hc hm in
theorem common_kernel (x : Localization φ) :
    canonical φ x = 0 ↔ ∀ p : SylvesterRank (Localization φ), p.scalarRank x = 0 := by
  rw [← scalarRank_comap_eq_zero (canonical φ) x]
  refine ⟨fun h p => ?_, fun h => h _⟩
  rw [unique_rank φ hc hm p ((divisionRank D).comap (canonical φ))]
  exact h

theorem maximal_of_unique_rank
    (h : ∀ p q : SylvesterRank (Localization φ), p = q) :
    IsMaximalRank (fun m n (A : Mat R m n) => (rowRank (A.map φ) : ℝ)) := by
  intro p hp m n A
  obtain ⟨U, _, f, q, hq, _, hu⟩ := p.exists_realization
  have hf (a : ℕ) (B : Mat R a a) (hb : IsUnit (B.map φ)) : IsUnit (B.map f) := by
    apply hu
    rw [hq]
    exact le_antisymm (p.rank_le_width B) ((congrArg (Nat.cast : ℕ → ℝ)
      (rowRank_isUnit hb)).symm.le.trans (hp a a B))
  let g := lift φ f hf
  have he := h (q.comap g) ((divisionRank D).comap (canonical φ))
  have hl := congrArg (fun r : SylvesterRank (Localization φ) =>
    r.rank (A.map (inclusion φ))) he
  change q.rank (A.map (g.comp (inclusion φ))) =
    (divisionRank D).rank (A.map ((canonical φ).comp (inclusion φ))) at hl
  rwa [show g.comp (inclusion φ) = f from lift_comp _ _ _, canonical_comp,
    (divisionRank D).rank_eq_rowRank, hq] at hl

end B0194.MatrixLocalization
