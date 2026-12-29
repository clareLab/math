module

public import B0184.Counter.Small

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {ε : ℝ}

theorem condInfoAt_le_log {A : Type} {P : Table A A} (r : Extension P)
    {e : A × A} (he : 0 < P e) :
    r.condInfoAt e ≤ log (min r.cardC r.cardD : ℝ) := by
  let μ := condLaw r.μ (fun i => (r.X i, r.Y i) = e)
  have hμ : IsLaw μ := isLaw_condLaw_cell r e he
  have hh : ∀ R : r.Ω → ℕ, entropy μ R ≤ log (supportCard r.μ R : ℝ) := by
    intro R
    have hs : supportImage μ R ⊆ supportImage r.μ R := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := mem_supportImage.mp hc
      unfold μ at hi
      rw [condLaw_cell] at hi
      split_ifs at hi
      · rw [lt_div_iff₀ he, zero_mul] at hi
        exact mem_supportImage.mpr ⟨i, hi, rfl⟩
      · exact absurd hi (lt_irrefl _)
    have hpos : 0 < (supportImage μ R).card := by
      obtain ⟨i, hi⟩ : ∃ i, 0 < μ i := by
        by_contra! h
        have : ∑ i, μ i ≤ 0 := sum_nonpos fun i _ => h i
        linarith [hμ.2]
      exact card_pos.mpr ⟨_, mem_supportImage.mpr ⟨i, hi, rfl⟩⟩
    have eq : supportCard r.μ R = (supportImage r.μ R).card := by
      unfold supportCard supportImage
      exact congrArg Finset.card (by ext x; simp)
    rw [eq]
    exact (entropy_le_log_card hμ R).trans (Real.log_le_log (Nat.cast_pos.mpr hpos)
      (Nat.cast_le.mpr (card_le_card hs)))
  have h1 := entropy_le_pair hμ.1 r.C r.D
  have h2 := entropy_le_pair hμ.1 r.D r.C
  rw [entropy_congr hμ.1 (f := fun i => (r.D i, r.C i)) (g := fun i => (r.C i, r.D i))
    (fun _ _ _ _ => by simp [and_comm])] at h2
  change entropy μ r.C + entropy μ r.D - entropy μ (fun i => (r.C i, r.D i)) ≤ _
  rcases le_total (r.cardC : ℝ) (r.cardD : ℝ) with h | h
  · rw [min_eq_left h, Extension.cardC]
    linarith [hh r.C]
  · rw [min_eq_right h, Extension.cardD]
    linarith [hh r.D]

theorem erasureDeficit_one (ε : ℝ) : erasureDeficit ε 1 = M (erasure ε) - T (erasure ε) := by
  rw [erasureDeficit, deficitRate, rate, T_power_one, Nat.cast_one, div_one]

theorem deficit_le_one (h0 : 0 < ε) (h1 : ε < 1) (r : Extension (erasure ε)) :
    r.ingletonDeficit ≤ erasureDeficit ε 1 := by
  rw [Extension.ingletonDeficit, r.mutualInfo_source (isLaw_erasure h0.le h1.le),
    erasureDeficit_one]
  exact sub_le_sub_left (T_le r) _

theorem erasure_record_bounds (h0 : 0 < ε) (h1 : ε < 1) (r : Extension (erasure ε)) :
    r.ingletonDeficit / ε ≤ 9 + r.condInfoAt (false, false) ∧
      r.ingletonDeficit / ε ≤ 13 + log (1 + logScale ε) := by
  refine ⟨?_, (div_le_iff₀' h0).mpr ((deficit_le_one h0 h1 r).trans
    (erasure_single_bound h0 h1))⟩
  have hQ : ∀ z, flippedErasure ε z = erasure ε ((Equiv.refl Bool).symm z.1,
      Equiv.boolNot.symm z.2) := fun z => rfl
  have hq := isLaw_congr (Equiv.refl Bool) Equiv.boolNot hQ (isLaw_erasure h0.le h1.le)
  have hd : ∀ i, 0 < flippedErasure ε (i, i) := by
    intro i
    cases i <;> simp [flippedErasure_ff, flippedErasure_tt] <;> linarith
  have hg : ∀ i, offDiagonalDegree (flippedErasure ε) i ≤ 1 := by
    intro i
    rw [offDiagonalDegree_eq]
    refine le_trans (card_incidentCells_le _ i) ?_
    rw [offDiagonal_flippedErasure h0, card_singleton]
  let s := r.map (Equiv.refl Bool) Equiv.boolNot hQ
  have hb := incident_degree_bound _ hq hd 1 le_rfl hg s (fun _ => 1 / ε) (fun z hz => by
    rw [offDiagonal_flippedErasure h0, mem_singleton] at hz
    subst z
    rw [flippedErasure_ft, one_div_mul_cancel h0.ne']
    exact max_le (incidentMass_le_one hq _) (incidentMass_le_one hq _))
  have hs : s.ingletonDeficit = r.ingletonDeficit := by
    unfold Extension.ingletonDeficit s
    rw [r.map_costT]
    congr 1
    exact mutualInfo_comp (φ := id) (ψ := not) r.isLaw.1 r.X r.Y Function.injective_id
      Bool.not_injective
  have he : s.condInfoAt (false, true) = r.condInfoAt (false, false) := by
    have h : (fun i => (r.X i, !(r.Y i)) = (false, true)) =
        (fun i => (r.X i, r.Y i) = (false, false)) := by ext; simp
    change mutualInfo (condLaw r.μ (fun i => (r.X i, !(r.Y i)) = (false, true))) r.C r.D = _
    rw [h]
    rfl
  rw [hs, offDiagonal_flippedErasure h0, sum_singleton, sum_singleton, flippedErasure_ft,
    Nat.cast_one, Real.log_one, add_zero, he, ← mul_add] at hb
  exact ((div_le_iff₀' h0).mpr hb).trans (add_le_add_right (min_le_left _ _) _)

end B0184
