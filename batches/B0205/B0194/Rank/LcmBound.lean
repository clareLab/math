module

public import B0194.Rank.FiniteSubgroup

@[expose] public noncomputable section

namespace B0194

universe u

theorem one_div_mem_of_lcm {G : Type*} [Group G] {d : ℕ} (hd : IsLcmFiniteSubgroupOrders G d)
    (R : AddSubgroup ℝ) (hR : ∀ H : Subgroup G, Finite H → (1 / (Nat.card H : ℝ)) ∈ R) :
    (1 / (d : ℝ)) ∈ R := by
  obtain ⟨hdpos, hdiv, hleast⟩ := hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  let J : Ideal ℤ :=
    { carrier := {z | (z : ℝ) / d ∈ R}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Int.cast_add, add_div] at ha hb ⊢
        exact R.add_mem ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, Int.cast_zero, zero_div]
        exact R.zero_mem
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Int.cast_mul] at ha ⊢
        have := R.zsmul_mem ha c
        rwa [zsmul_eq_mul, ← mul_div_assoc] at this }
  have hmem : ∀ H : Subgroup G, Finite H → ((d / Nat.card H : ℕ) : ℤ) ∈ J := by
    intro H hH
    have hn : 0 < Nat.card H := Nat.card_pos
    have hn' : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    show (((d / Nat.card H : ℕ) : ℤ) : ℝ) / d ∈ R
    have hcast : (((d / Nat.card H : ℕ) : ℤ) : ℝ) / d = 1 / (Nat.card H : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_div (hdiv H hH) (by exact_mod_cast hn.ne')]
      field_simp
    rw [hcast]
    exact hR H hH
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  have hdvd : ∀ z : ℤ, z ∈ J ↔ g ∣ z := by
    intro z
    rw [hg, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact Dvd.intro_left a rfl
    · rintro ⟨a, rfl⟩
      exact ⟨a, by rw [smul_eq_mul, mul_comm]⟩
  set a := g.natAbs with ha_def
  have ha : ∀ H : Subgroup G, Finite H → a ∣ d / Nat.card H := by
    intro H hH
    have := (hdvd _).1 (hmem H hH)
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at this
    exact this
  have had : a ∣ d := by
    have := ha ⊥ inferInstance
    rwa [Subgroup.card_bot, Nat.div_one] at this
  have hapos : 0 < a := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at had
    exact hdpos.ne' had
  have hmul : ∀ H : Subgroup G, Finite H → Nat.card H ∣ d / a := by
    intro H hH
    obtain ⟨t, ht⟩ := ha H hH
    have hd' : d = a * (Nat.card H * t) := by
      rw [← Nat.div_mul_cancel (hdiv H hH), ht]
      ring
    refine ⟨t, ?_⟩
    rw [hd', Nat.mul_div_cancel_left _ hapos]
  have hda := hleast (d / a) hmul
  have hpos : 0 < d / a := Nat.div_pos (Nat.le_of_dvd hdpos had) hapos
  have hle : d ≤ d / a := Nat.le_of_dvd hpos hda
  have ha1 : a = 1 := by
    have hdiv_le : d / a ≤ d := Nat.div_le_self d a
    have heq : d / a = d := le_antisymm hdiv_le hle
    have := Nat.div_mul_cancel had
    rw [heq] at this
    have h2 : d * a = d * 1 := by rw [mul_one]; exact this
    exact Nat.eq_of_mul_eq_mul_left hdpos h2
  have h1 : (1 : ℤ) ∈ J := by
    rw [hdvd]
    rw [ha_def, Int.natAbs_eq_iff] at ha1
    rcases ha1 with h | h <;> rw [h] <;> simp
  have : ((1 : ℤ) : ℝ) / d ∈ R := h1
  simpa using this

theorem lcm_rank_lower_bound : Statements.LcmRankLowerBound.{u} := by
  intro G _ d hd k
  apply one_div_mem_of_lcm hd
  intro H hH
  let := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact AddSubgroup.subset_closure ⟨1, 1, Matrix.of fun _ _ => average H k, tau_average H k⟩

end B0194
