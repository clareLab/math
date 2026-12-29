module

public import B0188.ProP.FiniteGeneration
public import B0183.ProP.CosetRestriction
public import B0188.ProP.WeightedConjugation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Filter Topology

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]

theorem commutator_sequence_eq_one (n : ℕ) {C : Type u} [Group C] [Finite C]
    (hc : Nat.card C = p ^ n) (x : ℕ → C)
    (hx : ∀ i, ∃ g, x (i + 1) = g * x i * g⁻¹ * (x i)⁻¹) : x n = 1 := by
  induction n generalizing C with
  | zero =>
    have : Subsingleton C := Finite.card_le_one_iff_subsingleton.mp (by simpa using hc.le)
    exact Subsingleton.elim _ _
  | succ n ih =>
    have hp : p.Prime := Fact.out
    have hC := IsPGroup.of_card (p := p) (n := n + 1) hc
    have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hc]
      exact one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _))
    have hcp : p ∣ Nat.card (Subgroup.center C) := by
      rcases (hC.to_subgroup (Subgroup.center C)).card_eq_or_dvd with h | h
      · exact absurd h (Finite.one_lt_card_iff_nontrivial.mpr hC.center_nontrivial).ne'
      · exact h
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hcp
    let Z := Subgroup.zpowers (z : C)
    have hZ : Z ≤ Subgroup.center C := Subgroup.zpowers_le.mpr z.property
    have : Z.Normal := Subgroup.normal_of_le_center hZ
    have hcard : Nat.card (C ⧸ Z) = p ^ n := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      have hh := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hc, pow_succ, Nat.card_zpowers, Subgroup.orderOf_coe, hz] at hh
      exact hh.symm
    let q := QuotientGroup.mk' Z
    have he := ih hcard (q ∘ x) (by
      intro i
      obtain ⟨g, hg⟩ := hx i
      exact ⟨q g, by simp only [Function.comp_apply, hg, map_mul, map_inv]⟩)
    have hmem : x n ∈ Z := (QuotientGroup.eq_one_iff _).mp he
    obtain ⟨g, hg⟩ := hx n
    rw [hg, Subgroup.mem_center_iff.mp (hZ hmem) g, mul_assoc (x n), mul_inv_cancel,
      mul_one, mul_inv_cancel]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (hG : IsProPGroup p G)

omit [T2Space G] in
theorem commutator_sequence_mem (U : OpenNormalSubgroup G) {n : ℕ}
    (hn : U.toSubgroup.index = p ^ n) (x : ℕ → G)
    (hx : ∀ i, ∃ g, x (i + 1) = g * x i * g⁻¹ * (x i)⁻¹) :
    ∀ m ≥ n, x m ∈ U := by
  let q := QuotientGroup.mk' U.toSubgroup
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hc : Nat.card (GroupQuotient U) = p ^ n := hn
  apply (QuotientGroup.eq_one_iff _).mp
  refine commutator_sequence_eq_one n hc (fun i => q (x (i + d))) ?_
  intro i
  obtain ⟨g, hg⟩ := hx (i + d)
  exact ⟨q g, by rw [Nat.add_right_comm, hg, map_mul, map_mul, map_mul, map_inv, map_inv]⟩

include hG in
theorem IsProPGroup.tendsto_commutator_sequence (x : ℕ → G)
    (hx : ∀ i, ∃ g, x (i + 1) = g * x i * g⁻¹ * (x i)⁻¹) :
    Tendsto x atTop (𝓝 1) := by
  intro s hs
  obtain ⟨U, hU⟩ := hG.basis s hs
  obtain ⟨n, hn⟩ := hG.index U
  exact eventually_atTop.2 ⟨n, fun i hi => hU (commutator_sequence_mem U hn x hx i hi)⟩

end B0188
