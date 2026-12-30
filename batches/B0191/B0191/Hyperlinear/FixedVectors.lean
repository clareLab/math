module

public import B0191.Hyperlinear.OrbitAverages
public import B0062.Elementary.PropT

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups SoficGroups.KunThomInvariantOrthogonal
open scoped InnerProductSpace

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (π : UnitaryRepresentation G E) (S : Finset G)

omit [CompleteSpace E] in
theorem average_sub_fixed (x y : E) (hy : ∀ g, π g y = y) (hs : 1 ∈ S) (m : ℕ) :
    (unitaryFinsetMarkov π S)^[m] (x - y) = (unitaryFinsetMarkov π S)^[m] x - y := by
  have hc : (S.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, hs⟩).ne'
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold unitaryFinsetMarkov
    simp only [map_sub, hy, Finset.sum_sub_distrib, Finset.sum_const, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem fixed_orthogonal (x : E) :
    ∃ y : E, (∀ g, π g y = y) ∧ ∀ z, (∀ g, π g z = z) → ⟪z, x - y⟫_ℂ = 0 := by
  let L := invariantSubmodule π
  have hL : IsClosed (L : Set E) := by
    change IsClosed {z : E | ∀ g, π g z = z}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (π g).continuous continuous_id
  let : CompleteSpace L := hL.completeSpace_coe
  exact ⟨L.starProjection x, L.orthogonalProjectionOnto x |>.property,
    fun z hz => (Submodule.mem_orthogonal _ _).mp (L.sub_starProjection_mem_orthogonal x) z hz⟩

theorem kazhdan_average_distance (Q : KazhdanPair.{0,0} G) (hs : 1 ∈ S)
    (hq : Q.generators ⊆ S) (x : E) :
    ∃ g ∈ S, ∀ (i j : ℕ) (u v : G),
      Q.kazhdanConstant *
        ‖π u ((unitaryFinsetMarkov π S)^[i] x) - π v ((unitaryFinsetMarkov π S)^[j] x)‖ ≤
      (kazhdanMarkovContractionFactor Q S ^ i + kazhdanMarkovContractionFactor Q S ^ j) *
        ‖π g x - x‖ := by
  obtain ⟨y, hy, hz⟩ := fixed_orthogonal π x
  have hc : ∃ g ∈ S, Q.kazhdanConstant * ‖x - y‖ ≤ ‖π g x - x‖ := by
    by_cases h : x - y = 0
    · exact ⟨1, hs, by rw [h, norm_zero, mul_zero]; exact norm_nonneg _⟩
    obtain ⟨g, hg, he⟩ := kazhdan_generator_displacement_of_orthogonal_invariants Q π _ h hz
    rw [map_sub, hy, sub_sub_sub_cancel_right] at he
    exact ⟨g, hq hg, he⟩
  obtain ⟨g, hg, he⟩ := hc
  refine ⟨g, hg, fun i j u v => ?_⟩
  have ht (i : ℕ) (u : G) :
      ‖π u ((unitaryFinsetMarkov π S)^[i] x) - y‖ ≤
        kazhdanMarkovContractionFactor Q S ^ i * ‖x - y‖ := by
    have hu := unitaryFinsetMarkov_iterate_norm_le Q π S hs hq _ hz i
    rw [average_sub_fixed π S x y hy hs] at hu
    rw [← (π u).norm_map] at hu
    rwa [map_sub, hy] at hu
  have hh := (norm_sub_le_norm_sub_add_norm_sub (π u ((unitaryFinsetMarkov π S)^[i] x)) y
    (π v ((unitaryFinsetMarkov π S)^[j] x))).trans
    (add_le_add (ht i u) ((norm_sub_rev _ _).le.trans (ht j v)))
  rw [← add_mul] at hh
  have hr := kazhdanMarkovContractionFactor_nonneg Q S
  refine (mul_le_mul_of_nonneg_left hh Q.positive.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end

end B0191
