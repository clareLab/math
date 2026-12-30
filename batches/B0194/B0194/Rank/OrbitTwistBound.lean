module

public import B0194.Rank.TwistedOrbit

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open InvariantSubspace PPSubspace Filter Topology

universe u

variable {G ι ρ : Type u} [Group G] {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
  {V V' : Type*} [MulAction G V] [MulAction G V'] {label : ι → V} {row : ρ → V'}
  (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  (hc : ∀ a, Twists (π.comp (C.H a).subtype))
  (hr : ∀ b, Twists (π.comp (R.H b).subtype))
  [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
  (hl : ∀ a b u (hu : ∀ g : C.H a, u⁻¹ * (g : G) * u ∈ R.H b),
    C.block R (convolveCLM M) a b u ≠ 0 →
      (∀ S : Finset (R.H b), ∃ L : Subgroup (R.H b),
        (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨ Function.Surjective (C.inclusion a u hu))

include hl in
theorem mapsTo_orbitSelection
    {W : ∀ a, InvariantSubspace (C.J a × Fin d) (C.H a)}
    {Y : ∀ b, InvariantSubspace (R.J b × Fin d) (R.H b)}
    (hm : (C.prod d).MapsTo (R.prod d) (convolveCLM (twistOf π M)) W Y) (t : ℝ) :
    C.MapsTo R (convolveCLM M) (C.orbitSelection π hc W t) (R.orbitSelection π hr Y t) := by
  intro a b u hu
  by_cases hz : C.block R (convolveCLM M) a b u = 0
  · intro x _
    rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨N, he⟩ := C.exists_block_matrix R M a b u
  obtain ⟨P, hp⟩ := (C.prod d).exists_block_matrix (R.prod d) (twistOf π M) a b u
  have ha := hm a b u hu
  rw [hp] at ha
  rw [C.orbitSelection_induced π hc a u (R.H b) hu (hr b) (hl a b u hu hz), he]
  apply map_twistedSelection (hr b) N
    (V := diagonalImage (fun i => π (R.t b i))⁻¹ (Y b))
  intro x hx
  rw [mem_diagonalImage, inv_inv] at hx ⊢
  rw [← C.block_diagonalAction π R M a b u N he P hp]
  exact ha _ hx

include hc hr hl in
theorem le_vnRank_twistOf
    (hs : RespectsStabilizers label row (convolveCLM M))
    (ha : (C.prod d).AttainsMinimum (R.prod d) (convolveCLM (twistOf π M))) :
    d * vnRank M ≤ vnRank (twistOf π M) := by
  rw [vnRank_eq_vnDim, vnRank_eq_vnDim, opRange_eq_range, opRange_eq_range]
  obtain ⟨W, Y, hm, he⟩ := ha
  have hi (t : ℝ) := C.rank_le R _ (convolveCLM_commutes M) hs
    (C.mapsTo_orbitSelection π R hc hr M hl (W := W) (Y := Y) hm t)
  have hl' : vnDim (convolveCLM M).range ≤
      (Fintype.card ι : ℝ) - (C.prod d).total W / d + (R.prod d).total Y / d := by
    refine ge_of_tendsto
      ((tendsto_const_nhds.sub (C.orbitSelection_average π hc W)).add
        (R.orbitSelection_average π hr Y)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => hi ((k : ℝ) / n)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hh
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    linarith
  by_cases hd : d = 0
  · rw [show (d : ℝ) = 0 by simp [hd], zero_mul]
    exact vnDim_nonneg _
  have hp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [he, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp at hl'
  linarith

end B0194.OrbitCoordinates
