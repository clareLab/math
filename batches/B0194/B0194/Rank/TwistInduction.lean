module

public import B0194.Rank.TwistPreimages

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open InvariantSubspace PPSubspace Matrix Filter Topology

universe u

variable {G ι ρ : Type u} [Group G] {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
  {V V' : Type*} [MulAction G V] [MulAction G V'] {label : ι → V} {row : ρ → V'}
  (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  (hc : ∀ a, Twists (π.comp (C.H a).subtype))
  (hr : ∀ b, Twists (π.comp (R.H b).subtype))

theorem orbitSelection_of_preimages (a : C.A) (u : G) (K : Subgroup G)
    (hu : ∀ g : C.H a, u⁻¹ * (g : G) * u ∈ K) (hk : Twists (π.comp K.subtype))
    (hl : TwistPreimages K)
    (W : ∀ a, InvariantSubspace (C.J a × Fin d) (C.H a)) (t : ℝ) :
    induced (C.inclusion_injective a u hu) (C.orbitSelection π hc W t a) =
      (twistedSelection hk (diagonalImage (fun i => π (C.t a i * u))⁻¹
        (induced (C.inclusion_injective a u hu) (W a))) t).1 := by
  let j := C.inclusion a u hu
  let B := (π u)⁻¹
  have he : (π.comp K.subtype).comp j = conjHom B (π.comp (C.H a).subtype) := by
    refine MonoidHom.ext fun g => ?_
    change π (u⁻¹ * (g : G) * u) = (π u)⁻¹ * π (g : G) * ((π u)⁻¹)⁻¹
    rw [map_mul, map_mul, map_inv, inv_inv]
  have hj : Twists ((π.comp K.subtype).comp j) := by
    intro m n A
    rw [he, twist_eq_twistOf, vnRank_twistOf_conjHom, vnRank_twistOf _ (hc a)]
  have hw : diagonalImage (fun i => π (C.t a i * u))⁻¹ (W a) =
      diagonalImage (fun _ => B) (diagonalImage (fun i => π (C.t a i))⁻¹ (W a)) := by
    refine Subtype.ext (Submodule.ext fun x => ?_)
    rw [mem_diagonalImage, inv_inv, mem_diagonalImage, mem_diagonalImage, inv_inv]
    refine iff_of_eq (congrArg (fun z => z ∈ (W a).1) ?_)
    apply vectorAt_ext
    intro i g
    rw [vectorAt_diagonalAction, vectorAt_diagonalAction, vectorAt_diagonalAction,
      mulVec_mulVec, Pi.inv_apply, map_mul, Units.val_mul]
    simp [B]
  rw [diagonalImage_induced, hw]
  rw [twistedSelection_of_preimages _ hk hj _ t hl, twistedSelection_conjHom B (hc a) hj he]
  rfl

variable [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
  (hl : ∀ b, TwistPreimages (R.H b))

include hl in
theorem mapsTo_of_preimages
    {W : ∀ a, InvariantSubspace (C.J a × Fin d) (C.H a)}
    {Y : ∀ b, InvariantSubspace (R.J b × Fin d) (R.H b)}
    (hm : (C.prod d).MapsTo (R.prod d) (convolveCLM (twistOf π M)) W Y) (t : ℝ) :
    C.MapsTo R (convolveCLM M) (C.orbitSelection π hc W t) (R.orbitSelection π hr Y t) := by
  intro a b u hu
  obtain ⟨N, he⟩ := C.exists_block_matrix R M a b u
  obtain ⟨P, hp⟩ := (C.prod d).exists_block_matrix (R.prod d) (twistOf π M) a b u
  have ha := hm a b u hu
  rw [hp] at ha
  rw [C.orbitSelection_of_preimages π hc a u (R.H b) hu (hr b) (hl b), he]
  apply map_twistedSelection (hr b) N
    (V := diagonalImage (fun i => π (R.t b i))⁻¹ (Y b))
  intro x hx
  rw [mem_diagonalImage, inv_inv] at hx ⊢
  rw [← C.block_diagonalAction π R M a b u N he P hp]
  exact ha _ hx

include hc hr hl in
theorem le_twist_of_preimages
    (hs : RespectsStabilizers label row (convolveCLM M))
    (ha : (C.prod d).AttainsMinimum (R.prod d) (convolveCLM (twistOf π M))) :
    d * vnRank M ≤ vnRank (twistOf π M) := by
  rw [vnRank_eq_vnDim, vnRank_eq_vnDim, opRange_eq_range, opRange_eq_range]
  obtain ⟨W, Y, hm, he⟩ := ha
  have hi (t : ℝ) := C.rank_le R _ (convolveCLM_commutes M) hs
    (C.mapsTo_of_preimages π R hc hr M hl (W := W) (Y := Y) hm t)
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
