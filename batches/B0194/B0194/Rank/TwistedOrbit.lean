module

public import B0194.Rank.TwistedCoefficients

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open InvariantSubspace PPSubspace Matrix Filter Topology

universe u

variable {G ι ρ : Type u} [Group G] {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
  {V V' : Type*} [MulAction G V] [MulAction G V'] {label : ι → V} {row : ρ → V'}
  (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  (hc : ∀ a, Twists (π.comp (C.H a).subtype))
  (hr : ∀ b, Twists (π.comp (R.H b).subtype))

def orbitSelection (W : ∀ a, InvariantSubspace (C.J a × Fin d) (C.H a)) (t : ℝ) :
    C.Family :=
  fun a => (twistedSelection (hc a)
    (diagonalImage (fun i => π (C.t a i))⁻¹ (W a)) t).1

theorem orbitSelection_average (W : ∀ a, InvariantSubspace (C.J a × Fin d) (C.H a)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      C.total (C.orbitSelection π hc W ((k : ℝ) / n))) / n) atTop
        (𝓝 ((C.prod d).total W / d)) := by
  have he (n : ℕ) : (∑ k ∈ Finset.range n, C.total (C.orbitSelection π hc W ((k : ℝ) / n))) / n =
      ∑ a : C.A, (∑ k ∈ Finset.range n, dim (C.orbitSelection π hc W ((k : ℝ) / n) a)) / n := by
    unfold total
    rw [Finset.sum_comm, Finset.sum_div]
  simp only [he]
  have hw : (C.prod d).total W = ∑ a : C.A, dim (W a) := rfl
  rw [hw, Finset.sum_div]
  apply tendsto_finsetSum
  intro a _
  have ht := twistedSelection_average (hc a) (diagonalImage (fun i => π (C.t a i))⁻¹ (W a))
  rw [dim_diagonalImage] at ht
  exact ht

theorem orbitSelection_induced (a : C.A) (u : G) (K : Subgroup G)
    (hu : ∀ g : C.H a, u⁻¹ * (g : G) * u ∈ K) (hk : Twists (π.comp K.subtype))
    (hl : (∀ S : Finset K, ∃ L : Subgroup K, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
      Function.Surjective (C.inclusion a u hu))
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
  rcases hl with hl | hl
  · rw [twistedSelection_induced _ hk hj _ t hl, twistedSelection_conjHom B (hc a) hj he]
    rfl
  rw [twistedSelection_induced_of_surjective _ hk hj _ t hl,
    twistedSelection_conjHom B (hc a) hj he]
  rfl

end B0194.OrbitCoordinates
