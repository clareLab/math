module

public import B0194.Lattice.OrbitOperator
public import B0194.Lattice.TwistedSelection

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

variable {G V V' ι ρ : Type*} [Group G] [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  (M : L2 (ι × G) →L[ℂ] L2 (ρ × G))

def total (W : C.Family) : ℝ := ∑ a, InvariantSubspace.dim (W a)

def images (hM : CommutesWithRightTranslations M) (W : C.Family) : R.Family :=
  fun b => ⨆ a, ⨆ u, ⨆ hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ R.H b,
    mapInv (C.block R M a b u) (C.block_commutes R M hM a b u)
      (induced (C.inclusion_injective a u hu) (W a))

theorem images_le_iff (hM : CommutesWithRightTranslations M) (W : C.Family) (Y : R.Family) :
    C.images R M hM W ≤ Y ↔ C.MapsTo R M W Y := by
  change (∀ b, C.images R M hM W b ≤ Y b) ↔ _
  simp only [images, iSup_le_iff, mapInv_le_iff]
  exact ⟨fun h a b => h b a, fun h b a => h a b⟩

theorem total_mono {W Z : C.Family} (h : W ≤ Z) : C.total W ≤ C.total Z :=
  Finset.sum_le_sum fun a _ => vnDim_mono (h a)

variable [Fintype ι] [Fintype ρ]

theorem total_eq (W : C.Family) : C.total W = vnDim (C.assemble W).1 :=
  (C.dim_assemble W).symm

theorem codimension_eq (W : C.Family) :
    (Fintype.card ι : ℝ) - C.total W =
      ∑ a, ((Fintype.card (C.J a) : ℝ) - InvariantSubspace.dim (W a)) := by
  rw [← Fintype.card_congr C.e, Fintype.card_sigma, Nat.cast_sum, Finset.sum_sub_distrib]
  rfl

def AttainsMinimum : Prop :=
  ∃ (W : C.Family) (Y : R.Family), C.MapsTo R M W Y ∧
    vnDim M.range = (Fintype.card ι : ℝ) - C.total W + R.total Y

theorem attainsMinimum_of_projection (D : InvariantSubspace ι G) (Z : InvariantSubspace ρ G)
    (hd : ∀ v, ∀ x ∈ D.1, l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ D.1)
    (hz : ∀ v, ∀ x ∈ Z.1, l2Select {p : ρ × G | p.2⁻¹ • row p.1 = v} x ∈ Z.1)
    (hm : ∀ x ∈ D.1, M x ∈ Z.1)
    (he : vnDim M.range = (Fintype.card ι : ℝ) - vnDim D.1 + vnDim Z.1) :
    C.AttainsMinimum R M := by
  obtain ⟨W, rfl⟩ := C.exists_assemble D hd
  obtain ⟨Y, rfl⟩ := R.exists_assemble Z hz
  exact ⟨W, Y, C.mapsTo_of_assemble R M hm, by rw [total_eq, total_eq, he]⟩

theorem rank_le (hM : CommutesWithRightTranslations M) (hs : RespectsStabilizers label row M)
    {W : C.Family} {Y : R.Family} (h : C.MapsTo R M W Y) :
    vnDim M.range ≤ (Fintype.card ι : ℝ) - C.total W + R.total Y := by
  rw [total_eq, total_eq]
  let D := C.assemble W
  have ha := vnDim_range_add_vnDim_ker M hM
  have hb := vnDim_map_add_vnDim_ker_inf M hM D.1 D.2.1 D.2.2
  have hc := vnDim_mono (show M.ker ⊓ D.1 ≤ M.ker from inf_le_left)
  have he := vnDim_mono (show D.1.map M.toLinearMap ≤ (R.assemble Y).1 from by
    rintro _ ⟨x, hx, rfl⟩
    exact C.assemble_mapsTo R M hM hs h x hx)
  change vnDim M.range ≤ (Fintype.card ι : ℝ) - vnDim D.1 + _
  linarith

theorem minimum_formula (hM : CommutesWithRightTranslations M)
    (hs : RespectsStabilizers label row M) (ha : C.AttainsMinimum R M) :
    IsLeast (Set.range fun W : C.Family =>
      (∑ a, ((Fintype.card (C.J a) : ℝ) - InvariantSubspace.dim (W a))) +
        R.total (C.images R M hM W)) (vnDim M.range) := by
  have h (W : C.Family) := C.rank_le R M hM hs
    ((C.images_le_iff R M hM W _).mp le_rfl)
  constructor
  · obtain ⟨W, Y, hy, he⟩ := ha
    refine ⟨W, ?_⟩
    dsimp only
    rw [← C.codimension_eq W]
    have hi := R.total_mono ((C.images_le_iff R M hM W Y).mpr hy)
    exact le_antisymm (by linarith) (h W)
  · rintro _ ⟨W, rfl⟩
    dsimp only
    rw [← C.codimension_eq W]
    exact h W

end B0194.OrbitCoordinates
