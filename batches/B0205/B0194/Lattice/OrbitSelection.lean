module

public import B0194.Lattice.TwistSelection
public import B0194.Lattice.OrbitMinimum

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open Filter Topology

variable {G V V' ι ρ : Type*} [Group G] [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  {d : ℕ}

abbrev TwistFamilies (d : ℕ) := ∀ a, UnitaryTwistData (C.J a) (C.H a) d

def transform (F : C.TwistFamilies d) (W : C.Family) : (C.prod d).Family :=
  fun a : C.A => (F a).transform (W a)

def selection (F : C.TwistFamilies d) (W : (C.prod d).Family) (t : ℝ) : C.Family :=
  fun a => (F a).selection (W a) t

theorem total_transform (F : C.TwistFamilies d) (W : C.Family) :
    (C.prod d).total (C.transform F W) = d * C.total W := by
  rw [total, total, Finset.mul_sum]
  exact Finset.sum_congr rfl fun (a : C.A) _ => (F a).isDimScalingInfHom.dim_map (W a)

theorem selection_average (F : C.TwistFamilies d) (W : (C.prod d).Family) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      C.total (C.selection F W ((k : ℝ) / n))) / n) atTop (𝓝 ((C.prod d).total W / d)) := by
  have he (n : ℕ) : (∑ k ∈ Finset.range n, C.total (C.selection F W ((k : ℝ) / n))) / n =
      ∑ a : C.A, (∑ k ∈ Finset.range n,
        InvariantSubspace.dim ((F a).selection (W a) ((k : ℝ) / n))) / n := by
    unfold total
    rw [Finset.sum_comm, Finset.sum_div]
    rfl
  simp only [he]
  rw [total, Finset.sum_div]
  exact tendsto_finsetSum _ fun a _ => (F a).selection_average (W a)

variable (M : L2 (ι × G) →L[ℂ] L2 (ρ × G))
  (S : L2 ((ι × Fin d) × G) →L[ℂ] L2 ((ρ × Fin d) × G))
  (F : C.TwistFamilies d) (E : R.TwistFamilies d)

def Compatible : Prop :=
  ∀ a b u (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ R.H b),
    ∃ B : UnitaryTwistData (C.J a) (R.H b) d,
      (B.restrict (C.inclusion a u hu)).transform = (F a).transform ∧
      B.Intertwines (E b) (C.block R M a b u) ((C.prod d).block (R.prod d) S a b u)

variable {C R M S F E}

theorem Compatible.transform (hc : C.Compatible R M S F E) {W : C.Family} {Y : R.Family}
    (h : C.MapsTo R M W Y) :
    (C.prod d).MapsTo (R.prod d) S (C.transform F W) (R.transform E Y) := by
  intro (a : C.A) (b : R.A) u hu
  obtain ⟨B, he, hi⟩ := hc a b u hu
  have ht := hi.map _ _ (h a b u hu)
  rw [B.transform_induced, he] at ht
  exact ht

theorem Compatible.selection (hc : C.Compatible R M S F E)
    (hM : CommutesWithRightTranslations M) (hS : CommutesWithRightTranslations S)
    {W : (C.prod d).Family} {Y : (R.prod d).Family} (h : (C.prod d).MapsTo (R.prod d) S W Y)
    (t : ℝ) : C.MapsTo R M (C.selection F W t) (R.selection E Y t) := by
  intro a b u hu
  obtain ⟨B, he, hi⟩ := hc a b u hu
  have ht := hi.selection (C.block_commutes R M hM a b u)
    ((C.prod d).block_commutes (R.prod d) S hS a b u)
    (W := induced (C.inclusion_injective a u hu) (W a)) (Z := Y b) (h a b u hu) t
  erw [B.selection_induced (C.inclusion_injective a u hu) (W a),
    UnitaryTwistData.selection_eq_of_transform_eq _ he] at ht
  exact ht

variable [Fintype ι] [Fintype ρ]

theorem Compatible.rank_le (hc : C.Compatible R M S F E)
    (hS : CommutesWithRightTranslations S)
    (hs : RespectsStabilizers (fun i : ι × Fin d => label i.1) (fun j => row j.1) S)
    (ha : C.AttainsMinimum R M) : vnDim S.range ≤ d * vnDim M.range := by
  obtain ⟨W, Y, h, he⟩ := ha
  have h1 := (C.prod d).rank_le (R.prod d) S hS hs (hc.transform h)
  rw [total_transform, total_transform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h1
  rw [he]
  linarith

theorem Compatible.le_rank (hc : C.Compatible R M S F E)
    (hM : CommutesWithRightTranslations M) (hS : CommutesWithRightTranslations S)
    (hs : RespectsStabilizers label row M) (ha : (C.prod d).AttainsMinimum (R.prod d) S) :
    d * vnDim M.range ≤ vnDim S.range := by
  obtain ⟨W, Y, h, he⟩ := ha
  have hi (t : ℝ) := C.rank_le R M hM hs (hc.selection hM hS h t)
  have hl : vnDim M.range ≤ (Fintype.card ι : ℝ) - (C.prod d).total W / d +
      (R.prod d).total Y / d := by
    refine ge_of_tendsto
      ((tendsto_const_nhds.sub (C.selection_average F W)).add (R.selection_average E Y)) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => hi ((k : ℝ) / n)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hh
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    linarith
  by_cases hd : d = 0
  · subst d
    rw [Nat.cast_zero, zero_mul, ← vnDim_bot (ι := ρ × Fin 0) (G := G)]
    exact vnDim_mono bot_le
  have hp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [he, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp at hl
  linarith

end B0194.OrbitCoordinates
