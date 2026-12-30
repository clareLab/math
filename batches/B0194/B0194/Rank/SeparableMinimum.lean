module

public import B0194.Rank.InducedInclusion
public import B0194.Rank.SeparableSupport
public import B0194.Rank.SimultaneousSelection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace

universe u

variable {G L : Type u} [Group G] [Group L]

theorem selection_target {ι H : Type u} [Group H] [Fintype ι] {i : H →* L}
    (hi : Function.Injective i) (W : InvariantSubspace ι H)
    (hs : W = ⊤ ∨ IsSeparableSubgroup i.range) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    induced hi (restrictedSpace hi (selection (induced hi W) t)) = selection (induced hi W) t := by
  rcases hs with rfl | hs
  · rw [induced_top]
    have he : selection (⊤ : InvariantSubspace ι L) t = ⊤ := by
      rcases ht.2.eq_or_lt with rfl | he
      · exact selection_self_one IsPP.top.closure
      · exact selection_self IsPP.top.closure ht.1 he
    have hu : restrictedSpace hi (⊤ : InvariantSubspace ι L) = ⊤ := by
      apply top_unique
      intro x _
      change homExtend hi ι x ∈ (⊤ : InvariantSubspace ι L).1
      rw [val_top]
      exact Submodule.mem_top
    rw [he, hu, induced_top]
  · exact selection_induced_separable hi hs W t

namespace OrbitCoordinates

variable {V V' : Type*} [MulAction G V] [MulAction G V']
  {ι ρ : Type u} {label : ι → V} {row : ρ → V'}
  (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  (f : G →* L) (hc : ∀ a, Function.Injective (f.comp (C.H a).subtype))
  (hr : ∀ b, Function.Injective (f.comp (R.H b).subtype))

def targetSpace (W : C.Family) (a : C.A) : InvariantSubspace (C.J a) L :=
  induced (hc a) (W a)

def targetSelection (W : C.Family) (t : ℝ) (a : C.A) : InvariantSubspace (C.J a) L :=
  PPSubspace.selection (C.targetSpace f hc W a) t

def sourceSelection (W : C.Family) (t : ℝ) : C.Family :=
  fun a => restrictedSpace (hc a) (C.targetSelection f hc W t a)

def targetTotal (W : C.Family) (t : ℝ) := ∑ a, dim (C.targetSelection f hc W t a)

theorem targetTotal_denominator (W : C.Family) (t : ℝ) {d : ℕ} (hd : RankDenominator L d)
    (hp : 0 < d) : ∃ z : ℤ, (d : ℝ) * C.targetTotal f hc W t = z := by
  choose z hz using fun a => (selection_mem (C.targetSpace f hc W a) t).dimension hd hp
  refine ⟨∑ a, z a, ?_⟩
  rw [targetTotal, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ => hz a

theorem exists_targetSelection {d : ℕ} (hd : RankDenominator L d) (hp : 0 < d)
    (W : C.Family) (Y : R.Family) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, R.targetTotal f hr Y t - C.targetTotal f hc W t ≤
      R.total Y - C.total W := by
  let J := Sum.elim C.J R.J
  let _ : ∀ i, Fintype (J i) := fun i => Sum.rec (motive := fun i => Fintype (J i))
    (fun a => C.finiteJ a) (fun b => R.finiteJ b) i
  let Z : ∀ i, InvariantSubspace (J i) L :=
    Sum.rec (motive := fun i => InvariantSubspace (J i) L)
      (C.targetSpace f hc W) (R.targetSpace f hr Y)
  let w : C.A ⊕ R.A → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)
  obtain ⟨t, ht, he⟩ := weighted_selection hd hp Z w
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at he
  change (∑ a, -1 * dim (C.targetSelection f hc W t a)) +
    (∑ b, 1 * dim (R.targetSelection f hr Y t b)) ≤
    (∑ a, -1 * dim (induced (hc a) (W a))) + ∑ b, 1 * dim (induced (hr b) (Y b)) at he
  simp only [neg_one_mul, one_mul, Finset.sum_neg_distrib, dim_induced] at he
  refine ⟨t, ht, ?_⟩
  rw [sub_eq_neg_add, sub_eq_neg_add]
  exact he

variable [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
  {W : C.Family} {Y : R.Family}

theorem mapsTo_sourceSelection (h : C.MapsTo R (convolveCLM M) W Y)
    (hs : ∀ a, W a = ⊤ ∨ IsSeparableSubgroup (f.comp (C.H a).subtype).range)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    C.MapsTo R (convolveCLM M) (C.sourceSelection f hc W t) (R.sourceSelection f hr Y t) := by
  intro a b u hu
  let j := C.inclusion a u hu
  have hj : Function.Injective j := C.inclusion_injective a u hu
  let k := (f.comp (R.H b).subtype).comp j
  have hk : Function.Injective k := (hr b).comp hj
  have he (x : C.H a) : k x = (f u)⁻¹ * f x * ((f u)⁻¹)⁻¹ := by
    change f (u⁻¹ * (x : G) * u) = _
    rw [map_mul, map_mul, map_inv, inv_inv]
  have hx : induced (hr b) (induced hj (C.sourceSelection f hc W t a)) =
      PPSubspace.selection (induced (hr b) (induced hj (W a))) t := by
    rw [induced_induced, induced_induced]
    exact translate_selected_induced (hc a) hk _ he _ _ _ (selection_target (hc a) _ (hs a) ht)
  obtain ⟨A, hA⟩ := C.exists_block_matrix R M a b u
  have hm := h a b u hu
  rw [hA] at hm ⊢
  have ha := (induced_mapInv_le_iff (hr b) A (induced hj (W a)) (Y b)).mpr hm
  let B := A.map (MonoidAlgebra.mapDomain (f.comp (R.H b).subtype))
  have hb := matrix_selection B (W := induced (hr b) (induced hj (W a)))
    (V := induced (hr b) (Y b)) ha t
  rw [← hx] at hb
  intro x hxx
  have hy := hb _ (homExtend_mem_induced (hr b) _ hxx)
  have he' : convolveCLM B (homExtend (hr b) (C.J a) x) =
      homExtend (hr b) (R.J b) (convolveCLM A x) := by
    have hv := homRestrict_convolveCLM (hr b) A (homExtend (hr b) (C.J a) x)
    rw [homRestrict_homExtend] at hv
    refine lp.ext (funext fun p => ?_)
    obtain ⟨r, l⟩ := p
    by_cases hl : l ∈ (f.comp (R.H b).subtype).range
    · obtain ⟨z, rfl⟩ := hl
      rw [homExtend_apply_self]
      exact congrArg (fun y : L2 (R.J b × R.H b) => (y : _ → ℂ) (r, z)) hv
    · rw [homExtend_apply_of_not_mem (hr b) _ _ hl, convolveCLM_apply, convolve_eq_sum_lmul]
      refine Finset.sum_eq_zero fun q _ => ?_
      unfold B
      rw [Matrix.map_apply]
      generalize A r q = v
      induction v using MonoidAlgebra.induction_linear with
      | zero => rw [MonoidAlgebra.mapDomain_zero, lmul_zero_left]; rfl
      | add a b ha hb =>
        rw [MonoidAlgebra.mapDomain_add, lmul_add_left, Pi.add_apply, ha, hb, add_zero]
      | single z c =>
        rw [MonoidAlgebra.mapDomain_single, lmul_single]
        dsimp only
        rw [homExtend_apply_of_not_mem (hr b) x q, mul_zero]
        exact mt (((f.comp (R.H b).subtype).range.mul_mem_cancel_left
          ((f.comp (R.H b).subtype).range.inv_mem ⟨z, rfl⟩)).mp) hl
  rw [he'] at hy
  exact hy

end OrbitCoordinates

end B0194
