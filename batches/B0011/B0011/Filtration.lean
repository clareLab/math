module

public import B0011.Statements.Main
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Pointwise

@[expose] public section

universe u

namespace B0011

open Module Pointwise

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

noncomputable def subspaceDistance {n : ℕ} (U V : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) V -
    2 * Module.finrank (ZMod 2) ↥(U ⊓ V)

theorem inf_univ_fin_succ {α : Type*} [SemilatticeInf α] [OrderTop α] {m : ℕ}
    (g : Fin (m + 1) → α) :
    Finset.univ.inf g = g 0 ⊓ Finset.univ.inf fun j : Fin m => g j.succ := by
  rw [Fin.univ_succ, Finset.inf_cons, Finset.inf_map]
  rfl

theorem strictMono_affine (t : ℝ) (ht : 0 < t) :
    StrictMono fun w : ℝ => 1 / 2 + t * (w - 1 / 2) :=
  fun x y hxy => by
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (1 / 2)) ht
    linarith

namespace RealFiltration

variable (f : RealFiltration K E)

theorem weight_zero : f.weight 0 = ⊤ :=
  (f.weight_eq_top_iff 0).2 rfl

theorem le_weight_add {t : WithTop ℝ} {u v : E} (hu : t ≤ f.weight u) (hv : t ≤ f.weight v) :
    t ≤ f.weight (u + v) :=
  (le_min hu hv).trans (f.min_le_weight_add u v)

def level (t : ℝ) : Submodule K E where
  carrier := {v | (t : WithTop ℝ) ≤ f.weight v}
  zero_mem' := by simp [f.weight_zero]
  add_mem' := fun {u v} hu hv => (le_min hu hv).trans (f.min_le_weight_add u v)
  smul_mem' c v hv := by
    by_cases hc : c = 0
    · simp [hc, f.weight_zero]
    · simpa [f.weight_smul c v hc] using hv

def strictLevel (t : ℝ) : Submodule K E where
  carrier := {v | (t : WithTop ℝ) < f.weight v}
  zero_mem' := by simp [f.weight_zero]
  add_mem' := fun {u v} hu hv => (lt_min hu hv).trans_le (f.min_le_weight_add u v)
  smul_mem' c v hv := by
    by_cases hc : c = 0
    · simp [hc, f.weight_zero]
    · simpa [f.weight_smul c v hc] using hv

noncomputable def homothety (t : ℝ) (ht : 0 < t) : RealFiltration K E where
  weight v := WithTop.map (fun w => 1 / 2 + t * (w - 1 / 2)) (f.weight v)
  weight_eq_top_iff v := by
    rw [WithTop.map_eq_top_iff]
    exact f.weight_eq_top_iff v
  weight_smul c v hc := by
    rw [f.weight_smul c v hc]
  min_le_weight_add u v := by
    have hm : Monotone (WithTop.map fun w : ℝ => 1 / 2 + t * (w - 1 / 2)) :=
      WithTop.monotone_map_iff.2 (strictMono_affine t ht).monotone
    rw [← hm.map_min]
    exact hm (f.min_le_weight_add u v)

def WeightsInUnitInterval : Prop :=
  ∀ v, v ≠ 0 → f.weight v ∈ Set.Icc (0 : WithTop ℝ) 1

theorem weight_ne_top {v : E} (hv : v ≠ 0) : f.weight v ≠ ⊤ :=
  fun h => hv ((f.weight_eq_top_iff v).1 h)

theorem weight_neg (v : E) : f.weight (-v) = f.weight v := by
  rw [← neg_one_smul K v, f.weight_smul _ _ (neg_ne_zero.2 one_ne_zero)]

theorem weight_add_eq_left {u v : E} (h : f.weight u < f.weight v) :
    f.weight (u + v) = f.weight u := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) (f.le_weight_add le_rfl h.le)
  have h1 := f.min_le_weight_add (u + v) (-v)
  rw [add_neg_cancel_right, f.weight_neg] at h1
  exact absurd (lt_min hlt h) (not_lt.2 h1)

theorem level_anti {s t : ℝ} (h : s ≤ t) : f.level t ≤ f.level s :=
  fun _ hv => (WithTop.coe_le_coe.2 h).trans hv

def restrict (H : Submodule K E) : RealFiltration K H where
  weight h := f.weight (h : E)
  weight_eq_top_iff h := by
    rw [f.weight_eq_top_iff, Submodule.coe_eq_zero]
  weight_smul c h hc := by
    rw [Submodule.coe_smul, f.weight_smul _ _ hc]
  min_le_weight_add u v := by
    rw [Submodule.coe_add]
    exact f.min_le_weight_add u v

theorem finite_range_weight [FiniteDimensional K E] : (Set.range f.weight).Finite := by
  have hanti : StrictAntiOn (fun t : ℝ => finrank K (f.level t))
      {t : ℝ | ∃ v, f.weight v = t} := by
    rintro s ⟨u, hu⟩ t ⟨w, -⟩ hst
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (f.level_anti hst.le) ?_)
    intro heq
    have hus : u ∈ f.level s := hu.symm.le
    have hut : u ∈ f.level t := heq ▸ hus
    have h2 : (t : WithTop ℝ) ≤ s := by
      have h3 : (t : WithTop ℝ) ≤ f.weight u := hut
      rwa [hu] at h3
    exact absurd (WithTop.coe_le_coe.1 h2) (not_le.2 hst)
  have hS : {t : ℝ | ∃ v, f.weight v = t}.Finite := by
    refine Set.Finite.of_finite_image ((Set.finite_Iic (finrank K E)).subset ?_) hanti.injOn
    rintro _ ⟨t, -, rfl⟩
    exact Submodule.finrank_le _
  refine ((hS.image ((↑) : ℝ → WithTop ℝ)).insert ⊤).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : f.weight v = ⊤
  · exact Set.mem_insert_iff.2 (Or.inl hv)
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hv
    exact Set.mem_insert_iff.2 (Or.inr ⟨t, ⟨v, ht.symm⟩, ht⟩)

theorem exists_weight_max [FiniteDimensional K E] [Nontrivial E] :
    ∃ v : E, v ≠ 0 ∧ ∀ w, f.weight v < f.weight w → w = 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hfin : (Set.range f.weight \ {⊤}).Finite :=
    f.finite_range_weight.subset Set.sdiff_subset
  obtain ⟨x, ⟨⟨v, rfl⟩, hxtop⟩, hmax⟩ :=
    Set.exists_max_image _ id hfin ⟨f.weight u, ⟨u, rfl⟩, f.weight_ne_top hu⟩
  refine ⟨v, fun hv => hxtop ?_, fun w hw => ?_⟩
  · rw [hv]
    exact f.weight_zero
  · by_contra hw0
    exact absurd (hmax (f.weight w) ⟨⟨w, rfl⟩, f.weight_ne_top hw0⟩) (not_le.2 hw)

theorem weight_smul_add_of_strictLevel_le {v : E} {t : ℝ} (hv : f.weight v = t)
    {H : Submodule K E} (hS : f.strictLevel t ≤ H) (hvH : v ∉ H) {a : K} (ha : a ≠ 0)
    {h : E} (hh : h ∈ H) : f.weight (a • v + h) = min (f.weight v) (f.weight h) := by
  have hav : f.weight (a • v) = f.weight v := f.weight_smul a v ha
  rcases lt_trichotomy (f.weight v) (f.weight h) with hlt | heq | hgt
  · rw [min_eq_left hlt.le]
    exact (f.weight_add_eq_left (hav.trans_lt hlt)).trans hav
  · rw [← heq, min_self]
    refine le_antisymm (not_lt.1 fun hlt => ?_) (f.le_weight_add hav.ge heq.le)
    have h2 : (t : WithTop ℝ) < f.weight (a • v + h) := by
      rwa [hv] at hlt
    have hmem : a • v + h ∈ H := hS h2
    have hav' : a • v ∈ H := by
      simpa using H.sub_mem hmem hh
    exact hvH ((H.smul_mem_iff ha).1 hav')
  · rw [min_eq_right hgt.le, add_comm]
    exact f.weight_add_eq_left (hgt.trans_eq hav.symm)

end RealFiltration

open RealFiltration

open Classical in
theorem isAdaptedBasis_iff_sum {ι : Type*} [Fintype ι] (f : RealFiltration K E)
    (b : Module.Basis ι K E) :
    IsAdaptedBasis f b ↔ ∀ c : ι → K, f.weight (∑ i, c i • b i) =
      Finset.univ.inf fun i => if c i = 0 then ⊤ else f.weight (b i) := by
  have key : ∀ c : ι →₀ K, b.repr.symm c = ∑ i, c i • b i := fun c => by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ fun i => zero_smul K (b i)]
  have hinf : ∀ c : ι →₀ K, c.support.inf (fun i => f.weight (b i)) =
      Finset.univ.inf fun i => if c i = 0 then ⊤ else f.weight (b i) := fun c => by
    apply le_antisymm
    · refine Finset.le_inf fun i _ => ?_
      split_ifs with hi
      · exact le_top
      · exact Finset.inf_le (Finsupp.mem_support_iff.2 hi)
    · refine Finset.le_inf fun i hi => (Finset.inf_le (Finset.mem_univ i)).trans ?_
      rw [ite_eq_right (Finsupp.mem_support_iff.1 hi)]
  constructor
  · intro h c
    have := h (Finsupp.equivFunOnFinite.symm c)
    rw [key, hinf] at this
    simpa using this
  · intro h c
    rw [key, hinf]
    exact h c

theorem level_eq_span_of_isAdaptedBasis {ι : Type*} {f : RealFiltration K E}
    {b : Module.Basis ι K E} (hb : IsAdaptedBasis f b) (t : ℝ) :
    f.level t = Submodule.span K (b '' {i | (t : WithTop ℝ) ≤ f.weight (b i)}) := by
  apply le_antisymm
  · intro v hv
    rw [b.mem_span_image]
    intro i hi
    have h1 := hb (b.repr v)
    rw [b.repr.symm_apply_apply] at h1
    have h2 : (t : WithTop ℝ) ≤ f.weight v := hv
    exact Finset.le_inf_iff.1 (h2.trans_eq h1) i hi
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hi

open Classical in
theorem isAdaptedBasis_mkFinCons (f : RealFiltration K E) {m : ℕ} {v : E} {t : ℝ}
    (hv : f.weight v = t) {H : Submodule K E} (hS : f.strictLevel t ≤ H)
    (b : Module.Basis (Fin m) K H) (hb : IsAdaptedBasis (f.restrict H) b)
    (hli : ∀ c : K, ∀ x ∈ H, c • v + x = 0 → c = 0)
    (hsp : ∀ z : E, ∃ c : K, z + c • v ∈ H) :
    IsAdaptedBasis f (Module.Basis.mkFinCons v b hli hsp) := by
  have hvH : v ∉ H := fun hvH => one_ne_zero (hli 1 (-v) (H.neg_mem hvH) (by simp))
  rw [isAdaptedBasis_iff_sum] at hb ⊢
  intro c
  have hsplit : ∑ i, c i • (Module.Basis.mkFinCons v b hli hsp) i =
      c 0 • v + ((∑ j, c j.succ • b j : H) : E) := by
    simp [Fin.sum_univ_succ]
  have hrest : f.weight ((∑ j, c j.succ • b j : H) : E) =
      Finset.univ.inf fun j => if c j.succ = 0 then ⊤ else f.weight (b j : E) :=
    hb fun j => c j.succ
  rw [hsplit, inf_univ_fin_succ]
  simp only [Module.Basis.coe_mkFinCons, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  by_cases h0 : c 0 = 0
  · rw [h0, zero_smul, zero_add, ite_eq_left rfl, top_inf_eq]
    exact hrest
  · rw [ite_eq_right h0,
      f.weight_smul_add_of_strictLevel_le hv hS hvH h0 (Submodule.coe_mem _), hrest]

theorem exists_common_adapted_basis_of_finrank_eq (m : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = m → ∀ f g : RealFiltration K V,
        ∃ b : Module.Basis (Fin m) K V, IsAdaptedBasis f b ∧ IsAdaptedBasis g b := by
  induction m with
  | zero =>
    intro V _ _ _ hV f g
    refine ⟨Module.finBasisOfFinrankEq K V hV, ?_, ?_⟩ <;>
      simp [isAdaptedBasis_iff_sum, RealFiltration.weight_zero]
  | succ m ih =>
    intro V _ _ _ hV f g
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    obtain ⟨v, hv0, hvmax⟩ := f.exists_weight_max
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (f.weight_ne_top hv0)
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (g.weight_ne_top hv0)
    have hvS : v ∉ g.strictLevel s := fun h => by
      have h' : (s : WithTop ℝ) < g.weight v := h
      rw [← hs] at h'
      exact lt_irrefl _ h'
    obtain ⟨φ, hφv, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvS inferInstance
    have hSg : g.strictLevel s ≤ LinearMap.ker φ := fun x hx => by
      have h1 : φ x ∈ (g.strictLevel s).map φ := Submodule.mem_map_of_mem hx
      rw [hmap, Submodule.mem_bot] at h1
      exact LinearMap.mem_ker.2 h1
    have hSf : f.strictLevel t ≤ LinearMap.ker φ := fun x hx => by
      have h1 : f.weight v < f.weight x := by
        rw [← ht]
        exact hx
      rw [hvmax x h1]
      exact Submodule.zero_mem _
    have hli : ∀ c : K, ∀ x ∈ LinearMap.ker φ, c • v + x = 0 → c = 0 := by
      intro c x hx hcx
      have h1 := congrArg φ hcx
      rw [map_add, map_smul, LinearMap.mem_ker.1 hx, map_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right hφv
    have hsp : ∀ z : V, ∃ c : K, z + c • v ∈ LinearMap.ker φ := fun z =>
      ⟨-(φ z / φ v), by
        rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, neg_mul,
          div_mul_cancel₀ _ hφv, add_neg_cancel]⟩
    have hH : finrank K (LinearMap.ker φ) = m := by
      have h1 := Module.finrank_eq_card_basis
        (Module.Basis.mkFinCons v (Module.finBasis K (LinearMap.ker φ)) hli hsp)
      rw [Fintype.card_fin, hV] at h1
      omega
    obtain ⟨b, hbf, hbg⟩ := ih hH (f.restrict (LinearMap.ker φ)) (g.restrict (LinearMap.ker φ))
    exact ⟨Module.Basis.mkFinCons v b hli hsp,
      isAdaptedBasis_mkFinCons f ht.symm hSf b hbf hli hsp,
      isAdaptedBasis_mkFinCons g hs.symm hSg b hbg hli hsp⟩

theorem exists_common_adapted_basis {n : ℕ} (f g : RealFiltration K (Fin n → K)) :
    ∃ b : Module.Basis (Fin n) K (Fin n → K), IsAdaptedBasis f b ∧ IsAdaptedBasis g b :=
  exists_common_adapted_basis_of_finrank_eq n (Module.finrank_fin_fun K) f g

theorem homothety_weight (f : RealFiltration K E) (t : ℝ) (ht : 0 < t) (v : E) :
    (f.homothety t ht).weight v = WithTop.map (fun w => 1 / 2 + t * (w - 1 / 2)) (f.weight v) :=
  rfl

theorem untopD_homothety_weight (f : RealFiltration K E) (t : ℝ) (ht : 0 < t) {v : E}
    (hv : v ≠ 0) :
    WithTop.untopD 0 ((f.homothety t ht).weight v) =
      1 / 2 + t * (WithTop.untopD 0 (f.weight v) - 1 / 2) := by
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.1 (f.weight_ne_top hv)
  rw [homothety_weight, ← hw, WithTop.map_coe, WithTop.untopD_coe, WithTop.untopD_coe]

theorem isAdaptedBasis_homothety_iff {ι : Type*} (f : RealFiltration K E) (t : ℝ)
    (ht : 0 < t) (b : Module.Basis ι K E) :
    IsAdaptedBasis (f.homothety t ht) b ↔ IsAdaptedBasis f b := by
  have hmono : Monotone (WithTop.map fun w : ℝ => 1 / 2 + t * (w - 1 / 2)) :=
    WithTop.monotone_map_iff.2 (strictMono_affine t ht).monotone
  have hinj : ∀ x y : WithTop ℝ, WithTop.map (fun w : ℝ => 1 / 2 + t * (w - 1 / 2)) x =
      WithTop.map (fun w : ℝ => 1 / 2 + t * (w - 1 / 2)) y → x = y :=
    fun _ _ h => WithTop.map_injective (strictMono_affine t ht).injective h
  have hinf : ∀ s : Finset ι,
      s.inf (fun i => WithTop.map (fun w : ℝ => 1 / 2 + t * (w - 1 / 2)) (f.weight (b i))) =
        WithTop.map (fun w : ℝ => 1 / 2 + t * (w - 1 / 2)) (s.inf fun i => f.weight (b i)) :=
    fun _ => (Finset.apply_inf_eq_inf_comp_of_linearOrder _ hmono rfl).symm
  constructor
  · intro h c
    exact hinj _ _ ((h c).trans (hinf _))
  · intro h c
    change WithTop.map (fun w : ℝ => 1 / 2 + t * (w - 1 / 2)) (f.weight (b.repr.symm c)) = _
    rw [h c]
    exact (hinf _).symm

theorem apartmentDist_homothety {ι : Type*} [Fintype ι] (f g : RealFiltration K E)
    (t : ℝ) (ht : 0 < t) (b : Module.Basis ι K E) :
    apartmentDist (f.homothety t ht) (g.homothety t ht) b = t * apartmentDist f g b := by
  unfold apartmentDist
  have hsum : ∑ i, (WithTop.untopD 0 ((f.homothety t ht).weight (b i)) -
      WithTop.untopD 0 ((g.homothety t ht).weight (b i))) ^ 2 =
      t ^ 2 * ∑ i, (WithTop.untopD 0 (f.weight (b i)) - WithTop.untopD 0 (g.weight (b i))) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [untopD_homothety_weight f t ht (b.ne_zero i),
      untopD_homothety_weight g t ht (b.ne_zero i)]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

theorem buildingDist_homothety {n : ℕ} (f g : RealFiltration K (Fin n → K)) (t : ℝ)
    (ht : 0 < t) :
    buildingDist (f.homothety t ht) (g.homothety t ht) = t * buildingDist f g := by
  unfold buildingDist
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg ht.le]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set, isAdaptedBasis_homothety_iff,
    apartmentDist_homothety, smul_eq_mul]
  constructor
  · rintro ⟨b, hf, hg, rfl⟩
    exact ⟨_, ⟨b, hf, hg, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, hf, hg, rfl⟩, rfl⟩
    exact ⟨b, hf, hg, rfl⟩

theorem exists_homothety_mem_Icc {m n : ℕ} (p : Fin m → RealFiltration K (Fin n → K)) :
    ∃ (t : ℝ) (ht : 0 < t), ∀ i, ((p i).homothety t ht).WeightsInUnitInterval := by
  have hfin : (⋃ i, Set.range (p i).weight).Finite :=
    Set.finite_iUnion fun i => (p i).finite_range_weight
  obtain ⟨R, hR⟩ := (hfin.image fun x => |WithTop.untopD 0 x|).bddAbove
  obtain ⟨R', hR'0, hR'⟩ : ∃ R' : ℝ, 0 ≤ R' ∧
      ∀ i v, |WithTop.untopD 0 ((p i).weight v)| ≤ R' :=
    ⟨max R 0, le_max_right R 0, fun i v => (mem_upperBounds.1 hR _
      (Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨i, v, rfl⟩))).trans (le_max_left R 0)⟩
  have hpos : (0 : ℝ) < 2 * R' + 1 := by linarith
  obtain ⟨t, ht, htR⟩ : ∃ t : ℝ, 0 < t ∧ t * (2 * R' + 1) = 1 :=
    ⟨1 / (2 * R' + 1), one_div_pos.2 hpos, one_div_mul_cancel hpos.ne'⟩
  refine ⟨t, ht, fun i v hv => ?_⟩
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.1 ((p i).weight_ne_top hv)
  have hwR := hR' i v
  rw [← hw, WithTop.untopD_coe, abs_le] at hwR
  rw [homothety_weight, ← hw, WithTop.map_coe]
  have h1 := mul_le_mul_of_nonneg_left hwR.1 ht.le
  have h2 := mul_le_mul_of_nonneg_left hwR.2 ht.le
  refine ⟨WithTop.coe_le_coe.2 ?_, WithTop.coe_le_coe.2 ?_⟩
  · nlinarith
  · nlinarith

end B0011
