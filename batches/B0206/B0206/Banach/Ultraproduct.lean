module

public import B0206.Banach.LpNorm
public import B0206.Defs.Banach
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0206.Banach

open Filter Topology

noncomputable section

section Construction

variable {I : Type*} (𝒰 : Ultrafilter I) (Z : I → Type*) [∀ i, NormedAddCommGroup (Z i)]
  [∀ i, NormedSpace ℝ (Z i)]

def nullSubmodule : Submodule ℝ (lp Z ⊤) where
  carrier := {x | Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 0)}
  add_mem' {x y} hx hy := by
    show Tendsto (fun i => ‖(x + y) i‖) 𝒰 (𝓝 0)
    refine squeeze_zero (g := fun i => ‖x i‖ + ‖y i‖) (fun i => norm_nonneg _) (fun i => ?_)
      (by simpa using (show Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 0) from hx).add hy)
    rw [lp.coeFn_add, Pi.add_apply]
    exact norm_add_le _ _
  zero_mem' := by
    show Tendsto (fun i => ‖(0 : lp Z ⊤) i‖) 𝒰 (𝓝 0)
    simp
  smul_mem' c x hx := by
    show Tendsto (fun i => ‖(c • x) i‖) 𝒰 (𝓝 0)
    have h := (show Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 0) from hx).const_mul ‖c‖
    rw [mul_zero] at h
    refine h.congr fun i => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul]

instance isClosed_nullSubmodule : IsClosed (nullSubmodule 𝒰 Z : Set (lp Z ⊤)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  rw [Metric.mem_closure_iff] at hx
  show Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hx (ε / 2) (half_pos hε)
  have hy' : Tendsto (fun i => ‖y i‖) 𝒰 (𝓝 0) := hy
  filter_upwards [Metric.tendsto_nhds.1 hy' (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hi ⊢
  have h1 : ‖x i - y i‖ ≤ ‖x - y‖ := by
    have := lp.norm_apply_le_norm (p := ⊤) (by simp) (x - y) i
    rwa [lp.coeFn_sub, Pi.sub_apply] at this
  have h2 := norm_le_insert' (x i) (y i)
  rw [dist_eq_norm] at hxy
  linarith

abbrev Ultraproduct : Type _ := lp Z ⊤ ⧸ nullSubmodule 𝒰 Z

omit [∀ i, NormedSpace ℝ (Z i)] in
theorem exists_tendsto_norm (x : lp Z ⊤) : ∃ L, Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 L) := by
  obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ‖x‖)).ultrafilter_le_nhds'
    (𝒰.map fun i => ‖x i‖) (by
      rw [Ultrafilter.mem_map]
      exact Filter.univ_mem' fun i => ⟨norm_nonneg _, lp.norm_apply_le_norm (by simp) x i⟩)
  refine ⟨L, ?_⟩
  rwa [Ultrafilter.coe_map] at hL

theorem tendsto_norm_of_sub_mem {x y : lp Z ⊤} (h : x - y ∈ nullSubmodule 𝒰 Z) {L : ℝ}
    (hx : Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 L)) : Tendsto (fun i => ‖y i‖) 𝒰 (𝓝 L) := by
  have h' : Tendsto (fun i => ‖x i - y i‖) 𝒰 (𝓝 0) := by
    have h'' : Tendsto (fun i => ‖(x - y) i‖) 𝒰 (𝓝 0) := h
    simpa only [lp.coeFn_sub, Pi.sub_apply] using h''
  have hd : Tendsto (fun i => ‖x i‖ - ‖y i‖) 𝒰 (𝓝 0) :=
    squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _) h'
  simpa using hx.sub hd

theorem norm_mk_of_tendsto {x : lp Z ⊤} {L : ℝ} (hL : Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 L)) :
    ‖(Submodule.Quotient.mk x : Ultraproduct 𝒰 Z)‖ = L := by
  have hL0 : 0 ≤ L := ge_of_tendsto' hL fun i => norm_nonneg _
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hA : ∀ᶠ i in (𝒰 : Filter I), ‖x i‖ < L + η :=
      hL.eventually (gt_mem_nhds (lt_add_of_pos_right L hη))
    classical
    let y : ∀ i, Z i := fun i => if ‖x i‖ < L + η then x i else 0
    have hy : Memℓp y ⊤ := by
      rw [memℓp_infty_iff]
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨i, rfl⟩
      by_cases hi : ‖x i‖ < L + η
      · simp only [y, ite_eq_left hi]
        exact lp.norm_apply_le_norm (by simp) x i
      · simp only [y, ite_eq_right hi, norm_zero]
        exact norm_nonneg _
    have hmk : (Submodule.Quotient.mk x : Ultraproduct 𝒰 Z) =
        Submodule.Quotient.mk (⟨y, hy⟩ : lp Z ⊤) := by
      rw [Submodule.Quotient.eq]
      show Tendsto (fun i => ‖(x - ⟨y, hy⟩ : lp Z ⊤) i‖) 𝒰 (𝓝 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hA] with i hi
      show 0 = ‖(x - ⟨y, hy⟩ : lp Z ⊤) i‖
      rw [lp.coeFn_sub, Pi.sub_apply]
      show 0 = ‖x i - y i‖
      simp only [y, ite_eq_left hi, sub_self, norm_zero]
    rw [hmk]
    refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
    refine lp.norm_le_of_forall_le (by linarith) fun i => ?_
    show ‖y i‖ ≤ L + η
    by_cases hi : ‖x i‖ < L + η
    · simp only [y, ite_eq_left hi]
      exact hi.le
    · simp only [y, ite_eq_right hi, norm_zero]
      linarith
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨m, hm, hmlt⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : Ultraproduct 𝒰 Z) hε
    have hxm : x - m ∈ nullSubmodule 𝒰 Z := (Submodule.Quotient.eq _).1 hm.symm
    have hmL := tendsto_norm_of_sub_mem 𝒰 Z hxm hL
    have : L ≤ ‖m‖ := le_of_tendsto' hmL fun i => lp.norm_apply_le_norm (by simp) m i
    linarith

theorem tendsto_norm_mk (x : lp Z ⊤) :
    Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 ‖(Submodule.Quotient.mk x : Ultraproduct 𝒰 Z)‖) := by
  obtain ⟨L, hL⟩ := exists_tendsto_norm 𝒰 Z x
  rw [norm_mk_of_tendsto 𝒰 Z hL]
  exact hL

def toUltraproduct (x : ∀ i, Z i) : Ultraproduct 𝒰 Z := by
  classical
  exact if h : Memℓp x ⊤ then Submodule.Quotient.mk ⟨x, h⟩ else 0

theorem toUltraproduct_of_memℓp {x : ∀ i, Z i} (hx : Memℓp x ⊤) :
    toUltraproduct 𝒰 Z x = Submodule.Quotient.mk ⟨x, hx⟩ := by
  unfold toUltraproduct
  rw [dite_eq_left hx]

omit [∀ i, NormedSpace ℝ (Z i)] in
theorem memℓp_of_bounded {x : ∀ i, Z i} (hx : ∃ M, ∀ i, ‖x i‖ ≤ M) : Memℓp x ⊤ := by
  obtain ⟨M, hM⟩ := hx
  rw [memℓp_infty_iff]
  exact ⟨M, by rintro _ ⟨i, rfl⟩; exact hM i⟩

theorem toUltraproduct_sub {x y : ∀ i, Z i} (hx : Memℓp x ⊤) (hy : Memℓp y ⊤) :
    toUltraproduct 𝒰 Z (x - y) = toUltraproduct 𝒰 Z x - toUltraproduct 𝒰 Z y := by
  rw [toUltraproduct_of_memℓp 𝒰 Z hx, toUltraproduct_of_memℓp 𝒰 Z hy,
    toUltraproduct_of_memℓp 𝒰 Z (hx.sub hy), ← Submodule.Quotient.mk_sub]
  rfl

theorem tendsto_norm_toUltraproduct {x : ∀ i, Z i} (hx : Memℓp x ⊤) :
    Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 ‖toUltraproduct 𝒰 Z x‖) := by
  rw [toUltraproduct_of_memℓp 𝒰 Z hx]
  exact tendsto_norm_mk 𝒰 Z ⟨x, hx⟩

theorem coe_sum_smul {m : ℕ} (a : Fin m → ℝ) (x : Fin m → lp Z ⊤) (k : I) :
    (∑ j, a j • x j : lp Z ⊤) k = ∑ j, a j • x j k := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply]

theorem mk_sum_smul {m : ℕ} (a : Fin m → ℝ) (x : Fin m → lp Z ⊤) :
    (Submodule.Quotient.mk (∑ j, a j • x j) : Ultraproduct 𝒰 Z) =
      ∑ j, a j • (Submodule.Quotient.mk (x j) : Ultraproduct 𝒰 Z) := by
  rw [← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]

theorem matrixBound_ultraproduct {r s K : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (h : ∀ i, MatrixBound (Z i) r s K) : MatrixBound (Ultraproduct 𝒰 Z) r s K := by
  intro m n T c hT y
  choose x hx using fun j => Submodule.Quotient.mk_surjective _ (y j)
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hlim : ∀ i, Tendsto (fun k => ‖∑ j, T i j • x j k‖) 𝒰 (𝓝 ‖∑ j, T i j • y j‖) := by
    intro i
    have h1 := tendsto_norm_mk 𝒰 Z (∑ j, T i j • x j)
    rw [mk_sum_smul] at h1
    simp only [hx, coe_sum_smul] at h1
    exact h1
  have hlim' : ∀ j, Tendsto (fun k => ‖x j k‖) 𝒰 (𝓝 ‖y j‖) := by
    intro j
    have h1 := tendsto_norm_mk 𝒰 Z (x j)
    rwa [hx j] at h1
  have hL : Tendsto (fun k => (∑ i, ‖∑ j, T i j • x j k‖ ^ s) ^ (1 / s)) 𝒰
      (𝓝 ((∑ i, ‖∑ j, T i j • y j‖ ^ s) ^ (1 / s))) :=
    (tendsto_finsetSum _ fun i _ => (hlim i).rpow_const (Or.inr hs0.le)).rpow_const
      (Or.inr (one_div_pos.2 hs0).le)
  have hR : Tendsto (fun k => K * c * (∑ j, ‖x j k‖ ^ r) ^ (1 / r)) 𝒰
      (𝓝 (K * c * (∑ j, ‖y j‖ ^ r) ^ (1 / r))) :=
    ((tendsto_finsetSum _ fun j _ => (hlim' j).rpow_const (Or.inr hr0.le)).rpow_const
      (Or.inr (one_div_pos.2 hr0).le)).const_mul _
  exact le_of_tendsto_of_tendsto' hL hR fun k => h k m n T c hT (fun j => x j k)

theorem orthoBound_ultraproduct {N : ℕ} {K : ℝ} (h : ∀ i, OrthoBound (Z i) N K) :
    OrthoBound (Ultraproduct 𝒰 Z) N K := by
  intro U hU y
  choose x hx using fun j => Submodule.Quotient.mk_surjective _ (y j)
  have hlim : ∀ i, Tendsto (fun k => ‖∑ j, U i j • x j k‖) 𝒰 (𝓝 ‖∑ j, U i j • y j‖) := by
    intro i
    have h1 := tendsto_norm_mk 𝒰 Z (∑ j, U i j • x j)
    rw [mk_sum_smul] at h1
    simp only [hx, coe_sum_smul] at h1
    exact h1
  have hlim' : ∀ j, Tendsto (fun k => ‖x j k‖) 𝒰 (𝓝 ‖y j‖) := by
    intro j
    have h1 := tendsto_norm_mk 𝒰 Z (x j)
    rwa [hx j] at h1
  have hL : Tendsto (fun k => (∑ i, ‖∑ j, U i j • x j k‖ ^ 2) ^ (1 / 2 : ℝ)) 𝒰
      (𝓝 ((∑ i, ‖∑ j, U i j • y j‖ ^ 2) ^ (1 / 2 : ℝ))) :=
    (tendsto_finsetSum _ fun i _ => (hlim i).pow 2).rpow_const (Or.inr (by norm_num))
  have hR : Tendsto (fun k => K * (∑ j, ‖x j k‖ ^ 2) ^ (1 / 2 : ℝ)) 𝒰
      (𝓝 (K * (∑ j, ‖y j‖ ^ 2) ^ (1 / 2 : ℝ))) :=
    ((tendsto_finsetSum _ fun j _ => (hlim' j).pow 2).rpow_const
      (Or.inr (by norm_num))).const_mul _
  exact le_of_tendsto_of_tendsto' hL hR fun k => h k U hU (fun j => x j k)

end Construction

theorem ultraproductExists : ∀ (I : Type) (𝒰 : Ultrafilter I) (Z : I → Type)
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)] [∀ i, CompleteSpace (Z i)],
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (J : (∀ i, Z i) → Y),
      (∀ x y : ∀ i, Z i, (∃ M, ∀ i, ‖x i‖ ≤ M) → (∃ M, ∀ i, ‖y i‖ ≤ M) →
        J (x - y) = J x - J y) ∧
      (∀ x : ∀ i, Z i, (∃ M, ∀ i, ‖x i‖ ≤ M) → Filter.Tendsto (fun i => ‖x i‖) 𝒰 (nhds ‖J x‖)) ∧
      (∀ r s K : ℝ, 1 ≤ r → 1 ≤ s → (∀ i, MatrixBound (Z i) r s K) → MatrixBound Y r s K) ∧
      ∀ (N : ℕ) (K : ℝ), (∀ i, OrthoBound (Z i) N K) → OrthoBound Y N K := by
  intro I 𝒰 Z _ _ _
  refine ⟨Ultraproduct 𝒰 Z, inferInstance, inferInstance, inferInstance, toUltraproduct 𝒰 Z,
    fun x y hx hy => toUltraproduct_sub 𝒰 Z (memℓp_of_bounded Z hx) (memℓp_of_bounded Z hy),
    fun x hx => tendsto_norm_toUltraproduct 𝒰 Z (memℓp_of_bounded Z hx),
    fun r s K hr hs h => matrixBound_ultraproduct 𝒰 Z hr hs h,
    fun N K h => orthoBound_ultraproduct 𝒰 Z h⟩

end

end B0206.Banach
