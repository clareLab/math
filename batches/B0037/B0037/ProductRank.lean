module

public import B0037.ClosureRank
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

namespace B0037

open Module Statements Filter Topology

noncomputable section

universe u

section Avg

variable {S : Type*} [Ring S]

theorem isSylvester_avg {r₁ r₂ : Mat S → ℝ} (h₁ : IsSylvester r₁) (h₂ : IsSylvester r₂) :
    IsSylvester (fun A => (1 / 2 : ℝ) * r₁ A + (1 / 2 : ℝ) * r₂ A) := by
  obtain ⟨a1, a2, a3, a4⟩ := h₁
  obtain ⟨b1, b2, b3, b4⟩ := h₂
  refine ⟨?_, fun A B => ?_, fun A C B => ?_, fun A B => ?_⟩
  · dsimp only
    rw [a1, b1]
    norm_num
  · dsimp only
    rw [a2, b2]
    ring
  · dsimp only
    have h1 := a3 A C B
    have h2 := b3 A C B
    linarith
  · dsimp only
    have h1 := a4 A B
    have h2 := b4 A B
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

end Avg

variable (K : Type u) [Field K] [Fintype K]

abbrev SS := Tf K × S0 K

def rankS (A : Mat (SS K)) : ℝ :=
  (1 / 2 : ℝ) * rankT K (Mat.map Prod.fst A) + (1 / 2 : ℝ) * rank0 K (Mat.map Prod.snd A)

theorem rankS_isSylvester : IsSylvester (rankS K) :=
  isSylvester_avg
    (isSylvester_comp' Prod.fst rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (rankT_isRankFn K).syl)
    (isSylvester_comp' Prod.snd rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (rank0_isSylvester K))

theorem rankS_faithful (A : Mat (SS K)) (h : rankS K A = 0) : A.2.2 = 0 := by
  have h1 := (rankT_isRankFn K).nonneg (Mat.map Prod.fst A)
  have h2 := rank0_nonneg K (Mat.map Prod.snd A)
  unfold rankS at h
  have e1 : rankT K (Mat.map Prod.fst A) = 0 := by linarith
  have e2 : rank0 K (Mat.map Prod.snd A) = 0 := by linarith
  have f1 := rankT_faithful K _ e1
  have f2 := rank0_faithful K _ e2
  refine Matrix.ext fun i j => Prod.ext ?_ ?_
  · exact congrFun (congrFun f1 i) j
  · exact congrFun (congrFun f2 i) j

theorem SS_regular (x : SS K) : ∃ y : SS K, x * y * x = x := by
  obtain ⟨y1, hy1⟩ := Tf_regular K x.1
  obtain ⟨y2, hy2⟩ := rank0_regular K x.2
  exact ⟨(y1, y2), Prod.ext hy1 hy2⟩

def prodRankAlg : RankAlgebra.{u} K where
  carrier := SS K
  rank := rankS K
  isSylvester := rankS_isSylvester K
  faithful := rankS_faithful K
  regular := SS_regular K

def rho : (K × Kr K) →ₐ[K] SS K := AlgHom.prodMap (Algebra.ofId K (Tf K)) (rho0 K)

theorem rho_apply (x : K × Kr K) : rho K x = (algebraMap K (Tf K) x.1, rho0 K x.2) := rfl

section Folner

def sEnum : ℕ → S0 K := (exists_surjective_nat (S0 K)).choose

theorem sEnum_surj : Function.Surjective (sEnum K) :=
  (exists_surjective_nat (S0 K)).choose_spec

def sqrtDim (n : ℕ) : ℕ := Nat.sqrt (finrank K (tSpace K n))

theorem sqrtDim_mono : Monotone (sqrtDim K) :=
  fun _ _ h => Nat.sqrt_le_sqrt (finrank_tSpace_mono K h)

theorem tendsto_sqrtDim : Tendsto (sqrtDim K) atTop atTop := by
  have hs : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
  exact hs.comp (tendsto_finrank_tSpace K)

open Classical in
def vGens (n : ℕ) : Finset (S0 K) := insert 1 ((Finset.range (sqrtDim K n)).image (sEnum K))

def vSpace (n : ℕ) : Submodule K (S0 K) := Submodule.span K (vGens K n : Set (S0 K))

instance finiteDimensional_vSpace (n : ℕ) : FiniteDimensional K (vSpace K n) :=
  FiniteDimensional.span_finset K (vGens K n)

theorem finrank_vSpace_le (n : ℕ) : finrank K (vSpace K n) ≤ sqrtDim K n + 1 := by
  classical
  have h1 : finrank K (vSpace K n) ≤ (vGens K n).card := finrank_span_finset_le_card (vGens K n)
  have h2 : (vGens K n).card ≤ sqrtDim K n + 1 := by
    unfold vGens
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact Finset.card_image_le.trans (Finset.card_range _).le
  exact h1.trans h2

theorem vSpace_mono : Monotone (vSpace K) := by
  classical
  intro m n h
  refine Submodule.span_mono ?_
  intro x hx
  simp only [vGens, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
    Set.mem_image, Set.mem_Iio] at hx ⊢
  rcases hx with hx | ⟨i, hi, rfl⟩
  · exact Or.inl hx
  · exact Or.inr ⟨i, lt_of_lt_of_le hi (sqrtDim_mono K h), rfl⟩

theorem one_mem_vSpace (n : ℕ) : (1 : S0 K) ∈ vSpace K n := by
  classical
  refine Submodule.subset_span ?_
  simp [vGens]

theorem sEnum_mem_vSpace {j n : ℕ} (h : j < sqrtDim K n) : sEnum K j ∈ vSpace K n := by
  classical
  refine Submodule.subset_span ?_
  simp only [vGens, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
    Set.mem_image, Set.mem_Iio]
  exact Or.inr ⟨j, h, rfl⟩

def wSpace (n : ℕ) : Submodule K (SS K) := (tSpace K n).prod (vSpace K n)

theorem finrank_wSpace (n : ℕ) :
    finrank K (wSpace K n) = finrank K (tSpace K n) + finrank K (vSpace K n) := by
  unfold wSpace
  rw [(Submodule.prodEquiv (tSpace K n) (vSpace K n)).finrank_eq, Module.finrank_prod]

instance finiteDimensional_wSpace (n : ℕ) : FiniteDimensional K (wSpace K n) :=
  Module.Finite.equiv (Submodule.prodEquiv (tSpace K n) (vSpace K n)).symm

theorem wSpace_mono : Monotone (wSpace K) :=
  fun _ _ h => Submodule.prod_mono (tSpace_mono K h) (vSpace_mono K h)

theorem one_mem_wSpace : (1 : SS K) ∈ wSpace K 0 :=
  Submodule.mem_prod.mpr ⟨(tField K 0).one_mem, one_mem_vSpace K 0⟩

theorem exists_mem_wSpace (a : SS K) : ∃ n, a ∈ wSpace K n := by
  obtain ⟨i, hi⟩ := tEnum_surj K a.1
  obtain ⟨j, hj⟩ := sEnum_surj K a.2
  obtain ⟨n, hn1, hn2⟩ := ((tendsto_sqrtDim K).eventually_gt_atTop j).and (eventually_ge_atTop i)
    |>.exists
  refine ⟨n, Submodule.mem_prod.mpr ⟨?_, ?_⟩⟩
  · rw [← hi]
    exact tEnum_mem K hn2
  · rw [← hj]
    exact sEnum_mem_vSpace K hn1

theorem sup_map_le (a : SS K) {n : ℕ} (ha : a.1 ∈ tField K n) :
    wSpace K n ⊔ (wSpace K n).map (LinearMap.mulLeft K a) ≤
      (tSpace K n).prod (vSpace K n ⊔ (vSpace K n).map (LinearMap.mulLeft K a.2)) := by
  refine sup_le (Submodule.prod_mono le_rfl le_sup_left) ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hw1, hw2⟩ := Submodule.mem_prod.mp hw
  refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
  · exact (tField K n).mul_mem ha hw1
  · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hw2)

theorem finrank_sup_map_le (a : SS K) {n : ℕ} (ha : a.1 ∈ tField K n) :
    finrank K ↥(wSpace K n ⊔ (wSpace K n).map (LinearMap.mulLeft K a)) ≤
      finrank K (tSpace K n) + 2 * finrank K (vSpace K n) := by
  have : FiniteDimensional K
      ↥((tSpace K n).prod (vSpace K n ⊔ (vSpace K n).map (LinearMap.mulLeft K a.2))) :=
    Module.Finite.equiv (Submodule.prodEquiv _ _).symm
  have h1 := Submodule.finrank_mono (sup_map_le K a ha)
  rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod] at h1
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (vSpace K n)
    ((vSpace K n).map (LinearMap.mulLeft K a.2))
  have h3 := Submodule.finrank_map_le (LinearMap.mulLeft K a.2) (vSpace K n)
  omega

theorem le_finrank_sup_map (a : SS K) (n : ℕ) :
    finrank K (wSpace K n) ≤ finrank K ↥(wSpace K n ⊔ (wSpace K n).map (LinearMap.mulLeft K a)) :=
  Submodule.finrank_mono le_sup_left

theorem ratio_bound {x t v s : ℝ} (h1 : t + v ≤ x) (h2 : x ≤ t + 2 * v) (h3 : v ≤ s + 1)
    (h4 : s * s ≤ t) (h5 : 1 ≤ s) :
    1 ≤ x / (t + v) ∧ x / (t + v) ≤ 1 + 2 / s := by
  have hs : 0 < s := by linarith
  have hss : s ≤ s * s := le_mul_of_one_le_left hs.le h5
  have htv : 0 < t + v := by linarith
  refine ⟨(one_le_div htv).mpr h1, ?_⟩
  rw [div_le_iff₀ htv]
  have hvs : v * s ≤ 2 * (t + v) := by
    have := mul_le_mul_of_nonneg_right h3 hs.le
    nlinarith
  have h6 : v ≤ 2 / s * (t + v) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  have h7 : (1 + 2 / s) * (t + v) = (t + v) + 2 / s * (t + v) := by ring
  rw [h7]
  linarith

theorem ratio_bound_at (a : SS K) {n : ℕ} (ha : a.1 ∈ tField K n) (hn : 1 ≤ sqrtDim K n) :
    1 ≤ (finrank K ↥(wSpace K n ⊔ (wSpace K n).map (LinearMap.mulLeft K a)) : ℝ) /
        finrank K (wSpace K n) ∧
      (finrank K ↥(wSpace K n ⊔ (wSpace K n).map (LinearMap.mulLeft K a)) : ℝ) /
          finrank K (wSpace K n) ≤
        1 + 2 / ((sqrtDim K n : ℕ) : ℝ) := by
  have e := finrank_wSpace K n
  have h1 := le_finrank_sup_map K a n
  have h2 := finrank_sup_map_le K a ha
  have h3 := finrank_vSpace_le K n
  have h4 : sqrtDim K n * sqrtDim K n ≤ finrank K (tSpace K n) :=
    Nat.sqrt_le (finrank K (tSpace K n))
  rw [e] at h1 ⊢
  push_cast
  exact ratio_bound (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
    (by exact_mod_cast h4) (by exact_mod_cast hn)

theorem tendsto_finrank_wSpace_sup_div (a : SS K) :
    Tendsto (fun n => (finrank K ↥(wSpace K n ⊔ (wSpace K n).map (LinearMap.mulLeft K a)) : ℝ) /
      finrank K (wSpace K n)) atTop (𝓝 1) := by
  obtain ⟨n₀, hn₀⟩ := exists_mem_tField K a.1
  have hs : Tendsto (fun n => ((sqrtDim K n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sqrtDim K)
  have hup : Tendsto (fun n => 1 + 2 / ((sqrtDim K n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).div_atTop hs
    have h3 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add h2
    rwa [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop n₀, (tendsto_sqrtDim K).eventually_ge_atTop 1] with n hn hn1
    exact (ratio_bound_at K a (tField_mono K hn hn₀) hn1).1
  · filter_upwards [eventually_ge_atTop n₀, (tendsto_sqrtDim K).eventually_ge_atTop 1] with n hn hn1
    exact (ratio_bound_at K a (tField_mono K hn hn₀) hn1).2

end Folner

end

end B0037
