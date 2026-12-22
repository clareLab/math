module

public import B0037.ProductRank

@[expose] public section

namespace B0037

open Module Statements Filter Topology

noncomputable section

universe u v w

section Indep

variable {R : Type v} [Ring R]

theorem iSupIndep_comap_subtype {M : Type*} [AddCommGroup M] [Module R M] (C : Submodule R M)
    {s : ℕ} {P : Fin s → Submodule R M} (hP : iSupIndep P) :
    iSupIndep fun i => (P i).comap C.subtype := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (x : M) ∈ P i := hx
  have hle : (⨆ (j) (_ : j ≠ i), (P j).comap C.subtype) ≤
      (⨆ (j) (_ : j ≠ i), P j).comap C.subtype :=
    iSup₂_le fun j hj => Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) => P j) j hj)
  have h2 : (x : M) ∈ ⨆ (j) (_ : j ≠ i), P j := hle hx'
  have h0 := (Submodule.disjoint_def.mp (iSupIndep_def.mp hP i)) _ h1 h2
  exact Subtype.ext h0

variable {K : Type u} [Field K] [Algebra K R]

theorem finrank_comap_subtype_le {M : Type*} [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower K R M] [FiniteDimensional K M] (C P : Submodule R M) :
    finrank K ↥(P.comap C.subtype) ≤ finrank K ↥P := by
  have e := Submodule.equivMapOfInjective C.subtype C.injective_subtype (P.comap C.subtype)
  rw [(e.restrictScalars K).finrank_eq]
  exact finrank_mono_restrictScalars (Submodule.map_comap_le _ _)

end Indep

variable (K : Type u) [Field K] [Fintype K]

abbrev RR := K × Kr K

instance finiteDimensional_Kr : FiniteDimensional K (Kr K) :=
  Module.Finite.of_injective (kronecker K 12).val.toLinearMap Subtype.val_injective

def ee : RR K := (0, 1)

omit [Fintype K] in
theorem ee_comm (r : RR K) : ee K * r = r * ee K := Prod.ext (by simp [ee]) (by simp [ee])

omit [Fintype K] in
theorem ee_idem : ee K * ee K = ee K := Prod.ext (by simp [ee]) (by simp [ee])

section Mod

variable {K}
variable (N : FinMod.{u, u, w} K (RR K))

def eLin : N.carrier →ₗ[RR K] N.carrier where
  toFun x := ee K • x
  map_add' := smul_add (ee K)
  map_smul' r x := by
    show ee K • r • x = r • ee K • x
    rw [smul_smul, smul_smul, ee_comm]

def eSub : Submodule (RR K) N.carrier := LinearMap.range (eLin N)

omit [Fintype K] in
theorem ee_smul_mem (x : N.carrier) : ee K • x ∈ eSub N := ⟨x, rfl⟩

omit [Fintype K] in
theorem ee_smul_of_mem {x : N.carrier} (hx : x ∈ eSub N) : ee K • x = x := by
  obtain ⟨y, rfl⟩ := hx
  show ee K • ee K • y = ee K • y
  rw [smul_smul, ee_idem]

abbrev eMod : FinMod.{u, u, w} K (RR K) := N.ofSubmodule (eSub N)

omit [Fintype K] in
theorem rankOn_eSub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (B : Matrix ι κ (RR K)) :
    rankOn K (eSub N) B = rankOn K N.carrier (B * Matrix.diagonal fun _ => ee K) := by
  have hD : ∀ x : κ → N.carrier,
      matAct (K := K) N.carrier (Matrix.diagonal fun _ : κ => ee K) x = fun k => ee K • x k := by
    intro x
    funext k
    rw [matAct_apply]
    simp [Matrix.diagonal_apply]
  have hrange : LinearMap.range (matAct (K := K) N.carrier (Matrix.diagonal fun _ : κ => ee K)) =
      LinearMap.range (inclPi K (eSub N) κ) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨fun k => ⟨ee K • x k, ee_smul_mem N (x k)⟩, ?_⟩
      rw [hD]
      rfl
    · rintro _ ⟨c, rfl⟩
      refine ⟨inclPi K (eSub N) κ c, ?_⟩
      rw [hD]
      funext k
      exact ee_smul_of_mem N (c k).2
  unfold rankOn
  rw [matAct_mul, LinearMap.range_comp, hrange, ← LinearMap.range_comp, matAct_inclPi,
    LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ (inclPi_injective (K := K) (eSub N) ι) _).finrank_eq

omit [Fintype K] in
theorem rankOn_ee : rankOn K N.carrier (of1 (ee K)) = finrank K (eSub N) := by
  have h := rankOn_eSub N (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) (RR K))
  rw [rankOn_one, Matrix.one_mul] at h
  have hd : (Matrix.diagonal fun _ : Fin (0 + 1) => ee K) = of1 (ee K) := by
    refine Matrix.ext fun i j => ?_
    have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
    subst hij
    simp [of1]
  rw [hd] at h
  rw [← h]
  simp

omit [Fintype K] in
theorem normRank_ee : normRank N ⟨0, 0, of1 (ee K)⟩ = (finrank K (eSub N) : ℝ) / N.dim := by
  rw [normRank_mk, rankOn_ee]

omit [Fintype K] in
theorem normRank_eMod (hN : 0 < N.dim) {a b : ℕ} (B : Matrix (Fin (a + 1)) (Fin (b + 1)) (RR K)) :
    normRank (eMod N) ⟨a, b, B⟩ =
      normRank N ⟨a, b, B * Matrix.diagonal fun _ => ee K⟩ / normRank N ⟨0, 0, of1 (ee K)⟩ := by
  have hd : (N.dim : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [normRank_ee, normRank_mk, normRank_mk, ← rankOn_eSub, div_div_div_cancel_right₀ hd]
  rfl

end Mod

section Limits

theorem rankS_def (A : Mat (SS K)) : rankS K A =
    (1 / 2 : ℝ) * rankT K (Mat.map Prod.fst A) + (1 / 2 : ℝ) * rank0 K (Mat.map Prod.snd A) :=
  rfl

theorem mat_map_mk {S S' : Type*} (f : S → S') {a b : ℕ}
    (X : Matrix (Fin (a + 1)) (Fin (b + 1)) S) :
    Mat.map f ⟨a, b, X⟩ = ⟨a, b, X.map f⟩ :=
  rfl

theorem rankS_ee : rankS K (Mat.map (rho K) ⟨0, 0, of1 (ee K)⟩) = 1 / 2 := by
  have h1 : ((of1 (ee K)).map (rho K)).map Prod.fst =
      (0 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) (Tf K)) := by
    refine Matrix.ext fun i j => ?_
    simp [of1, ee, rho_apply]
  have h2 : ((of1 (ee K)).map (rho K)).map Prod.snd =
      (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) (S0 K)) := by
    rw [← of1_one]
    refine Matrix.ext fun i j => ?_
    simp [of1, ee, rho_apply]
  rw [rankS_def, mat_map_mk, mat_map_mk, mat_map_mk, h1, h2, (rankT_isRankFn K).zero,
    (rank0_isSylvester K).1]
  norm_num

theorem rankS_eB {a b : ℕ} (B : Matrix (Fin (a + 1)) (Fin (b + 1)) (RR K)) :
    rankS K (Mat.map (rho K) ⟨a, b, B * Matrix.diagonal fun _ => ee K⟩) =
      1 / 2 * rinf K (Mat.map (kronRegHom K) ⟨a, b, B.map Prod.snd⟩) := by
  have h1 : ((B * Matrix.diagonal fun _ => ee K).map (rho K)).map Prod.fst = 0 := by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_diagonal, ee, rho_apply]
  have h2 : ((B * Matrix.diagonal fun _ => ee K).map (rho K)).map Prod.snd =
      (B.map Prod.snd).map (rho0 K) := by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_diagonal, ee, rho_apply]
  rw [rankS_def, mat_map_mk, mat_map_mk, mat_map_mk, h1, h2, (rankT_isRankFn K).zero, mul_zero,
    zero_add, ← mat_map_mk, rank0_rho0]

theorem matAct_kmodR (k : ℕ) {a b : ℕ} (B : Matrix (Fin (a + 1)) (Fin (b + 1)) (RR K)) :
    matAct (K := K) (kmodR (expMats K k)).carrier B =
      matAct (K := K) (endMod K k).carrier
        (((B.map Prod.snd).map (kronRegHom K)).map (evk K k)) := by
  refine LinearMap.ext fun x => funext fun i => ?_
  have h1 := matAct_apply (K := K) (M := (kmodR (expMats K k)).carrier) B x i
  have h2 := matAct_apply (K := K) (M := (endMod K k).carrier)
    (((B.map Prod.snd).map (kronRegHom K)).map (evk K k)) x i
  refine (h1.trans ?_).trans h2.symm
  rfl

theorem normRank_kmodR (k : ℕ) {a b : ℕ} (B : Matrix (Fin (a + 1)) (Fin (b + 1)) (RR K)) :
    normRank (kmodR (expMats K k)) ⟨a, b, B⟩ =
      nu K k (Mat.map (kronRegHom K) ⟨a, b, B.map Prod.snd⟩) := by
  show (finrank K ↥(LinearMap.range (matAct (K := K) (kmodR (expMats K k)).carrier B)) : ℝ) /
      (kmodR (expMats K k)).dim = (finrank K ↥(LinearMap.range (matAct (K := K) (endMod K k).carrier
        (((B.map Prod.snd).map (kronRegHom K)).map (evk K k)))) : ℝ) / (endMod K k).dim
  rw [matAct_kmodR]
  rfl

theorem tendsto_kmodR {a b : ℕ} (B : Matrix (Fin (a + 1)) (Fin (b + 1)) (RR K)) :
    Tendsto (fun i => normRank (kmodR (expMats K (subseq K i))) ⟨a, b, B⟩) atTop
      (𝓝 (rinf K (Mat.map (kronRegHom K) ⟨a, b, B.map Prod.snd⟩))) :=
  (tendsto_nu K _).congr fun i => (normRank_kmodR K (subseq K i) B).symm

end Limits

section Hyper

variable {K}

omit [Fintype K] in
theorem hyperfinite_eMod (N : ℕ → FinMod.{u, u, w} K (RR K)) (hH : Hyperfinite (Set.range N))
    (h3 : ∀ n, ((N n).dim : ℝ) ≤ 3 * finrank K (eSub (N n))) :
    Hyperfinite (Set.range fun n => eMod (N n)) := by
  intro η hη
  obtain ⟨L, hL⟩ := hH (η / 3) (by positivity)
  refine ⟨L, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨s, P, hind, hdim, hsum⟩ := hL (N n) ⟨n, rfl⟩
  let C := eSub (N n)
  refine ⟨s, fun i => (P i).comap C.subtype, iSupIndep_comap_subtype C hind,
    fun i => (finrank_comap_subtype_le C (P i)).trans (hdim i), ?_⟩
  let g : (N n).carrier →ₗ[RR K] C := (eLin (N n)).rangeRestrict
  have hg : Function.Surjective g := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)
  let D := ⨆ i, P i
  have hmap : D.map g ≤ ⨆ i, (P i).comap C.subtype := by
    show (⨆ i, P i).map g ≤ _
    rw [Submodule.map_iSup]
    refine iSup_mono fun i => ?_
    rw [Submodule.map_le_iff_le_comap]
    intro p hp
    show ee K • p ∈ P i
    exact (P i).smul_mem _ hp
  have e1 := finrank_map_add_finrank_inf_ker (g.restrictScalars K) (D.restrictScalars K)
  have e2 := LinearMap.finrank_range_add_finrank_ker (g.restrictScalars K)
  have hrange : LinearMap.range (g.restrictScalars K) = ⊤ :=
    LinearMap.range_eq_top.mpr hg
  rw [hrange, finrank_top] at e2
  have e3 : finrank K ↥(D.restrictScalars K ⊓ LinearMap.ker (g.restrictScalars K)) ≤
      finrank K ↥(LinearMap.ker (g.restrictScalars K)) := Submodule.finrank_mono inf_le_right
  have e4 : finrank K ↥(D.map g) ≤ finrank K ↥(⨆ i, (P i).comap C.subtype) :=
    finrank_mono_restrictScalars hmap
  have e5 : finrank K ↥((D.restrictScalars K).map (g.restrictScalars K)) = finrank K ↥(D.map g) :=
    rfl
  have hdN : (N n).dim = finrank K (N n).carrier := rfl
  have key : finrank K ↥D + finrank K ↥C ≤
      finrank K ↥(⨆ i, (P i).comap C.subtype) + (N n).dim := by
    have e6 : finrank K ↥(D.restrictScalars K) = finrank K ↥D := rfl
    omega
  have key' : (finrank K ↥D : ℝ) + finrank K ↥C ≤
      finrank K ↥(⨆ i, (P i).comap C.subtype) + (N n).dim := by exact_mod_cast key
  have hD : (1 - η / 3) * ((N n).dim : ℝ) ≤ finrank K ↥D := hsum
  have h3n := h3 n
  have hηN := mul_le_mul_of_nonneg_left h3n hη.le
  show (1 - η) * (finrank K ↥C : ℝ) ≤ finrank K ↥(⨆ i, (P i).comap C.subtype)
  nlinarith

end Hyper

theorem no_hyperfinite_limit (N : ℕ → FinMod.{u, u, w} K (RR K)) (hN : ∀ n, 0 < (N n).dim)
    (hH : Hyperfinite (Set.range N))
    (hlim : ∀ A : Mat (RR K),
      Tendsto (fun n => normRank (N n) A) atTop (𝓝 (rankS K (Mat.map (rho K) A)))) : False := by
  have he : Tendsto (fun n => normRank (N n) ⟨0, 0, of1 (ee K)⟩) atTop (𝓝 (1 / 2)) := by
    have h := hlim ⟨0, 0, of1 (ee K)⟩
    rwa [rankS_ee] at h
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
    (he.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 3 < 1 / 2)))
  let N' : ℕ → FinMod.{u, u, w} K (RR K) := fun n => N (n + n₂)
  have hN'e : ∀ n, (1 : ℝ) / 3 < (finrank K (eSub (N' n)) : ℝ) / (N' n).dim := fun n => by
    have h := hn₂ (n + n₂) (Nat.le_add_left _ _)
    rw [normRank_ee] at h
    exact h
  have hdim3 : ∀ n, ((N' n).dim : ℝ) ≤ 3 * finrank K (eSub (N' n)) := fun n => by
    have h := hN'e n
    have hd : (0 : ℝ) < (N' n).dim := by exact_mod_cast hN (n + n₂)
    rw [lt_div_iff₀ hd] at h
    linarith
  have hpos : ∀ n, 0 < (eMod (N' n)).dim := fun n => by
    have h := hN'e n
    have hd : (0 : ℝ) < (N' n).dim := by exact_mod_cast hN (n + n₂)
    have h0 : (0 : ℝ) < finrank K (eSub (N' n)) := by
      by_contra hc
      push Not at hc
      have : (finrank K (eSub (N' n)) : ℝ) / (N' n).dim ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hc hd.le
      linarith
    exact_mod_cast h0
  have hH' : Hyperfinite (Set.range N') := by
    intro η hη
    obtain ⟨L, hL⟩ := hH η hη
    exact ⟨L, fun M hM => hL M (by obtain ⟨n, rfl⟩ := hM; exact ⟨n + n₂, rfl⟩)⟩
  have hHe : Hyperfinite (Set.range fun n => eMod (N' n)) := hyperfinite_eMod N' hH' hdim3
  let Ex : ℕ → FinMod.{u, u, u} K (RR K) := fun n => kmodR (expMats K (subseq K n))
  have hEx_pos : ∀ n, 0 < (Ex n).dim := fun n => by
    show 0 < (kmodR (expMats K (subseq K n))).dim
    rw [kmodR_dim]
    simp [nk]
  have hdiff : ∀ A : Mat (RR K),
      Tendsto (fun n => normRank (eMod (N' n)) A - normRank (Ex n) A) atTop (𝓝 0) := by
    rintro ⟨a, b, B⟩
    have hnum := (tendsto_add_atTop_iff_nat n₂).mpr
      (hlim ⟨a, b, B * Matrix.diagonal fun _ => ee K⟩)
    rw [rankS_eB] at hnum
    have hden := (tendsto_add_atTop_iff_nat n₂).mpr he
    have h1 := hnum.div hden (by norm_num)
    have heq : 1 / 2 * rinf K (Mat.map (kronRegHom K) ⟨a, b, B.map Prod.snd⟩) / (1 / 2) =
        rinf K (Mat.map (kronRegHom K) ⟨a, b, B.map Prod.snd⟩) := by
      field_simp
    rw [heq] at h1
    have h1' : Tendsto (fun n => normRank (eMod (N' n)) ⟨a, b, B⟩) atTop
        (𝓝 (rinf K (Mat.map (kronRegHom K) ⟨a, b, B.map Prod.snd⟩))) :=
      h1.congr fun n => (normRank_eMod (N' n) (hN (n + n₂)) B).symm
    have h2 := h1'.sub (tendsto_kmodR K B)
    rwa [sub_self] at h2
  have hEx : Hyperfinite (Set.range Ex) :=
    hyperfinite_by_ranks K (RR K) (fun n => eMod (N' n)) Ex hpos hEx_pos hdiff hHe
  have hns : Tendsto (fun n => nk (subseq K n)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) (subseq_spec K).1.tendsto_atTop
  exact not_hyperfinite (fun n => nk (subseq K n)) hns (fun n => expMats K (subseq K n))
    (fun n => expMats_spec K (subseq K n)) hEx

theorem amenable_rank_algebra_counterexample :
    Statements.AmenableRankAlgebraCounterexample.{u, w} := by
  intro K _ _
  refine ⟨prodRankAlg K, rho K, ⟨wSpace K, fun n => finiteDimensional_wSpace K n, wSpace_mono K,
    one_mem_wSpace K, exists_mem_wSpace K, tendsto_finrank_wSpace_sup_div K⟩, ?_⟩
  intro N hN hH hlim
  exact no_hyperfinite_limit K N hN hH hlim

end

end B0037
