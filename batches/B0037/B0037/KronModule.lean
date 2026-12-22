module

public import B0037.Testing
public import B0037.Statements.Counterexample

@[expose] public section

namespace B0037

open Module Statements Filter

noncomputable section

universe u v w

section Entries

variable {K : Type u} [Field K] {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K}

theorem kron_mul_00 (hA : A ∈ kroneckerSet K m) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero fun k _ => by rw [hA.1 k, zero_mul], add_zero]

theorem kron_mul_j0 (hA : A ∈ kroneckerSet K m) (j : Fin m) :
    (A * B) j.succ 0 = A j.succ 0 * B 0 0 + A j.succ j.succ * B j.succ 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ,
    Finset.sum_eq_single j (fun k _ hk => by rw [hA.2.1 j k (Ne.symm hk), zero_mul])
      (fun h => absurd (Finset.mem_univ j) h)]

theorem kron_mul_jj (hA : A ∈ kroneckerSet K m) (hB : B ∈ kroneckerSet K m) (j : Fin m) :
    (A * B) j.succ j.succ = A j.succ j.succ * B j.succ j.succ := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ, hB.1 j, mul_zero, zero_add,
    Finset.sum_eq_single j (fun k _ hk => by rw [hA.2.1 j k (Ne.symm hk), zero_mul])
      (fun h => absurd (Finset.mem_univ j) h)]

end Entries

abbrev Kr (K : Type u) [Field K] := ↥(kronecker K 12)

section Module

variable {K : Type u} [Field K] {n : ℕ}

abbrev Vn (K : Type u) (n : ℕ) := (Fin n → K) × (Fin n → K)

def kronAct (X : Fin 12 → Matrix (Fin n) (Fin n) K) (A : Kr K) : Module.End K (Vn K n) :=
  (A.1 0 0 • LinearMap.fst K _ _).prod
    (∑ j : Fin 12, A.1 j.succ 0 • (Matrix.toLin' (X j) ∘ₗ LinearMap.fst K _ _) +
      A.1 1 1 • LinearMap.snd K _ _)

theorem kronAct_apply (X : Fin 12 → Matrix (Fin n) (Fin n) K) (A : Kr K) (p : Vn K n) :
    kronAct X A p = (A.1 0 0 • p.1,
      ∑ j : Fin 12, A.1 j.succ 0 • (X j).mulVec p.1 + A.1 1 1 • p.2) := by
  simp [kronAct, Matrix.toLin'_apply]

theorem kron_diag (A : Kr K) (j : Fin 12) : A.1 j.succ j.succ = A.1 1 1 :=
  A.2.2.2 j 0

def kronHom (X : Fin 12 → Matrix (Fin n) (Fin n) K) : Kr K →ₐ[K] Module.End K (Vn K n) where
  toFun := kronAct X
  map_one' := by
    refine LinearMap.ext fun p => ?_
    have h00 : (1 : Kr K).1 0 0 = 1 := by simp
    have hj : ∀ j : Fin 12, (1 : Kr K).1 j.succ 0 = 0 := fun j => by
      simp [Fin.succ_ne_zero]
    have h11 : (1 : Kr K).1 1 1 = 1 := by simp
    rw [kronAct_apply, h00, h11]
    simp [hj]
  map_mul' A B := by
    refine LinearMap.ext fun p => ?_
    change kronAct X (A * B) p = kronAct X A (kronAct X B p)
    have h00 : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 := kron_mul_00 A.2
    have hj0 : ∀ j : Fin 12,
        (A * B).1 j.succ 0 = A.1 j.succ 0 * B.1 0 0 + A.1 1 1 * B.1 j.succ 0 := fun j => by
      rw [← kron_diag A j]
      exact kron_mul_j0 A.2 j
    have h11 : (A * B).1 1 1 = A.1 1 1 * B.1 1 1 := kron_mul_jj A.2 B.2 0
    rw [kronAct_apply, kronAct_apply, kronAct_apply, h00, h11]
    simp only [hj0]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [mul_assoc]
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
      rw [mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
  map_zero' := by
    refine LinearMap.ext fun p => ?_
    rw [kronAct_apply]
    simp
  map_add' A B := by
    refine LinearMap.ext fun p => ?_
    change kronAct X (A + B) p = kronAct X A p + kronAct X B p
    rw [kronAct_apply, kronAct_apply, kronAct_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [add_mul]
    · simp only [Subalgebra.coe_add, Matrix.add_apply, Prod.snd_add, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      ring
  commutes' r := by
    refine LinearMap.ext fun p => ?_
    have h00 : (algebraMap K (Kr K) r).1 0 0 = r := by simp [Matrix.algebraMap_matrix_apply]
    have hj : ∀ j : Fin 12, (algebraMap K (Kr K) r).1 j.succ 0 = 0 := fun j => by
      simp [Matrix.algebraMap_matrix_apply, Fin.succ_ne_zero]
    have h11 : (algebraMap K (Kr K) r).1 1 1 = r := by simp [Matrix.algebraMap_matrix_apply]
    rw [kronAct_apply, h00, h11]
    simp [hj]
    rfl

def kmodR (X : Fin 12 → Matrix (Fin n) (Fin n) K) : FinMod.{u, u, u} K (K × Kr K) :=
  let _ : Module (K × Kr K) (Vn K n) :=
    Module.compHom (Vn K n) ((kronHom X).comp (AlgHom.snd K K (Kr K))).toRingHom
  let _ : IsScalarTower K (K × Kr K) (Vn K n) := ⟨fun c r p => by
    change ((kronHom X).comp (AlgHom.snd K K (Kr K)) (c • r)) p =
      c • ((kronHom X).comp (AlgHom.snd K K (Kr K)) r) p
    rw [map_smul]
    rfl⟩
  ⟨Vn K n⟩

theorem kmodR_dim (X : Fin 12 → Matrix (Fin n) (Fin n) K) : (kmodR X).dim = 2 * n := by
  change finrank K (Vn K n) = 2 * n
  rw [Module.finrank_prod, Module.finrank_fin_fun]
  ring

def kgen (a : K) (v : Fin 12 → K) (c : K) : Kr K :=
  ⟨Matrix.of fun i j => Fin.cases (Fin.cases a (fun _ => 0) j)
      (fun i' => Fin.cases (v i') (fun j' => if i' = j' then c else 0) j) i, by
    refine ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
    · simp
    · simp [hij]
    · simp⟩

theorem kgen_succ_succ (a : K) (v : Fin 12 → K) (c : K) (i j : Fin 12) :
    (kgen a v c).1 i.succ j.succ = if i = j then c else 0 := by
  simp [kgen]

theorem kronAct_kgen (X : Fin 12 → Matrix (Fin n) (Fin n) K) (a : K) (v : Fin 12 → K) (c : K)
    (p : Vn K n) :
    kronAct X (kgen a v c) p = (a • p.1, ∑ j : Fin 12, v j • (X j).mulVec p.1 + c • p.2) := by
  rw [kronAct_apply]
  have h1 : (kgen a v c).1 0 0 = a := by simp [kgen]
  have h2 : ∀ j : Fin 12, (kgen a v c).1 j.succ 0 = v j := fun j => by simp [kgen]
  have h3 : (kgen a v c).1 1 1 = c := by
    have := kgen_succ_succ a v c 0 0
    simpa using this
  rw [h1, h3]
  simp only [h2]

def fstK (X : Fin 12 → Matrix (Fin n) (Fin n) K) : (kmodR X).carrier →ₗ[K] (Fin n → K) :=
  LinearMap.fst K _ _

def sndK (X : Fin 12 → Matrix (Fin n) (Fin n) K) : (kmodR X).carrier →ₗ[K] (Fin n → K) :=
  LinearMap.snd K _ _

def inrK (X : Fin 12 → Matrix (Fin n) (Fin n) K) : (Fin n → K) →ₗ[K] (kmodR X).carrier :=
  LinearMap.inr K _ _

theorem inrK_injective (X : Fin 12 → Matrix (Fin n) (Fin n) K) : Function.Injective (inrK X) :=
  LinearMap.inr_injective

theorem eq_zero_of_fst_snd (X : Fin 12 → Matrix (Fin n) (Fin n) K) (v : (kmodR X).carrier)
    (h1 : fstK X v = 0) (h2 : sndK X v = 0) : v = 0 :=
  Prod.ext h1 h2

theorem ext_fst_snd (X : Fin 12 → Matrix (Fin n) (Fin n) K) {v v' : (kmodR X).carrier}
    (h1 : fstK X v = fstK X v') (h2 : sndK X v = sndK X v') : v = v' :=
  Prod.ext h1 h2

theorem fstK_inrK (X : Fin 12 → Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    fstK X (inrK X x) = 0 :=
  rfl

theorem sndK_inrK (X : Fin 12 → Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    sndK X (inrK X x) = x :=
  rfl

theorem fstK_smul (X : Fin 12 → Matrix (Fin n) (Fin n) K) (b a : K) (v : Fin 12 → K) (c : K)
    (w : (kmodR X).carrier) : fstK X (((b, kgen a v c) : K × Kr K) • w) = a • fstK X w :=
  congrArg Prod.fst (kronAct_kgen X a v c w)

theorem sndK_smul (X : Fin 12 → Matrix (Fin n) (Fin n) K) (b a : K) (v : Fin 12 → K) (c : K)
    (w : (kmodR X).carrier) :
    sndK X (((b, kgen a v c) : K × Kr K) • w) =
      ∑ j : Fin 12, v j • (X j).mulVec (fstK X w) + c • sndK X w :=
  congrArg Prod.snd (kronAct_kgen X a v c w)

def subU (X : Fin 12 → Matrix (Fin n) (Fin n) K) (W : Submodule (K × Kr K) (kmodR X).carrier) :
    Submodule K (Fin n → K) :=
  (W.restrictScalars K).map (fstK X)

def subZ (X : Fin 12 → Matrix (Fin n) (Fin n) K) (W : Submodule (K × Kr K) (kmodR X).carrier) :
    Submodule K (kmodR X).carrier :=
  (W.restrictScalars K) ⊓ LinearMap.ker (fstK X)

def joinJ (X : Fin 12 → Matrix (Fin n) (Fin n) K) (U : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) :=
  ⨆ j, U.map (Matrix.toLin' (X j))

theorem finrank_split (X : Fin 12 → Matrix (Fin n) (Fin n) K)
    (W : Submodule (K × Kr K) (kmodR X).carrier) :
    finrank K W = finrank K (subU X W) + finrank K (subZ X W) :=
  (finrank_map_add_finrank_inf_ker (fstK X) (W.restrictScalars K)).symm

theorem finrank_subU_le (X : Fin 12 → Matrix (Fin n) (Fin n) K)
    (W : Submodule (K × Kr K) (kmodR X).carrier) : finrank K (subU X W) ≤ finrank K W := by
  have := finrank_split X W
  omega

theorem finrank_joinJ_le (X : Fin 12 → Matrix (Fin n) (Fin n) K)
    (W : Submodule (K × Kr K) (kmodR X).carrier) :
    finrank K (joinJ X (subU X W)) ≤ finrank K (subZ X W) := by
  have hle : (joinJ X (subU X W)).map (inrK X) ≤ subZ X W := by
    rw [joinJ, Submodule.map_iSup]
    refine iSup_le fun j => ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
    have hmem : ((0 : K), kgen 0 (Pi.single j (1 : K)) 0) • w ∈ W :=
      W.smul_mem ((0 : K), kgen 0 (Pi.single j (1 : K)) 0) hw
    have heq : ((0 : K), kgen 0 (Pi.single j (1 : K)) 0) • w =
        inrK X (Matrix.toLin' (X j) (fstK X w)) := by
      refine ext_fst_snd X ?_ ?_
      · rw [fstK_smul, fstK_inrK, zero_smul]
      · rw [sndK_smul, sndK_inrK, zero_smul, add_zero, Matrix.toLin'_apply]
        rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_smul])
          (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_smul]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [← heq]
      exact hmem
    · exact fstK_inrK X _
  calc finrank K (joinJ X (subU X W))
      = finrank K ((joinJ X (subU X W)).map (inrK X)) :=
        (Submodule.equivMapOfInjective _ (inrK_injective X) _).finrank_eq
    _ ≤ finrank K (subZ X W) := Submodule.finrank_mono hle

def IsExpander (X : Fin 12 → Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ U : Submodule K (Fin n → K), 2 * finrank K U ≤ n → 3 * finrank K U ≤ 2 * finrank K (joinJ X U)

theorem three_mul_sum_finrank_le {X : Fin 12 → Matrix (Fin n) (Fin n) K} (hX : IsExpander X) {s : ℕ}
    (P : Fin s → Submodule (K × Kr K) (kmodR X).carrier) (hP : iSupIndep P)
    (hL : ∀ i, 2 * finrank K (P i) ≤ n) :
    3 * ∑ i, finrank K (P i) ≤ 5 * n := by
  classical
  have hi : ∀ i, 3 * finrank K (P i) ≤ 5 * finrank K (subZ X (P i)) := by
    intro i
    have h1 := finrank_split X (P i)
    have h2 := finrank_subU_le X (P i)
    have h3 := hX (subU X (P i)) (by have := hL i; omega)
    have h4 := finrank_joinJ_le X (P i)
    omega
  let σ : (∀ i, subZ X (P i)) →ₗ[K] (Fin n → K) :=
    ∑ i, sndK X ∘ₗ (subZ X (P i)).subtype ∘ₗ LinearMap.proj i
  have hσ : Function.Injective σ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hsum : ∑ i, ((z i : subZ X (P i)) : (kmodR X).carrier) = 0 := by
      refine eq_zero_of_fst_snd X _ ?_ ?_
      · rw [map_sum]
        exact Finset.sum_eq_zero fun i _ => (Submodule.mem_inf.mp (z i).2).2
      · rw [map_sum]
        simpa [σ, LinearMap.sum_apply] using hz
    funext i
    have h := iSupIndep.eq_zero_of_sum hP (fun i => ((z i : subZ X (P i)) : (kmodR X).carrier))
      (fun i => (Submodule.mem_inf.mp (z i).2).1) hsum i
    exact Subtype.ext h
  have hZ : ∑ i, finrank K (subZ X (P i)) ≤ n := by
    have := LinearMap.finrank_le_finrank_of_injective hσ
    rwa [Module.finrank_pi_fintype, Module.finrank_fin_fun] at this
  calc 3 * ∑ i, finrank K (P i) = ∑ i, 3 * finrank K (P i) := Finset.mul_sum _ _ _
    _ ≤ ∑ i, 5 * finrank K (subZ X (P i)) := Finset.sum_le_sum fun i _ => hi i
    _ = 5 * ∑ i, finrank K (subZ X (P i)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 5 * n := Nat.mul_le_mul_left _ hZ

end Module

section Sup

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

theorem finrank_iSup_le_sum {M : Type*} [AddCommGroup M] [Module R M] [Module K M]
    [IsScalarTower K R M] [FiniteDimensional K M] {s : ℕ} (P : Fin s → Submodule R M) :
    finrank K ↥(⨆ i, P i) ≤ ∑ i, finrank K (P i) := by
  classical
  let σ : (∀ i, P i) →ₗ[K] M := ∑ i, ((P i).subtype.restrictScalars K) ∘ₗ LinearMap.proj i
  have hle : (⨆ i, P i).restrictScalars K ≤ LinearMap.range σ := by
    intro x hx
    refine Submodule.iSup_induction P (motive := fun x => x ∈ LinearMap.range σ) hx ?_ ?_ ?_
    · intro i y hy
      refine ⟨Pi.single i ⟨y, hy⟩, ?_⟩
      simp only [σ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.restrictScalars_apply, Submodule.coe_subtype]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; rfl)
        (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    · exact Submodule.zero_mem _
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  calc finrank K ↥(⨆ i, P i) = finrank K ↥((⨆ i, P i).restrictScalars K) := rfl
    _ ≤ finrank K (LinearMap.range σ) := Submodule.finrank_mono hle
    _ ≤ finrank K (∀ i, P i) := LinearMap.finrank_range_le σ
    _ = ∑ i, finrank K (P i) := Module.finrank_pi_fintype K

end Sup

theorem not_hyperfinite {K : Type u} [Field K] (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
    (X : ∀ k, Fin 12 → Matrix (Fin (ns k)) (Fin (ns k)) K) (hX : ∀ k, IsExpander (X k)) :
    ¬ Hyperfinite (Set.range fun k => kmodR (X k)) := by
  intro h
  obtain ⟨L, hL⟩ := h (1 / 12) (by norm_num)
  obtain ⟨k, hk⟩ := (hns.eventually_ge_atTop (2 * L + 1)).exists
  obtain ⟨s, P, hind, hdim, hsum⟩ := hL (kmodR (X k)) ⟨k, rfl⟩
  have h1 := finrank_iSup_le_sum (K := K) P
  have h2 := three_mul_sum_finrank_le (hX k) P hind fun i =>
    le_trans (Nat.mul_le_mul_left 2 (hdim i)) (by omega)
  rw [kmodR_dim] at hsum
  have h3 : ((1 : ℝ) - 1 / 12) * ((2 * ns k : ℕ) : ℝ) ≤ ∑ i, finrank K (P i) := by
    refine hsum.trans ?_
    exact_mod_cast h1
  have h4 : (3 : ℝ) * ∑ i, (finrank K (P i) : ℝ) ≤ 5 * ns k := by exact_mod_cast h2
  have h5 : (1 : ℝ) ≤ ns k := by exact_mod_cast (by omega : 1 ≤ ns k)
  push_cast at h3
  nlinarith

end

end B0037
