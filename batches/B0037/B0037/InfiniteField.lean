module

public import B0037.SylTopology
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w

section Bounded

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

theorem iSupIndep_single {M : Type*} [AddCommGroup M] [Module R M] (P : Fin 1 → Submodule R M) :
    iSupIndep P := by
  rw [iSupIndep_def]
  intro i
  have : (⨆ (j : Fin 1) (_ : j ≠ i), P j) = ⊥ := by
    refine le_bot_iff.mp (iSup₂_le fun j hj => ?_)
    exact absurd (Subsingleton.elim j i) hj
  rw [this]
  exact disjoint_bot_right

theorem hyperfinite_of_bounded (H : Set (FinMod.{u, v, w} K R)) (L : ℕ)
    (h : ∀ M ∈ H, M.dim ≤ L) : Hyperfinite H := by
  intro η hη
  refine ⟨L, fun M hM => ⟨1, fun _ => ⊤, iSupIndep_single _, fun _ => ?_, ?_⟩⟩
  · show finrank K ↥(⊤ : Submodule R M.carrier) ≤ L
    rw [finrank_top_restrictScalars]
    exact h M hM
  · have : (⨆ _ : Fin 1, (⊤ : Submodule R M.carrier)) = ⊤ := iSup_const
    show (1 - η) * (M.dim : ℝ) ≤ finrank K ↥(⨆ _ : Fin 1, (⊤ : Submodule R M.carrier))
    rw [this, finrank_top_restrictScalars]
    have : (0 : ℝ) ≤ M.dim := by positivity
    unfold FinMod.dim at this ⊢
    nlinarith

end Bounded

section Kron

variable (K : Type u) [Field K]

def kron2Mat (x : K) (A : ↥(kronecker K 2)) : Matrix (Fin 2) (Fin 2) K :=
  !![A.1 0 0, 0; A.1 1 0 + x * A.1 2 0, A.1 1 1]

variable {K}

theorem kron_entries (A : ↥(kronecker K 2)) :
    A.1 0 1 = 0 ∧ A.1 0 2 = 0 ∧ A.1 1 2 = 0 ∧ A.1 2 1 = 0 ∧ A.1 2 2 = A.1 1 1 := by
  obtain ⟨h0, h1, h2⟩ := A.2
  exact ⟨h0 0, h0 1, h1 0 1 (by decide), h1 1 0 (by decide), h2 1 0⟩

def kron2Hom (x : K) : ↥(kronecker K 2) →ₐ[K] Matrix (Fin 2) (Fin 2) K where
  toFun := kron2Mat K x
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kron2Mat]
  map_mul' A B := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := kron_entries A
    obtain ⟨b1, b2, b3, b4, b5⟩ := kron_entries B
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kron2Mat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, a1, a2, a3, a4, a5,
        b1, b4]
    ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kron2Mat]
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kron2Mat]
    ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kron2Mat, Matrix.algebraMap_matrix_apply]

def kron2End (x : K) : ↥(kronecker K 2) →ₐ[K] Module.End K (Fin 2 → K) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Module.End K (Fin 2 → K)).toAlgHom.comp
    (kron2Hom x)

def kmod2 (x : K) : FinMod.{u, u, u} K ↥(kronecker K 2) :=
  let _ : Module ↥(kronecker K 2) (Fin 2 → K) := Module.compHom (Fin 2 → K) (kron2End x).toRingHom
  let _ : IsScalarTower K ↥(kronecker K 2) (Fin 2 → K) := ⟨fun c A v => by
    change (kron2End x (c • A)) v = c • (kron2End x A) v
    rw [map_smul]
    rfl⟩
  ⟨Fin 2 → K⟩

theorem kmod2_smul (x : K) (A : ↥(kronecker K 2)) (v : (kmod2 x).carrier) :
    A • v = (kron2Mat K x A).mulVec v :=
  rfl

theorem kmod2_dim (x : K) : (kmod2 x).dim = 2 :=
  Module.finrank_fin_fun K

def kel (a b c d : K) : ↥(kronecker K 2) :=
  ⟨!![a, 0, 0; b, c, 0; d, 0, c], by
    refine ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩
    · fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hij
    · fin_cases i <;> fin_cases j <;> rfl⟩

theorem kel_smul (x a b c d : K) (v : (kmod2 x).carrier) :
    kel a b c d • v = ![a * v 0, (b + x * d) * v 0 + c * v 1] := by
  rw [kmod2_smul]
  funext i
  fin_cases i <;> simp [kron2Mat, kel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem eq_of_kmod2_iso {x y : K} (e : (kmod2 x).carrier ≃ₗ[↥(kronecker K 2)] (kmod2 y).carrier) :
    x = y := by
  have hA := e.map_smul (kel 1 0 0 0) ![1, 0]
  have hB := e.map_smul (kel 0 1 0 0) ![1, 0]
  have hC := e.map_smul (kel 0 0 0 1) ![1, 0]
  rw [kel_smul x 1 0 0 0 ![1, 0], kel_smul y 1 0 0 0 (e ![1, 0])] at hA
  rw [kel_smul x 0 1 0 0 ![1, 0], kel_smul y 0 1 0 0 (e ![1, 0])] at hB
  rw [kel_smul x 0 0 0 1 ![1, 0], kel_smul y 0 0 0 1 (e ![1, 0])] at hC
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    zero_add, add_zero, one_mul, zero_mul] at hA hB hC
  have hC' : e ![0, x] = x • e ![0, 1] := by
    have h := (e.restrictScalars K).map_smul x ![0, 1]
    have hv : (x • (![0, 1] : (kmod2 x).carrier) : (kmod2 x).carrier) = ![0, x] := by
      funext i
      fin_cases i <;> simp
    calc e ![0, x] = e (x • (![0, 1] : (kmod2 x).carrier)) := by rw [hv]
      _ = x • e ![0, 1] := h
  rw [hC', hB] at hC
  have h1 : x * e ![1, 0] 0 = y * e ![1, 0] 0 := congrFun hC 1
  have hw0 : (e ![1, 0]) 0 ≠ 0 := by
    intro h0
    have hz : e ![1, 0] = 0 := by
      rw [hA, h0]
      funext i
      fin_cases i <;> rfl
    have h2 := e.injective (hz.trans (map_zero e).symm)
    have h3 : (1 : K) = 0 := congrFun h2 0
    exact one_ne_zero h3
  exact mul_right_cancel₀ hw0 h1

theorem kmod2_not_close {x y : K} (hxy : x ≠ y) : ¬ EpsClose (1 / 4) (kmod2 x) (kmod2 y) := by
  rintro ⟨P, Q, ⟨φ⟩, hP, hQ⟩
  rw [kmod2_dim] at hP hQ
  have hPtop : P = ⊤ := by
    have hle := finrank_submodule_le (K := K) P
    rw [show finrank K (kmod2 x).carrier = 2 from kmod2_dim x] at hle
    have h2 : finrank K P = 2 := by
      have : (3 / 2 : ℝ) ≤ finrank K P := by norm_num at hP; linarith
      have h' : 1 < finrank K P := by exact_mod_cast (by linarith : (1 : ℝ) < finrank K P)
      omega
    have : P.restrictScalars K = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [show finrank K (kmod2 x).carrier = 2 from kmod2_dim x]; exact h2)
    exact Submodule.restrictScalars_injective K _ _ (by rw [this, Submodule.restrictScalars_top])
  have hQtop : Q = ⊤ := by
    have hle := finrank_submodule_le (K := K) Q
    rw [show finrank K (kmod2 y).carrier = 2 from kmod2_dim y] at hle
    have h2 : finrank K Q = 2 := by
      have : (3 / 2 : ℝ) ≤ finrank K Q := by norm_num at hQ; linarith
      have h' : 1 < finrank K Q := by exact_mod_cast (by linarith : (1 : ℝ) < finrank K Q)
      omega
    have : Q.restrictScalars K = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [show finrank K (kmod2 y).carrier = 2 from kmod2_dim y]; exact h2)
    exact Submodule.restrictScalars_injective K _ _ (by rw [this, Submodule.restrictScalars_top])
  subst hPtop hQtop
  exact hxy (eq_of_kmod2_iso (Submodule.topEquiv.symm.trans (φ.trans Submodule.topEquiv)))

theorem hyperfinite_dim2 :
    Hyperfinite {M : FinMod.{u, u, u} K ↥(kronecker K 2) | M.dim = 2} :=
  hyperfinite_of_bounded _ 2 fun _ hM => le_of_eq hM

variable [Infinite K]

theorem exists_not_epsClose_normRank_eq (t : ℕ) (T : Fin t → Mat ↥(kronecker K 2)) :
    ∃ M N : FinMod.{u, u, u} K ↥(kronecker K 2), M.dim = 2 ∧ N.dim = 2 ∧
      (∀ i, normRank M (T i) = normRank N (T i)) ∧ ¬ EpsClose (1 / 4) M N := by
  let f : K → ∀ i : Fin t, Fin (((T i).1 + 1) * 2 + 1) := fun x i =>
    ⟨rankOn K (kmod2 x).carrier (T i).2.2, by
      have := rankOn_le_rows (K := K) (M := (kmod2 x).carrier) (T i).2.2
      rw [Fintype.card_fin, show finrank K (kmod2 x).carrier = 2 from kmod2_dim x] at this
      omega⟩
  obtain ⟨x, y, hxy, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨kmod2 x, kmod2 y, kmod2_dim x, kmod2_dim y, fun i => ?_, kmod2_not_close hxy⟩
  have h := congrArg Fin.val (congrFun hf i)
  have h' : rankOn K (kmod2 x).carrier (T i).2.2 = rankOn K (kmod2 y).carrier (T i).2.2 := h
  rw [normRank_eq, normRank_eq, kmod2_dim, kmod2_dim, h']

theorem exists_not_epsClose_dist_lt (d : MetricSpace (Syl ↥(kronecker K 2)))
    (hd : d.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Syl ↥(kronecker K 2))))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (M N : FinMod.{u, u, u} K ↥(kronecker K 2)) (x y : Syl ↥(kronecker K 2)),
      M.dim = 2 ∧ N.dim = 2 ∧ x.1 = normRank M ∧ y.1 = normRank N ∧
      @dist _ d.toDist x y < δ ∧ ¬ EpsClose (1 / 4) M N := by
  let p : K → Syl ↥(kronecker K 2) := fun x =>
    ⟨normRank (kmod2 x), normRank_isSylvester _ (by rw [kmod2_dim]; norm_num)⟩
  obtain ⟨x, y, hxy, hd'⟩ := exists_close_pair d hd isCompact_sylBox p
    (fun x => normRank_mem_box (kmod2 x)) hδ
  exact ⟨kmod2 x, kmod2 y, p x, p y, kmod2_dim x, kmod2_dim y, rfl, rfl, hd',
    kmod2_not_close hxy⟩

end Kron

end

end B0037
