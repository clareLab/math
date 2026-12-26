module

public import B0138.Rank.Halving
public import B0138.Rank.System
public import B0138.Variety.Dense

@[expose] public section

namespace B0138

open Finset B0055 Function Matrix MultilinearSystem

open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

omit [Fintype K] [DecidableEq K] in
theorem isMultilinearOn_snoc {W : Type} [AddCommGroup W] [Module K W]
    (T : (Fin 4 → W) →ₘₗ[K] K) (w : W) :
    IsMultilinearOn (univ : Finset (Fin 3)) fun x => T (Fin.snoc x w) where
  eq_of_eqOn h h' hh := by rw [funext fun i => hh i (mem_univ i)]
  map_add h i _ a b := by
    simp only [Fin.snoc_update]
    exact T.map_update_add _ _ _ _
  map_smul h i _ c a := by
    simp only [Fin.snoc_update]
    rw [T.map_update_smul, smul_eq_mul, RingHom.id_apply]

noncomputable def kernelSystem (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) :
    MultilinearSystem K (Fin n → K) 3 where
  size := n
  support _ := univ
  form j x := T (Fin.snoc x (Pi.single j 1))
  isMultilinearOn _ := isMultilinearOn_snoc T _

omit [Fintype K] [DecidableEq K] in
theorem mem_variety_kernelSystem {T : (Fin 4 → Fin n → K) →ₘₗ[K] K} {x : Fin 3 → Fin n → K} :
    x ∈ (kernelSystem T).variety ↔ ∀ y, T (Fin.snoc x y) = 0 := by
  constructor
  · intro hx y
    have e : ∀ v, T (Fin.snoc x v) = T.toLinearMap (Fin.snoc x 0) (Fin.last 3) v := fun v => by
      rw [MultilinearMap.toLinearMap_apply, Fin.update_snoc_last]
    rw [e, pi_eq_sum_univ' y, map_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [map_smul, ← e, smul_eq_mul]
    have h : T (Fin.snoc x (Pi.single j 1)) = 0 := mem_variety.1 hx j
    rw [h, mul_zero]
  · intro h j
    exact h _

theorem snoc_insertNth_last {W : Type} (x : Fin 2 → W) (u y : W) :
    Fin.snoc ((Fin.last 2).insertNth u x) y = ![x 0, x 1, u, y] := by
  rw [Fin.insertNth_last']
  funext l
  fin_cases l <;> rfl

omit [Fintype K] [DecidableEq K] in
theorem mulVec_transpose_fibreMatrix (T : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (x : Fin 2 → Fin n → K) (u : Fin n → K) (j : Fin n) :
    ((fibreMatrix T x)ᵀ *ᵥ u) j = T ![x 0, x 1, u, Pi.single j 1] := by
  have e : ∀ v, T ![x 0, x 1, v, Pi.single j 1] =
      T.toLinearMap ![x 0, x 1, 0, Pi.single j 1] 2 v := fun v => by
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext l
    fin_cases l <;> rfl
  conv_rhs => rw [e, pi_eq_sum_univ' u, map_sum]
  simp only [mulVec, dotProduct, transpose_apply, fibreMatrix]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, ← e, smul_eq_mul, mul_comm]

theorem exists_system_rank_fibreMatrix_le (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) {r : ℝ}
    (hr : 0 ≤ r) (hT : AnalyticRankLE T r) :
    ∃ (Γ : MultilinearSystem K (Fin n → K) 2) (β : ℕ),
      ((Γ.size + β : ℕ) : ℝ) ≤ denseConst 3 * (r + 1) ∧ (0 : Fin 2 → Fin n → K) ∈ Γ.variety ∧
        ∀ x ∈ Γ.variety, (fibreMatrix T x).rank ≤ β := by
  have hdense : (Fintype.card (Fin n → K) : ℝ) ^ 3 ≤ (Fintype.card K : ℝ) ^ r *
      #(univ.filter fun x => x ∈ (kernelSystem T).variety) := by
    have h : #(univ.filter fun x => x ∈ (kernelSystem T).variety) = kernelCount T := by
      unfold kernelCount
      exact congrArg card (filter_congr fun x _ => mem_variety_kernelSystem)
    rw [h]
    exact hT
  obtain ⟨Γ'', hsub, h0, hsize⟩ := denseVarietyBound 3 (kernelSystem T) r hr hdense
  let Γ : MultilinearSystem K (Fin n → K) 2 :=
    ofFintype (ι := {j : Fin Γ''.size // Fin.last 2 ∉ Γ''.support j})
      (fun j => (Γ''.slice (Fin.last 2) 0).support j.1)
      (fun j => (Γ''.slice (Fin.last 2) 0).form j.1)
      (fun j => (Γ''.slice (Fin.last 2) 0).isMultilinearOn j.1)
  refine ⟨Γ, #(univ.filter fun j => Fin.last 2 ∈ Γ''.support j), ?_, ?_, fun x hx => ?_⟩
  · have h1 : Γ.size + #(univ.filter fun j => Fin.last 2 ∈ Γ''.support j) = Γ''.size := by
      rw [size_ofFintype, Fintype.card_subtype, add_comm,
        card_filter_add_card_filter_not (s := univ), card_univ, Fintype.card_fin]
    rw [h1]
    exact hsize
  · have hz : Fin.insertNth (α := fun _ => Fin n → K) (Fin.last 2) 0 0 = 0 := by
      funext l
      rcases Fin.eq_self_or_eq_succAbove (Fin.last 2) l with rfl | ⟨l, rfl⟩ <;> simp
    refine mem_variety_ofFintype.2 fun j => ?_
    show Γ''.form j.1 (Fin.insertNth (α := fun _ => Fin n → K) (Fin.last 2) 0 0) = 0
    rw [hz]
    exact h0 j.1
  · set z0 : Fin 3 → Fin n → K := (Fin.last 2).insertNth 0 x with hz0def
    have hz0 : z0 ∈ Γ''.variety := by
      rw [mem_variety]
      intro j
      by_cases hj : Fin.last 2 ∈ Γ''.support j
      · have h0 : (0 : Fin n → K) ∈ Γ''.fibre z0 (Fin.last 2) := zero_mem _
        have h1 := (mem_fibre.1 h0) j hj
        rwa [hz0def, Fin.update_insertNth] at h1
      · exact (mem_variety_ofFintype.1 hx) ⟨j, hj⟩
    set M := fibreMatrix T x with hM
    have hker : Γ''.fibre z0 (Fin.last 2) ≤ LinearMap.ker Mᵀ.mulVecLin := by
      intro u hu
      have h1 : update z0 (Fin.last 2) u ∈ Γ''.variety := (mem_fibre_iff hz0).1 hu
      have h2 := mem_variety_kernelSystem.1 (hsub h1)
      rw [hz0def, Fin.update_insertNth] at h2
      rw [LinearMap.mem_ker]
      funext j
      rw [mulVecLin_apply, hM, mulVec_transpose_fibreMatrix, Pi.zero_apply,
        ← snoc_insertNth_last x u]
      exact h2 _
    have hcard1 := card_le_card_fibre_mul Γ'' z0 (Fin.last 2)
    have hcard2 : Nat.card (Γ''.fibre z0 (Fin.last 2)) ≤ Nat.card (LinearMap.ker Mᵀ.mulVecLin) :=
      Nat.card_le_card_of_injective (Submodule.inclusion hker) (Submodule.inclusion_injective hker)
    have hkercard : Nat.card (LinearMap.ker Mᵀ.mulVecLin) =
        Fintype.card K ^ Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) := by
      rw [Nat.card_eq_fintype_card (α := LinearMap.ker Mᵀ.mulVecLin),
        Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker Mᵀ.mulVecLin)]
    have hW : Fintype.card (Fin n → K) = Fintype.card K ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin]
    have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hrank : M.rank = Module.finrank K (LinearMap.range Mᵀ.mulVecLin) := by
      rw [← rank_transpose M]
      rfl
    have hpow : Fintype.card K ^ n ≤
        Fintype.card K ^ (Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) +
          #(univ.filter fun j => Fin.last 2 ∈ Γ''.support j)) := by
      rw [pow_add, ← hkercard, ← hW]
      exact hcard1.trans (Nat.mul_le_mul_right _ hcard2)
    have h3 := (Nat.pow_le_pow_iff_right Fintype.one_lt_card).1 hpow
    omega

end B0138
