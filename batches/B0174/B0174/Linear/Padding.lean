module

public import B0174.Linear.Basic
public import B0038.Linear.Rank

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements Polynomial

noncomputable section

variable {K : Type*} [Field K]

def padExt {n M : ℕ} (_hnM : n ≤ M) : (Fin n → K) →ₗ[K] (Fin M → K) where
  toFun v i := if h : (i : ℕ) < n then v ⟨i, h⟩ else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def padRes {n M : ℕ} (hnM : n ≤ M) : (Fin M → K) →ₗ[K] (Fin n → K) :=
  LinearMap.funLeft K K (Fin.castLE hnM)

theorem padRes_comp_padExt {n M : ℕ} (hnM : n ≤ M) :
    padRes (K := K) hnM ∘ₗ padExt hnM = LinearMap.id := by
  ext v j
  simp [padRes, padExt, LinearMap.funLeft_apply]

theorem sum_fin_castLE {n M : ℕ} (hnM : n ≤ M) {A : Type*} [AddCommMonoid A] (f : Fin M → A)
    (hf : ∀ j : Fin M, n ≤ (j : ℕ) → f j = 0) : ∑ j, f j = ∑ j : Fin n, f (Fin.castLE hnM j) := by
  calc ∑ j, f j = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hnM), f j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j ?_).symm
        by_contra hlt
        push Not at hlt
        exact hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
    _ = ∑ j : Fin n, f (Fin.castLE hnM j) := Finset.sum_map _ _ _

theorem toLin'_pad {n M : ℕ} (hnM : n ≤ M) (A : Matrix (Fin n) (Fin n) K) :
    toLin' (pad M A) = padExt hnM ∘ₗ toLin' A ∘ₗ padRes hnM := by
  ext w i
  simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, padExt, padRes, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.funLeft_apply]
  split_ifs with hi
  · rw [sum_fin_castLE hnM]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [pad, hi]
    · intro j hj
      simp [pad, show ¬ (j : ℕ) < n by omega]
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp [pad, hi]

theorem pad_injective {n M : ℕ} (hnM : n ≤ M) {A B : Matrix (Fin n) (Fin n) K}
    (h : pad M A = pad M B) : A = B := by
  ext i j
  have := congrFun (congrFun h (Fin.castLE hnM i)) (Fin.castLE hnM j)
  simpa [pad] using this

theorem pad_mul {n M : ℕ} (hnM : n ≤ M) (A B : Matrix (Fin n) (Fin n) K) :
    pad M (A * B) = pad M A * pad M B := by
  apply (Matrix.toLin' (R := K) (m := Fin M) (n := Fin M)).injective
  rw [Matrix.toLin'_mul, toLin'_pad hnM, toLin'_pad hnM, toLin'_pad hnM, Matrix.toLin'_mul]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [show padRes hnM (padExt hnM (toLin' B (padRes hnM v))) = toLin' B (padRes hnM v) from
    LinearMap.congr_fun (padRes_comp_padExt hnM) _]

theorem pad_sub {n M : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    pad M (A - B) = pad M A - pad M B := by
  ext i j
  simp only [pad, Matrix.sub_apply]
  split_ifs <;> simp

theorem pad_map {L : Type*} [Field L] {n M : ℕ} (f : K →+* L) (A : Matrix (Fin n) (Fin n) K) :
    pad M (A.map f) = (pad M A).map f := by
  ext i j
  simp only [pad, Matrix.map_apply]
  split_ifs <;> simp

theorem eq_zero_of_rank_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (h : A.rank = 0) :
    A = 0 := by
  have h' : rk (toLin' A) = 0 := h
  have := eq_zero_of_rk_eq_zero _ h'
  exact (Matrix.toLin' (R := K) (m := Fin m) (n := Fin m)).injective (by rw [this, map_zero])

theorem aeval_conj_X_mul {U E : Type*} [AddCommGroup U] [Module K U] [AddCommGroup E]
    [Module K E] (j : U →ₗ[K] E) (q : E →ₗ[K] U) (hqj : q ∘ₗ j = LinearMap.id)
    (G : Module.End K U) (ψ : K[X]) :
    aeval (j ∘ₗ G ∘ₗ q) (X * ψ) = j ∘ₗ aeval G (X * ψ) ∘ₗ q := by
  have hpow : ∀ n : ℕ, (j ∘ₗ G ∘ₗ q) ^ (n + 1) = j ∘ₗ (G ^ (n + 1)) ∘ₗ q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      refine LinearMap.ext fun x => ?_
      have h := LinearMap.congr_fun hqj (G (q x))
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
      simp only [mul_apply_eq_comp, LinearMap.comp_apply]
      rw [h, pow_succ G (n + 1), mul_apply_eq_comp]
  induction ψ using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, map_add, map_add, hf, hg]
    ext x
    simp
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', map_mul, map_mul, aeval_C,
      aeval_C, map_pow, map_pow, aeval_X, aeval_X, hpow]
    ext x
    simp [Algebra.algebraMap_eq_smul_one]

end

end B0174
