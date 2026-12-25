module

public import B0042.Statements.Main
public import B0031.PSD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0042

open Matrix Complex Statements
open scoped ComplexOrder

noncomputable section

section Parties

variable {κ : Type} [DecidableEq κ] {d : κ → ℕ}

def idxEquiv (S : Finset κ) : IdxIn d S × IdxOut d S ≃ Idx d :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) fun i => Fin (d i)).symm

theorem idxEquiv_apply (S : Finset κ) (u : IdxIn d S) (v : IdxOut d S) :
    idxEquiv S (u, v) = join S u v := rfl

end Parties

def piProdEquiv {V T₁ T₂ : Type*} (e : T₁ × T₂ ≃ V) (n : ℕ) :
    (Fin n → T₁) × (Fin n → T₂) ≃ (Fin n → V) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => T₁) (fun _ => T₂)).symm.trans
    (Equiv.piCongrRight fun _ => e)

def tpow {V : Type*} (φ : V → ℂ) (n : ℕ) (x : Fin n → V) : ℂ := ∏ k, φ (x k)

theorem marginal_eq {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) :
    marginal S σ = B0031.margOf (piProdEquiv (idxEquiv S) n) σ := rfl

theorem nonempty_of_unit {V : Type*} [Fintype V] {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [dotProduct, Finset.univ_eq_empty, Finset.sum_empty] at hψ
  exact zero_ne_one hψ

theorem card_pos_of_unit {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] (e : T₁ × T₂ ≃ V)
    {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : 0 < Fintype.card T₁ := by
  obtain ⟨x⟩ := nonempty_of_unit hψ
  exact Fintype.card_pos_iff.mpr ⟨(e.symm x).1⟩

def sqNorm {T : Type*} [Fintype T] (c : T → ℂ) : ℝ := ∑ i, ‖c i‖ ^ 2

theorem sqNorm_nonneg {T : Type*} [Fintype T] (c : T → ℂ) : 0 ≤ sqNorm c :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖c i‖

theorem star_dotProduct_self_eq {T : Type*} [Fintype T] (c : T → ℂ) :
    star c ⬝ᵥ c = (sqNorm c : ℂ) := by
  show ∑ i, star (c i) * c i = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' (c i)

theorem sqNorm_smul {T : Type*} [Fintype T] (a : ℂ) (c : T → ℂ) :
    sqNorm (a • c) = ‖a‖ ^ 2 * sqNorm c := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem sqNorm_eq_zero {T : Type*} [Fintype T] {c : T → ℂ} (h : sqNorm c = 0) : c = 0 := by
  have h2 := star_dotProduct_self_eq c
  rw [h, Complex.ofReal_zero] at h2
  exact dotProduct_star_self_eq_zero.mp h2

theorem sqNorm_pos {T : Type*} [Fintype T] {c : T → ℂ} (h : c ≠ 0) : 0 < sqNorm c :=
  (sqNorm_nonneg c).lt_of_ne' fun h0 => h (sqNorm_eq_zero h0)

theorem abs_sqrt_sqNorm_sub_le {T : Type*} [Fintype T] (a b : T → ℂ) :
    |Real.sqrt (sqNorm a) - Real.sqrt (sqNorm b)| ≤ Real.sqrt (sqNorm (a - b)) := by
  have h := abs_norm_sub_norm_le (WithLp.toLp 2 a : EuclideanSpace ℂ T) (WithLp.toLp 2 b)
  rw [← WithLp.toLp_sub, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq] at h
  exact h

theorem norm_dotProduct_le {T : Type*} [Fintype T] (a b : T → ℂ) :
    ‖star a ⬝ᵥ b‖ ≤ Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b) := by
  calc ‖star a ⬝ᵥ b‖ = ‖∑ i, star (a i) * b i‖ := rfl
    _ ≤ ∑ i, ‖star (a i) * b i‖ := norm_sum_le _ _
    _ = ∑ i, ‖a i‖ * ‖b i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)

open scoped Classical in
def normalized {T : Type*} [Fintype T] [DecidableEq T] (v₀ : T) (c : T → ℂ) : T → ℂ :=
  if c = 0 then Pi.single v₀ 1 else (((Real.sqrt (sqNorm c))⁻¹ : ℝ) : ℂ) • c

theorem normalized_unit {T : Type*} [Fintype T] [DecidableEq T] (v₀ : T) (c : T → ℂ) :
    star (normalized v₀ c) ⬝ᵥ normalized v₀ c = 1 := by
  unfold normalized
  split_ifs with h
  · rw [dotProduct_single, Pi.star_apply, Pi.single_eq_same, star_one, mul_one]
  · have hpos := sqNorm_pos h
    rw [star_dotProduct_self_eq, sqNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

theorem smul_normalized {T : Type*} [Fintype T] [DecidableEq T] (v₀ : T) (c : T → ℂ) :
    (Real.sqrt (sqNorm c) : ℂ) • normalized v₀ c = c := by
  unfold normalized
  split_ifs with h
  · rw [h]
    simp [sqNorm]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (sqNorm_pos h)).ne',
      Complex.ofReal_one, one_smul]

variable {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]

def reshapeMat (e : T₁ × T₂ ≃ V) (φ : V → ℂ) : Matrix T₁ T₂ ℂ := fun u v => φ (e (u, v))

def reducedMat (e : T₁ × T₂ ≃ V) (φ : V → ℂ) : Matrix T₁ T₁ ℂ := reshapeMat e φ * (reshapeMat e φ)ᴴ

omit [Fintype V] [Fintype T₁] [DecidableEq T₁] in
theorem reducedMat_isHermitian (e : T₁ × T₂ ≃ V) (φ : V → ℂ) : (reducedMat e φ).IsHermitian :=
  isHermitian_mul_conjTranspose_self _

def eig (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) : T₁ → ℝ := (reducedMat_isHermitian e ψ).eigenvalues

def eigv (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (k : T₁) : T₁ → ℂ :=
  ⇑((reducedMat_isHermitian e ψ).eigenvectorBasis k)

def coef (e : T₁ × T₂ ≃ V) (b : T₁ → T₁ → ℂ) (φ : V → ℂ) (j : T₁) : T₂ → ℂ :=
  fun v => ∑ u, star (b j u) * φ (e (u, v))

structure IsONB (b : T₁ → T₁ → ℂ) : Prop where
  orth : ∀ j k, star (b j) ⬝ᵥ b k = if j = k then 1 else 0
  compl : ∀ u u', ∑ j, b j u * star (b j u') = if u = u' then 1 else 0

def LogRatioLE {T : Type*} (l : T → ℝ) (K : ℝ) : Prop :=
  ∀ j k, l j ≠ 0 → l k ≠ 0 → Real.log (l j) - Real.log (l k) ≤ K

def vnEntropy (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) : ℝ := ∑ k, Real.negMulLog (eig e ψ k)

def centeredLogEig (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (k : T₁) : ℝ :=
  Real.log (eig e ψ k) + vnEntropy e ψ

omit [Fintype V] in
theorem isONB_eigenvectorBasis {A : Matrix T₁ T₁ ℂ} (hA : A.IsHermitian) :
    IsONB fun j => ⇑(hA.eigenvectorBasis j) where
  orth j k := by
    have h := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  compl u u' := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2) u) u'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply] using h

omit [Fintype V] in
theorem isONB_eigv (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) : IsONB (eigv e ψ) :=
  isONB_eigenvectorBasis (reducedMat_isHermitian e ψ)

omit [Fintype V] [Fintype T₂] in
theorem eq_sum_coef {b : T₁ → T₁ → ℂ} (hb : IsONB b) (e : T₁ × T₂ ≃ V) (φ : V → ℂ) (u : T₁)
    (v : T₂) : φ (e (u, v)) = ∑ j, b j u * coef e b φ j v := by
  symm
  calc ∑ j, b j u * coef e b φ j v
      = ∑ j, ∑ u', b j u * star (b j u') * φ (e (u', v)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [coef, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u' _ => (mul_assoc _ _ _).symm
    _ = ∑ u', (∑ j, b j u * star (b j u')) * φ (e (u', v)) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = φ (e (u, v)) := by
        simp only [hb.compl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]

omit [Fintype V] [Fintype T₂] in
theorem coef_eq_of_expansion {b : T₁ → T₁ → ℂ} (hb : IsONB b) (e : T₁ × T₂ ≃ V)
    {φ : V → ℂ} {f : T₁ → T₂ → ℂ} (h : ∀ u v, φ (e (u, v)) = ∑ k, b k u * f k v) (j : T₁) :
    coef e b φ j = f j := by
  funext v
  calc coef e b φ j v = ∑ u, ∑ k, star (b j u) * (b k u * f k v) := by
        simp only [coef, h, Finset.mul_sum]
    _ = ∑ k, (star (b j) ⬝ᵥ b k) * f k v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => (mul_assoc _ _ _).symm
    _ = f j v := by
        simp only [hb.orth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]

theorem sum_dotProduct_coef {b : T₁ → T₁ → ℂ} (hb : IsONB b) (e : T₁ × T₂ ≃ V)
    (φ φ' : V → ℂ) : ∑ j, star (coef e b φ j) ⬝ᵥ coef e b φ' j = star φ ⬝ᵥ φ' := by
  have hstar : ∀ j v, star (coef e b φ j v) = ∑ u, b j u * star (φ (e (u, v))) := by
    intro j v
    simp only [coef, star_sum, star_mul', star_star]
  have h1 : star φ ⬝ᵥ φ' = ∑ v, ∑ u, star (φ (e (u, v))) * φ' (e (u, v)) := by
    rw [← Fintype.sum_prod_type_right (fun p : T₁ × T₂ => star (φ (e p)) * φ' (e p))]
    exact (Equiv.sum_comp e (fun x => star (φ x) * φ' x)).symm
  rw [h1]
  calc ∑ j, star (coef e b φ j) ⬝ᵥ coef e b φ' j
      = ∑ j, ∑ v, ∑ u, b j u * star (φ (e (u, v))) * coef e b φ' j v := by
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Pi.star_apply, hstar, Finset.sum_mul]
    _ = ∑ v, ∑ u, ∑ j, b j u * star (φ (e (u, v))) * coef e b φ' j v := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ v, ∑ u, star (φ (e (u, v))) * φ' (e (u, v)) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        rw [eq_sum_coef hb e φ' u v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

theorem sum_sqNorm_coef {b : T₁ → T₁ → ℂ} (hb : IsONB b) (e : T₁ × T₂ ≃ V) (φ : V → ℂ) :
    ∑ j, sqNorm (coef e b φ j) = sqNorm φ := by
  have h := sum_dotProduct_coef hb e φ φ
  simp only [star_dotProduct_self_eq, ← Complex.ofReal_sum] at h
  exact_mod_cast h

omit [Fintype V] [DecidableEq T₁] [Fintype T₂] in
theorem coef_sub (e : T₁ × T₂ ≃ V) (b : T₁ → T₁ → ℂ) (φ φ' : V → ℂ) (j : T₁) :
    coef e b (φ - φ') j = coef e b φ j - coef e b φ' j := by
  funext v
  simp only [coef, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype V] [DecidableEq T₁] [Fintype T₂] in
theorem coef_smul (e : T₁ × T₂ ≃ V) (b : T₁ → T₁ → ℂ) (c : ℂ) (φ : V → ℂ) (j : T₁) :
    coef e b (c • φ) j = c • coef e b φ j := by
  funext v
  simp only [coef, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

omit [Fintype V] in
theorem coef_eigv_orth (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (k l : T₁) :
    star (coef e (eigv e ψ) ψ k) ⬝ᵥ coef e (eigv e ψ) ψ l =
      if k = l then (eig e ψ k : ℂ) else 0 := by
  have hc : ∀ j, coef e (eigv e ψ) ψ j = star (eigv e ψ j) ᵥ* reshapeMat e ψ := fun j => rfl
  have hv : reducedMat e ψ *ᵥ eigv e ψ k = (eig e ψ k : ℂ) • eigv e ψ k := by
    have h := (reducedMat_isHermitian e ψ).mulVec_eigenvectorBasis k
    unfold eigv eig
    rw [h]
    funext u
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hc, hc, Matrix.star_vecMul, star_star, dotProduct_comm, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← reducedMat, hv, dotProduct_smul, (isONB_eigv e ψ).orth l k, smul_eq_mul]
  by_cases h : k = l
  · subst h
    simp
  · simp [h, Ne.symm h]

omit [Fintype V] in
theorem eig_eq_sqNorm (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (k : T₁) :
    eig e ψ k = sqNorm (coef e (eigv e ψ) ψ k) := by
  have h := coef_eigv_orth e ψ k k
  rw [ite_eq_left rfl, star_dotProduct_self_eq] at h
  exact_mod_cast h.symm

omit [Fintype V] in
theorem eig_nonneg (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (k : T₁) : 0 ≤ eig e ψ k := by
  rw [eig_eq_sqNorm]
  exact sqNorm_nonneg _

theorem sum_eig (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ k, eig e ψ k = 1 := by
  have h := sum_sqNorm_coef (isONB_eigv e ψ) e ψ
  have h1 : sqNorm ψ = 1 := by
    have h2 := star_dotProduct_self_eq ψ
    rw [hψ] at h2
    exact_mod_cast h2.symm
  simp only [← eig_eq_sqNorm] at h
  rw [h, h1]

theorem eig_le_one (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (k : T₁) :
    eig e ψ k ≤ 1 := by
  rw [← sum_eig e hψ]
  exact Finset.single_le_sum (fun l _ => eig_nonneg e ψ l) (Finset.mem_univ k)

omit [Fintype V] in
theorem coef_eigv_eq_zero (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) {k : T₁} (h : eig e ψ k = 0) :
    coef e (eigv e ψ) ψ k = 0 := by
  rw [eig_eq_sqNorm] at h
  exact sqNorm_eq_zero h

theorem abs_centeredLogEig_le (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig e ψ) K) {k : T₁} (hk : eig e ψ k ≠ 0) : |centeredLogEig e ψ k| ≤ K := by
  have h : centeredLogEig e ψ k =
      ∑ l, eig e ψ l * (Real.log (eig e ψ k) - Real.log (eig e ψ l)) := by
    simp only [centeredLogEig, vnEntropy, Real.negMulLog, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_eig e hψ, one_mul, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [h]
  calc |∑ l, eig e ψ l * (Real.log (eig e ψ k) - Real.log (eig e ψ l))|
      ≤ ∑ l, |eig e ψ l * (Real.log (eig e ψ k) - Real.log (eig e ψ l))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, eig e ψ l * K := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_of_nonneg (eig_nonneg e ψ l)]
        by_cases hl : eig e ψ l = 0
        · rw [hl, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (abs_sub_le_iff.mpr ⟨hK k l hk hl, hK l k hl hk⟩) (eig_nonneg e ψ l)
    _ = K := by rw [← Finset.sum_mul, sum_eig e hψ, one_mul]

theorem sum_eig_centeredLogEig (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ k, eig e ψ k * centeredLogEig e ψ k = 0 := by
  simp only [centeredLogEig, vnEntropy, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_eig e hψ, one_mul, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

theorem sum_eig_centeredLogEig_sq (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig e ψ) K) : ∑ k, eig e ψ k * centeredLogEig e ψ k ^ 2 ≤ K ^ 2 / 2 := by
  have h1 := sum_eig e hψ
  have h0 := sum_eig_centeredLogEig e hψ
  have hinner : ∀ k, ∑ l, eig e ψ l * (centeredLogEig e ψ k - centeredLogEig e ψ l) ^ 2 =
      centeredLogEig e ψ k ^ 2 + ∑ l, eig e ψ l * centeredLogEig e ψ l ^ 2 := by
    intro k
    have e1 : ∀ l, eig e ψ l * (centeredLogEig e ψ k - centeredLogEig e ψ l) ^ 2 =
        centeredLogEig e ψ k ^ 2 * eig e ψ l -
          2 * centeredLogEig e ψ k * (eig e ψ l * centeredLogEig e ψ l) +
          eig e ψ l * centeredLogEig e ψ l ^ 2 := fun l => by ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h0]
    ring
  have hle : ∀ k, eig e ψ k ≠ 0 →
      ∑ l, eig e ψ l * (centeredLogEig e ψ k - centeredLogEig e ψ l) ^ 2 ≤ K ^ 2 := by
    intro k hk
    calc ∑ l, eig e ψ l * (centeredLogEig e ψ k - centeredLogEig e ψ l) ^ 2
        ≤ ∑ l, eig e ψ l * K ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases hl : eig e ψ l = 0
          · rw [hl, zero_mul, zero_mul]
          have hd : centeredLogEig e ψ k - centeredLogEig e ψ l =
              Real.log (eig e ψ k) - Real.log (eig e ψ l) := by
            simp only [centeredLogEig]
            ring
          refine mul_le_mul_of_nonneg_left ?_ (eig_nonneg e ψ l)
          rw [hd]
          have h4 := hK l k hl hk
          exact sq_le_sq' (by linarith) (hK k l hk hl)
      _ = K ^ 2 := by rw [← Finset.sum_mul, h1, one_mul]
  have hsum :
      ∑ k, eig e ψ k * ∑ l, eig e ψ l * (centeredLogEig e ψ k - centeredLogEig e ψ l) ^ 2 ≤
        K ^ 2 := by
    calc ∑ k, eig e ψ k * ∑ l, eig e ψ l * (centeredLogEig e ψ k - centeredLogEig e ψ l) ^ 2
        ≤ ∑ k, eig e ψ k * K ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : eig e ψ k = 0
          · rw [hk, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hle k hk) (eig_nonneg e ψ k)
      _ = K ^ 2 := by rw [← Finset.sum_mul, h1, one_mul]
  simp only [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul] at hsum
  linarith

omit [Fintype V] in
theorem eq_sum_coef_normalized [DecidableEq T₂] {b : T₁ → T₁ → ℂ} (hb : IsONB b) (e : T₁ × T₂ ≃ V)
    (φ : V → ℂ) (v₀ : T₂) (u : T₁) (v : T₂) :
    φ (e (u, v)) = ∑ j, (Real.sqrt (sqNorm (coef e b φ j)) : ℂ) * b j u *
      normalized v₀ (coef e b φ j) v := by
  rw [eq_sum_coef hb e φ u v]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun (smul_normalized v₀ (coef e b φ j)) v
  rw [Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  ring

end

section Products

variable {V T₁ T₂ ι : Type*}

theorem tpow_decomp [Fintype ι] (e : T₁ × T₂ ≃ V) (φ : V → ℂ) (c : ι → ℂ) (b : ι → T₁ → ℂ)
    (w : ι → T₂ → ℂ) (h : ∀ u v, φ (e (u, v)) = ∑ j, c j * b j u * w j v) (n : ℕ)
    (u : Fin n → T₁) (v : Fin n → T₂) :
    tpow φ n (piProdEquiv e n (u, v)) =
      ∑ J : Fin n → ι, (∏ k, c (J k)) * (∏ k, b (J k) (u k)) * ∏ k, w (J k) (v k) := by
  calc tpow φ n (piProdEquiv e n (u, v)) = ∏ k, φ (e (u k, v k)) := rfl
    _ = ∏ k, ∑ j, c j * b j (u k) * w j (v k) := Finset.prod_congr rfl fun k _ => h (u k) (v k)
    _ = ∑ J : Fin n → ι, ∏ k, c (J k) * b (J k) (u k) * w (J k) (v k) :=
        Fintype.prod_sum fun k j => c j * b j (u k) * w j (v k)
    _ = _ := by simp only [Finset.prod_mul_distrib]

theorem star_prod_dotProduct [Fintype T₁] {n : ℕ} (f g : Fin n → T₁ → ℂ) :
    star (fun u : Fin n → T₁ => ∏ k, f k (u k)) ⬝ᵥ (fun u => ∏ k, g k (u k)) =
      ∏ k, star (f k) ⬝ᵥ g k := by
  calc _ = ∑ u : Fin n → T₁, ∏ k, star (f k (u k)) * g k (u k) := by
        show ∑ u : Fin n → T₁, star (∏ k, f k (u k)) * ∏ k, g k (u k) = _
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [star_prod, Finset.prod_mul_distrib]
    _ = _ := (Fintype.prod_sum fun k a => star (f k a) * g k a).symm

theorem prod_orthonormal [Fintype T₁] [DecidableEq ι] (b : ι → T₁ → ℂ)
    (hb : ∀ j k, star (b j) ⬝ᵥ b k = if j = k then 1 else 0) {n : ℕ} (J J' : Fin n → ι) :
    star (fun u : Fin n → T₁ => ∏ k, b (J k) (u k)) ⬝ᵥ (fun u => ∏ k, b (J' k) (u k)) =
      if J = J' then 1 else 0 := by
  refine (star_prod_dotProduct (fun k => b (J k)) (fun k => b (J' k))).trans ?_
  simp only [hb]
  by_cases h : J = J'
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun k _ => ite_eq_left (congrFun h k)
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem prod_unit [Fintype T₂] (w : ι → T₂ → ℂ) (hw : ∀ j, star (w j) ⬝ᵥ w j = 1) {n : ℕ}
    (J : Fin n → ι) :
    star (fun v : Fin n → T₂ => ∏ k, w (J k) (v k)) ⬝ᵥ (fun v => ∏ k, w (J k) (v k)) = 1 :=
  (star_prod_dotProduct (fun k => w (J k)) (fun k => w (J k))).trans
    (Finset.prod_eq_one fun k _ => hw (J k))

theorem sum_norm_prod_rpow [Fintype ι] (q : ℝ) (c : ι → ℂ) (n : ℕ) :
    ∑ J : Fin n → ι, ‖∏ k, c (J k)‖ ^ q = (∑ j, ‖c j‖ ^ q) ^ n := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Complex.norm_prod]
  exact (Real.finsetProd_rpow Finset.univ (fun k => ‖c (J k)‖) (fun k _ => norm_nonneg _) _).symm

theorem sqNorm_tpow [Fintype V] (φ : V → ℂ) (n : ℕ) : sqNorm (tpow φ n) = sqNorm φ ^ n := by
  have h : star (tpow φ n) ⬝ᵥ tpow φ n = (star φ ⬝ᵥ φ) ^ n :=
    (star_prod_dotProduct (fun _ => φ) (fun _ => φ)).trans (Fin.prod_const n _)
  rw [star_dotProduct_self_eq, star_dotProduct_self_eq, ← Complex.ofReal_pow] at h
  exact_mod_cast h

end Products

end B0042
