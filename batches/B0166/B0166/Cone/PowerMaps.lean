module

public import B0166.Cone.Dependence
public import B0166.Product.Power
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Module

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

def wordProductOf (μ : BilinearProduct F A) {d : ℕ} (b : Fin d → A) :
    ∀ {m : ℕ}, (Fin (m + 1) → Fin d) → A
  | 0, w => b (w 0)
  | _ + 1, w => μ (b (w 0)) (wordProductOf μ b (Fin.tail w))

def consEquivFun (β : Type*) (m : ℕ) : (Fin (m + 1) → β) ≃ β × (Fin m → β) where
  toFun w := (w 0, Fin.tail w)
  invFun p := Fin.cons p.1 p.2
  left_inv w := Fin.cons_self_tail w
  right_inv p := by simp

theorem sum_fun_succ {β M : Type*} [Fintype β] [AddCommMonoid M] {m : ℕ}
    (G : (Fin (m + 1) → β) → M) :
    ∑ w, G w = ∑ a, ∑ w : Fin m → β, G (Fin.cons a w) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (consEquivFun β m) _ _ fun w => by
    simp [consEquivFun, Fin.cons_self_tail]

theorem power_sum_expansion (μ : BilinearProduct F A) {d : ℕ} (b : Fin d → A) (y : Fin d → F)
    (m : ℕ) : power μ (m + 1) (∑ k, y k • b k) =
      ∑ w : Fin (m + 1) → Fin d, (∏ j, y (w j)) • wordProductOf μ b w := by
  induction m with
  | zero =>
    rw [power_one, sum_fun_succ (fun w : Fin (0 + 1) → Fin d =>
      (∏ j, y (w j)) • wordProductOf μ b w)]
    simp [wordProductOf]
  | succ m ih =>
    rw [power_succ μ (by omega), ih, sum_fun_succ (fun w : Fin (m + 1 + 1) → Fin d =>
      (∏ j, y (w j)) • wordProductOf μ b w)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro w _
    simp [wordProductOf, Fin.tail_cons, Fin.prod_univ_succ, mul_comm]

theorem isHomogeneous_wordMonomial {d : ℕ} {m : ℕ} (w : Fin m → Fin d) (c : F) :
    (C c * ∏ j, X (w j) : MvPolynomial (Fin d) F).IsHomogeneous m := by
  have h := IsHomogeneous.prod (univ : Finset (Fin m)) (fun j => (X (w j) : MvPolynomial (Fin d) F))
    (fun _ => 1) (fun j _ => isHomogeneous_X F (w j))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact (h.C_mul c)

theorem finrank_le_of_power_map [IsAlgClosed F] (μ : BilinearProduct F A) (V : Submodule F A)
    [FiniteDimensional F V] {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (L : A →ₗ[F] W) (m : ℕ) (H : ∀ v ∈ V, L (power μ (m + 1) v) = 0 → v = 0) :
    finrank F V ≤ finrank F W := by
  let b := Module.finBasis F V
  let c := Module.finBasis F W
  let bv : Fin (finrank F V) → A := fun k => (b k : A)
  let f : Fin (finrank F W) → MvPolynomial (Fin (finrank F V)) F := fun j =>
    ∑ w : Fin (m + 1) → Fin (finrank F V), C (c.repr (L (wordProductOf μ bv w)) j) *
      ∏ i, X (w i)
  have hf : ∀ j, (f j).IsHomogeneous (m + 1) := fun j =>
    IsHomogeneous.sum _ _ _ fun w _ => isHomogeneous_wordMonomial w _
  have heval : ∀ y j, eval y (f j) = c.repr (L (power μ (m + 1) (∑ k, y k • bv k))) j := by
    intro y j
    simp only [f, map_sum, eval_mul, eval_C, eval_prod, eval_X]
    rw [power_sum_expansion, map_sum, map_sum, Finset.sum_apply']
    refine sum_congr rfl fun w _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have H' : ∀ y : Fin (finrank F V) → F, (∀ j, eval y (f j) = 0) → y = 0 := by
    intro y hy
    have hL : L (power μ (m + 1) (∑ k, y k • bv k)) = 0 := by
      apply c.repr.injective
      ext j
      rw [← heval, hy j, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hv : (∑ k, y k • bv k) = ((∑ k, y k • b k : V) : A) := by
      simp [bv]
    rw [hv] at hL
    have h0 : (∑ k, y k • b k : V) = 0 :=
      (Submodule.coe_eq_zero).mp (H _ (Submodule.coe_mem _) hL)
    funext k
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) y h0 k
  exact le_of_forms_trivial_zero f (fun _ => m + 1) hf (fun _ => by omega) H'

theorem finrank_le_of_power_map_submodule [IsAlgClosed F] (μ : BilinearProduct F A)
    (V : Submodule F A) [FiniteDimensional F V] (W : Submodule F A) [FiniteDimensional F W]
    (L : A →ₗ[F] A) (m : ℕ) (hW : ∀ v ∈ V, L (power μ (m + 1) v) ∈ W)
    (H : ∀ v ∈ V, L (power μ (m + 1) v) = 0 → v = 0) : finrank F V ≤ finrank F W := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (LinearMap.id : W →ₗ[F] W)
  refine finrank_le_of_power_map μ V (π.comp L) m fun v hv h0 => H v hv ?_
  have hπv : π (L (power μ (m + 1) v)) = ⟨L (power μ (m + 1) v), hW v hv⟩ := by
    have := congrArg (fun g => g ⟨L (power μ (m + 1) v), hW v hv⟩) hπ
    simpa using this
  rw [LinearMap.comp_apply, hπv] at h0
  exact congrArg Subtype.val h0

theorem power_mem_span_words (μ : BilinearProduct F A) (V : Submodule F A)
    [FiniteDimensional F V] (L : A →ₗ[F] A) (m : ℕ) (v : A) (hv : v ∈ V) :
    L (power μ (m + 1) v) ∈ Submodule.span F (Set.range fun w : Fin (m + 1) →
      Fin (finrank F V) => L (wordProductOf μ (fun k => ((Module.finBasis F V) k : A)) w)) := by
  have hrep := (Module.finBasis F V).sum_repr ⟨v, hv⟩
  have : v = ∑ k, (Module.finBasis F V).repr ⟨v, hv⟩ k • ((Module.finBasis F V) k : A) := by
    have := congrArg Subtype.val hrep
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [this, power_sum_expansion, map_sum]
  exact Submodule.sum_mem _ fun w _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

end B0166
