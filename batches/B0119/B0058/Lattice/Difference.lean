module

public import B0058.Lattice.Morphism
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0058

open Finset Function

variable {ι κ A : Type*} [AddCommGroup A]

def vertexSign [Fintype ι] (v : ι → Fin 2) : ℤ :=
  ∏ i, if v i = 1 then 1 else -1

theorem mobius_univ_eq_sum [Fintype ι] [DecidableEq ι] (f : (ι → Fin 2) → A) :
    mobius f univ = ∑ v, vertexSign v • f v := by
  unfold mobius
  rw [Finset.powerset_univ]
  refine Fintype.sum_equiv ⟨indicatorVertex, support, fun T => support_indicatorVertex T,
    fun v => indicatorVertex_support v⟩ _ _ (fun T => ?_)
  congr 1
  simp only [Equiv.coe_fn_mk, vertexSign]
  have h : ∀ i, (if indicatorVertex T i = 1 then (1 : ℤ) else -1) = if i ∈ T then 1 else -1 := by
    intro i
    by_cases hi : i ∈ T <;> simp [indicatorVertex, hi]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff,
    Finset.card_univ, Finset.inter_univ]

theorem vertexSign_comp_equiv [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : ι → Fin 2) :
    vertexSign (v ∘ e.symm) = vertexSign v := by
  unfold vertexSign
  exact Fintype.prod_equiv e.symm _ _ (fun k => rfl)

theorem mobius_univ_comp_equiv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (f : (κ → Fin 2) → A) :
    mobius (fun v : ι → Fin 2 => f (v ∘ e.symm)) univ = mobius f univ := by
  rw [mobius_univ_eq_sum, mobius_univ_eq_sum]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ (fun v => ?_)
  have : (e.arrowCongr (Equiv.refl (Fin 2))) v = v ∘ e.symm := rfl
  rw [this, vertexSign_comp_equiv]

theorem vertexSign_snoc {r : ℕ} (w : Fin r → Fin 2) (s : Fin 2) :
    vertexSign (Fin.snoc w s : Fin (r + 1) → Fin 2) =
      vertexSign w * (if s = 1 then 1 else -1) := by
  unfold vertexSign
  rw [Fin.prod_univ_castSucc]
  simp

theorem mobius_univ_snoc {r : ℕ} (f : (Fin (r + 1) → Fin 2) → A) :
    mobius f univ = mobius (fun w : Fin r → Fin 2 => f (Fin.snoc w 1)) univ -
      mobius (fun w : Fin r → Fin 2 => f (Fin.snoc w 0)) univ := by
  rw [mobius_univ_eq_sum, mobius_univ_eq_sum, mobius_univ_eq_sum]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 2) (fun p => vertexSign
    (Fin.snoc p.2 p.1 : Fin (r + 1) → Fin 2) • f (Fin.snoc p.2 p.1))
    (fun v => vertexSign v • f v) (fun p => by simp [Fin.snocEquiv_apply])]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [vertexSign_snoc]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

theorem parallelepiped_snoc {r : ℕ} {G : Type*} [AddCommGroup G] (x : G) (h : Fin r → G)
    (h₀ : G) (w : Fin r → Fin 2) (s : Fin 2) :
    parallelepiped x (Fin.snoc h h₀ : Fin (r + 1) → G) (Fin.snoc w s : Fin (r + 1) → Fin 2) =
      parallelepiped (x + ((s : ℕ) : ℤ) • h₀) h w := by
  unfold parallelepiped
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  abel

variable {n : ℕ}

def iteratedDiff {r : ℕ} (h : Fin r → Fin n → ℤ) (F : (Fin n → ℤ) → A) (x : Fin n → ℤ) : A :=
  mobius (fun v : Fin r → Fin 2 => F (parallelepiped x h v)) univ

theorem iteratedDiff_zero (h : Fin 0 → Fin n → ℤ) (F : (Fin n → ℤ) → A) (x : Fin n → ℤ) :
    iteratedDiff h F x = F x := by
  simp [iteratedDiff, mobius, parallelepiped, Finset.univ_eq_empty]

theorem iteratedDiff_snoc {r : ℕ} (h : Fin r → Fin n → ℤ) (h₀ : Fin n → ℤ)
    (F : (Fin n → ℤ) → A) (x : Fin n → ℤ) :
    iteratedDiff (Fin.snoc h h₀ : Fin (r + 1) → Fin n → ℤ) F x =
      iteratedDiff h F (x + h₀) - iteratedDiff h F x := by
  unfold iteratedDiff
  rw [mobius_univ_snoc]
  simp only [parallelepiped_snoc]
  simp

theorem iteratedDiff_comp_perm {r : ℕ} (h : Fin r → Fin n → ℤ) (σ : Equiv.Perm (Fin r))
    (F : (Fin n → ℤ) → A) (x : Fin n → ℤ) :
    iteratedDiff (h ∘ σ) F x = iteratedDiff h F x := by
  unfold iteratedDiff
  have : (fun v : Fin r → Fin 2 => F (parallelepiped x (h ∘ σ) v)) =
      fun v => (fun w => F (parallelepiped x h w)) (v ∘ σ.symm) := by
    funext v
    exact congrArg F (parallelepiped_comp_equiv σ x h v).symm
  rw [this]
  exact mobius_univ_comp_equiv σ (fun w => F (parallelepiped x h w))

theorem mobius_add [Fintype ι] [DecidableEq ι] (f g : (ι → Fin 2) → A) (S : Finset ι) :
    mobius (fun v => f v + g v) S = mobius f S + mobius g S := by
  unfold mobius
  rw [← Finset.sum_add_distrib]
  simp [smul_add]

theorem mobius_neg [Fintype ι] [DecidableEq ι] (f : (ι → Fin 2) → A) (S : Finset ι) :
    mobius (fun v => -f v) S = -mobius f S := by
  unfold mobius
  rw [← Finset.sum_neg_distrib]
  simp [smul_neg]

end B0058
