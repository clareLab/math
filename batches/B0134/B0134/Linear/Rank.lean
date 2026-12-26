module

public import B0038.Linear.Rank

@[expose] public section

namespace B0134

open Module B0038

universe u

noncomputable section

variable {K : Type u} [Field K]

section Maps

variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

theorem rk_le_of_le_ker [FiniteDimensional K U] (f : U →ₗ[K] W) (S : Submodule K U)
    (h : S ≤ LinearMap.ker f) : rk f ≤ finrank K U - finrank K S := by
  have h₁ := rk_add_finrank_ker f
  have h₂ := Submodule.finrank_mono h
  omega

theorem rk_pi_le [FiniteDimensional K U] {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, FiniteDimensional K (W i)]
    (f : ∀ i, U →ₗ[K] W i) : rk (LinearMap.pi f) ≤ ∑ i, rk (f i) := by
  have e : LinearMap.pi f = ∑ i, LinearMap.single K W i ∘ₗ f i := by
    refine LinearMap.ext fun x => funext fun j => ?_
    simp
  rw [e]
  exact (rk_sum_le _ _).trans (Finset.sum_le_sum fun i _ => rk_comp_le_right _ _)

theorem finrank_sub_finrank_iInf_ker_le [FiniteDimensional K U] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)] (f : ∀ i, U →ₗ[K] W i) :
    finrank K U - finrank K ↥(⨅ i, LinearMap.ker (f i)) ≤ ∑ i, rk (f i) := by
  have h₁ := rk_add_finrank_ker (LinearMap.pi f)
  rw [LinearMap.ker_pi] at h₁
  have h₂ := rk_pi_le f
  omega

theorem rk_mkQ_comp_le [FiniteDimensional K U] [FiniteDimensional K W] (S : Submodule K W)
    (f : U →ₗ[K] W) : rk (S.mkQ ∘ₗ f) ≤ finrank K W - finrank K S := by
  have h₁ := rk_comp_le_left f S.mkQ
  have h₂ : rk S.mkQ ≤ finrank K (W ⧸ S) := by
    unfold rk
    exact Submodule.finrank_le _
  have h₃ := Submodule.finrank_quotient_add_finrank S
  omega

end Maps

section End

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem rk_comm_le_of_sub (X Y Y' : Module.End K V) :
    rk (comm X Y') ≤ rk (comm X Y) + 2 * rk (Y' - Y) := by
  have e : comm X Y' = comm X Y + (X * (Y' - Y) - (Y' - Y) * X) := by
    simp only [B0038.comm]
    noncomm_ring
  rw [e]
  have h₁ := rk_add_le (comm X Y) (X * (Y' - Y) - (Y' - Y) * X)
  have h₂ := rk_sub_le (X * (Y' - Y)) ((Y' - Y) * X)
  have h₃ := rk_mul_le_right X (Y' - Y)
  have h₄ := rk_mul_le_left (Y' - Y) X
  omega

theorem rk_comm_le_of_sub_sub (X X' Y Y' : Module.End K V) :
    rk (comm X' Y') ≤ rk (comm X Y) + 2 * rk (X' - X) + 2 * rk (Y' - Y) := by
  have h₁ := rk_comm_le_of_sub X Y Y'
  have h₂ := rk_comm_le_of_sub Y' X X'
  rw [rk_comm_symm Y' X', rk_comm_symm Y' X] at h₂
  omega

theorem rk_comm_list_prod_le (X : Module.End K V) (l : List (Module.End K V)) :
    rk (comm X l.prod) ≤ (l.map fun Y => rk (comm X Y)).sum := by
  induction l with
  | nil => simp [B0038.comm]
  | cons Y l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (rk_comm_mul_le X Y l.prod).trans (Nat.add_le_add_left ih _)

end End

end

end B0134
