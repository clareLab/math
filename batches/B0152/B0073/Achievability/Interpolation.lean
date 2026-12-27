module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace B0073

open Finset Polynomial

variable (F : Type*) [Field F] (W : Type*) [AddCommGroup W] [Module F W]

def polynomialMaps (n : ℕ) : Submodule F (F → W) :=
  Submodule.span F {g | ∃ m ≤ n, ∃ w : W, g = fun y => y ^ m • w}

variable {F W}

theorem monomial_mem {m n : ℕ} (h : m ≤ n) (w : W) :
    (fun y : F => y ^ m • w) ∈ polynomialMaps F W n :=
  Submodule.subset_span ⟨m, h, w, rfl⟩

theorem polynomialMaps_mono {m n : ℕ} (h : m ≤ n) :
    polynomialMaps F W m ≤ polynomialMaps F W n :=
  Submodule.span_mono fun _ ⟨i, hi, w, hg⟩ => ⟨i, hi.trans h, w, hg⟩

theorem const_mem (n : ℕ) (w : W) : (fun _ : F => w) ∈ polynomialMaps F W n := by
  have := monomial_mem (F := F) (Nat.zero_le n) w
  simpa only [pow_zero, one_smul] using this

theorem comp_mem {W' : Type*} [AddCommGroup W'] [Module F W'] (φ : W →ₗ[F] W') {n : ℕ}
    {g : F → W} (hg : g ∈ polynomialMaps F W n) :
    (fun y => φ (g y)) ∈ polynomialMaps F W' n := by
  have h : (polynomialMaps F W n).map (φ.compLeft F) ≤ polynomialMaps F W' n := by
    rw [polynomialMaps, Submodule.map_span_le]
    rintro _ ⟨m, hm, w, rfl⟩
    have := monomial_mem (F := F) hm (φ w)
    convert this using 1
    funext y
    change φ (y ^ m • w) = _
    exact map_smul φ _ _
  exact h ⟨g, hg, rfl⟩

theorem smul_mem {a b : ℕ} {α : F → F} {g : F → W} (hα : α ∈ polynomialMaps F F a)
    (hg : g ∈ polynomialMaps F W b) : (fun y => α y • g y) ∈ polynomialMaps F W (a + b) := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, c, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨m', hm', w, rfl⟩ := hx'
      have := monomial_mem (F := F) (Nat.add_le_add hm hm') (c • w)
      convert this using 1
      funext y
      simp only [smul_eq_mul, smul_smul]
      congr 1
      ring
    | zero =>
      convert (polynomialMaps F W (a + b)).zero_mem using 1
      funext y
      simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      funext z
      simp [smul_add]
    | smul r x _ hx =>
      convert Submodule.smul_mem _ r hx using 1
      funext z
      simp [smul_comm r]
  | zero =>
    convert (polynomialMaps F W (a + b)).zero_mem using 1
    funext y
    simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    funext z
    simp [add_smul]
  | smul r x _ hx =>
    convert Submodule.smul_mem _ r hx using 1
    funext z
    simp [smul_smul]

theorem mul_mem {a b : ℕ} {α β : F → F} (hα : α ∈ polynomialMaps F F a)
    (hβ : β ∈ polynomialMaps F F b) : (fun y => α y * β y) ∈ polynomialMaps F F (a + b) :=
  smul_mem hα hβ

theorem sum_fun_mem {ι : Type*} (s : Finset ι) {n : ℕ} (g : ι → F → W)
    (h : ∀ i ∈ s, g i ∈ polynomialMaps F W n) :
    (fun y => ∑ i ∈ s, g i y) ∈ polynomialMaps F W n := by
  have : (fun y => ∑ i ∈ s, g i y) = ∑ i ∈ s, g i := by
    funext y
    simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ h

theorem prod_mem {ι : Type*} (s : Finset ι) (f : ι → F → F) (n : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ polynomialMaps F F (n i)) :
    (fun y => ∏ i ∈ s, f i y) ∈ polynomialMaps F F (∑ i ∈ s, n i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const_mem (F := F) 0 (1 : F)
  | cons a s ha ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact mul_mem (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem affine_mem (α β : F) : (fun y => α + β * y) ∈ polynomialMaps F F 1 := by
  have h0 := monomial_mem (F := F) (Nat.zero_le 1) α
  have h1 := monomial_mem (F := F) (le_refl 1) β
  convert add_mem h0 h1 using 1
  funext y
  simp [mul_comm]

theorem affine_pow_mem (α β : F) (b : ℕ) :
    (fun y => (α + β * y) ^ b) ∈ polynomialMaps F F b := by
  induction b with
  | zero => simpa using const_mem (F := F) 0 (1 : F)
  | succ b ih =>
    have := mul_mem (affine_mem α β) ih
    rw [add_comm 1 b] at this
    convert this using 1
    funext y
    ring

theorem pi_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {g : F → ι → W}
    (h : ∀ i, (fun y => g y i) ∈ polynomialMaps F W n) :
    g ∈ polynomialMaps F (ι → W) n := by
  have : g = fun y => ∑ i, LinearMap.single F (fun _ => W) i (g y i) := by
    funext y
    simp only [LinearMap.coe_single]
    exact (Finset.univ_sum_single (g y)).symm
  rw [this]
  exact sum_fun_mem _ _ fun i _ => comp_mem _ (h i)

theorem apply_mem {ι : Type*} {n : ℕ} {g : F → ι → W} (h : g ∈ polynomialMaps F (ι → W) n)
    (i : ι) : (fun y => g y i) ∈ polynomialMaps F W n :=
  comp_mem (LinearMap.proj i) h

theorem eval_mem (f : F[X]) {n : ℕ} (h : f.natDegree ≤ n) :
    (fun y => f.eval y) ∈ polynomialMaps F F n := by
  have : (fun y => f.eval y) = fun y => ∑ i ∈ range (n + 1), y ^ i • f.coeff i := by
    funext y
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le h)]
    simp [smul_eq_mul, mul_comm]
  rw [this]
  exact sum_fun_mem _ _ fun i hi => monomial_mem (Nat.lt_succ_iff.mp (mem_range.mp hi)) _

variable [DecidableEq F]

noncomputable def lagrangeBasis (S : Finset F) (σ y : F) : F :=
  (Lagrange.basis S id σ).eval y

theorem lagrangeBasis_self {S : Finset F} {τ : F} (h : τ ∈ S) : lagrangeBasis S τ τ = 1 :=
  Lagrange.eval_basis_self (v := id) (Set.injOn_id _) h

theorem lagrangeBasis_of_ne {S : Finset F} {σ τ : F} (hne : σ ≠ τ) (h : τ ∈ S) :
    lagrangeBasis S σ τ = 0 :=
  Lagrange.eval_basis_of_ne (v := id) hne h

theorem lagrangeBasis_mem {S : Finset F} {σ : F} {n : ℕ} (hσ : σ ∈ S) (hS : S.card = n + 1) :
    lagrangeBasis S σ ∈ polynomialMaps F F n := by
  refine eval_mem _ ?_
  rw [Lagrange.natDegree_basis (v := id) (Set.injOn_id _) hσ, hS]
  omega

theorem sum_lagrangeBasis_mul_pow {S : Finset F} {n m : ℕ} (hS : S.card = n + 1) (hm : m ≤ n)
    (y : F) : ∑ σ ∈ S, lagrangeBasis S σ y * σ ^ m = y ^ m := by
  have hdeg : (X ^ m : F[X]).degree < S.card := by
    rw [degree_X_pow, hS]
    exact_mod_cast Nat.lt_succ_of_le hm
  have h := congrArg (eval y) (Lagrange.eq_interpolate (v := id) (Set.injOn_id _) hdeg)
  rw [eval_X_pow, Lagrange.interpolate_apply, eval_finsetSum] at h
  rw [h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [lagrangeBasis, mul_comm]

theorem eq_sum_lagrangeBasis {S : Finset F} {n : ℕ} (hS : S.card = n + 1) {g : F → W}
    (hg : g ∈ polynomialMaps F W n) (y : F) :
    g y = ∑ σ ∈ S, lagrangeBasis S σ y • g σ := by
  induction hg using Submodule.span_induction generalizing y with
  | mem x hx =>
    obtain ⟨m, hm, w, rfl⟩ := hx
    simp only [smul_smul, ← Finset.sum_smul, sum_lagrangeBasis_mul_pow hS hm]
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [Pi.add_apply, hx y, hx' y]
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  | smul r x _ hx =>
    rw [Pi.smul_apply, hx y, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_comm r]

theorem mem_of_nodes {S : Finset F} {n : ℕ} (hS : S.card = n + 1) {g : F → W}
    (hg : g ∈ polynomialMaps F W n) {U : Submodule F W} (hU : ∀ σ ∈ S, g σ ∈ U) (y : F) :
    g y ∈ U := by
  rw [eq_sum_lagrangeBasis hS hg y]
  exact U.sum_mem fun σ hσ => U.smul_mem _ (hU σ hσ)

noncomputable def interpolation (S : Finset F) (w : F → W) (y : F) : W :=
  ∑ σ ∈ S, lagrangeBasis S σ y • w σ

theorem interpolation_mem {S : Finset F} {n : ℕ} (hS : S.card = n + 1) (w : F → W) :
    interpolation S w ∈ polynomialMaps F W n := by
  refine sum_fun_mem _ _ fun σ hσ => ?_
  have := smul_mem (lagrangeBasis_mem hσ hS) (const_mem (F := F) 0 (w σ))
  rwa [Nat.add_zero] at this

theorem interpolation_apply_of_mem {S : Finset F} (w : F → W) {τ : F} (h : τ ∈ S) :
    interpolation S w τ = w τ := by
  unfold interpolation
  rw [Finset.sum_eq_single τ (fun σ _ hne => by rw [lagrangeBasis_of_ne hne h, zero_smul])
    (fun hn => absurd h hn), lagrangeBasis_self h, one_smul]

end B0073
