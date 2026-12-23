module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

namespace B0079

open Polynomial

noncomputable section

variable (K : Type*) [Field K] (E : Type*) [AddCommGroup E] [Module K E]

def polyLE (d : ℕ) : Submodule K (K → E) :=
  Submodule.span K {f | ∃ k ≤ d, ∃ e : E, f = fun y => y ^ k • e}

variable {K E}

theorem monomial_mem_polyLE {d k : ℕ} (hk : k ≤ d) (e : E) :
    (fun y : K => y ^ k • e) ∈ polyLE K E d :=
  Submodule.subset_span ⟨k, hk, e, rfl⟩

theorem const_mem_polyLE (d : ℕ) (e : E) : (fun _ : K => e) ∈ polyLE K E d := by
  convert monomial_mem_polyLE (K := K) (Nat.zero_le d) e using 1
  ext y
  simp

theorem polyLE_mono {d d' : ℕ} (h : d ≤ d') : polyLE K E d ≤ polyLE K E d' :=
  Submodule.span_mono fun _ ⟨k, hk, e, hf⟩ => ⟨k, hk.trans h, e, hf⟩

theorem sum_mem_polyLE {ι : Type*} (s : Finset ι) {d : ℕ} {g : ι → K → E}
    (hg : ∀ a ∈ s, g a ∈ polyLE K E d) : (fun y => ∑ a ∈ s, g a y) ∈ polyLE K E d := by
  rw [← Finset.sum_fn]
  exact Submodule.sum_mem _ hg

theorem pow_smul_mem_polyLE {d : ℕ} (i : ℕ) {f : K → E} (hf : f ∈ polyLE K E d) :
    (fun y => y ^ i • f y) ∈ polyLE K E (i + d) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, e, rfl⟩ := hf
    convert monomial_mem_polyLE (K := K) (Nat.add_le_add_left hk i) e using 1
    ext y
    rw [pow_add, mul_smul]
  | zero =>
    convert Submodule.zero_mem (polyLE K E (i + d)) using 1
    ext y
    simp
  | add f g _ _ hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    ext y
    simp only [Pi.add_apply, smul_add]
  | smul a f _ hf =>
    convert Submodule.smul_mem _ a hf using 1
    ext y
    simp only [Pi.smul_apply]
    exact smul_comm _ _ _

theorem smul_mem_polyLE {m d : ℕ} {g : K → K} (hg : g ∈ polyLE K K m) {f : K → E}
    (hf : f ∈ polyLE K E d) : (fun y => g y • f y) ∈ polyLE K E (m + d) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, hk, c, rfl⟩ := hg
    have := Submodule.smul_mem _ c
      (polyLE_mono (Nat.add_le_add_right hk d) (pow_smul_mem_polyLE k hf))
    convert this using 1
    ext y
    simp [smul_smul, mul_comm]
  | zero =>
    convert Submodule.zero_mem (polyLE K E (m + d)) using 1
    ext y
    simp
  | add g g' _ _ hg hg' =>
    convert Submodule.add_mem _ hg hg' using 1
    ext y
    simp [add_smul]
  | smul a g _ hg =>
    convert Submodule.smul_mem _ a hg using 1
    ext y
    simp [smul_smul]

theorem mul_mem_polyLE {m d : ℕ} {g f : K → K} (hg : g ∈ polyLE K K m)
    (hf : f ∈ polyLE K K d) : (fun y => g y * f y) ∈ polyLE K K (m + d) :=
  smul_mem_polyLE hg hf

theorem eval_mem_polyLE {d : ℕ} (P : K[X]) (hP : P.natDegree ≤ d) :
    (fun y => P.eval y) ∈ polyLE K K d := by
  have : (fun y => P.eval y) =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • (fun y : K => y ^ i • (1 : K)) := by
    ext y
    rw [eval_eq_sum_range, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [this]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  exact monomial_mem_polyLE (by have := Finset.mem_range.mp hi; omega) _

theorem affine_mem_polyLE (c ζ : K) : (fun y : K => c * y - ζ) ∈ polyLE K K 1 := by
  have h := Submodule.sub_mem _ (Submodule.smul_mem _ c (monomial_mem_polyLE (K := K)
    (le_refl 1) (1 : K))) (const_mem_polyLE (K := K) 1 ζ)
  convert h using 1
  ext y
  simp

theorem affine_pow_mem_polyLE (c ζ : K) (m : ℕ) :
    (fun y : K => (c * y - ζ) ^ m) ∈ polyLE K K m := by
  induction m with
  | zero => simpa using const_mem_polyLE (K := K) 0 (1 : K)
  | succ m ih =>
    have h : (fun y : K => (c * y - ζ) ^ (m + 1)) = fun y => (c * y - ζ) * (c * y - ζ) ^ m := by
      ext y
      ring
    rw [h, show m + 1 = 1 + m by omega]
    exact mul_mem_polyLE (affine_mem_polyLE c ζ) ih

theorem map_mem_polyLE {E' : Type*} [AddCommGroup E'] [Module K E'] (L : E →ₗ[K] E') {d : ℕ}
    {f : K → E} (hf : f ∈ polyLE K E d) : (fun y => L (f y)) ∈ polyLE K E' d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, e, rfl⟩ := hf
    convert monomial_mem_polyLE (K := K) hk (L e) using 1
    ext y
    simp
  | zero =>
    convert Submodule.zero_mem (polyLE K E' d) using 1
    ext y
    simp
  | add f g _ _ hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    ext y
    simp
  | smul a f _ hf =>
    convert Submodule.smul_mem _ a hf using 1
    ext y
    simp

theorem apply_mem_polyLE {ι : Type*} {E' : Type*} [AddCommGroup E'] [Module K E'] {d : ℕ}
    {f : K → ι → E'} (hf : f ∈ polyLE K (ι → E') d) (i : ι) :
    (fun y => f y i) ∈ polyLE K E' d :=
  map_mem_polyLE (LinearMap.proj (R := K) (φ := fun _ : ι => E') i) hf

theorem pi_mem_polyLE {ι : Type*} [Fintype ι] [DecidableEq ι] {E' : Type*} [AddCommGroup E']
    [Module K E'] {d : ℕ} {f : K → ι → E'} (hf : ∀ i, (fun y => f y i) ∈ polyLE K E' d) :
    f ∈ polyLE K (ι → E') d := by
  have : f = fun y => ∑ i, Pi.single i (f y i) := by
    ext y j
    simp
  rw [this]
  exact sum_mem_polyLE _ fun i _ =>
    map_mem_polyLE (LinearMap.single K (fun _ : ι => E') i) (hf i)

section Interp

variable {ι : Type*} [DecidableEq ι]

def interp (s : Finset ι) (v : ι → K) (val : ι → E) : K → E :=
  fun y => ∑ i ∈ s, (Lagrange.basis s v i).eval y • val i

theorem interp_mem_polyLE {s : Finset ι} {v : ι → K} (hv : Set.InjOn v s) (val : ι → E) :
    interp s v val ∈ polyLE K E (s.card - 1) := by
  refine sum_mem_polyLE s fun i hi => ?_
  have h := smul_mem_polyLE (eval_mem_polyLE (Lagrange.basis s v i)
    (Lagrange.natDegree_basis hv hi).le) (const_mem_polyLE (K := K) 0 (val i))
  simpa using h

theorem interp_node {s : Finset ι} {v : ι → K} (hv : Set.InjOn v s) (val : ι → E) {i : ι}
    (hi : i ∈ s) : interp s v val (v i) = val i := by
  unfold interp
  rw [Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self hv hi, one_smul]
  · intro j _ hji
    rw [Lagrange.eval_basis_of_ne hji hi, zero_smul]
  · intro h
    exact absurd hi h

theorem interp_congr {s : Finset ι} {v : ι → K} {val val' : ι → E}
    (h : ∀ i ∈ s, val i = val' i) : interp s v val = interp s v val' := by
  ext y
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem interp_add (s : Finset ι) (v : ι → K) (val val' : ι → E) :
    interp s v (val + val') = interp s v val + interp s v val' := by
  ext y
  simp [interp, smul_add, Finset.sum_add_distrib]

theorem interp_smul (s : Finset ι) (v : ι → K) (a : K) (val : ι → E) :
    interp s v (a • val) = a • interp s v val := by
  ext y
  simp [interp, Finset.smul_sum, smul_comm a]

theorem interp_eq {s : Finset ι} {v : ι → K} (hv : Set.InjOn v s) {d : ℕ} {f : K → E}
    (hf : f ∈ polyLE K E d) (hd : d < s.card) : interp s v (fun i => f (v i)) = f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, e, rfl⟩ := hf
    have hdeg : (X ^ k : K[X]).degree < s.card := by
      rw [degree_X_pow]
      exact_mod_cast (lt_of_le_of_lt hk hd)
    have hX := Lagrange.eq_interpolate hv hdeg
    rw [Lagrange.interpolate_apply] at hX
    ext y
    have hy := congrArg (Polynomial.eval y) hX
    simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at hy
    simp only [interp, smul_smul]
    rw [← Finset.sum_smul, hy]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  | zero =>
    ext y
    simp [interp]
  | add f g _ _ hf hg =>
    have : (fun i => (f + g) (v i)) = (fun i => f (v i)) + (fun i => g (v i)) := rfl
    rw [this, interp_add, hf, hg]
  | smul a f _ hf =>
    have : (fun i => (a • f) (v i)) = a • (fun i => f (v i)) := rfl
    rw [this, interp_smul, hf]

theorem interp_mem_submodule {s : Finset ι} {v : ι → K} {val : ι → E} (P : Submodule K E)
    (h : ∀ i ∈ s, val i ∈ P) (y : K) : interp s v val y ∈ P :=
  Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (h i hi)

end Interp

end

end B0079
