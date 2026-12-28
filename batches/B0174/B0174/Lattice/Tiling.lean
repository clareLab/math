module

public import B0174.Lattice.Fundamental
public import B0174.Lattice.Projection
public import B0174.Lattice.Triangular
public import B0174.Lattice.Coordinates
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0174

open Finset Module B0041

noncomputable section

structure TilingData (r : ℕ) (Λ : AddSubgroup (Fin r → ℤ)) (θ η' : ℝ) where
  q : ℕ
  a : ℕ
  p : ℕ
  gH : Fin q → Fin r → ℤ
  gC : Fin a → Fin r → ℤ
  D : Finset (Fin r → ℤ)
  red : (Fin r → ℤ) → Fin r → ℤ
  coefH : (Fin r → ℤ) → Fin q → ℤ
  coefC : (Fin r → ℤ) → Fin a → ℤ
  φ : Fin p → (Fin r → ℤ) →+ ℝ
  δ : ℕ
  ρ : ℕ
  B : ℕ
  β : ℕ
  p_le : p ≤ r
  decomp : ∀ z, z = red z + ∑ k, coefH z k • gH k + ∑ m, coefC z m • gC m
  red_mem : ∀ z, red z ∈ D
  unique : ∀ d ∈ D, ∀ d' ∈ D, ∀ (n n' : Fin q → ℤ) (c c' : Fin a → ℤ),
    d + ∑ k, n k • gH k + ∑ m, c m • gC m = d' + ∑ k, n' k • gH k + ∑ m, c' m • gC m →
      d = d' ∧ n = n' ∧ c = c'
  gH_mem : ∀ k, gH k ∈ Λ
  gH_nrm : ∀ k, nrm (gH k) ≤ β
  D_nrm : ∀ d ∈ D, nrm d ≤ δ
  inner : ∀ i, (((D.filter fun d => ¬ (coefC (d + Pi.single i 1) = 0 ∧
    ∀ k, (coefH (d + Pi.single i 1) k).natAbs ≤ B)).card : ℝ) ≤ η' * D.card)
  radius : δ + 1 + q * B * β ≤ ρ
  φ_int : ∀ l ∈ Λ, ∀ k, ∃ n : ℤ, φ k l = n
  φ_surj : ∀ n : Fin p → ℤ, ∃ l ∈ Λ, ∀ k, φ k l = n k
  φ_ker : ∀ l ∈ Λ, (∀ k, φ k l = 0) → ∃ n : Fin q → ℤ, l = ∑ k, n k • gH k
  φ_gH : ∀ k j, φ j (gH k) = 0
  φ_small : ∀ k z, nrm z ≤ 2 * δ + 1 → |φ k z| ≤ θ

def coordBound (r R : ℕ) : ℕ := r.factorial * (r * R) ^ r

def tileLength (r N R : ℕ) : ℕ := 72 * r * N * coordBound r R

def tileDiameter (r N R : ℕ) : ℕ := r * (r * R + tileLength r N R)

def tileRadius (r N R : ℕ) : ℕ :=
  tileDiameter r N R + 1 + r * (coordBound r R + 1) * (r * R)

def scaleStep (r N R : ℕ) : ℕ :=
  r * r * R + 72 * r * N * (2 ^ r * r.factorial * r) * (2 * tileDiameter r N R + 1) + 1

def scale (r N k : ℕ) : ℕ := (scaleStep r N)^[k] 1

theorem coordBound_mono (r : ℕ) {R R' : ℕ} (h : R ≤ R') : coordBound r R ≤ coordBound r R' := by
  unfold coordBound
  gcongr

theorem tileDiameter_mono (r N : ℕ) {R R' : ℕ} (h : R ≤ R') :
    tileDiameter r N R ≤ tileDiameter r N R' := by
  unfold tileDiameter tileLength
  have := coordBound_mono r h
  gcongr

theorem tileRadius_mono (r N : ℕ) {R R' : ℕ} (h : R ≤ R') :
    tileRadius r N R ≤ tileRadius r N R' := by
  unfold tileRadius
  have := coordBound_mono r h
  have := tileDiameter_mono r N h
  gcongr

theorem le_scaleStep (r N R : ℕ) (hr : 1 ≤ r) : R ≤ scaleStep r N R := by
  unfold scaleStep
  have : R ≤ r * r * R := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem scale_mono (r N : ℕ) (hr : 1 ≤ r) : Monotone (scale r N) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold scale
  rw [Function.iterate_succ_apply']
  exact le_scaleStep r N _ hr

theorem one_le_scale (r N k : ℕ) (hr : 1 ≤ r) : 1 ≤ scale r N k := by
  have := scale_mono r N hr (Nat.zero_le k)
  simpa [scale] using this

theorem one_le_coordBound (r R : ℕ) (hr : 1 ≤ r) (hR : 1 ≤ R) : 1 ≤ coordBound r R := by
  unfold coordBound
  have h1 : 1 ≤ r.factorial := Nat.factorial_pos r
  have h2 : 1 ≤ (r * R) ^ r := Nat.one_le_pow _ _ (by positivity)
  nlinarith

namespace TilingData

variable {r : ℕ} {Λ : AddSubgroup (Fin r → ℤ)} {θ η' : ℝ} (T : TilingData r Λ θ η')

theorem red_mem_of_unique (z : Fin r → ℤ) (d : Fin r → ℤ) (hd : d ∈ T.D) (n : Fin T.q → ℤ)
    (c : Fin T.a → ℤ) (hz : z = d + ∑ k, n k • T.gH k + ∑ m, c m • T.gC m) :
    T.red z = d ∧ T.coefH z = n ∧ T.coefC z = c := by
  have h := T.unique _ (T.red_mem z) d hd (T.coefH z) n (T.coefC z) c
    ((T.decomp z).symm.trans hz)
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem red_add_lattice (z : Fin r → ℤ) (n : Fin T.q → ℤ) (c : Fin T.a → ℤ) :
    T.red (z + ∑ k, n k • T.gH k + ∑ m, c m • T.gC m) = T.red z ∧
      T.coefH (z + ∑ k, n k • T.gH k + ∑ m, c m • T.gC m) = T.coefH z + n ∧
      T.coefC (z + ∑ k, n k • T.gH k + ∑ m, c m • T.gC m) = T.coefC z + c := by
  refine T.red_mem_of_unique _ (T.red z) (T.red_mem z) (T.coefH z + n) (T.coefC z + c) ?_
  conv_lhs => rw [T.decomp z]
  simp only [Pi.add_apply, add_smul, sum_add_distrib]
  abel

theorem red_red_add (z v : Fin r → ℤ) : T.red (T.red z + v) = T.red (z + v) := by
  have h := (T.red_add_lattice (T.red z + v) (T.coefH z) (T.coefC z)).1
  rw [← h]
  congr 1
  conv_rhs => rw [T.decomp z]
  abel

theorem red_of_mem (d : Fin r → ℤ) (hd : d ∈ T.D) : T.red d = d ∧ T.coefH d = 0 :=
  have h := T.red_mem_of_unique d d hd 0 0 (by simp)
  ⟨h.1, h.2.1⟩

theorem eq_of_red_add_eq {d d' : Fin r → ℤ} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (v : Fin r → ℤ)
    (h : T.red (d + v) = T.red (d' + v)) : d = d' := by
  have e1 := T.decomp (d + v)
  have e2 := T.decomp (d' + v)
  rw [h] at e1
  have key : d + ∑ k, T.coefH (d' + v) k • T.gH k + ∑ m, T.coefC (d' + v) m • T.gC m =
      d' + ∑ k, T.coefH (d + v) k • T.gH k + ∑ m, T.coefC (d + v) m • T.gC m := by
    linear_combination e1 - e2
  exact (T.unique d hd d' hd' _ _ _ _ key).1

end TilingData

theorem repr_mem_span_inl {q a r : ℕ} (Bv : Basis (Fin q ⊕ Fin a) ℝ (Fin r → ℝ))
    (x : Fin r → ℝ) (hx : x ∈ Submodule.span ℝ (Set.range fun k => Bv (Sum.inl k))) (m : Fin a) :
    Bv.repr x (Sum.inr m) = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  rw [map_sum, Finset.sum_apply']
  simp [Basis.repr_self]

end

end B0174
