module

public import B0186.NormalClosure
public import B0186.Words

public section

namespace B0186

open Statements

universe u

open B0174

variable {S T : Type} {F : Type*} [Field F] {n : ℕ} {R : Set (FreeGroup S)}

theorem integer_bound {t : ℝ} (ht : 0 < t) :
    ∃ k : ℕ, (k : ℝ) < t ∧ ∀ j : ℕ, (j : ℝ) < t → j ≤ k := by
  have hc : 1 ≤ ⌈t⌉₊ := Nat.ceil_pos.mpr ht
  refine ⟨⌈t⌉₊ - 1, ?_, ?_⟩
  · rw [Nat.cast_sub hc, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one ht.le]
  · intro j hj
    have h : j < ⌈t⌉₊ := Nat.lt_ceil.mpr hj
    omega

theorem lift_subst {K : Type*} [CommRing K] (a : FreeGroup T →* FreeGroup S)
    (A : S → UnitMat K n) (z : FreeGroup T) :
    FreeGroup.lift (substTuple a A) z = FreeGroup.lift A (a z) := by
  have h : FreeGroup.lift (substTuple a A) = (FreeGroup.lift A).comp a :=
    FreeGroup.ext_hom _ _ fun t => by simp [substTuple]
  exact DFunLike.congr_fun h z

theorem map_subst {K : Type*} [CommRing K] (f : K →+* F) (a : FreeGroup T →* FreeGroup S)
    (A : S → UnitMat K n) :
    mapped f (substTuple a A) = substTuple a (mapped f A) := by
  have e : (Matrix.GeneralLinearGroup.map f).comp (FreeGroup.lift A) =
      FreeGroup.lift (mapped f A) := FreeGroup.ext_hom _ _ fun s => by simp [mapped]
  exact funext fun t => DFunLike.congr_fun e (a (FreeGroup.of t))

theorem defect_mul (A : S → UnitMat F n) (x y : FreeGroup S) :
    relRank A (x * y) ≤ relRank A x + relRank A y := by
  have hd := isBiInvariant_glDist (F := F) n
  let f := FreeGroup.lift A
  change glDist F n (f (x * y)) 1 ≤ glDist F n (f x) 1 + glDist F n (f y) 1
  have e := hd.right (f y) (f x) 1
  rw [one_mul] at e
  rw [map_mul, ← e]
  exact hd.triangle _ _ _

theorem defect_conjugate (A : S → UnitMat F n) (g x : FreeGroup S) (b : Bool) :
    relRank A (g * (if b then x else x⁻¹) * g⁻¹) = relRank A x := by
  let f := FreeGroup.lift A
  have hd := isBiInvariant_glDist (F := F) n
  have h (z : FreeGroup S) : relRank A (g * z * g⁻¹) = relRank A z := by
    change glDist F n (f (g * z * g⁻¹)) 1 = glDist F n (f z) 1
    rw [map_mul, map_mul, map_inv, ← hd.left (f g) (f z) 1,
      ← hd.right (f g)⁻¹ (f g * f z) (f g * 1), mul_one, mul_inv_cancel]
  rw [h]
  cases b
  · change glDist F n (f x⁻¹) 1 = glDist F n (f x) 1
    rw [map_inv, ← hd.inv_dist (f x) 1, inv_one]
  · rfl

theorem defect_of_areaLE {K d : ℕ} {z : FreeGroup S} (A : S → UnitMat F n)
    (h : ∀ r ∈ R, relRank A r ≤ d) (hz : areaLE R K z) : relRank A z ≤ K * d := by
  obtain ⟨l, hl, hr, rfl⟩ := hz
  refine le_trans ?_ (Nat.mul_le_mul_right d hl)
  clear hl
  induction l with
  | nil => simp [relRank]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul, add_comm _ d]
    refine (defect_mul _ _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [defect_conjugate]
      exact h _ (hr x (by simp))
    · exact ih fun y hy => hr y (List.mem_cons_of_mem _ hy)

theorem defect_lt {K : ℕ} {z : FreeGroup S} {A : S → UnitMat F n} {t : ℝ}
    (hn : 0 < n) (hk : 0 < K) (ht : 0 < t) (h : defectLt R A (t / K))
    (hz : areaLE R K z) : (relRank A z : ℝ) < t * n := by
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  obtain ⟨d, hd, he⟩ := integer_bound (show 0 < t / K * n by positivity)
  have e := defect_of_areaLE A (fun r hr => he _ (h r hr)) hz
  calc
    (relRank A z : ℝ) ≤ (K : ℝ) * d := by exact_mod_cast e
    _ < K * (t / K * n) := mul_lt_mul_of_pos_left hd hk'
    _ = t * n := by field_simp

end B0186
