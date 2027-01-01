module

public import B0206.Optimal.HeisenbergModel
public import B0206.Statements.Auxiliary
public import B0197.Heis.Lattice

@[expose] public section

namespace B0206.Optimal

open B0206.Base B0206.Statements B0197 B0197.Statements
open HeisenbergLieAlgebra

variable {k : ℕ}

theorem wordDist_comm_le (g h : lattice k) : wordDist g h ≤ wordDist h g := by
  apply wordDist_le
  have h1 := (isWord_wordDist h g).inv
  rwa [mul_inv_rev, inv_inv] at h1

theorem wordDist_comm' (g h : lattice k) : wordDist g h = wordDist h g :=
  le_antisymm (wordDist_comm_le g h) (wordDist_comm_le h g)

theorem wordDist_triangle (g h j : lattice k) : wordDist g j ≤ wordDist g h + wordDist h j := by
  apply wordDist_le
  have h1 := (isWord_wordDist g h).mul (isWord_wordDist h j)
  rwa [mul_assoc, mul_inv_cancel_left] at h1

theorem finite_latticeGens : (latticeGens k).Finite := by
  refine (Set.finite_range fun p : Fin k × Bool =>
    if p.2 then (⟨Pi.single p.1 1, 0, 0⟩ : Heis k) else ⟨0, Pi.single p.1 1, 0⟩).subset ?_
  rintro g ⟨i, rfl | rfl⟩
  · exact ⟨(i, true), by simp⟩
  · exact ⟨(i, false), by simp⟩

theorem finite_letters :
    {s : Heis k | s ∈ latticeGens k ∨ s⁻¹ ∈ latticeGens k}.Finite := by
  refine (finite_latticeGens.union (finite_latticeGens.preimage inv_injective.injOn)).subset ?_
  rintro s (hs | hs)
  · exact Or.inl hs
  · exact Or.inr hs

theorem finite_isWord_le (N : ℕ) : {x : Heis k | ∃ n ≤ N, IsWord n x}.Finite := by
  induction N with
  | zero =>
    refine (Set.finite_singleton 1).subset ?_
    rintro x ⟨n, hn, l, hl, -, rfl⟩
    have hl0 : l = [] := List.length_eq_zero_iff.1 (by omega)
    simp [hl0]
  | succ N ih =>
    refine (ih.union (Set.Finite.image2 (· * ·) finite_letters ih)).subset ?_
    rintro x ⟨n, hn, l, hl, hs, rfl⟩
    rcases Nat.lt_or_ge n (N + 1) with h | h
    · exact Or.inl ⟨n, by omega, l, hl, hs, rfl⟩
    · right
      cases l with
      | nil => simp at hl; omega
      | cons s l' =>
        refine ⟨s, hs s List.mem_cons_self, l'.prod,
          ⟨l'.length, by simp at hl; omega, l', rfl,
            fun t ht => hs t (List.mem_cons_of_mem _ ht), rfl⟩, by simp⟩

theorem finite_wordDist_le (g : lattice k) (r : ℝ) :
    {h : lattice k | (wordDist g h : ℝ) ≤ r}.Finite := by
  have hinj : Function.Injective fun h : lattice k => (g : Heis k)⁻¹ * (h : Heis k) := by
    intro a b hab
    exact Subtype.ext (mul_left_cancel hab)
  refine ((finite_isWord_le ⌊r⌋₊).preimage hinj.injOn).subset ?_
  intro h hh
  refine ⟨wordDist g h, ?_, isWord_wordDist g h⟩
  exact Nat.le_floor hh

theorem heisenbergLatticeFacts : Auxiliary.HeisenbergLatticeFacts := by
  intro k hk1
  have hk : 0 < k := hk1
  refine ⟨⟨fun g => by simp [wordDist_self], fun g h => by dsimp only; rw [wordDist_comm'],
    fun g h j => by dsimp only; exact_mod_cast wordDist_triangle g h j, fun g h hgh => ?_⟩,
    finite_wordDist_le, ?_⟩
  · dsimp only
    have h1 := one_le_heisDist_of_ne hk hgh
    have h2 := heisDist_le_wordDist g h
    linarith
  · refine ⟨HeisenbergLieAlgebra k, inferInstance, inferInstance, inferInstance,
      stratification k hk,
      fun g => ofHeis (g : Heis k), 1 / (2 * k + 10), 1, by positivity, fun g h => ⟨?_, ?_⟩⟩
    · rw [carnotCaratheodoryDist_ofHeis]
      have h1 := wordDist_le_heisDist hk g h
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    · rw [carnotCaratheodoryDist_ofHeis, one_mul]
      exact heisDist_le_wordDist g h

theorem euclideanIntoCarnot : Auxiliary.EuclideanIntoCarnot := by
  intro h hh1
  have hh : 0 < h := hh1
  refine ⟨HeisenbergLieAlgebra h, inferInstance, inferInstance, inferInstance, stratification h hh,
    fun x => ofHeis ⟨fun i => x i, 0, 0⟩, (stratification_step hh).ge, fun x y => ?_⟩
  rw [carnotCaratheodoryDist_ofHeis, heisDist_eq_one_left]
  set p : (Fin h → ℝ) × (Fin h → ℝ) := (fun i => y i - x i, 0) with hp
  have hprod : (⟨fun i => x i, 0, 0⟩ : Heis h)⁻¹ * ⟨fun i => y i, 0, 0⟩ = horiz p := by
    ext i
    · simp [Heis.mul_x, Heis.inv_x, horiz, hp]
      ring
    · simp [Heis.mul_y, Heis.inv_y, horiz, hp]
    · simp [Heis.mul_t, Heis.inv_t, Heis.inv_x, Heis.inv_y, horiz, symp]
  rw [hprod]
  have hn : horizNorm p = ‖x - y‖ := by
    rw [horizNorm, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hp, Pi.zero_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    ring
  apply le_antisymm
  · calc heisDist 1 (horiz p) ≤ pathLength [p] :=
          heisDist_le_pathLength [p] (by simp [pathProd])
      _ = ‖x - y‖ := by simp [pathLength, hn]
  · rw [← hn]
    exact horizNorm_le_heisDist hh (horiz p)

end B0206.Optimal
