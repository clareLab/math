import B0004.VectorMain
import B0004.Statements.Main

namespace B0004

open Finset Statements

section VecFinal

variable (I : VecInst) (k : ℕ)

lemma vconds_length : (vecSystem I k).conds.length = k * (I.cols.length + 1) := by
  rw [vconds_def, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    smul_eq_mul]

lemma vconds_sum :
    ((vecSystem I k).conds.map fun γ => 8 + γ.rhs.length).sum ≤
      (vecSystem I k).conds.length * 9 := by
  apply sum_map_le
  intro γ hγ
  obtain ⟨a, p, rfl⟩ := vconds_cases I k γ hγ
  simp only [vPrefixCond]
  split_ifs <;> simp

lemma vprefix_len (a : Fin k) (p : Fin (I.cols.length + 1)) :
    (vPrefixEq (k := k) a p).length ≤ 3 := by
  simp only [vPrefixEq]
  split_ifs <;> simp

lemma tgt_len (i : Fin I.h) : (tgtEq I k i).1.length ≤ 1 + k * I.cols.length := by
  simp only [tgtEq, List.length_cons, List.length_flatMap, List.length_map]
  have := sum_map_le (List.finRange k)
    (fun a : Fin k => ((List.finRange I.cols.length).filter fun p => I.cols.get p i).length)
    I.cols.length (fun a _ => list_filter_le _)
  rw [List.length_finRange] at this
  omega

lemma veqs_sum : ((vecSystem I k).eqs.map fun q => q.1.length).sum ≤
    1 + k * (3 * (I.cols.length + 1) + 2) + I.h * (1 + k * I.cols.length) := by
  rw [veqs_def, List.map_append, List.sum_append, List.map_cons, List.sum_cons, sum_map_flatMap]
  have h1 : ((List.finRange k).map fun a =>
      ((((List.finRange (I.cols.length + 1)).map (fun p => (vPrefixEq a p, false))) ++
        [(([VSym.pre a (Fin.last _), VSym.one] : List (VS I k)), false)]).map
          fun q : List (VS I k) × Bool => q.1.length).sum).sum ≤
      k * (3 * (I.cols.length + 1) + 2) := by
    have := sum_map_le (List.finRange k) (fun a =>
      ((((List.finRange (I.cols.length + 1)).map (fun p => (vPrefixEq a p, false))) ++
        [(([VSym.pre a (Fin.last _), VSym.one] : List (VS I k)), false)]).map
          fun q : List (VS I k) × Bool => q.1.length).sum) (3 * (I.cols.length + 1) + 2) (by
      intro a _
      rw [List.map_append, List.sum_append, List.map_map]
      have h2 := sum_map_le (List.finRange (I.cols.length + 1))
        ((fun q : List (VS I k) × Bool => q.1.length) ∘ fun p => (vPrefixEq a p, false)) 3
        (fun p _ => vprefix_len I k a p)
      rw [List.length_finRange] at h2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil]
      omega)
    rw [List.length_finRange] at this
    exact this
  have h3 : (((List.finRange I.h).map (tgtEq I k)).map fun q : List (VS I k) × Bool =>
      q.1.length).sum ≤ I.h * (1 + k * I.cols.length) := by
    rw [List.map_map]
    have := sum_map_le (List.finRange I.h)
      ((fun q : List (VS I k) × Bool => q.1.length) ∘ tgtEq I k) (1 + k * I.cols.length)
      (fun i _ => tgt_len I k i)
    rw [List.length_finRange] at this
    exact this
  refine add_le_add (add_le_add (le_of_eq rfl) ?_) ?_
  · exact h1
  · exact h3

theorem vec_card_le :
    (reduceVec I k).card ≤ 256 * (k + 1) * (I.cols.length + 2) * (I.h + 1) := by
  have h1 := card_compile_le (vecSystem I k)
  rw [cycleLen_eq] at h1
  have h2 := veqs_sum I k
  have h3 := vconds_sum I k
  rw [vconds_length] at h1 h3
  set D := I.cols.length
  set P := (k + 1) * (D + 2) * (I.h + 1) with hP
  have p1 : k * (D + 1) ≤ P := by
    calc k * (D + 1) ≤ (k + 1) * (D + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ P := Nat.le_mul_of_pos_right _ (by omega)
  have p2 : k ≤ P := le_trans (by nlinarith) p1
  have p3 : I.h ≤ P := by
    calc I.h ≤ 1 * 1 * (I.h + 1) := by omega
      _ ≤ P := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  have p4 : I.h * (k * D) ≤ P := by
    calc I.h * (k * D) ≤ (I.h + 1) * ((k + 1) * (D + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = P := by rw [hP]; ring
  have p5 : 1 ≤ P := by
    rw [hP]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [reduceVec]
  nlinarith

theorem vectorToSparse : VectorToSparse := by
  intro I k
  have hsys := sysOK_vec I k
  have hsat : (reduceVec I k).Sat ↔ I.Yes k := by
    rw [reduceVec, compile_sat_iff _ hsys, vec_symSol_iff]
  have hexc : ∀ x, (reduceVec I k).Holds x → (reduceVec I k).twoTrueCount x = 6 * k := by
    intro x hx
    rw [reduceVec] at hx ⊢
    rw [twoTrueCount_compile _ hsys x hx]
    rw [compile_holds] at hx
    have hy : (fun c => x (.inl c)) ∈ BSol (vecSystem I k) := by
      simp only [BSol, mem_filter, mem_univ, true_and]
      exact ⟨cycleEqs_par _ (cycles_ne _ hsys) x hx.1, hx.2⟩
    rw [vec_cond_count I k _ (symSol_of_bsol _ hy)]
  refine ⟨compile_exact _ (cycles_ne _ hsys), hsat, hexc, ?_, vec_card_le I k⟩
  constructor
  · rintro ⟨x, hx, -⟩
    exact hsat.1 ⟨x, hx⟩
  · intro hy
    obtain ⟨x, hx⟩ := hsat.2 hy
    exact ⟨x, hx, le_of_eq (hexc x hx)⟩

end VecFinal

end B0004
