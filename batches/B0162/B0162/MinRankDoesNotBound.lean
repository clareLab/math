module

public import B0162.FaceMatrices
public import B0162.LowerSide

@[expose] public section

namespace B0162

open Finset Matrix Module

theorem rank_le_rank_add_one {k : ℕ} {J : Type*} [Fintype J] (M : Matrix (Fin k) J (ZMod 2))
    (M' : Matrix (Fin (k + 1)) J (ZMod 2)) (h : ∀ a, M' a.castSucc = M a) :
    M'.rank ≤ M.rank + 1 := by
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  have hsub : Submodule.span (ZMod 2) (Set.range M'.row) ≤
      Submodule.span (ZMod 2) (Set.range M.row) ⊔
        Submodule.span (ZMod 2) {M' (Fin.last k)} := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    induction a using Fin.lastCases with
    | last => exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    | cast a =>
      refine Submodule.mem_sup_left (Submodule.subset_span ⟨a, ?_⟩)
      exact (h a).symm
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (Submodule.span (ZMod 2) (Set.range M.row))
    (Submodule.span (ZMod 2) {M' (Fin.last k)})
  have h3 := finrank_span_le_card (R := ZMod 2) ({M' (Fin.last k)} : Set (J → ZMod 2))
  simp only [Set.toFinset_singleton, card_singleton] at h3
  omega

variable {N n : ℕ} (g : ℕ → Fin N → SignType) (κ : Fin n → Fin N → SignType)

noncomputable def firstRows (k : ℕ) : PartialMatrix (ZMod 2) (Fin k) (Fin n) :=
  facePattern (fun a : Fin k => g a) κ

theorem minRank_firstRows_le_succ (k : ℕ) :
    minRank (firstRows g κ k) ≤ minRank (firstRows g κ (k + 1)) := by
  obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank (firstRows g κ (k + 1))
  have hc : IsCompletion (firstRows g κ k) (M.submatrix Fin.castSucc id) :=
    fun a b x h => hM (Fin.castSucc a) b x h
  calc minRank (firstRows g κ k) ≤ (M.submatrix Fin.castSucc id).rank := minRank_le hc
    _ ≤ M.rank := rank_submatrix_le M _ _
    _ = _ := hr

theorem minRank_firstRows_succ_le (k : ℕ) :
    minRank (firstRows g κ (k + 1)) ≤ minRank (firstRows g κ k) + 1 := by
  obtain ⟨M, hM, hr⟩ := exists_rank_eq_minRank (firstRows g κ k)
  let M' : Matrix (Fin (k + 1)) (Fin n) (ZMod 2) := Fin.snoc (α := fun _ => Fin n → ZMod 2)
    (fun a => M a) (canonicalCompletion (firstRows g κ (k + 1)) (Fin.last k))
  have hM' : IsCompletion (firstRows g κ (k + 1)) M' := by
    intro a b x h
    induction a using Fin.lastCases with
    | last =>
      simp only [M', Fin.snoc_last]
      exact isCompletion_canonicalCompletion _ _ _ _ h
    | cast a =>
      simp only [M', Fin.snoc_castSucc]
      exact hM a b x h
  calc minRank (firstRows g κ (k + 1)) ≤ M'.rank := minRank_le hM'
    _ ≤ M.rank + 1 := rank_le_rank_add_one M M' fun a => by simp [M', Fin.snoc_castSucc]
    _ = _ := by rw [hr]

theorem minRank_firstRows_zero : minRank (firstRows g κ 0) = 0 :=
  Nat.le_zero.1 ((minRank_le (isCompletion_canonicalCompletion _)).trans (rank_le_height _))

theorem exists_eq_of_steps (f : ℕ → ℕ) (h0 : f 0 = 0) (hstep : ∀ k, f (k + 1) ≤ f k + 1)
    {r : ℕ} : ∀ K, r ≤ f K → ∃ k ≤ K, f k = r
  | 0, h => ⟨0, le_rfl, by omega⟩
  | K + 1, h => by
    by_cases h' : r ≤ f K
    · obtain ⟨k, hk, e⟩ := exists_eq_of_steps f h0 hstep K h'
      exact ⟨k, by omega, e⟩
    · exact ⟨K + 1, le_rfl, by have := hstep K; omega⟩

theorem min_rank_does_not_bound :
    (∀ (r : ℕ) (ε : ℝ), 2 ≤ r → 0 < ε → ∃ (m n : ℕ) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n)),
      minRank A = r ∧ (SimpleGraph.addCayley (generatingSet A)).CliqueFree 5 ∧
      ∃ M f, IsCompletion A M ∧ Consistent A f ∧
        (1 / 4 - ε) * 2 ^ n ≤ ((solutions M f).card : ℝ)) ∧
    ∃ (n : ℕ) (A : PartialMatrix (ZMod 2) (Fin 1) (Fin n)), minRank A = 1 ∧
      (SimpleGraph.addCayley (generatingSet A)).CliqueFree 3 ∧
      ∃ M f, IsCompletion A M ∧ Consistent A f ∧ 2 * (solutions M f).card = 2 ^ n := by
  refine ⟨fun r ε hr hε => ?_, exists_minRank_one⟩
  classical
  set t := 2 * r with ht
  set δ := min ε (1 / 21) with hδdef
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ21 : δ ≤ 1 / 21 := min_le_right _ _
  set M := ⌈((t + 2 : ℝ) / (4 * δ)) ^ 2⌉₊ + t with hMdef
  set N := M + 1 with hNdef
  have htN : t + 1 ≤ N := by omega
  have hsq : (t + 2 : ℝ) / (4 * Real.sqrt N) ≤ δ := by
    have h1 : ((t + 2 : ℝ) / (4 * δ)) ^ 2 ≤ N := by
      refine (Nat.le_ceil _).trans ?_
      simp only [hNdef, hMdef]
      push_cast
      linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    have h2 : (t + 2 : ℝ) / (4 * δ) ≤ Real.sqrt N := (le_abs_self _).trans (Real.abs_le_sqrt h1)
    have hs : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) h2
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hq : (t + 1 : ℝ) / (4 * Real.sqrt N) ≤ δ :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hsq
  let K := Fintype.card (FaceRow N t)
  let eR := Fintype.equivFin (FaceRow N t)
  let n := Fintype.card (FaceCol N t)
  let eC := Fintype.equivFin (FaceCol N t)
  let g : ℕ → Fin N → SignType := fun a => if h : a < K then (eR.symm ⟨a, h⟩).1 else 0
  let κ : Fin n → Fin N → SignType := fun b => (eC.symm b).1
  have hg : ∀ a (h : a < K), g a = (eR.symm ⟨a, h⟩).1 := fun a h => dite_eq_left h
  have hrowK : ∀ a (h : a < K), N - t ≤ alternation (g a) := fun a h => by
    rw [hg a h]
    exact (eR.symm ⟨a, h⟩).2
  have h1N : N - t ≤ alternation (constantVector N 1) := by
    rw [alternation_constantVector (by decide)]
    omega
  have hfull : t + 4 ≤ 2 * minRank (firstRows g κ K) := by
    refine two_mul_minRank_ge_alternation htN (fun a => hrowK a a.2) (fun x hx => ?_)
      (fun v hv hv' => ⟨eC ⟨v, hv, hv'⟩, by simp [κ]⟩) (eR ⟨constantVector N 1, h1N⟩)
    refine ⟨eR ⟨x, hx⟩, ?_⟩
    rw [hg _ (eR ⟨x, hx⟩).2]
    simp
  obtain ⟨k, hk, hkr⟩ := exists_eq_of_steps (r := r) (fun k => minRank (firstRows g κ k))
    (minRank_firstRows_zero g κ) (minRank_firstRows_succ_le g κ) K (by omega)
  have hrow : ∀ a : Fin k, N - t ≤ alternation (g a) := fun a => hrowK a (by omega)
  have hι : ∀ a : Fin k, g a ≠ 0 := fun a => ne_zero_of_le_alternation htN (hrow a)
  have hsize : ∀ a : Fin k, N - t ≤ hammingNorm (g a) :=
    fun a => (hrow a).trans (alternation_le_hammingNorm _)
  have h0N : N - t ≤ alternation (constantVector N (-1)) := by
    rw [alternation_constantVector (by decide)]
    omega
  obtain ⟨L, hind, -, hL⟩ := exists_solutions_card_ge_facePattern (ι := fun a : Fin k => g a)
    (κ := κ) htN hι hsize
    (j₀ := eC ⟨constantVector N (-1), fun _ => show (-1 : SignType) ≠ 0 by decide, h0N⟩)
    (by simp only [κ, Equiv.symm_apply_apply]; rfl)
    (fun j => ⟨eC ⟨Function.update (constantVector N (-1)) j 1,
      update_constantVector_ne_zero j, le_alternation_update (by omega) j⟩, by
        simp only [κ, Equiv.symm_apply_apply]; rfl⟩)
  rw [Fintype.card_fin] at hL
  have hLge : (1 / 4 - δ) * (2 : ℝ) ^ n ≤ L.card :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hL
  refine ⟨k, n, firstRows g κ k, hkr, fun s hs => ?_, ?_⟩
  · have := card_mul_card_le (firstRows g κ k) s L
      (fun x hx y hy hxy => (adj_iff _ x y).1 (hs.isClique hx hy hxy)) hind
    rw [hs.card_eq, Fintype.card_fin] at this
    have hR : (5 : ℝ) * L.card ≤ 2 ^ n := by exact_mod_cast this
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  · obtain ⟨f, hf, hsub⟩ := exists_solutions_superset (firstRows g κ k) (L : Set _) hind
    refine ⟨_, f, isCompletion_canonicalCompletion _, hf, ?_⟩
    have hcard : L.card ≤ (solutions (canonicalCompletion (firstRows g κ k)) f).card :=
      card_le_card fun z hz => hsub z hz
    calc (1 / 4 - ε) * (2 : ℝ) ^ n ≤ (1 / 4 - δ) * 2 ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ L.card := hLge
      _ ≤ _ := by exact_mod_cast hcard

end B0162
