module

public import B0140.Construction.Merges
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

namespace B0140

open B0047

def blockEntropy {V : Type} [Fintype V] [DecidableEq V] (a : V → ℕ) (m : ℕ) (U : Finset V) : ℝ :=
  ((min (∑ x ∈ U, a x) m : ℕ) : ℝ) + ((min (∑ x ∈ Uᶜ, a x) m : ℕ) : ℝ) - (m : ℝ)

theorem exists_registers_prime {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] {p : ℕ} (hp : p.Prime) (a : ι → V → ℕ) (m : ι → ℕ)
    (hm : ∀ j, m j ≤ ∑ x, a j x) (hb : ∑ j, ∑ x, a j x ≤ p) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (place : κ → V)
      (C : AddSubgroup (κ → ZMod p)), ∀ U,
        siteEntropy place (subgroupState C) U = ∑ j, blockEntropy (a j) (m j) U := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have : Fact (n + 1).Prime := ⟨hp⟩
  exact exists_registers n a m hm fun j =>
    (Finset.single_le_sum (f := fun j => ∑ x, a j x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans hb

variable {L : Type} [Fintype L] [DecidableEq L]

theorem sum_option_elim (f : L → ℕ) (U : Finset (Option L)) :
    ∑ o ∈ U, o.elim 0 f = ∑ x ∈ siteSet U, f x := by
  calc ∑ o ∈ U, o.elim 0 f = ∑ o, if o ∈ U then o.elim 0 f else 0 := by
        rw [← Finset.sum_filter, Finset.filter_univ_mem]
    _ = ∑ x, if some x ∈ U then f x else 0 := by
        rw [Fintype.sum_option]
        simp
    _ = ∑ x ∈ siteSet U, f x := by rw [siteSet, Finset.sum_filter]

theorem siteSet_compl (U : Finset (Option L)) : siteSet Uᶜ = (siteSet U)ᶜ := by
  ext x
  simp [siteSet]

theorem starCut_option (w : L → ℕ) (U : Finset (Option L)) :
    starCut (fun o => o.elim 0 w) U = starCut w (siteSet U) := by
  have h : ∀ U' : Finset (Option L), ∑ o ∈ U', ((o.elim 0 w : ℕ) : ℝ) =
      ∑ x ∈ siteSet U', (w x : ℝ) := fun U' => by
    rw [← Nat.cast_sum, sum_option_elim, Nat.cast_sum]
  simp only [starCut]
  rw [h, h, siteSet_compl]

theorem blockEntropy_double {V : Type} [Fintype V] [DecidableEq V] (w : V → ℕ) (X : Finset V) :
    blockEntropy (fun x => 2 * w x) (∑ x, w x) X = 2 * starCut w X := by
  rw [blockEntropy, doubled_block_starCut]

theorem blockEntropy_double_option (w : L → ℕ) (U : Finset (Option L)) :
    blockEntropy (fun o => 2 * o.elim 0 w) (∑ o : Option L, o.elim 0 w) U =
      2 * starCut w (siteSet U) := by
  rw [blockEntropy_double, starCut_option]

theorem blockEntropy_ghz [Nonempty L] (X : Finset L) :
    blockEntropy (fun _ => 1) 1 X = fullGhzTable X := by
  rw [blockEntropy]
  exact single_block_fullGhzTable X

theorem blockEntropy_ghz_option [Nonempty L] (U : Finset (Option L)) :
    blockEntropy (fun o : Option L => o.elim 0 fun _ => 1) 1 U = fullGhzTable (siteSet U) := by
  rw [blockEntropy, sum_option_elim, sum_option_elim, siteSet_compl]
  exact single_block_fullGhzTable (siteSet U)

omit [Fintype L] [DecidableEq L] in
theorem sum_prod_fin_subtype (P : Finset (L → ℕ)) (M : ℕ) (f : (L → ℕ) → ℝ) :
    ∑ q : {w // w ∈ P} × Fin M, f q.1.1 = M * ∑ w ∈ P, f w := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_coe_sort P f]

def bulkMultiplicity (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) :
    ({w // w ∈ P} × Fin M) ⊕ Option (Fin 2) → Option L → ℕ
  | .inl q => fun o => 2 * o.elim 0 q.1.1
  | .inr none => fun o => o.elim 0 fun _ => 1
  | .inr (some _) => fun o => 2 * extendWeight d o

def bulkDimension (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) :
    ({w // w ∈ P} × Fin M) ⊕ Option (Fin 2) → ℕ
  | .inl q => ∑ o : Option L, o.elim 0 q.1.1
  | .inr none => 1
  | .inr (some _) => ∑ o, extendWeight d o

def boundaryMultiplicity (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) :
    ({w // w ∈ P} × Fin M) ⊕ Option (Fin 2) → L → ℕ
  | .inl q => fun x => 2 * q.1.1 x
  | .inr none => fun _ => 1
  | .inr (some _) => fun x => 2 * d x

def boundaryDimension (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ) :
    ({w // w ∈ P} × Fin M) ⊕ Option (Fin 2) → ℕ
  | .inl q => ∑ x, q.1.1 x
  | .inr none => 1
  | .inr (some _) => ∑ x, d x

theorem sum_blockEntropy_bulk [Nonempty L] (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ)
    (U : Finset (Option L)) :
    ∑ j, blockEntropy (bulkMultiplicity P M d j) (bulkDimension P M d j) U =
      bulkTable P M d U := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_two]
  simp only [bulkMultiplicity, bulkDimension, blockEntropy_ghz_option, blockEntropy_double,
    starCut_option]
  rw [sum_prod_fin_subtype P M fun w => 2 * starCut w (siteSet U), ← Finset.mul_sum, bulkTable]
  ring

theorem sum_blockEntropy_boundary [Nonempty L] (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ)
    (S : Finset L) :
    ∑ j, blockEntropy (boundaryMultiplicity P M d j) (boundaryDimension P M d j) S =
      boundaryTable P M d S := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_two]
  simp only [boundaryMultiplicity, boundaryDimension, blockEntropy_double, blockEntropy_ghz]
  rw [sum_prod_fin_subtype P M fun w => 2 * starCut w S, ← Finset.mul_sum, boundaryTable]
  ring

omit [DecidableEq L] in
theorem bulkDimension_le [Nonempty L] (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ)
    (j : ({w // w ∈ P} × Fin M) ⊕ Option (Fin 2)) :
    bulkDimension P M d j ≤ ∑ o, bulkMultiplicity P M d j o := by
  rcases j with q | _ | _
  · simp only [bulkDimension, bulkMultiplicity]
    exact Finset.sum_le_sum fun o _ => by omega
  · obtain ⟨x⟩ := ‹Nonempty L›
    simp only [bulkDimension, bulkMultiplicity]
    exact Finset.single_le_sum (f := fun o : Option L => o.elim 0 fun _ => 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (some x))
  · simp only [bulkDimension, bulkMultiplicity]
    exact Finset.sum_le_sum fun o _ => by omega

omit [DecidableEq L] in
theorem boundaryDimension_le [Nonempty L] (P : Finset (L → ℕ)) (M : ℕ) (d : L → ℕ)
    (j : ({w // w ∈ P} × Fin M) ⊕ Option (Fin 2)) :
    boundaryDimension P M d j ≤ ∑ x, boundaryMultiplicity P M d j x := by
  rcases j with q | _ | _
  · simp only [boundaryDimension, boundaryMultiplicity]
    exact Finset.sum_le_sum fun o _ => by omega
  · obtain ⟨x⟩ := ‹Nonempty L›
    simp only [boundaryDimension, boundaryMultiplicity]
    exact Finset.single_le_sum (f := fun _ : L => 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  · simp only [boundaryDimension, boundaryMultiplicity]
    exact Finset.sum_le_sum fun o _ => by omega

variable {P : Finset (L → ℕ)} {d : L → ℕ}

theorem isMinCutTable_grouping_site {M : ℕ} (i : L) (μ : (L → ℕ) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hμ : ∀ w ∈ P, |μ w| ≤ M)
    (hdec : ∀ X, fullGhzTable X + 4 * starCut (addUnit d i) X =
      ∑ w ∈ P, μ w * starCut w X + c * starCut (addUnit d i) X)
    (φ : Option L → L) (hφ : φ none = φ (some i)) :
    IsMinCutTable fun S => bulkTable P M d (Finset.univ.filter fun v => φ v ∈ S) := by
  have hπ : ∀ v : Option L, φ (v.elim (some i) some) = φ v := by
    intro v
    rcases v with _ | x
    · exact hφ.symm
    · rfl
  refine isMinCutTable_of_comp (π := fun v => v.elim (some i) some) hπ ?_
  have h := (isMinCutTable_site_merge i μ hc hμ hdec).pullback (some : L → Option L)
  convert h using 1
  funext Y
  rw [bulkTable, siteSet_filter_none, starCut_filter_none]
  rfl

theorem isMinCutTable_grouping_pair {M : ℕ} {i j : L} (hij : i ≠ j) (μ : (L → ℕ) → ℝ)
    (hμ : ∀ w ∈ P, |μ w| ≤ M)
    (hdec : ∀ X, (i ∈ X ↔ j ∈ X) → fullGhzTable X = ∑ w ∈ P, μ w * starCut w X)
    (φ : Option L → L) (hφ : φ (some i) = φ (some j)) :
    IsMinCutTable fun S => bulkTable P M d (Finset.univ.filter fun v => φ v ∈ S) := by
  have hπ : ∀ v : Option L, φ (Option.map (mergeLabel i j) v) = φ v := by
    intro v
    rcases v with _ | x
    · rfl
    · simp only [Option.map_some, mergeLabel]
      split_ifs with h
      · rw [h]
        exact hφ
      · rfl
  refine isMinCutTable_of_comp (π := Option.map (mergeLabel i j)) hπ ?_
  have h1 := (isMinCutTable_pair_merge hij μ hμ hdec).pullback (some : L → Option L)
  have h2 := ((isMinCutTable_starCut (extendWeight d)).pullback
    (Option.map (mergeLabel i j))).smul (by norm_num : (0 : ℝ) ≤ 4)
  convert h1.add h2 using 1
  funext Y
  have hs : siteSet (Finset.univ.filter fun v => Option.map (mergeLabel i j) v ∈ Y) =
      Finset.univ.filter fun x => mergeLabel i j x ∈ Finset.univ.filter fun a => some a ∈ Y := by
    ext x
    simp [siteSet]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [bulkTable, hs, mergedTable]

theorem exists_failure_of_starSpan [Nonempty L] {F : (Finset L → ℝ) → ℝ}
    (hF : IsLinearMap ℝ F) (hP : ∀ w ∈ P, F (starCut w) = 0)
    (hspan : ∀ s, IsSymTable s → F s = 0 → ∃ μ : (L → ℕ) → ℝ, s = ∑ w ∈ P, μ w • starCut w)
    (hsep : ∀ i j, i ≠ j → ∃ x, IsSymTable x ∧ (∀ X, (i ∈ X ↔ j ∈ X) → x X = 0) ∧ F x ≠ 0)
    (hghz : F fullGhzTable = -3) (hd : F (starCut d) = 0)
    (hγ : ∀ i, 1 ≤ F (starCut (addUnit d i))) :
    ∃ (p : ℕ) (_ : p.Prime) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (place : κ → Option L) (C : AddSubgroup (κ → ZMod p)) (c : ℝ),
      0 ≤ c ∧
      (∀ φ : Option L → L, IsMinCutTable fun S =>
          siteEntropy place (subgroupState C) (Finset.univ.filter fun v => φ v ∈ S)) ∧
      F (minGeneralizedEntropy (siteLabelWeight c) (siteEntropy place (subgroupState C))) = -3 ∧
      ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (place' : κ' → L)
          (C' : AddSubgroup (κ' → ZMod p)), ∀ S,
        minGeneralizedEntropy (siteLabelWeight c) (siteEntropy place (subgroupState C)) S =
          siteEntropy place' (subgroupState C') S := by
  choose μs cs hcs hdecs using fun i => exists_decomposition_site hF hspan hghz i (hγ i)
  choose μp hdecp using fun i j => exists_decomposition_pair hF hspan hsep i j
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, (∀ i, ∀ w ∈ P, |μs i w| ≤ M) ∧
      ∀ i j, ∀ w ∈ P, |μp i j w| ≤ M := by
    set B1 := ∑ i, ∑ w ∈ P, |μs i w|
    set B2 := ∑ i, ∑ j, ∑ w ∈ P, |μp i j w|
    have hB1 : 0 ≤ B1 := by positivity
    have hB2 : 0 ≤ B2 := by positivity
    refine ⟨⌈B1 + B2⌉₊, fun i w hw => ?_, fun i j w hw => ?_⟩
    · have h1 : |μs i w| ≤ B1 :=
        (Finset.single_le_sum (f := fun w => |μs i w|) (fun _ _ => abs_nonneg _) hw).trans
          (Finset.single_le_sum (f := fun i => ∑ w ∈ P, |μs i w|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      exact (by linarith : |μs i w| ≤ B1 + B2).trans (Nat.le_ceil _)
    · have h1 : |μp i j w| ≤ B2 :=
        ((Finset.single_le_sum (f := fun w => |μp i j w|) (fun _ _ => abs_nonneg _) hw).trans
          (Finset.single_le_sum (f := fun j => ∑ w ∈ P, |μp i j w|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ∑ w ∈ P, |μp i j w|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ i))
      exact (by linarith : |μp i j w| ≤ B1 + B2).trans (Nat.le_ceil _)
  set c := ∑ U, bulkTable P M d U
  have hc : ∀ U, bulkTable P M d U ≤ c := fun U =>
    Finset.single_le_sum (fun U _ => bulkTable_nonneg P M d U) (Finset.mem_univ U)
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun U _ => bulkTable_nonneg P M d U
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes
    (∑ j, ∑ o, bulkMultiplicity P M d j o + ∑ j, ∑ x, boundaryMultiplicity P M d j x)
  obtain ⟨κ, hκ1, hκ2, place, C, hC⟩ := exists_registers_prime hp (bulkMultiplicity P M d)
    (bulkDimension P M d) (bulkDimension_le P M d) (by omega)
  obtain ⟨κ', hκ1', hκ2', place', C', hC'⟩ := exists_registers_prime hp
    (boundaryMultiplicity P M d) (boundaryDimension P M d) (boundaryDimension_le P M d)
    (by omega)
  have hsite : siteEntropy place (subgroupState C) = bulkTable P M d :=
    funext fun U => (hC U).trans (sum_blockEntropy_bulk P M d U)
  refine ⟨p, hp, κ, hκ1, hκ2, place, C, c, hc0, fun φ => ?_, ?_, κ', hκ1', hκ2', place', C',
    fun S => ?_⟩
  · rw [hsite]
    obtain ⟨u, v, huv, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ
      (by rw [Fintype.card_option]; omega)
    rcases u with _ | i <;> rcases v with _ | j
    · exact absurd rfl huv
    · exact isMinCutTable_grouping_site j (μs j) (hcs j) (hM1 j) (hdecs j) φ hφ
    · exact isMinCutTable_grouping_site i (μs i) (hcs i) (hM1 i) (hdecs i) φ hφ.symm
    · have hij : i ≠ j := fun h => huv (by rw [h])
      exact isMinCutTable_grouping_pair hij (μp i j) (hM2 i j) (hdecp i j hij) φ hφ
  · rw [hsite, funext (minGeneralizedEntropy_bulkTable P M d hc)]
    have hb : boundaryTable P M d =
        (2 * M : ℝ) • ∑ w ∈ P, starCut w + fullGhzTable + (4 : ℝ) • starCut d := by
      funext S
      simp [boundaryTable, Finset.sum_apply]
    have hsum : F (∑ w ∈ P, starCut w) = 0 := by
      rw [← IsLinearMap.mk'_apply hF, map_sum]
      exact Finset.sum_eq_zero fun w hw => (IsLinearMap.mk'_apply hF _).trans (hP w hw)
    rw [hb, hF.map_add, hF.map_add, hF.map_smul, hF.map_smul, hsum, hghz, hd]
    simp
  · rw [hsite, minGeneralizedEntropy_bulkTable P M d hc, hC', sum_blockEntropy_boundary]

end B0140
