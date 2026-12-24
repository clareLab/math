module

public import B0103.Main.Independence

@[expose] public section

namespace B0103

open Finset

variable {n p : ℕ} {e : Fin n → ℕ}

theorem iterate_fwdDiff_eq_neg_sum {A B : Type*} [AddCommGroup A] [AddCommGroup B] {N : ℕ}
    {h : A} (hN : N • h = 0) (hN1 : 1 ≤ N) (g : A → B) :
    (fwdDiff h)^[N] g = -∑ j ∈ Ico 1 N, N.choose j • (fwdDiff h)^[j] g := by
  funext y
  have key := shift_eq_sum_fwdDiff_iter h g N y
  rw [hN, add_zero, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N), zero_add, Nat.choose_self, one_smul,
    Nat.choose_zero_right, one_smul, Function.iterate_zero, id_eq] at key
  have h3 : g y + ((∑ j ∈ Ico 1 N, N.choose j • (fwdDiff h)^[j] g y) +
      (fwdDiff h)^[N] g y) = g y + 0 := by
    rw [add_zero, ← add_assoc]
    exact key.symm
  rw [Pi.neg_apply, Finset.sum_apply]
  simp only [Pi.smul_apply]
  exact eq_neg_of_add_eq_zero_right (add_left_cancel h3)

theorem multiFwdDiff_single_iterate {B : Type*} [AddCommGroup B] (i : Fin n) (m : ℕ)
    (P : CyclicProduct p e → B) :
    multiFwdDiff p e (Pi.single i m) P = (fwdDiff (generator p e i))^[m] P := by
  rw [multiFwdDiff_eq, foldr_iterate_single,
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i), mul_one]

theorem pow_nsmul_generator (i : Fin n) : p ^ e i • generator p e i = 0 := by
  funext j
  simp only [Pi.smul_apply, Pi.zero_apply]
  by_cases hj : j = i
  · subst hj
    rw [generator_apply_self, nsmul_eq_mul, mul_one, ZMod.natCast_self]
  · rw [generator_apply_ne hj, smul_zero]

theorem multiFwdDiff_zero_of_forall_lt_pow {B : Type*} [AddCommGroup B] (hp : p ≠ 0)
    {u : CyclicProduct p e → B}
    (hu : ∀ s : Fin n → ℕ, (∀ i, s i < p ^ e i) → multiFwdDiff p e s u 0 = 0)
    (α : Fin n → ℕ) : multiFwdDiff p e α u 0 = 0 := by
  suffices h : ∀ m (α : Fin n → ℕ), ∑ i, α i = m → multiFwdDiff p e α u 0 = 0 from h _ α rfl
  intro m
  refine Nat.strong_induction_on m fun m ih => ?_
  intro α hα
  by_cases hall : ∀ i, α i < p ^ e i
  · exact hu α hall
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hN1 : 1 ≤ p ^ e i := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp)
    obtain ⟨β, rfl⟩ : ∃ β : Fin n → ℕ, α = β + Pi.single i (p ^ e i) := by
      refine ⟨α - Pi.single i (p ^ e i), funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hj]
        omega
    have hsum : ∀ t : ℕ, ∑ k, (β + Pi.single i t : Fin n → ℕ) k = ∑ k, β k + t := fun t => by
      simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, Finset.sum_pi_single']
      simp
    rw [multiFwdDiff_add_index, multiFwdDiff_single_iterate,
      iterate_fwdDiff_eq_neg_sum (pow_nsmul_generator (p := p) (e := e) i) hN1,
      ← multiFwdDiffHom_apply, map_neg,
      map_sum, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : ∑ k, (β + Pi.single i j : Fin n → ℕ) k < m := by
      have h1 := hsum j
      have h2 := hsum (p ^ e i)
      have h3 := (Finset.mem_Ico.1 hj).2
      omega
    have hz := ih _ hlt (β + Pi.single i j) rfl
    rw [map_nsmul, Pi.smul_apply, multiFwdDiffHom_apply, ← multiFwdDiff_single_iterate,
      ← multiFwdDiff_add_index, hz, smul_zero]

theorem eq_zero_of_forall_lt_pow {B : Type*} [AddCommGroup B] (hp : p ≠ 0)
    {u : CyclicProduct p e → B}
    (hu : ∀ s : Fin n → ℕ, (∀ i, s i < p ^ e i) → multiFwdDiff p e s u 0 = 0) : u = 0 := by
  rw [← basisDiffsVanish_zero_iff (p := p) (e := e)]
  exact basisDiffsVanish_of_diffs hp fun α _ => multiFwdDiff_zero_of_forall_lt_pow hp hu α

variable [NeZero p]

theorem exists_eq_toAddCircle {x : UnitAddCircle} (hx : p • x = 0) :
    ∃ μ : ZMod p, ZMod.toAddCircle μ = x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : ((p • t : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_nsmul]
    exact hx
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ZMod p), ?_⟩
  rw [ZMod.toAddCircle_intCast]
  congr 1
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
  rw [div_eq_iff hp0, hk]
  ring

theorem nsmul_binomialMap (r : Fin n → ℕ) : p • binomialMap p e r = 0 := by
  rw [binomialMap_eq]
  funext x
  rw [Pi.smul_apply, Function.comp_apply, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul, map_zero, Pi.zero_apply]

theorem eq_sum_binomialMap (hp : p.Prime) {g : CyclicProduct p e → UnitAddCircle}
    (hg : p • g = 0) (hg0 : g 0 = 0) :
    ∃ c : (Fin n → ℕ) → ℕ, (∀ r, c r < p) ∧
      g = ∑ r ∈ binomialIndices p e, c r • binomialMap p e r := by
  have hread : ∀ s, ∃ μ : ZMod p, ZMod.toAddCircle μ = multiFwdDiff p e s g 0 := by
    intro s
    apply exists_eq_toAddCircle
    rw [← multiFwdDiffHom_apply, ← Pi.smul_apply, ← map_nsmul, hg, map_zero, Pi.zero_apply]
  choose μ hμ using hread
  refine ⟨fun s => (μ s).val, fun s => ZMod.val_lt (μ s), ?_⟩
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_lt_pow hp.ne_zero
  intro s hs
  rw [← multiFwdDiffHom_apply, map_sub, Pi.sub_apply, multiFwdDiffHom_apply,
    multiFwdDiffHom_apply, sub_eq_zero]
  by_cases hs0 : s = 0
  · subst hs0
    rw [multiFwdDiff_zero_index, multiFwdDiff_zero_index, hg0, Finset.sum_apply]
    refine (Finset.sum_eq_zero fun r hr => ?_).symm
    rw [Pi.smul_apply, binomialMap_zero_point hp (mem_binomialIndices.1 hr).1, smul_zero]
  · have hsD : s ∈ binomialIndices p e := mem_binomialIndices.2 ⟨hs0, hs⟩
    rw [multiFwdDiff_sum_binomialMap_zero hp _ hsD, ZMod.natCast_zmod_val, hμ]

noncomputable def signedRootMap (p : ℕ) [NeZero p] (e r : Fin n → ℕ) (R : ℕ) :
    CyclicProduct p e → UnitAddCircle :=
  ((-1 : ℤ) ^ (R - initialLayer p e r R)) • rootMapOf p e r R

section Signed

variable {r : Fin n → ℕ} {R : ℕ}

theorem hasDegreeAtMost_signedRootMap (hp : p.Prime) (hr : r ∈ binomialIndices p e)
    (hR : 1 ≤ R) : HasDegreeAtMost (rootDegree p e r R) (signedRootMap p e r R) :=
  (hasDegreeAtMost_rootMapOf hp hr hR).zsmul _

theorem signedRootMap_zero (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    signedRootMap p e r R 0 = 0 := by
  rw [signedRootMap, Pi.smul_apply, rootMapOf_zero hp hr hR, smul_zero]

theorem nsmul_signedRootMap (hr : r ∈ binomialIndices p e) :
    p ^ R • signedRootMap p e r R = 0 := by
  rw [signedRootMap, smul_comm, nsmul_rootMapOf hr, smul_zero]

theorem nsmul_signedRootMap_of_lt (hr : r ∈ binomialIndices p e) {m : ℕ} (hm : R ≤ m) :
    p ^ m • signedRootMap p e r R = 0 := by
  rw [show m = (m - R) + R by omega, pow_add, mul_smul, nsmul_signedRootMap hr, smul_zero]

theorem nsmul_signedRootMap_eq (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    p ^ (R - 1) • signedRootMap p e r R = binomialMap p e r := by
  rw [signedRootMap, smul_comm, nsmul_rootMapOf_eq hp hr hR, ← mul_smul, ← mul_pow]
  norm_num

end Signed

theorem sum_signedRootMap_zero (hp : p.Prime) (R : ℕ) (a : (Fin n → ℕ) → ℕ → ℕ) :
    (∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • signedRootMap p e r j) 0 = 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Pi.smul_apply, signedRootMap_zero hp hr (Finset.mem_Icc.1 hj).1, smul_zero]

theorem exists_expansion (hp : p.Prime) (R : ℕ) :
    ∀ f : CyclicProduct p e → UnitAddCircle, p ^ R • f = 0 → f 0 = 0 →
      ∃ a : (Fin n → ℕ) → ℕ → ℕ, (∀ r j, a r j < p) ∧
        f = ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • signedRootMap p e r j := by
  induction R with
  | zero =>
    intro f hf _
    refine ⟨fun _ _ => 0, fun _ _ => (NeZero.pos p), ?_⟩
    rw [pow_zero, one_smul] at hf
    rw [hf]
    simp
  | succ R ih =>
    intro f hf hf0
    have hg : p • (p ^ R • f) = 0 := by rw [← mul_smul, ← pow_succ']; exact hf
    have hg0 : (p ^ R • f) 0 = 0 := by rw [Pi.smul_apply, hf0, smul_zero]
    obtain ⟨c, hc, hgc⟩ := eq_sum_binomialMap hp hg hg0
    set h := ∑ r ∈ binomialIndices p e, c r • signedRootMap p e r (R + 1) with hh
    have hph : p ^ R • h = p ^ R • f := by
      rw [hgc, hh, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have h1 := nsmul_signedRootMap_eq hp hr (R := R + 1) (by omega)
      rw [Nat.add_sub_cancel] at h1
      rw [smul_comm, h1]
    have hf' : p ^ R • (f - h) = 0 := by rw [smul_sub, hph, sub_self]
    have hf0' : (f - h) 0 = 0 := by
      rw [Pi.sub_apply, hf0, hh, Finset.sum_apply, Finset.sum_eq_zero, sub_zero]
      intro r hr
      rw [Pi.smul_apply, signedRootMap_zero hp hr (R := R + 1) (by omega), smul_zero]
    obtain ⟨a, ha, hfa⟩ := ih (f - h) hf' hf0'
    refine ⟨fun r j => if j = R + 1 then c r else a r j, fun r j => by
      dsimp only
      split_ifs
      · exact hc r
      · exact ha r j, ?_⟩
    have hsplit : ∀ r ∈ binomialIndices p e,
        ∑ j ∈ Icc 1 (R + 1), (if j = R + 1 then c r else a r j) • signedRootMap p e r j =
          ∑ j ∈ Icc 1 R, a r j • signedRootMap p e r j + c r • signedRootMap p e r (R + 1) := by
      intro r _
      rw [Finset.sum_Icc_succ_top (show 1 ≤ R + 1 by omega), ite_eq_left rfl]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (by have := (Finset.mem_Icc.1 hj).2; omega)]
    show f = ∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 (R + 1),
      (if j = R + 1 then c r else a r j) • signedRootMap p e r j
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← hfa, ← hh, sub_add_cancel]

end B0103
