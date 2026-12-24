module

public import B0103.Main.Expansion

@[expose] public section

namespace B0103

open Finset

variable {n p : ℕ} {e : Fin n → ℕ} [NeZero p]

theorem rootDegree_le_of_hasDegreeAtMost (hp : p.Prime) (he : Monotone e) {R k : ℕ}
    (a : (Fin n → ℕ) → ℕ → ℕ) (ha : ∀ r j, a r j < p)
    (hk : HasDegreeAtMost k
      (∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • signedRootMap p e r j))
    {r : Fin n → ℕ} (hr : r ∈ binomialIndices p e) {j : ℕ} (hj : j ∈ Icc 1 R)
    (hne : a r j ≠ 0) : rootDegree p e r j ≤ k := by
  set s := (binomialIndices p e ×ˢ Icc 1 R).filter fun z => a z.1 z.2 ≠ 0 with hs
  have hsmem : ∀ z ∈ s, z.1 ∈ binomialIndices p e ∧ 1 ≤ z.2 := fun z hz => by
    have h := (Finset.mem_product.1 (Finset.mem_filter.1 hz).1)
    exact ⟨h.1, (Finset.mem_Icc.1 h.2).1⟩
  set γ : (Fin n → ℕ) × ℕ → ℤ := fun z =>
    (a z.1 z.2 : ℤ) * (-1) ^ (z.2 - initialLayer p e z.1 z.2) with hγ
  have hγp : ∀ z ∈ s, ¬ (p : ℤ) ∣ γ z := by
    intro z hz hdvd
    have hne' := (Finset.mem_filter.1 hz).2
    have hunit : IsUnit ((-1 : ℤ) ^ (z.2 - initialLayer p e z.1 z.2)) :=
      (isUnit_neg_one (α := ℤ)).pow _
    have h1 : (p : ℤ) ∣ (a z.1 z.2 : ℤ) := (IsUnit.dvd_mul_right hunit).1 hdvd
    have h2 : p ∣ a z.1 z.2 := by exact_mod_cast h1
    have h3 := ha z.1 z.2
    have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne') h2
    omega
  have hf : (∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • signedRootMap p e r j) =
      ∑ z ∈ s, γ z • rootMapOf p e z.1 z.2 := by
    rw [← Finset.sum_product', hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h
    · show a z.1 z.2 • signedRootMap p e z.1 z.2 =
        ((a z.1 z.2 : ℤ) * (-1) ^ (z.2 - initialLayer p e z.1 z.2)) • rootMapOf p e z.1 z.2
      rw [signedRootMap, ← natCast_zsmul, smul_smul]
    · push Not at h
      rw [h, zero_smul]
  by_contra hlt
  push Not at hlt
  have hzs : (r, j) ∈ s := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr, hj⟩, hne⟩
  obtain ⟨z1, hz1, hd1⟩ := Finset.exists_mem_eq_sup s ⟨_, hzs⟩
    fun z => rootDegree p e z.1 z.2
  obtain ⟨α, hα, hread⟩ := exists_diff_ne_zero hp he s hsmem γ hγp
    (d := s.sup fun z => rootDegree p e z.1 z.2)
    (fun z hz => Finset.le_sup (f := fun z => rootDegree p e z.1 z.2) hz) ⟨z1, hz1, hd1.symm⟩
  have hle : rootDegree p e r j ≤ s.sup fun z => rootDegree p e z.1 z.2 :=
    Finset.le_sup (f := fun z => rootDegree p e z.1 z.2) hzs
  rw [← hf] at hread
  exact hread (by
    rw [multiFwdDiff_eq_zero_of_hasDegreeAtMost (α := α) hp.ne_zero hk (by omega), Pi.zero_apply])

theorem eq_of_sum_binomialMap_eq (hp : p.Prime) {c c' : (Fin n → ℕ) → ℕ}
    (hc : ∀ r, c r < p) (hc' : ∀ r, c' r < p)
    (h : ∑ r ∈ binomialIndices p e, c r • binomialMap p e r =
      ∑ r ∈ binomialIndices p e, c' r • binomialMap p e r)
    {r : Fin n → ℕ} (hr : r ∈ binomialIndices p e) : c r = c' r := by
  have h1 := congrArg (fun f => multiFwdDiff p e r f 0) h
  rw [multiFwdDiff_sum_binomialMap_zero hp _ hr, multiFwdDiff_sum_binomialMap_zero hp _ hr] at h1
  have h2 := ZMod.toAddCircle_injective _ h1
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hc r), Nat.mod_eq_of_lt (hc' r)] at h2
  exact h2

theorem nsmul_expansion (hp : p.Prime) {R : ℕ} (hR : 1 ≤ R) (a : (Fin n → ℕ) → ℕ → ℕ) :
    p ^ (R - 1) • (∑ r ∈ binomialIndices p e, ∑ j ∈ Icc 1 R, a r j • signedRootMap p e r j) =
      ∑ r ∈ binomialIndices p e, a r R • binomialMap p e r := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  rw [Finset.smul_sum, Finset.sum_Icc_succ_top (show 1 ≤ R' + 1 by omega), smul_comm,
    nsmul_signedRootMap_eq hp hr hR, Finset.sum_eq_zero, zero_add]
  intro j hj
  rw [smul_comm, nsmul_signedRootMap_of_lt (R := j) (m := R' + 1 - 1) hr
    (by have := (Finset.mem_Icc.1 hj).2; omega), smul_zero]

theorem leastRootDegree_mem (hp : p.Prime) {R : ℕ} (hR : 1 ≤ R)
    (lam : (Fin n → ℕ) → ZMod p) :
    ∃ Q : CyclicProduct p e → UnitAddCircle,
      HasDegreeAtMost (((binomialIndices p e).filter fun r => lam r ≠ 0).sup
        fun r => rootDegree p e r R) Q ∧
      p ^ (R - 1) • Q = ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r := by
  refine ⟨∑ r ∈ binomialIndices p e, (lam r).val • signedRootMap p e r R, ?_, ?_⟩
  · refine HasDegreeAtMost.sum _ fun r hr => ?_
    by_cases hl : lam r = 0
    · rw [hl, ZMod.val_zero, zero_smul]
      exact HasDegreeAtMost.zero _
    · exact ((hasDegreeAtMost_signedRootMap hp hr hR).mono
        (Finset.le_sup (f := fun r => rootDegree p e r R)
          (Finset.mem_filter.2 ⟨hr, hl⟩))).nsmul _
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [smul_comm, nsmul_signedRootMap_eq hp hr hR]

theorem leastRootDegree_le (hp : p.Prime) (he : Monotone e) {R : ℕ} (hR : 1 ≤ R)
    (lam : (Fin n → ℕ) → ZMod p) {k : ℕ} {Q : CyclicProduct p e → UnitAddCircle}
    (hQ : HasDegreeAtMost k Q)
    (hQR : p ^ (R - 1) • Q = ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r) :
    ((binomialIndices p e).filter fun r => lam r ≠ 0).sup (fun r => rootDegree p e r R) ≤ k := by
  set f := Q - fun _ => Q 0 with hfdef
  have hb0 : (∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r) 0 = 0 := by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun r hr => by
      rw [Pi.smul_apply, binomialMap_zero_point hp (mem_binomialIndices.1 hr).1, smul_zero]
  have hQ0 : p ^ (R - 1) • Q 0 = 0 := by
    have := congrFun hQR 0
    rw [Pi.smul_apply] at this
    rw [this, hb0]
  have hpf : p ^ (R - 1) • f = ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r := by
    rw [hfdef, smul_sub, hQR]
    have : (p ^ (R - 1) • fun _ : CyclicProduct p e => Q 0) = 0 := by
      funext x
      rw [Pi.smul_apply, hQ0, Pi.zero_apply]
    rw [this, sub_zero]
  have hfR : p ^ R • f = 0 := by
    rw [show R = (R - 1) + 1 by omega, pow_succ, mul_comm, mul_smul, hpf, Finset.smul_sum]
    exact Finset.sum_eq_zero fun r _ => by rw [smul_comm, nsmul_binomialMap, smul_zero]
  have hf0 : f 0 = 0 := by rw [hfdef, Pi.sub_apply, sub_self]
  have hfk : HasDegreeAtMost k f := hQ.sub (HasDegreeAtMost.const k (Q 0))
  obtain ⟨a, ha, hfa⟩ := exists_expansion hp R f hfR hf0
  have hcmp := nsmul_expansion (e := e) hp hR a
  rw [← hfa, hpf] at hcmp
  refine Finset.sup_le fun r hr => ?_
  obtain ⟨hrD, hl⟩ := Finset.mem_filter.1 hr
  have heq := eq_of_sum_binomialMap_eq hp (fun r => ZMod.val_lt (lam r)) (fun r => ha r R)
    hcmp hrD
  rw [hfa] at hfk
  refine rootDegree_le_of_hasDegreeAtMost hp he a ha hfk hrD
    (Finset.mem_Icc.2 ⟨hR, le_rfl⟩) ?_
  rw [← heq]
  exact fun h => hl ((ZMod.val_eq_zero (lam r)).1 h)

theorem leastRootDegreeFiniteAbelian : LeastRootDegreeFiniteAbelian := by
  intro p hp n e _ he K _ _ R hR lam _
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, fun k ⟨Q, hQ, hQR⟩ => ?_⟩
  · obtain ⟨Q, hQ, hQR⟩ := leastRootDegree_mem (e := e) hp hR lam
    refine ⟨Q ∘ AddMonoidHom.fst (CyclicProduct p e) K, hQ.comp _, ?_⟩
    funext z
    have := congrFun hQR z.1
    rw [Pi.smul_apply] at this
    rw [Pi.smul_apply, Function.comp_apply, AddMonoidHom.coe_fst, this, Finset.sum_apply]
    simp only [Pi.smul_apply]
  · refine leastRootDegree_le hp he hR lam (hQ.comp (AddMonoidHom.inl (CyclicProduct p e) K)) ?_
    funext x
    have := congrFun hQR (x, 0)
    rw [Pi.smul_apply] at this
    rw [Pi.smul_apply, Function.comp_apply, AddMonoidHom.inl_apply, this, Finset.sum_apply]
    simp only [Pi.smul_apply]

end B0103
