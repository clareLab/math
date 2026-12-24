module

public import B0103.Construction.Leading
public import B0103.Construction.RootMap

@[expose] public section

namespace B0103

open Finset

variable {n p : ℕ} {e r : Fin n → ℕ} {R : ℕ}

noncomputable def rootMapOf (p : ℕ) [NeZero p] (e r : Fin n → ℕ) (R : ℕ) :
    CyclicProduct p e → UnitAddCircle :=
  (rootLiftData p e r R).rootMap p e r

section Properties

variable [NeZero p]

theorem hasDegreeAtMost_rootMapOf (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    HasDegreeAtMost (rootDegree p e r R) (rootMapOf p e r R) := by
  rw [← rootLiftData_degree hp hr hR]
  exact LiftData.hasDegreeAtMost_rootMap hp (rootLiftData_admissible hp hr hR)

theorem rootMapOf_zero (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    rootMapOf p e r R 0 = 0 :=
  LiftData.rootMap_zero hp (rootLiftData_admissible hp hr hR) (mem_binomialIndices.1 hr).1

theorem nsmul_rootMapOf (hr : r ∈ binomialIndices p e) : p ^ R • rootMapOf p e r R = 0 := by
  have h := LiftData.nsmul_rootMap (D := rootLiftData p e r R) (p := p) (e := e) (r := r)
  rwa [rootLiftData_startExponent_digitBound hr] at h

theorem nsmul_rootMapOf_eq (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R) :
    p ^ (R - 1) • rootMapOf p e r R =
      ((-1 : ℤ) ^ (R - initialLayer p e r R)) • binomialMap p e r := by
  have h := LiftData.nsmul_rootMap_eq hp (rootLiftData_admissible hp hr hR)
    (mem_binomialIndices.1 hr).2
  rwa [rootLiftData_startExponent_digitBound hr, rootLiftData_totalLift hr] at h

theorem diffs_rootMapOf (hp : p.Prime) (hr : r ∈ binomialIndices p e) (hR : 1 ≤ R)
    {α : Fin n → ℕ} (hα : ∑ i, α i = rootDegree p e r R) :
    p ^ initialLayer p e r R • multiFwdDiff p e α (rootMapOf p e r R) 0 = 0 ∧
      p ^ (initialLayer p e r R - 1) • multiFwdDiff p e α (rootMapOf p e r R) 0 =
        ZMod.toAddCircle
          (if (rootLiftData p e r R).InIndexSet p r α then (1 : ZMod p) else 0) := by
  have h := LiftData.nsmul_multiFwdDiff_rootMap_top hp (rootLiftData_admissible hp hr hR)
    (α := α) (by rw [rootLiftData_degree hp hr hR]; exact hα)
  rwa [rootLiftData_startExponent_zero] at h

end Properties

theorem multiFwdDiff_eq_zero_of_hasDegreeAtMost {B : Type*} [AddCommGroup B] (hp : p ≠ 0)
    {k : ℕ} {f : CyclicProduct p e → B} (hf : HasDegreeAtMost k f) {α : Fin n → ℕ}
    (hα : k + 1 ≤ ∑ i, α i) : multiFwdDiff p e α f = 0 :=
  ((hasDegreeAtMost_iff_basisDiffsVanish hp k f).1 hf).mono hα α rfl

theorem toAddCircle_intCast_ne_zero [NeZero p] {γ : ℤ} (hγ : ¬ (p : ℤ) ∣ γ) :
    ZMod.toAddCircle ((γ : ℤ) : ZMod p) ≠ 0 := by
  intro h
  rw [← map_zero (ZMod.toAddCircle (N := p))] at h
  exact hγ ((ZMod.intCast_zmod_eq_zero_iff_dvd γ p).1 (ZMod.toAddCircle_injective _ h))

theorem exists_top_diff_ne_zero [NeZero p] (hp : p.Prime) (he : Monotone e)
    (s : Finset ((Fin n → ℕ) × ℕ)) (hs : ∀ z ∈ s, z.1 ∈ binomialIndices p e ∧ 1 ≤ z.2)
    (γ : (Fin n → ℕ) × ℕ → ℤ) (hγ : ∀ z ∈ s, ¬ (p : ℤ) ∣ γ z) {d : ℕ}
    (hd : ∀ z ∈ s, rootDegree p e z.1 z.2 ≤ d) (hz : ∃ z ∈ s, rootDegree p e z.1 z.2 = d) :
    ∃ α : Fin n → ℕ, ∑ i, α i = d ∧
      p ^ ((s.filter fun z => rootDegree p e z.1 z.2 = d).sup
        (fun z => initialLayer p e z.1 z.2) - 1) •
        multiFwdDiff p e α (∑ z ∈ s, γ z • rootMapOf p e z.1 z.2) 0 ≠ 0 := by
  set Z := s.filter fun z => rootDegree p e z.1 z.2 = d with hZ
  have hZne : Z.Nonempty := by
    obtain ⟨z, hz, hzd⟩ := hz
    exact ⟨z, Finset.mem_filter.2 ⟨hz, hzd⟩⟩
  obtain ⟨z1, hz1, hc1⟩ := Finset.exists_mem_eq_sup Z hZne fun z => initialLayer p e z.1 z.2
  set c := Z.sup fun z => initialLayer p e z.1 z.2 with hc
  set W := Z.filter fun z => initialLayer p e z.1 z.2 = c with hW
  have hWne : W.Nonempty := ⟨z1, Finset.mem_filter.2 ⟨hz1, hc1.symm⟩⟩
  obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image W
    (fun z => weightedSum (leadingExponent p e z.1 z.2)) hWne
  have hz0W := Finset.mem_filter.1 hz0
  have hz0Z := Finset.mem_filter.1 hz0W.1
  obtain ⟨hr0, hR0⟩ := hs z0 hz0Z.1
  set α := leadingExponent p e z0.1 z0.2 with hα
  have hαT : (rootLiftData p e z0.1 z0.2).InIndexSet p z0.1 α :=
    leadingExponent_inIndexSet hp he hr0 hR0
  have hαd : ∑ i, α i = d := by
    rw [LiftData.sum_eq_degree (rootLiftData_admissible hp hr0 hR0) hαT,
      rootLiftData_degree hp hr0 hR0,
      hz0Z.2]
  refine ⟨α, hαd, ?_⟩
  have hterm : ∀ z ∈ s, p ^ (c - 1) • (γ z • multiFwdDiff p e α (rootMapOf p e z.1 z.2) 0) =
      if z = z0 then γ z0 • ZMod.toAddCircle (1 : ZMod p) else 0 := by
    intro z hzs
    obtain ⟨hr, hR⟩ := hs z hzs
    rw [smul_comm]
    rcases lt_or_eq_of_le (hd z hzs) with hlt | heq
    · rw [multiFwdDiff_eq_zero_of_hasDegreeAtMost (α := α) hp.ne_zero
        (hasDegreeAtMost_rootMapOf hp hr hR) (by omega), Pi.zero_apply, smul_zero, smul_zero,
        ite_eq_right]
      rintro rfl
      omega
    · have hzZ : z ∈ Z := Finset.mem_filter.2 ⟨hzs, heq⟩
      have hcz : initialLayer p e z.1 z.2 ≤ c :=
        Finset.le_sup (f := fun z => initialLayer p e z.1 z.2) hzZ
      have hread := diffs_rootMapOf hp hr hR (α := α) (by rw [hαd, heq])
      rcases lt_or_eq_of_le hcz with hclt | hceq
      · have hpow : p ^ (c - 1) = p ^ (c - 1 - initialLayer p e z.1 z.2) *
            p ^ initialLayer p e z.1 z.2 := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow, mul_smul, hread.1, smul_zero, smul_zero, ite_eq_right]
        rintro rfl
        omega
      · have hzW : z ∈ W := Finset.mem_filter.2 ⟨hzZ, hceq⟩
        rw [← hceq, hread.2]
        by_cases hzz : z = z0
        · subst hzz
          rw [ite_eq_left hαT, ite_eq_left rfl]
        · rw [ite_eq_right hzz, ite_eq_right, map_zero, smul_zero]
          intro hT
          have hle := weightedSum_le hp he hr hR hT
          have h1 : weightedSum (leadingExponent p e z.1 z.2) ≤ weightedSum α := hmax z hzW
          have hlm : α = leadingExponent p e z.1 z.2 := hle.2 (by omega)
          obtain ⟨h1', h2'⟩ := eq_of_leadingExponent_eq hp he hr0 hr hR0 hR
            (by rw [hz0W.2, hceq]) hlm
          exact hzz (Prod.ext h1'.symm h2'.symm)
  have hsum : p ^ (c - 1) • multiFwdDiff p e α (∑ z ∈ s, γ z • rootMapOf p e z.1 z.2) 0 =
      γ z0 • ZMod.toAddCircle (1 : ZMod p) := by
    rw [← multiFwdDiffHom_apply, map_sum, Finset.sum_apply, Finset.smul_sum]
    simp only [map_zsmul, Pi.smul_apply, multiFwdDiffHom_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hz0Z.1]
  rw [hsum, ← map_zsmul, zsmul_eq_mul, mul_one]
  exact toAddCircle_intCast_ne_zero (hγ z0 hz0Z.1)

theorem exists_diff_ne_zero [NeZero p] (hp : p.Prime) (he : Monotone e)
    (s : Finset ((Fin n → ℕ) × ℕ)) (hs : ∀ z ∈ s, z.1 ∈ binomialIndices p e ∧ 1 ≤ z.2)
    (γ : (Fin n → ℕ) × ℕ → ℤ) (hγ : ∀ z ∈ s, ¬ (p : ℤ) ∣ γ z) {d : ℕ}
    (hd : ∀ z ∈ s, rootDegree p e z.1 z.2 ≤ d) (hz : ∃ z ∈ s, rootDegree p e z.1 z.2 = d) :
    ∃ α : Fin n → ℕ, ∑ i, α i = d ∧
      multiFwdDiff p e α (∑ z ∈ s, γ z • rootMapOf p e z.1 z.2) 0 ≠ 0 := by
  obtain ⟨α, hα, h⟩ := exists_top_diff_ne_zero hp he s hs γ hγ hd hz
  exact ⟨α, hα, fun h0 => h (by rw [h0, smul_zero])⟩

theorem exists_indexSet_unique (hp : p.Prime) (he : Monotone e)
    (s : Finset ((Fin n → ℕ) × ℕ)) (hs : ∀ z ∈ s, z.1 ∈ binomialIndices p e ∧ 1 ≤ z.2)
    {c : ℕ} (hc : ∀ z ∈ s, initialLayer p e z.1 z.2 = c) (hne : s.Nonempty) :
    ∃ z0 ∈ s, (rootLiftData p e z0.1 z0.2).InIndexSet p z0.1 (leadingExponent p e z0.1 z0.2) ∧
      ∀ z ∈ s, z ≠ z0 →
        ¬ (rootLiftData p e z.1 z.2).InIndexSet p z.1 (leadingExponent p e z0.1 z0.2) := by
  obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image s
    (fun z => weightedSum (leadingExponent p e z.1 z.2)) hne
  obtain ⟨hr0, hR0⟩ := hs z0 hz0
  refine ⟨z0, hz0, leadingExponent_inIndexSet hp he hr0 hR0, fun z hz hzz hT => hzz ?_⟩
  obtain ⟨hr, hR⟩ := hs z hz
  have hle := weightedSum_le hp he hr hR hT
  have h1 : weightedSum (leadingExponent p e z.1 z.2) ≤
      weightedSum (leadingExponent p e z0.1 z0.2) := hmax z hz
  have hlm := hle.2 (by omega)
  obtain ⟨h1', h2'⟩ := eq_of_leadingExponent_eq hp he hr0 hr hR0 hR
    (by rw [hc z0 hz0, hc z hz]) hlm
  exact Prod.ext h1'.symm h2'.symm

end B0103
