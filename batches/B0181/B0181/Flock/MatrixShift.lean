module

public import B0181.Flock.MatrixStep

@[expose] public section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {M : Matroid α} {ν : Finset α → ℤ} {B : Finset α} {a : α → ℤ}

omit [Fintype α] [DecidableEq α] in
theorem initialBases_add_one (M : Matroid α) (ν : Finset α → ℤ) (a : α → ℤ) :
    initialBases M ν (a + 1) = initialBases M ν a := by
  ext B
  simp only [initialBases, Set.mem_ofPred_eq, Pi.add_apply, Pi.one_apply,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine and_congr_right fun hB => forall_congr' fun C => forall_congr' fun hC => ?_
  have hcard : B.card = C.card := by
    have hc := hB.encard_eq_eRank.trans hC.encard_eq_eRank.symm
    simpa using hc
  rw [hcard]
  omega

omit [Fintype α] in
theorem normalizedMatrix_add_one (σ : K ≃+* K) (c : Finset α → α → α → K)
    (i j : α) : normalizedMatrix M ν σ c (a + 1) B i j =
      σ (normalizedMatrix M ν σ c a B i j) := by
  simp only [normalizedMatrix, initialBases_add_one, Pi.add_apply, Pi.one_apply]
  split_ifs <;> simp [show a i + 1 = 1 + a i by ring, zpow_one_add, RingAut.mul_apply]

omit [Fintype α] in
theorem mem_iff_sum_normalizedRow {W : Submodule K (α → K)}
    (hB : Function.Bijective (restrictTo W ↑B)) (w : α → K) :
    w ∈ W ↔ ∀ j, ∑ i ∈ B, w i * normalizedRow hB i j = w j := by
  have he (j : α) :
      ∑ i ∈ B, w i * normalizedRow hB i j = (∑ i ∈ B, w i • normalizedRow hB i) j := by
    simp [Finset.sum_apply]
  simp_rw [he]
  refine ⟨fun hw j => congrFun (sum_smul_normalizedRow hB hw) j, fun h => ?_⟩
  have hm : ∑ i ∈ B, w i • normalizedRow hB i ∈ W :=
    W.sum_mem fun i _ => W.smul_mem _ (normalizedRow_mem hB i)
  exact (funext h) ▸ hm

theorem mem_add_one_iff_of_normalizedMatrix {V : (α → ℤ) → Submodule K (α → K)}
    (σ : K ≃+* K) (c : Finset α → α → α → K)
    (hb : ∀ a (B : Finset α), B ∈ initialBases M ν a →
      Function.Bijective (restrictTo (V a) ↑B))
    (he : ∀ a B, B ∈ initialBases M ν a → matrixSpace B (normalizedMatrix M ν σ c a B) = V a)
    (a : α → ℤ) (w : α → K) : w ∈ V a ↔ σ ∘ w ∈ V (a + 1) := by
  obtain ⟨B, ha⟩ := initialBases_nonempty M ν a
  have hd : B ∈ initialBases M ν (a + 1) := by rwa [initialBases_add_one]
  rw [mem_iff_sum_normalizedRow (hb _ _ ha), mem_iff_sum_normalizedRow (hb _ _ hd)]
  refine forall_congr' fun j => ?_
  have hsum : σ (∑ i ∈ B, w i * normalizedRow (hb a B ha) i j) =
      ∑ i ∈ B, (σ ∘ w) i * normalizedRow (hb _ _ hd) i j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [normalizedRow_of_matrixSpace σ c _ (he _ _ ha) i hi,
      normalizedRow_of_matrixSpace σ c _ (he _ _ hd) i hi, normalizedMatrix_add_one, map_mul]
    rfl
  rw [← hsum, Function.comp_apply, σ.injective.eq_iff]

end B0181
