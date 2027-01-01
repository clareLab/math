module

public import B0191.Hyperlinear.MatrixFamilies

@[expose] public section

namespace B0191

noncomputable section

open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {d : ℕ}

namespace IsOrthogonalFamily

variable {p : ι → ComplexMatrix d} (hp : IsOrthogonalFamily p)

include hp

theorem mul_sum (i : ι) : p i * ∑ j, p j = p i := by
  rw [Finset.mul_sum, Finset.sum_eq_single i, hp.2.1]
  · exact fun j _ h => hp.2.2 i j h.symm
  · simp

theorem sum_star : star (∑ i, p i) = ∑ i, p i := by
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => hp.1 i

theorem sum_idempotent : (∑ i, p i) * (∑ i, p i) = ∑ i, p i := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => hp.mul_sum i

theorem sum_sq : ‖matrixVector (∑ i, p i)‖ ^ 2 = ∑ i, ‖matrixVector (p i)‖ ^ 2 := by
  have he (x : ComplexMatrix d) (h : star x = x) (h' : x * x = x) :
      ‖matrixVector x‖ ^ 2 = RCLike.re (x.trace / (d : ℂ)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), matrixVector_inner, h, h']
  rw [he _ hp.sum_star hp.sum_idempotent, Matrix.trace_sum, Finset.sum_div, map_sum]
  exact Finset.sum_congr rfl fun i _ => (he _ (hp.1 i) (hp.2.1 i)).symm

theorem card_le (hne : ∀ i, p i ≠ 0) :
    Fintype.card ι ≤ Module.finrank ℂ (ComplexMatrix d) := by
  classical
  suffices LinearIndependent ℂ p from this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun x => p i * x) hc
  change p i * (∑ j, c j • p j) = p i * 0 at h
  rw [mul_zero, Finset.mul_sum, Finset.sum_eq_single i, mul_smul_comm, hp.2.1] at h
  · exact (smul_eq_zero.mp h).resolve_right (hne i)
  · intro j _ hj
    rw [mul_smul_comm, hp.2.2 i j hj.symm, smul_zero]
  · simp

end IsOrthogonalFamily

theorem exists_maximal_projections (B : ComplexMatrix d → Prop) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ComplexMatrix d),
      IsOrthogonalFamily p ∧ (∀ i, p i ≠ 0 ∧ B (p i)) ∧
      ∀ x : ComplexMatrix d, star x = x → x * x = x → x ≠ 0 →
        (∑ i, p i) * x = 0 → ¬ B x := by
  classical
  let P (n : ℕ) := ∃ (ι : Type) (_ : Fintype ι) (p : ι → ComplexMatrix d),
    Fintype.card ι = n ∧ IsOrthogonalFamily p ∧ ∀ i, p i ≠ 0 ∧ B (p i)
  let N := Module.finrank ℂ (ComplexMatrix d)
  have h₀ : P 0 := ⟨Empty, inferInstance, Empty.elim, Fintype.card_empty,
    ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, fun i => i.elim⟩
  obtain ⟨ι, _, p, he, hp, hb⟩ := Nat.findGreatest_spec (Nat.zero_le N) h₀
  refine ⟨ι, inferInstance, p, hp, hb, ?_⟩
  intro x hx hx' hn hz hB
  have ha (i : ι) : p i * x = 0 := by
    rw [← hp.mul_sum i, mul_assoc, hz, mul_zero]
  let q : Option ι → ComplexMatrix d := fun o => o.elim x p
  have hq : IsOrthogonalFamily q := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | i)
      · exact hx
      · exact hp.1 i
    · rintro (_ | i)
      · exact hx'
      · exact hp.2.1 i
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · change x * p j = 0
        simpa only [star_mul, hp.1 j, hx, star_zero] using congrArg star (ha j)
      · exact ha i
      · exact hp.2.2 i j (fun h => hij (congrArg some h))
  have hq' : ∀ i, q i ≠ 0 ∧ B (q i)
    | none => ⟨hn, hB⟩
    | some i => hb i
  have hle : Fintype.card (Option ι) ≤ Nat.findGreatest P N :=
    Nat.le_findGreatest (hq.card_le fun i => (hq' i).1) ⟨_, _, q, rfl, hq, hq'⟩
  rw [Fintype.card_option, he] at hle
  exact Nat.not_succ_le_self _ hle

end

end B0191
