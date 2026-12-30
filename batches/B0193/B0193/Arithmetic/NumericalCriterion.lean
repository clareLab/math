module

public import B0193.Arithmetic.LowerClassGrowth
public import B0193.Arithmetic.UniformClassGrowth
import B0193.Arithmetic.ContractionConjugacy
import B0193.Arithmetic.FiniteRamification

public section

open NumberField
open scoped MvPowerSeries.WithPiTopology Pointwise

namespace B0193

private theorem ramified_representatives {p d : ℕ} [hp : Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)) :
    let G := Ω ≃ₐ[K] Ω
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Ideal (integralClosure ℤ Ω)),
      (∀ i, (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
        ((P i).inertia G).map π ≠ ⊥) ∧
      (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (p : integralClosure ℤ Ω) ∈ Q →
        (Q.inertia G).map π ≠ ⊥ → ∃ i, ∃ g : G, Q = g • P i) := by
  intro G
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let A := integralClosure ℤ Ω
  let V := {v : Ideal (𝓞 K) | ∃ P : Ideal A, P.IsMaximal ∧ (p : A) ∈ P ∧
    P.comap (integerEmbedding K Ω) = v ∧ (P.inertia G).map π ≠ ⊥}
  have hv : V.Finite := by
    refine (finite_contractions K (p : A) (Nat.cast_ne_zero.mpr hp.out.ne_zero)).subset ?_
    rintro v ⟨P, _, h, e, _⟩
    exact ⟨P, e, h⟩
  choose P hm hp' he hn using fun i : V => i.property
  refine ⟨V, hv.fintype, P, fun i => ⟨hm i, hp' i, hn i⟩, ?_⟩
  intro Q hQ hq ne
  let i : V := ⟨_, Q, hQ, hq, rfl, ne⟩
  let : Q.IsMaximal := hQ
  let : (P i).IsMaximal := hm i
  obtain ⟨g, hg, _⟩ := (contraction_conjugacy K Ω (P i) Q).mp (he i)
  exact ⟨i, g, hg⟩

private theorem growth_threshold {p : ℕ} [hp : Fact p.Prime] (B b c W : ℕ) :
    ∃ m : ℕ, ∀ w t : ℕ, w ≤ W → t ≤ B →
      t < (p - 1) * p ^ (m + 1 + b) ∧ t + c + w < p ^ (m + 1) := by
  let m := B + c + W
  have large (k : ℕ) : k < p ^ (k + 1) := by
    induction k with
    | zero => exact pow_pos hp.out.pos _
    | succ k ih => exact lt_of_le_of_lt ih (Nat.pow_lt_pow_right hp.out.one_lt
        (Nat.lt_succ_self _))
  refine ⟨m, fun w t hw ht => ?_⟩
  have h : t + c + w < p ^ (m + 1) :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_right ht c) hw) (large m)
  have he : p ^ (m + 1) ≤ (p - 1) * p ^ (m + 1 + b) :=
    (Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.out.one_lt))
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (by omega) h) he, h⟩

theorem numerical_criterion : Statements.NumericalCriterion := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G X j R
  obtain ⟨ν, μ, cν, cμ, ha, hi, fg, upper⟩ := uniform_class_growth p d K Ω π cπ sπ
  obtain ⟨ν', μ', cν', cμ', ha', hi', fg', lower⟩ := lower_class_growth p d K Ω π cπ sπ
  let V := Fin (d + 2) → PadicInt p
  let : T2Space (Multiplicative V) := inferInstanceAs (T2Space V)
  have hc : IsClosed (π.ker : Set G) :=
    (isClosed_singleton (x := (1 : Multiplicative V))).preimage cπ
  obtain ⟨_, _, _, _, _, uniq⟩ := unramified_module p K Ω π.ker hc
  obtain ⟨ν₀, c₀, _, _, unique⟩ := unramified_finite_generation p (d + 2) K Ω π cπ sπ
  have hv : ν' = ν := (uniq ν' cν').trans (uniq ν cν).symm
  subst ν'
  have hv : ν₀ = ν := (uniq ν₀ c₀).trans (uniq ν cν).symm
  subst ν₀
  have hm : μ' = μ := (unique μ' ⟨cμ', ha', hi', fg'⟩).trans
    (unique μ ⟨cμ, ha, hi, fg⟩).symm
  subst μ'
  let : Module (PadicInt p) X := ν
  let : Module R X := μ
  refine ⟨ν, μ, cν, cμ, ha, hi, fg, fun useRank => ?_⟩
  constructor
  · intro hx
    obtain ⟨v, b, B, _, pos⟩ := upper hx
    obtain ⟨ι, fi, P, hP, cover⟩ := ramified_representatives π
    let Q := planeCoordinates π v
    let H := fun i => MulAction.stabilizer G (P i)
    let r := fun i => Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G))
    let W := ∑ i, ((H i).map Q).index * (r i - 1)
    obtain ⟨m, hm⟩ := growth_threshold (p := p) B b ((d + 1).choose 2) W
    let n := m + 1 + b
    let D := Multiplicative (ZMod (p ^ (m + 1)))
    let : TopologicalSpace D := ⊥
    let : DiscreteTopology D := ⟨rfl⟩
    let q := (planeReduction p (m + 1)).comp Q
    obtain ⟨cQ, _, coord⟩ := plane_coordinates p d G π cπ sπ v
    have cq : Continuous q := (plane_reduction p (m + 1)).1.comp cQ
    have sq := (coord (m + 1)).1
    have hk : π.ker ≤ q.ker := by
      intro g hg
      unfold q
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      have ez : Q g = 1 := by simp [Q, planeCoordinates, MonoidHom.mem_ker.mp hg]
      rw [ez, map_one]
    obtain ⟨idx, _, hpairs⟩ := pos (m + 1)
    obtain ⟨hI, ⟨h, fe, fl, f, ⟨hf, _, _, hb, eq⟩, _⟩, _⟩ := hpairs n le_rfl
    refine ⟨m, n, q, cq, sq, hk, hI, ι, fi, P, hP, cover, h, fe, fl, f, hf, ?_⟩
    let w := ∑ i, ((H i).map q).index * (r i - 1)
    have hw : w ≤ W := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hr : 2 ≤ r i
      · obtain ⟨hpos, dvd⟩ := idx (P i) (hP i).1 hr
        exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos dvd)
      · rw [show r i - 1 = 0 by omega, mul_zero, mul_zero]
    obtain ⟨h₁, h₂⟩ := hm w _ hw hb
    dsimp only
    rw [← eq, Nat.add_sub_cancel_left, ite_self]
    exact ⟨h₁, h₂.trans_le (Nat.le_add_right _ _)⟩
  · rintro ⟨m, n, q, cq, sq, hk, hI, ι, fi, P, hP, cover, h, fe, fl, f, hf, h₁, h₂⟩
    by_contra hn
    let D := Multiplicative (ZMod (p ^ (m + 1)))
    let : TopologicalSpace D := ⊥
    let : DiscreteTopology D := ⟨rfl⟩
    let E := axisField q n
    let L := axisField q (n + 1)
    let : NumberField E := NumberField.of_module_finite K E
    let : NumberField L := NumberField.of_module_finite K L
    let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    obtain ⟨_, _, _, a, ⟨ha', _, ht, result⟩, _⟩ := lower hn m q cq sq hk n hI ι P hP cover
    have e : a = f := (primary_class_norm p E L).1.unique ha' hf
    subst a
    let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
    have hr : t ≤ if useRank then t else (classNumber L).factorization p -
        (classNumber E).factorization p := by
      split
      · exact le_rfl
      · change (classNumber E).factorization p + t ≤ (classNumber L).factorization p at ht
        omega
    rcases result with hl | ⟨_, hl⟩
    · exact (hr.trans_lt h₁).not_ge hl
    · exact ((Nat.add_le_add_right (Nat.add_le_add_right hr _) _).trans_lt h₂).not_ge hl

end B0193
