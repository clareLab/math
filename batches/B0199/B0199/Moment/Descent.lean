module

public import B0199.Moment.Assembly
public import B0199.Moment.PhaseTorsion

public section

namespace B0199.Moment.Assembly

open B0199.Moment B0199.Cyclic B0198.Cohomology Filter Topology Finset

variable {D : Datum}

theorem exists_levelStart (d : LowDatum D) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ (-1 : ℤˣ) ^ m₀ = levelSign D d.lattice := by
  rcases Int.units_eq_one_or (levelSign D d.lattice) with h | h
  · exact ⟨4, by norm_num, by rw [h]; exact Even.neg_one_pow ⟨2, rfl⟩⟩
  · exact ⟨3, le_rfl, by rw [h]; exact Odd.neg_one_pow ⟨1, rfl⟩⟩

theorem neg_one_pow_add_two_mul {s : ℤˣ} {m₀ : ℕ} (h : (-1 : ℤˣ) ^ m₀ = s) (l : ℕ) :
    (-1 : ℤˣ) ^ (m₀ + 2 * l) = s := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, h]

theorem enlargedSet_above (D : Datum) (q : B0198.Arithmetic.PrimeIdeal D.F)
    (hq : (D.p : NumberField.RingOfIntegers D.F) ∈ q.asIdeal) : q ∈ enlargedSet D :=
  (Arith.enlargedSetSpec D).2.1 q hq

theorem sc_pos (D : Datum) : ∀ᶠ H in atTop, 0 < sc D H := by
  filter_upwards [eventually_gt_atTop 1] with H hH
  unfold sc scale
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hH) _)

theorem liftSet_anti (d : LowDatum D) (R : ℕ) (H : ℝ) {j j' : ℕ} (hj : 2 ≤ j) (h : j ≤ j') :
    liftSet d R j' H ⊆ liftSet d R j H := by
  induction j', h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ k hk ih => exact ((firstMomentBoundsP.1 D d).2.2.2.1 R k H (hj.trans hk)).trans ih

theorem eventCount_subtype {α : Type} (A : ℝ → Set α) [∀ X, Fintype (A X)]
    (Q : ℝ → α → Prop) (X : ℝ) :
    Algebra.eventCount (Ω := fun X => A X) (fun X x => Q X x.1) X =
      ({x | x ∈ A X ∧ Q X x}.ncard : ℝ) := by
  classical
  unfold Algebra.eventCount
  have e : {x | x ∈ A X ∧ Q X x} =
      Subtype.val '' (↑(univ.filter fun x : A X => Q X x.1) : Set (A X)) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

theorem tendsto_liftableGenerating (hB : BrauerInjectivityP) (D : Datum) (d : LowDatum D) :
    Tendsto (fun H => ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      liftableGenerating d H χ}.ncard : ℝ) / sc D H) atTop (𝓝 0) := by
  classical
  obtain ⟨m₀, hm₀, hs₀⟩ := exists_levelStart d
  obtain ⟨c₀, F₀, hF₀⟩ := phaseOnLP hB D
  obtain ⟨hfin, hb, ⟨Cc, hc⟩, -, -⟩ := firstMomentBoundsP.1 D d
  obtain ⟨E, Cf, -, hsamp, -, -, -, hcount⟩ :=
    Arith.characterFibres D.p D.F D.L (enlargedSet D) (enlargedSet_above D)
  let inst : ∀ H, Fintype (charSample D.p D.L (enlargedSet D) H) := fun H => (hsamp H).fintype
  have hj : ∀ l, 2 ≤ m₀ - 1 + 2 * l := fun l => by omega
  let s : ℕ → ℕ → ∀ H, Finset (liftCarrier d H) := fun R l H => (hfin R (m₀ - 1 + 2 * l) H).toFinset
  let z : ZMod D.p → ℕ → ℕ → ∀ H, liftCarrier d H → ℂ := fun c _ l _ i =>
    toComplex (c.val • phaseValueP d i.1.1 (m₀ + 2 * l) F₀ i.2.1)
  have hs : ∀ R l H, ((s R l H).card : ℝ) =
      ((liftSet d R (m₀ - 1 + 2 * l) H).ncard : ℝ) := fun R l H => by
    rw [Set.ncard_eq_toFinset_card _ (hfin R (m₀ - 1 + 2 * l) H)]
  refine Tendsto.congr (fun H => ?_) (Algebra.stepDescent D.p
    (fun H => charSample D.p D.L (enlargedSet D) H) (fun H => liftCarrier d H)
    (fun H χ => liftableGenerating d H χ.1) s z (sc D) Cf Cc (sc_pos D) ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [eventCount_subtype (fun H => charSample D.p D.L (enlargedSet D) H)
      (fun H χ => liftableGenerating d H χ) H]
  · intro R hR
    filter_upwards [eventually_ge_atTop 3] with H hH
    rw [hs]
    have h1 : ((liftSet d R (m₀ - 1 + 2 * 0) H).ncard : ℝ) ≤ ((liftSet d R 2 H).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (liftSet_anti d R H le_rfl (hj 0)) (hfin R 2 H)
    have h2 := hb R hR H
    have h3 := hcount H hH
    have hR2 : (0 : ℝ) ≤ (R : ℝ) ^ 2 := sq_nonneg _
    calc ((liftSet d R (m₀ - 1 + 2 * 0) H).ncard : ℝ) ≤ (R : ℝ) ^ 2 *
          (charSample D.p D.L (enlargedSet D) H).ncard := h1.trans h2
      _ ≤ (R : ℝ) ^ 2 * (Cf * scale D.p D.F D.L H) := mul_le_mul_of_nonneg_left h3 hR2
      _ = Cf * (R : ℝ) ^ 2 * sc D H := by unfold sc; ring
  · intro R hR l
    have h := hc R hR (m₀ - 1 + 2 * l) (hj l)
    intro ε hε
    filter_upwards [h ε hε] with H hH
    rw [eventCount_subtype (fun H => charSample D.p D.L (enlargedSet D) H)
      (fun H χ => liftableGenerating d H χ) H, hs]
    exact hH
  · intro R l H
    exact (Set.Finite.toFinset_subset_toFinset).mpr (liftSet_anti d R H (hj l) (by omega))
  · intro R l H i c
    refine ⟨(norm_toComplex _).le, by simp [z, toComplex_zero], fun hi => ?_⟩
    rw [Set.Finite.mem_toFinset] at hi
    obtain ⟨h, h', -, -, hz⟩ := admissiblePhaseP D d i.1.1 (m₀ + 2 * l) (by omega)
      (neg_one_pow_add_two_mul hs₀ l)
    have hL : HasLift D d.lattice 2 (m₀ + 2 * l + 1) i.1.1 i.2.1 := by
      have e : m₀ + 2 * l + 1 = (m₀ - 1 + 2 * (l + 1)) := by omega
      rw [e]
      exact hi.2.2.2.2.2.2
    simp [z, hz i.2.1 i.2.2 hL F₀, toComplex_zero]
  · intro R l H i
    refine ⟨toComplex (phaseValueP d i.1.1 (m₀ + 2 * l) F₀ i.2.1), ?_, fun c => ?_⟩
    · rw [← toComplex_nsmul, nsmul_phaseValueP d i.1.1 (m₀ + 2 * l) (by omega), toComplex_zero]
    · exact toComplex_nsmul _ _
  · intro R hR l c hc0
    have h := phaseSumsP D d R (m₀ + 2 * l) hR (by omega) (neg_one_pow_add_two_mul hs₀ l) c₀ F₀
      hF₀ c hc0
    rw [show m₀ + 2 * l - 1 = m₀ - 1 + 2 * l by omega] at h
    refine h.congr fun H => ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin R (m₀ - 1 + 2 * l) H)]

end B0199.Moment.Assembly
