module

public import B0208.UnitaryOverlap.Main

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077

theorem pauliX_mem_unitaryGroup : pauliX ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, isHermitian_pauliX.eq, pauliX_mul_self]

theorem pauliZ_mem_unitaryGroup : pauliZ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, isHermitian_pauliZ.eq, pauliZ_mul_self]

theorem jordanWignerFactor_mem_unitaryGroup {K : ℕ} (l t : Fin K) :
    jordanWignerFactor l t ∈ unitaryGroup (Fin 2) ℂ := by
  unfold jordanWignerFactor
  split_ifs
  · exact pauliZ_mem_unitaryGroup
  · exact pauliX_mem_unitaryGroup
  · exact one_mem _

theorem ite_pauliZ_mul_mem_unitaryGroup {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P ∈ unitaryGroup (Fin 2) ℂ) (b : Prop) [Decidable b] :
    (if b then pauliZ else 1) * P ∈ unitaryGroup (Fin 2) ℂ := by
  split_ifs
  · exact mul_mem pauliZ_mem_unitaryGroup hP
  · exact mul_mem (one_mem _) hP

variable {r K n : ℕ}

noncomputable def controlQubit (hn : K * (r * r) + K = n) (l : Fin K) :
    Fin r × Fin r → Fin n :=
  fun p => qubitEquiv hn (Sum.inl (l, p.1, p.2))

noncomputable def targetSiteFactor (hn : K * (r * r) + K = n) (l : Fin K) (q : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Sum.elim (fun _ => 1) (fun t => jordanWignerFactor l t) ((qubitEquiv hn).symm q)

theorem controlQubit_injective (hn : K * (r * r) + K = n) (l : Fin K) :
    Function.Injective (controlQubit hn l) := by
  intro p p' h
  have h' := (qubitEquiv hn).injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact Prod.ext h'.2.1 h'.2.2

theorem targetSiteFactor_mem_unitaryGroup (hn : K * (r * r) + K = n) (l : Fin K) (q : Fin n) :
    targetSiteFactor hn l q ∈ unitaryGroup (Fin 2) ℂ := by
  unfold targetSiteFactor
  rcases (qubitEquiv hn).symm q with p | t
  · exact one_mem _
  · exact jordanWignerFactor_mem_unitaryGroup l t

theorem mem_selectedSet_controlQubit (hn : K * (r * r) + K = n) (l l' : Fin K)
    (σ : Perm (Fin r)) (i j : Fin r) :
    qubitEquiv hn (Sum.inl (l', i, j)) ∈ selectedSet (controlQubit hn l) σ ↔
      l' = l ∧ j = σ i := by
  simp only [selectedSet, controlQubit, Finset.mem_image, Finset.mem_univ, true_and,
    (qubitEquiv hn).injective.eq_iff, Sum.inl.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', h1, h2, h3⟩
    subst h1 h2
    exact ⟨rfl, h3.symm⟩
  · rintro ⟨rfl, h⟩
    exact ⟨i, rfl, rfl, h.symm⟩

theorem not_mem_selectedSet_controlQubit (hn : K * (r * r) + K = n) (l : Fin K)
    (σ : Perm (Fin r)) (t : Fin K) :
    qubitEquiv hn (Sum.inr t) ∉ selectedSet (controlQubit hn l) σ := by
  simp [selectedSet, controlQubit, (qubitEquiv hn).injective.eq_iff]

theorem controlIndicator_mul_targetFactor_mul_signFactor (hn : K * (r * r) + K = n)
    (l : Fin K) (σ : Perm (Fin r)) (q : Fin n) (a : Fin 2 × Fin 2) :
    controlIndicator hn q a * targetFactor hn l q a * signFactor hn l σ q a =
      ((if q ∈ selectedSet (controlQubit hn l) σ then pauliZ else 1) *
        targetSiteFactor hn l q) a.1 a.2 := by
  obtain ⟨u, rfl⟩ := (qubitEquiv hn).surjective q
  rcases a with ⟨a1, a2⟩
  rcases u with ⟨l', i, j⟩ | t
  · simp only [mem_selectedSet_controlQubit, controlIndicator, targetFactor, signFactor,
      targetSiteFactor, Equiv.symm_apply_apply, Sum.elim_inl, mul_one]
    by_cases hl : l' = l <;> by_cases hj : j = σ i <;>
      fin_cases a1 <;> fin_cases a2 <;> simp [hl, hj, pauliZ, rademacherValue]
  · simp only [controlIndicator, targetFactor, signFactor, targetSiteFactor,
      Equiv.symm_apply_apply, Sum.elim_inr, one_mul, mul_one,
      not_mem_selectedSet_controlQubit, ↓reduceIte]

theorem determinantOperator_eq_sum (hn : K * (r * r) + K = n) :
    determinantOperator (r := r) hn = ∑ l : Fin K, ∑ σ : Perm (Fin r),
      (((Perm.sign σ : ℤ) : ℂ) * ((1 / (Real.sqrt K * Real.sqrt r.factorial) : ℝ) : ℂ)) •
        selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ := by
  ext y x
  rw [determinantOperator_eq, operatorFunction]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, selectedOperator,
    productOperator]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.ofReal_div, detAmplitude_readControls, Finset.sum_div, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hq : ∏ q, ((if q ∈ selectedSet (controlQubit hn l) σ then pauliZ else 1) *
      targetSiteFactor hn l q) (y q) (x q) =
      (∏ q, controlIndicator hn q (pairConfiguration y x q)) *
        (∏ q, targetFactor hn l q (pairConfiguration y x q)) *
          ∏ q, signFactor hn l σ q (pairConfiguration y x q) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ =>
      (controlIndicator_mul_targetFactor_mul_signFactor hn l σ q (y q, x q)).symm
  rw [hq]
  push_cast
  ring

theorem norm_overlap_determinantOperator_le (hn : K * (r * r) + K = n)
    (π : Perm (Fin n)) {V : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hV : ∀ q, V q ∈ unitaryGroup (Fin 2) ℂ) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x‖ ≤
      2 ^ n * (Real.sqrt K * Real.sqrt ((1 + Real.sqrt 2) ^ r) / Real.sqrt r.factorial) := by
  set w : ℝ := 1 / (Real.sqrt K * Real.sqrt r.factorial) with hwdef
  have hw : 0 ≤ w := by
    rw [hwdef]
    positivity
  set Y := permutationOperator (q := 2) π * productOperator V
  have e : ∑ y, ∑ x, star (Y y x) * determinantOperator (r := r) hn y x =
      ∑ l : Fin K, (w : ℂ) * ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
        ((∏ _i : Fin r, (1 : ℂ)) * ∑ y, ∑ x, star (Y y x) *
          selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x) := by
    rw [determinantOperator_eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.prod_const_one, one_mul]
    calc ∑ y, ∑ x, ∑ l : Fin K, ∑ σ : Perm (Fin r), star (Y y x) *
          (((Perm.sign σ : ℤ) : ℂ) * (w : ℂ) *
            selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x)
        = ∑ y, ∑ l : Fin K, ∑ x, ∑ σ : Perm (Fin r), star (Y y x) *
          (((Perm.sign σ : ℤ) : ℂ) * (w : ℂ) *
            selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ l : Fin K, ∑ y, ∑ x, ∑ σ : Perm (Fin r), star (Y y x) *
          (((Perm.sign σ : ℤ) : ℂ) * (w : ℂ) *
            selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x) :=
          Finset.sum_comm
      _ = ∑ l : Fin K, ∑ σ : Perm (Fin r), ∑ y, ∑ x, star (Y y x) *
          (((Perm.sign σ : ℤ) : ℂ) * (w : ℂ) *
            selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x) := by
          exact Finset.sum_congr rfl fun l _ =>
            (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ =>
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          ring
  rw [e]
  have hterm : ∀ l : Fin K, ‖(w : ℂ) * ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
      ((∏ _i : Fin r, (1 : ℂ)) * ∑ y, ∑ x, star (Y y x) *
        selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x)‖ ≤
      w * (2 ^ n * Real.sqrt ((1 + Real.sqrt 2) ^ r)) := by
    intro l
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (norm_sum_sign_mul_selectedOperator_le
      (ξ := fun _ _ => 1) (controlQubit_injective hn l) (fun _ _ => by simp)
      (targetSiteFactor_mem_unitaryGroup hn l) hV π) hw
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (K : ℝ) * (w * (2 ^ n * Real.sqrt ((1 + Real.sqrt 2) ^ r))) =
      2 ^ n * ((K / Real.sqrt K) * Real.sqrt ((1 + Real.sqrt 2) ^ r) /
        Real.sqrt r.factorial) := by
    rw [hwdef]
    ring
  rw [h1, Real.div_sqrt]

end B0208
