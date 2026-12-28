module

public import Lueck.Theorem
public import Mathlib.GroupTheory.CoprodI

@[expose] public section

namespace B0175

open Polynomial

variable {K : Type*} [Field K]

def coefficientMatrix (A : Matrix (Fin 2) (Fin 2) K[X]) (k : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  A.map fun q => q.coeff k

theorem coefficientMatrix_add (A B : Matrix (Fin 2) (Fin 2) K[X]) (k : ℕ) :
    coefficientMatrix (A + B) k = coefficientMatrix A k + coefficientMatrix B k := by
  ext i j
  simp [coefficientMatrix]

theorem coefficientMatrix_X_smul_succ (A : Matrix (Fin 2) (Fin 2) K[X]) (k : ℕ) :
    coefficientMatrix ((X : K[X]) • A) (k + 1) = coefficientMatrix A k := by
  ext i j
  simp [coefficientMatrix, coeff_X_mul]

theorem coefficientMatrix_map_C_mul (N : Matrix (Fin 2) (Fin 2) K)
    (A : Matrix (Fin 2) (Fin 2) K[X]) (k : ℕ) :
    coefficientMatrix (N.map C * A) k = N * coefficientMatrix A k := by
  ext i j
  simp [coefficientMatrix, Matrix.mul_apply, coeff_C_mul]

theorem coefficientMatrix_one_zero : coefficientMatrix (1 : Matrix (Fin 2) (Fin 2) K[X]) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coefficientMatrix]

theorem coefficientMatrix_one_succ (k : ℕ) :
    coefficientMatrix (1 : Matrix (Fin 2) (Fin 2) K[X]) (k + 1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coefficientMatrix, coeff_one]

theorem coefficientMatrix_mul_zero (A B : Matrix (Fin 2) (Fin 2) K[X]) :
    coefficientMatrix (A * B) 0 = coefficientMatrix A 0 * coefficientMatrix B 0 := by
  ext i j
  simp [coefficientMatrix, Matrix.mul_apply]

noncomputable def stepMatrix (N : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K[X] :=
  1 + (X : K[X]) • N.map C

theorem stepMatrix_mul (N : Matrix (Fin 2) (Fin 2) K) (A : Matrix (Fin 2) (Fin 2) K[X]) :
    stepMatrix N * A = A + (X : K[X]) • (N.map C * A) := by
  rw [stepMatrix, add_mul, one_mul, smul_mul_assoc]

theorem coefficientMatrix_stepMatrix_zero (N : Matrix (Fin 2) (Fin 2) K) :
    coefficientMatrix (stepMatrix N) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coefficientMatrix, stepMatrix]

theorem stepMatrix_mul_stepMatrix {N N' : Matrix (Fin 2) (Fin 2) K} (h : N * N' = 0) :
    stepMatrix N * stepMatrix N' = stepMatrix (N + N') := by
  have h' : N.map C * N'.map C = (0 : Matrix (Fin 2) (Fin 2) K[X]) := by
    rw [← Matrix.map_mul, h, Matrix.map_zero _ (map_zero C)]
  rw [stepMatrix_mul]
  simp only [stepMatrix, mul_add, mul_one, mul_smul_comm, h', smul_zero, add_zero,
    Matrix.map_add _ (map_add C), smul_add]
  abel

theorem coefficientMatrix_prod_stepMatrix (l : List (Matrix (Fin 2) (Fin 2) K)) :
    coefficientMatrix (l.map stepMatrix).prod l.length = l.prod ∧
      ∀ k, l.length < k → coefficientMatrix (l.map stepMatrix).prod k = 0 := by
  induction l with
  | nil =>
    refine ⟨by simp [coefficientMatrix_one_zero], fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp [coefficientMatrix_one_succ]
  | cons N l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, stepMatrix_mul]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [coefficientMatrix_add, coefficientMatrix_X_smul_succ, coefficientMatrix_map_C_mul, ih.1,
        ih.2 (l.length + 1) (by omega)]
      simp
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [coefficientMatrix_add, coefficientMatrix_X_smul_succ, coefficientMatrix_map_C_mul,
        ih.2 _ (by omega), ih.2 _ (by omega)]
      simp

def rankOne (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![-b, 1; -a * b, a]

theorem rankOne_mul_rankOne (a b c d : K) : rankOne a b * rankOne c d = (c - b) • rankOne a d := by
  simp only [rankOne, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem rankOne_ne_zero (a b : K) : rankOne a b ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [rankOne] at this

theorem exists_prod_smul_rankOne (x : K × K) (l : List (K × K)) (h0 : ∀ y ∈ x :: l, y.1 ≠ 0)
    (hc : List.IsChain (fun y z : K × K => y.2 ≠ z.2) (x :: l)) :
    ∃ s : K, s ≠ 0 ∧ ∃ b : K,
      ((x :: l).map fun y => y.1 • rankOne y.2 y.2).prod = s • rankOne x.2 b := by
  induction l generalizing x with
  | nil => exact ⟨x.1, h0 x (by simp), x.2, by simp⟩
  | cons y l ih =>
    have hc' := List.isChain_cons_cons.1 hc
    obtain ⟨s, hs, b, hb⟩ := ih y (fun z hz => h0 z (List.mem_cons_of_mem _ hz)) hc'.2
    refine ⟨x.1 * s * (y.2 - x.2),
      mul_ne_zero (mul_ne_zero (h0 x (by simp)) hs) (sub_ne_zero.2 hc'.1.symm), b, ?_⟩
    rw [List.map_cons, List.prod_cons, hb, smul_mul_smul_comm, rankOne_mul_rankOne, smul_smul]

theorem prod_smul_rankOne_ne_zero (l : List (K × K)) (hl : l ≠ []) (h0 : ∀ y ∈ l, y.1 ≠ 0)
    (hc : List.IsChain (fun y z : K × K => y.2 ≠ z.2) l) :
    (l.map fun y => y.1 • rankOne y.2 y.2).prod ≠ 0 := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨s, hs, b, hb⟩ := exists_prod_smul_rankOne x l h0 hc
  rw [hb]
  exact smul_ne_zero hs (rankOne_ne_zero _ _)

variable {M : Type*} [AddCommGroup M]

noncomputable def stepHom (α : M →+ K) (a : K) :
    Multiplicative M →* Matrix (Fin 2) (Fin 2) K[X] where
  toFun t := stepMatrix (α t.toAdd • rankOne a a)
  map_one' := by simp [stepMatrix]
  map_mul' s t := by
    rw [stepMatrix_mul_stepMatrix]
    · simp [toAdd_mul, add_smul]
    · rw [smul_mul_smul_comm, rankOne_mul_rankOne, sub_self, zero_smul, smul_zero]

variable {ι : Type*}

noncomputable def lineRepresentation (α : ι → M →+ K) (ℓ : ι → K) :
    Monoid.CoprodI (fun _ : ι => Multiplicative M) →* (Matrix (Fin 2) (Fin 2) K[X])ˣ :=
  Monoid.CoprodI.lift fun f => (stepHom (α f) (ℓ f)).toHomUnits

variable (α : ι → M →+ K) (ℓ : ι → K)

theorem lineRepresentation_of (f : ι) (t : Multiplicative M) :
    (lineRepresentation α ℓ (Monoid.CoprodI.of (i := f) t) : Matrix (Fin 2) (Fin 2) K[X]) =
      stepMatrix (α f t.toAdd • rankOne (ℓ f) (ℓ f)) := by
  simp [lineRepresentation, stepHom]

theorem lineRepresentation_list_prod (l : List (Σ _ : ι, Multiplicative M)) :
    (lineRepresentation α ℓ (l.map fun x => Monoid.CoprodI.of (i := x.1) x.2).prod :
      Matrix (Fin 2) (Fin 2) K[X]) =
      (l.map fun x => stepMatrix (α x.1 x.2.toAdd • rankOne (ℓ x.1) (ℓ x.1))).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, map_mul, Units.val_mul, ih,
      lineRepresentation_of]

theorem coefficientMatrix_lineRepresentation_zero
    (g : Monoid.CoprodI fun _ : ι => Multiplicative M) :
    coefficientMatrix (lineRepresentation α ℓ g : Matrix (Fin 2) (Fin 2) K[X]) 0 = 1 := by
  induction g using Monoid.CoprodI.induction_on with
  | one => simp [coefficientMatrix_one_zero]
  | of f t => rw [lineRepresentation_of, coefficientMatrix_stepMatrix_zero]
  | mul x y hx hy => rw [map_mul, Units.val_mul, coefficientMatrix_mul_zero, hx, hy, one_mul]

open Classical in
noncomputable def eraseFactors (s : Set ι) :
    Monoid.CoprodI (fun _ : ι => Multiplicative M) →*
      Monoid.CoprodI fun _ : ι => Multiplicative M :=
  Monoid.CoprodI.lift fun f =>
    if f ∈ s then 1 else Monoid.CoprodI.of (M := fun _ : ι => Multiplicative M) (i := f)

open Classical in
theorem lineRepresentation_eraseFactors_list_prod (s : Set ι)
    (l : List (Σ _ : ι, Multiplicative M)) :
    (lineRepresentation α ℓ (eraseFactors s
      (l.map fun x => Monoid.CoprodI.of (i := x.1) x.2).prod) :
      Matrix (Fin 2) (Fin 2) K[X]) =
      ((l.filter fun x => x.1 ∉ s).map
        fun x => stepMatrix (α x.1 x.2.toAdd • rankOne (ℓ x.1) (ℓ x.1))).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Units.val_mul, ih, List.filter_cons]
    by_cases hx : x.1 ∈ s
    · simp [eraseFactors, hx]
    · simp [eraseFactors, hx, lineRepresentation_of]

noncomputable def reductionModPow (m : ℕ) :
    (Matrix (Fin 2) (Fin 2) K[X])ˣ →* (Matrix (Fin 2) (Fin 2) (AdjoinRoot (X ^ m : K[X])))ˣ :=
  Units.map (AdjoinRoot.mk (X ^ m : K[X])).mapMatrix.toMonoidHom

theorem reductionModPow_eq_iff {m : ℕ} {A B : (Matrix (Fin 2) (Fin 2) K[X])ˣ} :
    reductionModPow m A = reductionModPow m B ↔
      ∀ k < m, coefficientMatrix (A : Matrix (Fin 2) (Fin 2) K[X]) k =
        coefficientMatrix (B : Matrix (Fin 2) (Fin 2) K[X]) k := by
  rw [Units.ext_iff]
  change (A : Matrix (Fin 2) (Fin 2) K[X]).map (AdjoinRoot.mk (X ^ m)) =
      (B : Matrix (Fin 2) (Fin 2) K[X]).map (AdjoinRoot.mk (X ^ m)) ↔ _
  constructor
  · intro h k hk
    ext i j
    have h1 := congrFun (congrFun h i) j
    rw [Matrix.map_apply, Matrix.map_apply, AdjoinRoot.mk_eq_mk, X_pow_dvd_iff] at h1
    have h2 := h1 k hk
    rw [coeff_sub, sub_eq_zero] at h2
    exact h2
  · intro h
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub, sub_eq_zero]
    exact congrFun (congrFun (h k hk) i) j

theorem hasPowerIndex_ker_reductionModPow {T : Type*} [Group T] [Finite K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (θ : T →* (Matrix (Fin 2) (Fin 2) K[X])ˣ)
    (hθ : ∀ g, coefficientMatrix (θ g : Matrix (Fin 2) (Fin 2) K[X]) 0 = 1) (m : ℕ) :
    Lueck.HasPowerIndex p ((reductionModPow m).comp θ).ker := by
  have : Finite (AdjoinRoot (X ^ m : K[X])) := by
    have := (monic_X_pow (R := K) m).finite_adjoinRoot
    exact Module.finite_of_finite K
  have : ((reductionModPow (K := K) m).comp θ).ker.FiniteIndex := Subgroup.finiteIndex_ker _
  refine Lueck.HasPowerIndex.iff_pow_mem.2 fun g => ⟨m, ?_⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_pow, ← map_one (reductionModPow m),
    reductionModPow_eq_iff]
  intro k hk
  have hdvd (i j : Fin 2) :
      X ∣ (θ g : Matrix (Fin 2) (Fin 2) K[X]) i j - (1 : Matrix (Fin 2) (Fin 2) K[X]) i j := by
    rw [X_dvd_iff, coeff_sub, sub_eq_zero]
    exact congrFun₂ ((hθ g).trans coefficientMatrix_one_zero.symm) i j
  choose A hA using hdvd
  have := charP_of_injective_algebraMap (algebraMap K (Matrix (Fin 2) (Fin 2) K[X])).injective p
  have e : (θ g : Matrix (Fin 2) (Fin 2) K[X]) = 1 + (X : K[X]) • Matrix.of A := by
    ext i j
    simp [← hA]
  have lt : ¬p ^ m ≤ k := (hk.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)).not_ge
  rw [Units.val_pow_eq_pow_val, e, add_pow_char_pow_of_commute _ _ (Commute.one_left _),
    _root_.smul_pow, one_pow, Units.val_one]
  ext i j
  simp [coefficientMatrix, coeff_X_pow_mul', lt]

theorem isChain_ne_comp {β γ : Type*} (g : ι → γ) (l : List (Σ _ : ι, β))
    (hl : l.IsChain fun x y => x.1 ≠ y.1) (hg : Set.InjOn g {f | ∃ x ∈ l, x.1 = f}) :
    l.IsChain fun x y => g x.1 ≠ g y.1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      have h := List.isChain_cons_cons.1 hl
      refine List.isChain_cons_cons.2
        ⟨fun he => h.1 (hg ⟨x, by simp, rfl⟩ ⟨y, by simp, rfl⟩ he), ih h.2 ?_⟩
      refine hg.mono ?_
      rintro f ⟨z, hz, hzf⟩
      exact ⟨z, List.mem_cons_of_mem _ hz, hzf⟩

variable {α ℓ}

theorem coefficientMatrix_lineRepresentation_word (hα : ∀ f, Function.Injective (α f))
    (w : Monoid.CoprodI.Word fun _ : ι => Multiplicative M)
    (hℓ : Set.InjOn ℓ {f | ∃ x ∈ w.toList, x.1 = f}) (hw : w.toList ≠ []) :
    coefficientMatrix (lineRepresentation α ℓ w.prod : Matrix (Fin 2) (Fin 2) K[X])
      w.toList.length ≠ 0 := by
  have hp : w.prod = (w.toList.map fun x => Monoid.CoprodI.of (i := x.1) x.2).prod := rfl
  rw [hp, lineRepresentation_list_prod]
  have hl : (w.toList.map fun x => stepMatrix (α x.1 x.2.toAdd • rankOne (ℓ x.1) (ℓ x.1))) =
      ((w.toList.map fun x => (α x.1 x.2.toAdd, ℓ x.1)).map
        fun y => y.1 • rankOne y.2 y.2).map stepMatrix := by
    simp only [List.map_map]
    rfl
  rw [hl, ← List.length_map (f := fun x : (Σ _ : ι, Multiplicative M) => (α x.1 x.2.toAdd, ℓ x.1)),
    ← List.length_map (f := fun y : K × K => y.1 • rankOne y.2 y.2),
    (coefficientMatrix_prod_stepMatrix _).1]
  refine prod_smul_rankOne_ne_zero _ (by simpa using hw) ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have h1 := w.ne_one x hx
    exact (map_ne_zero_iff _ (hα x.1)).2 fun h =>
      h1 (by simpa using congrArg Multiplicative.ofAdd h)
  · rw [List.isChain_map]
    exact isChain_ne_comp ℓ w.toList w.chain_ne hℓ

theorem reductionModPow_lineRepresentation_ne_one (hα : ∀ f, Function.Injective (α f))
    {m : ℕ} (w : Monoid.CoprodI.Word fun _ : ι => Multiplicative M)
    (hℓ : Set.InjOn ℓ {f | ∃ x ∈ w.toList, x.1 = f})
    (hw : w.toList ≠ []) (hm : w.toList.length < m) :
    reductionModPow m (lineRepresentation α ℓ w.prod) ≠ 1 := by
  intro h
  rw [← map_one (reductionModPow m), reductionModPow_eq_iff] at h
  have h1 := h _ hm
  obtain ⟨k, hk⟩ : ∃ k, w.toList.length = k + 1 :=
    ⟨w.toList.length - 1, by have := List.length_pos_of_ne_nil hw; omega⟩
  rw [Units.val_one, hk, coefficientMatrix_one_succ, ← hk] at h1
  exact coefficientMatrix_lineRepresentation_word hα w hℓ hw h1

theorem reductionModPow_lineRepresentation_ne_eraseFactors (hα : ∀ f, Function.Injective (α f))
    {m : ℕ} (w : Monoid.CoprodI.Word fun _ : ι => Multiplicative M)
    (hℓ : Set.InjOn ℓ {f | ∃ x ∈ w.toList, x.1 = f})
    (hm : w.toList.length < m) (s : Set ι) (hs : ∃ x ∈ w.toList, x.1 ∈ s) :
    reductionModPow m (lineRepresentation α ℓ w.prod) ≠
      reductionModPow m (lineRepresentation α ℓ (eraseFactors s w.prod)) := by
  classical
  intro h
  rw [reductionModPow_eq_iff] at h
  have h1 := h _ hm
  obtain ⟨x, hx, hxs⟩ := hs
  have hw : w.toList ≠ [] := List.ne_nil_of_mem hx
  have hp : w.prod = (w.toList.map fun x => Monoid.CoprodI.of (i := x.1) x.2).prod := rfl
  have hlt : (w.toList.filter fun x => x.1 ∉ s).length < w.toList.length :=
    List.length_filter_lt_length_iff_exists.2 ⟨x, hx, by simpa using hxs⟩
  have h2 := (coefficientMatrix_prod_stepMatrix ((w.toList.filter fun x => x.1 ∉ s).map
    fun x => α x.1 x.2.toAdd • rankOne (ℓ x.1) (ℓ x.1))).2 w.toList.length
    (by rw [List.length_map]; exact hlt)
  rw [List.map_map] at h2
  rw [hp, lineRepresentation_eraseFactors_list_prod, ← hp] at h1
  exact coefficientMatrix_lineRepresentation_word hα w hℓ hw (h1.trans h2)

end B0175
