module

public import B0194.Analysis.GroupVonNeumannAlgebra

@[expose] public noncomputable section

namespace B0194.GroupVonNeumannAlgebra

open ContinuousLinearMap

variable {ι κ μ G : Type*} [Group G]

abbrev Bounded (G : Type*) [Group G] := Algebra (Fin 1) G

def component (i : ι) : L2 (ι × G) →L[ℂ] L2 (Fin 1 × G) :=
  coordinateRestrict (fun _ => i) (fun _ _ _ => Subsingleton.elim _ _)

def injection (i : ι) : L2 (Fin 1 × G) →L[ℂ] L2 (ι × G) :=
  coordinateExtend (fun _ => i) (fun _ _ _ => Subsingleton.elim _ _)

omit [Group G] in
theorem component_ext {x y : L2 (ι × G)} (h : ∀ i, component i x = component i y) :
    x = y := by
  refine lp.ext (funext fun p => ?_)
  exact congrArg (fun z : L2 (Fin 1 × G) => (z : Fin 1 × G → ℂ) (0, p.2)) (h p.1)

omit [Group G] in
theorem component_injection (i : ι) (x : L2 (Fin 1 × G)) :
    component i (injection i x) = x :=
  coordinateRestrict_coordinateExtend _ _ x

omit [Group G] in
theorem component_injection_ne {i j : ι} (h : i ≠ j) (x : L2 (Fin 1 × G)) :
    component i (injection j x) = 0 :=
  coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => h.symm) x

omit [Group G] in
theorem sum_injection [Fintype ι] (x : L2 (ι × G)) :
    ∑ i, injection i (component i x) = x := by
  classical
  apply component_ext
  intro i
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), component_injection]
  exact fun j _ h => component_injection_ne h.symm _

variable [Fintype ι] [Fintype κ] [Fintype μ]

def operator (M : Matrix ι κ (Bounded G)) : L2 (κ × G) →L[ℂ] L2 (ι × G) :=
  ∑ i, injection i ∘L (∑ j, (M i j).val ∘L component j)

theorem component_operator (M : Matrix ι κ (Bounded G)) (x : L2 (κ × G)) (i : ι) :
    component i (operator M x) = ∑ j, (M i j).val (component j x) := by
  classical
  rw [operator, sum_apply, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    comp_apply, component_injection, sum_apply]
  · rfl
  · intro j _ h
    rw [comp_apply, component_injection_ne h.symm]

theorem operator_commutes (M : Matrix ι κ (Bounded G)) :
    CommutesWithRightTranslations (operator M) := by
  intro g x
  apply component_ext
  intro i
  change component i (operator M (rightTranslate g x)) = rightTranslate g (component i _)
  rw [component_operator, component_operator, map_sum]
  exact Finset.sum_congr rfl fun j _ => commutes (M i j) g (component j x)

theorem entry_operator (M : Matrix ι κ (Bounded G)) (i : ι) (j : κ) (x : L2 (Fin 1 × G)) :
    component i (operator M (injection j x)) = (M i j).val x := by
  classical
  rw [component_operator, Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
    component_injection]
  intro k _ h
  rw [component_injection_ne h, map_zero]

theorem operator_injective : Function.Injective (operator (G := G) (ι := ι) (κ := κ)) := by
  intro M N he
  refine Matrix.ext fun i j => Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  rw [← entry_operator, ← entry_operator, he]

theorem operator_surjective (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (ht : CommutesWithRightTranslations T) :
    ∃ M : Matrix ι κ (Bounded G), operator M = T := by
  let M : Matrix ι κ (Bounded G) := Matrix.of fun i j =>
    ⟨component i ∘L T ∘L injection j,
      (coordinateRestrict_commutes _ _).comp (ht.comp (coordinateExtend_commutes _ _))⟩
  refine ⟨M, ContinuousLinearMap.ext fun x => component_ext fun i => ?_⟩
  rw [component_operator]
  change ∑ j, component i (T (injection j (component j x))) = _
  rw [← map_sum, ← map_sum, sum_injection]

theorem operator_zero : operator (0 : Matrix ι κ (Bounded G)) = 0 := by
  refine ContinuousLinearMap.ext fun x => component_ext fun i => ?_
  rw [component_operator, zero_apply, map_zero]
  exact Finset.sum_eq_zero fun _ _ => rfl

theorem operator_one [DecidableEq ι] (x : L2 (ι × G)) :
    operator (1 : Matrix ι ι (Bounded G)) x = x := by
  apply component_ext
  intro i
  rw [component_operator, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Matrix.one_apply_eq]
  · rfl
  intro j _ h
  rw [Matrix.one_apply_ne h.symm]
  rfl

theorem operator_add (A B : Matrix ι κ (Bounded G)) :
    operator (A + B) = operator A + operator B := by
  refine ContinuousLinearMap.ext fun x => component_ext fun i => ?_
  rw [add_apply, map_add, component_operator, component_operator, component_operator,
    ← Finset.sum_add_distrib]
  rfl

theorem operator_mul (A : Matrix ι κ (Bounded G)) (B : Matrix κ μ (Bounded G)) :
    operator (A * B) = operator A ∘L operator B := by
  refine ContinuousLinearMap.ext fun x => component_ext fun i => ?_
  have hsum (f : κ → Bounded G) (v : L2 (Fin 1 × G)) :
      (∑ k, f k).val v = ∑ k, (f k).val v := by
    classical
    generalize (Finset.univ : Finset κ) = s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
      rfl
  simp only [comp_apply, component_operator, Matrix.mul_apply, hsum, map_sum]
  exact Finset.sum_comm

theorem operator_singleton (A : Bounded G) :
    operator (Matrix.of fun (_ _ : Fin 1) => A) = A.val := by
  refine ContinuousLinearMap.ext fun x => component_ext fun i => ?_
  have hc (i : Fin 1) (z : L2 (Fin 1 × G)) : component i z = z := by
    refine lp.ext (funext fun p => ?_)
    change (z : Fin 1 × G → ℂ) (i, p.2) = _
    rw [Subsingleton.elim i p.1]
  rw [component_operator, Fintype.sum_unique, hc, hc]
  rfl

end B0194.GroupVonNeumannAlgebra
