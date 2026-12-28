module

public import B0174.Integer.Triple
public import B0174.Rational.Main

@[expose] public section

namespace B0174

open Matrix Module B0038 Polynomial Statements

noncomputable section

section Idempotent

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (Z Q : A)
  (hZQ : Z * Q = 0) (hQZ : Q * Z = 0) (hQ : Q * Q = Q)
include hZQ hQZ hQ

theorem pow_succ_add_idempotent (n : ℕ) : (Z + Q) ^ (n + 1) = Z ^ (n + 1) + Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, hQZ, hQ, pow_succ Z (n + 1),
      show Z ^ (n + 1) * Q = 0 by rw [pow_succ, mul_assoc, hZQ, mul_zero]]
    abel

theorem aeval_add_idempotent (φ : R[X]) (h0 : φ.eval 0 = 0) (h1 : φ.eval 1 = 0) :
    aeval (Z + Q) φ = aeval Z φ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.sum_range_succ',
    Finset.sum_range_succ' (fun i => φ.coeff i • Z ^ i)]
  simp only [pow_succ_add_idempotent Z Q hZQ hQZ hQ, smul_add, Finset.sum_add_distrib, pow_zero]
  have hc0 : φ.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, h0]
  have hsum : ∑ i ∈ Finset.range φ.natDegree, φ.coeff (i + 1) = 0 := by
    have e := h1
    rw [eval_eq_sum_range, Finset.sum_range_succ'] at e
    simpa [hc0] using e
  rw [← Finset.sum_smul, hsum, zero_smul, add_zero]

end Idempotent

section Coordinates

variable {Vi E : Type*} [Fintype Vi] [DecidableEq Vi] [Fintype E] [DecidableEq E]

def gradedEmbed (g : Monomial → Vi → ℂ) : Monomial × Vi ⊕ E → ℂ
  | .inl (t, v) => g t v
  | .inr _ => 0

omit [Fintype Vi] [DecidableEq Vi] [Fintype E] [DecidableEq E] in
theorem gradedEmbed_add (g g' : Monomial → Vi → ℂ) (x : Monomial × Vi ⊕ E) :
    gradedEmbed (g + g') x = gradedEmbed g x + gradedEmbed g' x := by
  rcases x with ⟨t, v⟩ | k
  · rfl
  · simp [gradedEmbed]

omit [Fintype Vi] [DecidableEq Vi] [Fintype E] [DecidableEq E] in
theorem gradedEmbed_smul (c : ℂ) (g : Monomial → Vi → ℂ) (x : Monomial × Vi ⊕ E) :
    gradedEmbed (c • g) x = c * gradedEmbed g x := by
  rcases x with ⟨t, v⟩ | k
  · rfl
  · simp [gradedEmbed]

variable {K M : ℕ} (ω : Fin K ≃ Monomial × Vi ⊕ E) (hKM : K ≤ M)

def embedGraded : (Monomial → Vi → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
  padExt hKM ∘ₗ
    { toFun := fun g i => gradedEmbed g (ω i)
      map_add' := fun g g' => funext fun i => gradedEmbed_add g g' (ω i)
      map_smul' := fun c g => funext fun i => gradedEmbed_smul c g (ω i) }

def projectGraded : (Fin M → ℂ) →ₗ[ℂ] (Monomial → Vi → ℂ) :=
  { toFun := fun u t v => u (ω.symm (.inl (t, v)))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } ∘ₗ padRes hKM

def padPart : Module.End ℂ (Fin M → ℂ) :=
  padExt hKM ∘ₗ
    { toFun := fun u i => if (ω i).isRight then u i else 0
      map_add' := fun u u' => funext fun i => by
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c u => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp } ∘ₗ padRes hKM

omit [Fintype Vi] [DecidableEq Vi] [Fintype E] [DecidableEq E] in
theorem projectGraded_embedGraded :
    projectGraded ω hKM ∘ₗ embedGraded ω hKM = LinearMap.id := by
  refine LinearMap.ext fun g => funext fun t => funext fun v => ?_
  simp only [projectGraded, embedGraded, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, padRes_padExt_apply, Equiv.apply_symm_apply, LinearMap.id_apply]
  rfl

omit [Fintype Vi] [DecidableEq Vi] [Fintype E] [DecidableEq E] in
theorem padPart_embedGraded : padPart ω hKM ∘ₗ embedGraded ω hKM = 0 := by
  refine LinearMap.ext fun g => funext fun i => ?_
  simp only [padPart, embedGraded, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, padRes_padExt_apply, LinearMap.zero_apply, Pi.zero_apply]
  have : (fun i => if (ω i).isRight then gradedEmbed g (ω i) else 0) = 0 := by
    funext i
    generalize ω i = x
    rcases x with ⟨t, v⟩ | k
    · simp
    · simp [gradedEmbed]
  rw [this, map_zero]
  rfl

omit [Fintype Vi] [DecidableEq Vi] [Fintype E] [DecidableEq E] in
theorem projectGraded_padPart : projectGraded ω hKM ∘ₗ padPart ω hKM = 0 := by
  refine LinearMap.ext fun u => funext fun t => funext fun v => ?_
  simp only [projectGraded, padPart, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, padRes_padExt_apply, Equiv.apply_symm_apply, Sum.isRight_inl,
    Bool.false_eq_true, ↓reduceIte, LinearMap.zero_apply, Pi.zero_apply]

omit [Fintype Vi] [DecidableEq Vi] [Fintype E] [DecidableEq E] in
theorem padPart_padPart : padPart ω hKM * padPart ω hKM = padPart ω hKM := by
  refine LinearMap.ext fun u => ?_
  simp only [padPart, mul_apply_eq_comp, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, padRes_padExt_apply]
  congr 1
  funext i
  split_ifs <;> rfl

omit [DecidableEq Vi] [DecidableEq E] in
theorem toLin'_pad_submatrix (A : Matrix (Monomial × Vi ⊕ E) (Monomial × Vi ⊕ E) ℂ)
    (u : Fin M → ℂ) :
    toLin' (pad M (A.submatrix ω ω)) u = padExt hKM ((A *ᵥ (padRes hKM u ∘ ω.symm)) ∘ ω) := by
  rw [toLin'_pad hKM, LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply,
    submatrix_mulVec_equiv]

end Coordinates

section Shift

variable {Vi E : Type*} [Fintype Vi] [DecidableEq Vi] [Fintype E] [DecidableEq E]

def stepSum (step : Monomial → Option (Monomial × Fin 5)) (B : Fin 5 → Module.End ℂ (Vi → ℂ))
    (g : Monomial → Vi → ℂ) (t' : Monomial) : Vi → ℂ :=
  ∑ t, (step t).elim 0 fun c => if c.1 = t' then B c.2 (g t) else 0

theorem mulVec_pmat_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Option ι)
    (u : ι → ℂ) (i : ι) : (pmat ℂ f *ᵥ u) i = ∑ j, if f j = some i then u j else 0 := by
  simp only [mulVec, dotProduct, pmat_apply, ite_mul, one_mul, zero_mul]

theorem mulVec_pmat_gradedMap_inl (step : Monomial → Option (Monomial × Fin 5))
    (β : Fin 5 → Vi → Option Vi) (u : Monomial × Vi ⊕ E → ℂ) (t' : Monomial) (v' : Vi) :
    (pmat ℂ (gradedMap step β) *ᵥ u) (.inl (t', v')) =
      stepSum step (fun b => toLin' (pmat ℂ (β b))) (fun t v => u (.inl (t, v))) t' v' := by
  rw [mulVec_pmat_apply, Fintype.sum_sum_type, stepSum, Finset.sum_apply]
  have hinr : ∑ k : E, (if gradedMap (E := E) step β (.inr k) = some (.inl (t', v')) then
      u (.inr k) else 0) = 0 := Finset.sum_eq_zero fun k _ => by simp [gradedMap]
  rw [hinr, add_zero, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases hs : step t with
  | none => simp [gradedMap, hs]
  | some c =>
    simp only [Option.elim_some]
    by_cases hc : c.1 = t'
    · rw [ite_eq_left hc, Matrix.toLin'_apply, mulVec_pmat_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [gradedMap, hs, Option.bind_some]
      cases hb : β c.2 v with
      | none => simp
      | some w => simp [hc]
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun v _ => ?_
      simp only [gradedMap, hs, Option.bind_some]
      cases hb : β c.2 v with
      | none => simp
      | some w => simp [hc]

theorem mulVec_pmat_gradedMap_inr (step : Monomial → Option (Monomial × Fin 5))
    (β : Fin 5 → Vi → Option Vi) (u : Monomial × Vi ⊕ E → ℂ) (k : E) :
    (pmat ℂ (gradedMap step β) *ᵥ u) (.inr k) = 0 := by
  rw [mulVec_pmat_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [ite_eq_right (gradedMap_ne_inr step β j k)]

theorem sum_monomial {N : Type*} [AddCommMonoid N] (g : Monomial → N) :
    ∑ t, g t = g .one + g .x + g .y + g .x2 + g .xy + g .y2 + g .x3 + g .x2y + g .xy2 +
      g .y3 + g .top := by
  rw [show (Finset.univ : Finset Monomial) =
    {.one, .x, .y, .x2, .xy, .y2, .x3, .x2y, .xy2, .y3, .top} from rfl]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    or_self, not_false_eq_true, Finset.sum_singleton]
  abel

omit [Fintype Vi] [DecidableEq Vi] in
theorem shiftXFun_eq_stepSum (B : Fin 5 → Module.End ℂ (Vi → ℂ)) (hB : B 0 = 1)
    (g : Monomial → Vi → ℂ) (t' : Monomial) : shiftXFun B g t' = stepSum xStep B g t' := by
  rw [stepSum, sum_monomial]
  cases t' <;> simp [shiftXFun, xStep, hB]

omit [Fintype Vi] [DecidableEq Vi] in
theorem shiftYFun_eq_stepSum (B : Fin 5 → Module.End ℂ (Vi → ℂ)) (hB : B 0 = 1)
    (g : Monomial → Vi → ℂ) (t' : Monomial) : shiftYFun B g t' = stepSum yStep B g t' := by
  rw [stepSum, sum_monomial]
  cases t' <;> simp [shiftYFun, yStep, hB]

theorem one_add_pmat_mulVec (step : Monomial → Option (Monomial × Fin 5))
    (β : Fin 5 → Vi → Option Vi) (S : Module.End ℂ (Monomial → Vi → ℂ))
    (hS : ∀ g t', S g t' = stepSum step (fun b => toLin' (pmat ℂ (β b))) g t')
    (u : Monomial × Vi ⊕ E → ℂ) :
    (1 + pmat ℂ (gradedMap step β)) *ᵥ u =
      gradedEmbed ((1 + S) fun t v => u (.inl (t, v))) +
        fun x => if x.isRight then u x else 0 := by
  funext x
  rw [add_mulVec, one_mulVec, Pi.add_apply, Pi.add_apply]
  rcases x with ⟨t', v'⟩ | k
  · rw [mulVec_pmat_gradedMap_inl]
    simp only [gradedEmbed, LinearMap.add_apply, one_apply_eq_self, Pi.add_apply, hS,
      Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, add_zero]
  · rw [mulVec_pmat_gradedMap_inr]
    simp [gradedEmbed]

variable {K M : ℕ} (ω : Fin K ≃ Monomial × Vi ⊕ E) (hKM : K ≤ M)

theorem toLin'_pad_one_add_pmat (step : Monomial → Option (Monomial × Fin 5))
    (β : Fin 5 → Vi → Option Vi) (S : Module.End ℂ (Monomial → Vi → ℂ))
    (hS : ∀ g t', S g t' = stepSum step (fun b => toLin' (pmat ℂ (β b))) g t') :
    toLin' (pad M ((1 + pmat ℂ (gradedMap step β)).submatrix ω ω)) =
      embedGraded ω hKM ∘ₗ (1 + S) ∘ₗ projectGraded ω hKM + padPart ω hKM := by
  refine LinearMap.ext fun u => funext fun i => ?_
  rw [toLin'_pad_submatrix ω hKM, one_add_pmat_mulVec step β S hS]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, embedGraded, padPart, projectGraded,
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, padExt,
    Pi.add_apply, Equiv.symm_apply_apply]
  split_ifs <;> simp

theorem mulVec_pmat_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι ≃ ι) (u : ι → ℂ) :
    pmat ℂ (fun j => some (τ j)) *ᵥ u = u ∘ τ.symm := by
  funext x
  rw [mulVec_pmat_apply, Finset.sum_eq_single (τ.symm x)]
  · simp
  · intro z _ hz
    have : τ z ≠ x := fun e => hz (by rw [← e, Equiv.symm_apply_apply])
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem toLin'_pad_shift_comp (α : Vi ≃ Vi) :
    toLin' (pad M ((pmat ℂ fun j => some (degreeShift (E := E) α j)).submatrix ω ω)) ∘ₗ
        embedGraded ω hKM =
      embedGraded ω hKM ∘ₗ diagMap (toLin' (pmat ℂ fun v => some (α v))) := by
  refine LinearMap.ext fun g => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toLin'_pad_submatrix ω hKM, mulVec_pmat_equiv]
  have hres : padRes hKM (embedGraded ω hKM g) = fun i => gradedEmbed g (ω i) :=
    padRes_padExt_apply hKM _
  rw [hres]
  show padExt hKM _ = padExt hKM _
  congr 1
  funext i
  show gradedEmbed g (ω (ω.symm ((degreeShift α).symm (ω i)))) =
    gradedEmbed (diagMap (toLin' (pmat ℂ fun v => some (α v))) g) (ω i)
  rw [Equiv.apply_symm_apply]
  generalize ω i = x
  rcases x with ⟨t, v⟩ | k
  · show gradedEmbed g ((degreeShift α).symm (.inl (t, v))) =
      (toLin' (pmat ℂ fun v => some (α v)) (g t)) v
    rw [Matrix.toLin'_apply, mulVec_pmat_equiv]
    rfl
  · rfl

end Shift

end

end B0174
