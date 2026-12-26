module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import B0134.Polynomial.OrderedEvaluation

@[expose] public section

namespace B0134

open Module B0038 MvPolynomial

universe u

noncomputable section

variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {s : ℕ}

theorem orderedMonomial_single [FiniteDimensional K V] (T : Fin s → Module.End K V)
    (j : Fin s) :
    orderedMonomial T (Finsupp.single j 1) = T j := by
  have h := rk_mul_orderedMonomial_sub_le T 0 j
  rw [orderedMonomial_zero, mul_one, zero_add] at h
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
  exact (sub_eq_zero.1 (eq_zero_of_rk_eq_zero _ (Nat.le_zero.1 h))).symm

theorem orderedEval_X [FiniteDimensional K V] (T : Fin s → Module.End K V)
    (j : Fin s) :
    orderedEval T (X j : MvPolynomial (Fin s) K) = T j := by
  rw [show (X j : MvPolynomial (Fin s) K) = monomial (Finsupp.single j 1) 1 from rfl,
    orderedEval_monomial, one_smul, orderedMonomial_single]

theorem list_prod_ofFn_apply {R : Type*} [Ring R] {n : ℕ} (f : Fin n → Module.End K V)
    (g : Fin n → R) (φ : R →+ V) (h : ∀ k r, f k (φ r) = φ (g k * r)) (r : R) :
    (List.ofFn f).prod (φ r) = φ ((List.ofFn g).prod * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_apply_eq_comp,
      ih (fun k => f k.succ) (fun k => g k.succ) (fun k => h k.succ), h, mul_assoc]

theorem pow_apply_of_apply {R : Type*} [Ring R] (Y : Module.End K V) (y : R) (φ : R →+ V)
    (h : ∀ r, Y (φ r) = φ (y * r)) (e : ℕ) (r : R) : (Y ^ e) (φ r) = φ (y ^ e * r) := by
  induction e generalizing r with
  | zero => simp
  | succ e ih => rw [pow_succ, mul_apply_eq_comp, h, ih, pow_succ, mul_assoc]

variable (T : Fin s → Module.End K V) (I : Ideal (MvPolynomial (Fin s) K))
  {Δ : Finset (Fin s →₀ ℕ)} (β : Basis Δ K (MvPolynomial (Fin s) K ⧸ I))

def quotientVariable (j : Fin s) : MvPolynomial (Fin s) K ⧸ I := Ideal.Quotient.mk I (X j)

theorem aeval_quotientVariable (f : MvPolynomial (Fin s) K) :
    aeval (quotientVariable I) f = Ideal.Quotient.mk I f := by
  have h : (aeval (quotientVariable I) : MvPolynomial (Fin s) K →ₐ[K] _) =
      Ideal.Quotient.mkₐ K I :=
    MvPolynomial.algHom_ext fun j => by simp [quotientVariable, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

def relationDefect (j : Fin s) (a : Δ) : Module.End K V :=
  T j * orderedMonomial T (a : Fin s →₀ ℕ) -
    ∑ b : Δ, β.repr (quotientVariable I j * β a) b • orderedMonomial T (b : Fin s →₀ ℕ)

def relationKernel : Submodule K V :=
  ⨅ p : Fin s × Δ, LinearMap.ker (relationDefect T I β p.1 p.2)

def basisEval (v : V) : (MvPolynomial (Fin s) K ⧸ I) →ₗ[K] V :=
  β.constr K fun a : Δ => orderedMonomial T (a : Fin s →₀ ℕ) v

theorem basisEval_basis (v : V) (a : Δ) :
    basisEval T I β v (β a) = orderedMonomial T (a : Fin s →₀ ℕ) v :=
  β.constr_basis K _ a

variable {T I β}

theorem apply_basisEval {v : V} (hv : v ∈ relationKernel T I β) (j : Fin s)
    (r : MvPolynomial (Fin s) K ⧸ I) :
    T j (basisEval T I β v r) = basisEval T I β v (quotientVariable I j * r) := by
  have h : T j ∘ₗ basisEval T I β v =
      basisEval T I β v ∘ₗ LinearMap.mulLeft K (quotientVariable I j) := by
    refine β.ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, basisEval_basis]
    have hd : relationDefect T I β j a v = 0 := (Submodule.mem_iInf _).1 hv (j, a)
    rw [relationDefect, LinearMap.sub_apply, sub_eq_zero, mul_apply_eq_comp] at hd
    rw [hd, LinearMap.sum_apply]
    conv_rhs => rw [← β.sum_repr (quotientVariable I j * β a)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, basisEval_basis, LinearMap.smul_apply]
  exact congrArg (fun F : (MvPolynomial (Fin s) K ⧸ I) →ₗ[K] V => F r) h

theorem orderedMonomial_basisEval {v : V} (hv : v ∈ relationKernel T I β) (a : Fin s →₀ ℕ)
    (r : MvPolynomial (Fin s) K ⧸ I) :
    orderedMonomial T a (basisEval T I β v r) =
      basisEval T I β v (orderedMonomial (quotientVariable I) a * r) := by
  unfold orderedMonomial
  exact list_prod_ofFn_apply _ _ (basisEval T I β v).toAddMonoidHom
    (fun k r => pow_apply_of_apply (T k) (quotientVariable I k)
      (basisEval T I β v).toAddMonoidHom (fun r => apply_basisEval hv k r) (a k) r) r

theorem orderedEval_basisEval {v : V} (hv : v ∈ relationKernel T I β)
    (f : MvPolynomial (Fin s) K) (r : MvPolynomial (Fin s) K ⧸ I) :
    orderedEval T f (basisEval T I β v r) = basisEval T I β v (Ideal.Quotient.mk I f * r) := by
  rw [← aeval_quotientVariable, ← orderedEval_eq_aeval, orderedEval, orderedEval,
    LinearMap.sum_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, orderedMonomial_basisEval hv, smul_mul_assoc, map_smul]

variable (T I β)

def relationSubspace : Submodule K V :=
  ⨆ v : relationKernel T I β, LinearMap.range (basisEval T I β (v : V))

variable {T I β}

theorem relationSubspace_induction {P : V → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ v ∈ relationKernel T I β, ∀ r, P (basisEval T I β v r)) {w : V}
    (hw : w ∈ relationSubspace T I β) : P w :=
  Submodule.iSup_induction _ (motive := P) hw
    (fun v x hx => by
      obtain ⟨r, rfl⟩ := LinearMap.mem_range.1 hx
      exact hgen v v.2 r) h0 hadd

theorem basisEval_mem {v : V} (hv : v ∈ relationKernel T I β) (r : MvPolynomial (Fin s) K ⧸ I) :
    basisEval T I β v r ∈ relationSubspace T I β :=
  Submodule.mem_iSup_of_mem (⟨v, hv⟩ : relationKernel T I β) ⟨r, rfl⟩

theorem orderedEval_mem (f : MvPolynomial (Fin s) K) {w : V}
    (hw : w ∈ relationSubspace T I β) : orderedEval T f w ∈ relationSubspace T I β := by
  refine relationSubspace_induction (P := fun w => orderedEval T f w ∈ relationSubspace T I β)
    ?_ ?_ ?_ hw
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro v hv r
    rw [orderedEval_basisEval hv]
    exact basisEval_mem hv _

theorem orderedEval_mul_apply (f g : MvPolynomial (Fin s) K) {w : V}
    (hw : w ∈ relationSubspace T I β) :
    orderedEval T (f * g) w = orderedEval T f (orderedEval T g w) := by
  refine relationSubspace_induction
    (P := fun w => orderedEval T (f * g) w = orderedEval T f (orderedEval T g w)) ?_ ?_ ?_ hw
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro v hv r
    rw [orderedEval_basisEval hv, orderedEval_basisEval hv, orderedEval_basisEval hv,
      map_mul (Ideal.Quotient.mk I) f g, mul_assoc]

theorem orderedEval_apply_eq_zero {f : MvPolynomial (Fin s) K} (hf : f ∈ I) {w : V}
    (hw : w ∈ relationSubspace T I β) : orderedEval T f w = 0 := by
  refine relationSubspace_induction (P := fun w => orderedEval T f w = 0) ?_ ?_ ?_ hw
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy, add_zero]
  · intro v hv r
    rw [orderedEval_basisEval hv, Ideal.Quotient.eq_zero_iff_mem.2 hf, zero_mul, map_zero]

variable (T I β)

def relationEvaluation :
    MvPolynomial (Fin s) K →ₐ[K] Module.End K ↥(relationSubspace T I β) :=
  AlgHom.ofLinearMap
    { toFun := fun f => (orderedEval T f).restrict fun w hw => orderedEval_mem f hw
      map_add' := fun f g => LinearMap.ext fun w => Subtype.ext (by
        simp [orderedEval_add])
      map_smul' := fun c f => LinearMap.ext fun w => Subtype.ext (by
        simp [orderedEval_smul]) }
    (LinearMap.ext fun w => Subtype.ext (by simp [orderedEval_one]))
    (fun f g => LinearMap.ext fun w => Subtype.ext (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrict_apply,
        mul_apply_eq_comp]
      exact orderedEval_mul_apply f g w.2))

theorem relationEvaluation_apply (f : MvPolynomial (Fin s) K) (w : ↥(relationSubspace T I β)) :
    (relationEvaluation T I β f w : V) = orderedEval T f w := rfl

def relationAction :
    (MvPolynomial (Fin s) K ⧸ I) →ₐ[K] Module.End K ↥(relationSubspace T I β) :=
  Ideal.Quotient.liftₐ I (relationEvaluation T I β) fun f hf =>
    LinearMap.ext fun w => Subtype.ext (by
      rw [relationEvaluation_apply, LinearMap.zero_apply, Submodule.coe_zero]
      exact orderedEval_apply_eq_zero hf w.2)

theorem relationAction_mk (f : MvPolynomial (Fin s) K) (w : ↥(relationSubspace T I β)) :
    (relationAction T I β (Ideal.Quotient.mk I f) w : V) = orderedEval T f w := by
  simp only [relationAction, Ideal.Quotient.liftₐ_apply]
  rfl

theorem relationAction_quotientVariable [FiniteDimensional K V] (j : Fin s)
    (w : ↥(relationSubspace T I β)) :
    (relationAction T I β (quotientVariable I j) w : V) = T j w := by
  rw [quotientVariable, relationAction_mk, orderedEval_X]

def relationExtension (C : Submodule K V) (hC : IsCompl (relationSubspace T I β) C) :
    ((MvPolynomial (Fin s) K ⧸ I) × K) →ₐ[K] Module.End K V :=
  ((Submodule.prodEquivOfIsCompl _ C hC).conjAlgEquiv K).toAlgHom.comp
    ((LinearMap.prodMapAlgHom K _ _).comp
      ((relationAction T I β).prodMap (Algebra.ofId K (Module.End K C))))

theorem relationExtension_apply (C : Submodule K V) (hC : IsCompl (relationSubspace T I β) C)
    (r : MvPolynomial (Fin s) K ⧸ I) (c : K) (w : ↥(relationSubspace T I β)) :
    relationExtension T I β C hC (r, c) w = (relationAction T I β r w : V) := by
  change (Submodule.prodEquivOfIsCompl _ C hC)
    (LinearMap.prodMap (relationAction T I β r) (algebraMap K (Module.End K C) c)
      ((Submodule.prodEquivOfIsCompl _ C hC).symm w)) = _
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearMap.prodMap_apply, map_zero,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]

theorem exists_relation_extension [FiniteDimensional K V] (h0 : (0 : Fin s →₀ ℕ) ∈ Δ) :
    ∃ ψ : ((MvPolynomial (Fin s) K ⧸ I) × K) →ₐ[K] Module.End K V,
      (∀ j, rk (T j - ψ (quotientVariable I j, 1)) ≤
        ∑ j', ∑ a : Δ, rk (relationDefect T I β j' a)) ∧
      (∀ j, IsUnit (T j) → IsUnit (ψ (quotientVariable I j, 1))) ∧
      ((∀ j (a : Δ), relationDefect T I β j a = 0) → ∀ j, ψ (quotientVariable I j, 1) = T j) := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (relationSubspace T I β)
  have hle : relationKernel T I β ≤ relationSubspace T I β := by
    intro v hv
    have h := basisEval_mem hv (β ⟨0, h0⟩)
    rwa [basisEval_basis, orderedMonomial_zero, one_apply_eq_self] at h
  have hcodim : finrank K V - finrank K ↥(relationSubspace T I β) ≤
      ∑ j', ∑ a : Δ, rk (relationDefect T I β j' a) := by
    have h₁ := finrank_sub_finrank_iInf_ker_le (W := fun _ : Fin s × Δ => V)
      fun p : Fin s × Δ => relationDefect T I β p.1 p.2
    have h₂ := Submodule.finrank_mono hle
    have e : ∑ p : Fin s × Δ, rk (relationDefect T I β p.1 p.2) =
        ∑ j', ∑ a : Δ, rk (relationDefect T I β j' a) := Fintype.sum_prod_type _
    rw [e] at h₁
    unfold relationKernel at h₂
    omega
  refine ⟨relationExtension T I β C hC, fun j => ?_, fun j hu => ?_, fun hd j => ?_⟩
  · refine (rk_le_of_le_ker _ _ fun w hw => ?_).trans hcodim
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have h := relationExtension_apply T I β C hC (quotientVariable I j) 1 ⟨w, hw⟩
    rw [relationAction_quotientVariable] at h
    exact h.symm
  · have hact : IsUnit (relationAction T I β (quotientVariable I j)) := by
      rw [Module.End.isUnit_iff] at hu ⊢
      have hi : Function.Injective (relationAction T I β (quotientVariable I j)) := by
        intro w w' h
        have h' := congrArg Subtype.val h
        rw [relationAction_quotientVariable, relationAction_quotientVariable] at h'
        exact Subtype.ext (hu.1 h')
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    have hp : IsUnit (((relationAction T I β).prodMap (Algebra.ofId K (Module.End K C)))
        (quotientVariable I j, 1)) := by
      show IsUnit ((relationAction T I β (quotientVariable I j),
        Algebra.ofId K (Module.End K C) 1) : _ × _)
      rw [Prod.isUnit_iff, map_one]
      exact ⟨hact, isUnit_one⟩
    exact hp.map (((Submodule.prodEquivOfIsCompl _ C hC).conjAlgEquiv K).toAlgHom.comp
      (LinearMap.prodMapAlgHom K _ _))
  · have htop : relationSubspace T I β = ⊤ := by
      refine eq_top_iff.2 fun v _ => hle ?_
      exact (Submodule.mem_iInf _).2 fun p => by rw [LinearMap.mem_ker, hd p.1 p.2,
        LinearMap.zero_apply]
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ relationSubspace T I β := htop ▸ Submodule.mem_top
    have h := relationExtension_apply T I β C hC (quotientVariable I j) 1 ⟨v, hv⟩
    rw [relationAction_quotientVariable] at h
    exact h

end

end B0134
