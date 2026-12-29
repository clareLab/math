module

public import B0176.Series.FiniteCoefficients
public import B0176.Series.WeakDimension
public import B0176.Valuation.FiniteImage
public import B0176.Valuation.SphericallyComplete
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w z

section Interpolation

variable (Γ : Type v) [LinearOrder Γ]

def InterpolationBetween (A : Type w) (B : Type z) : Prop :=
  ∀ (α : A → Γ) (β : B → Γ), (∀ a b, α a ≤ β b) → ∃ γ : Γ, (∀ a, α a ≤ γ) ∧ ∀ b, γ ≤ β b

variable {Γ}

theorem InterpolationOver.interpolationBetween {ι : Type u} {A : Type w} {B : Type z}
    (h : InterpolationOver Γ ι) (sA : ι → A) (hA : Function.Surjective sA) (sB : ι → B)
    (hB : Function.Surjective sB) : InterpolationBetween Γ A B := by
  intro α β hαβ
  obtain ⟨γ, h1, h2⟩ := h (α ∘ sA) (β ∘ sB) fun i j => hαβ _ _
  refine ⟨γ, fun a => ?_, fun b => ?_⟩
  · obtain ⟨i, rfl⟩ := hA a
    exact h1 i
  · obtain ⟨i, rfl⟩ := hB b
    exact h2 i

end Interpolation

namespace Series

section Recursion

variable {B : Type u} [Ring B] {X : Type w}

theorem exists_eq_mulVec_of_forall {b l : ℕ} (M : Set (Fin b → Series B X))
    (U : Matrix (Fin b) (Fin l) (Series B X)) (Q : (Fin l → B) → Prop)
    (step : ∀ y ∈ M, ∃ d : Fin l → B, Q d ∧ coeffVec y [] = coeffMatrix U [] *ᵥ d ∧
      ∀ x, (fun i => rightQuotient x ((y - U *ᵥ fun j => C (d j)) i)) ∈ M)
    {y : Fin b → Series B X} (hy : y ∈ M) :
    ∃ f : Fin l → Series B X, y = U *ᵥ f ∧ ∀ w, Q (coeffVec f w) := by
  choose d hQ hd hM using step
  let next : ∀ z ∈ M, X → M := fun z hz x => ⟨_, hM z hz x⟩
  let res := residual M next ⟨y, hy⟩
  let dd : List X → Fin l → B := fun v => d (res v).1 (res v).2
  have claim : ∀ (v z : List X), coeffVec (res v).1 z = coeffVec y (z ++ v) -
      ∑ k ∈ Finset.range v.length, coeffMatrix U (z ++ v.take (k + 1)) *ᵥ dd (v.drop (k + 1)) := by
    intro v
    induction v with
    | nil =>
      intro z
      simp only [List.append_nil, List.length_nil, Finset.range_zero, Finset.sum_empty, sub_zero]
      rfl
    | cons x v ih =>
      intro z
      have e1 : coeffVec (res (x :: v)).1 z =
          coeffVec (res v).1 (z ++ [x]) - coeffMatrix U (z ++ [x]) *ᵥ dd v := by
        show coeffVec ((res v).1 - U *ᵥ fun j => C (dd v j)) (z ++ [x]) = _
        rw [coeffVec_sub, coeffVec_mulVec_C]
      rw [e1, ih, List.length_cons, Finset.sum_range_succ', List.append_assoc,
        List.singleton_append]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero,
        List.append_assoc, List.singleton_append]
      abel
  refine ⟨fun j => ⟨fun v => dd v j⟩, ?_, fun w => hQ _ _⟩
  funext i
  ext v
  have h1 := congrFun (claim v []) i
  have h2 := congrFun (hd (res v).1 (res v).2) i
  have h3 := congrFun (coeffVec_mulVec U (fun j => (⟨fun v => dd v j⟩ : Series B X)) v) i
  simp only [List.nil_append] at h1
  rw [Finset.sum_range_succ', List.take_zero, List.drop_zero] at h3
  have h4 : coeffVec (U *ᵥ fun j => (⟨fun v => dd v j⟩ : Series B X)) v i =
      ((U *ᵥ fun j => (⟨fun v => dd v j⟩ : Series B X)) i).coeff v := rfl
  rw [← h4, h3]
  have h5 : (y i).coeff v = coeffVec y v i := rfl
  rw [h5]
  have h6 : coeffVec y v i = coeffVec (res v).1 [] i + (∑ k ∈ Finset.range v.length,
      coeffMatrix U (v.take (k + 1)) *ᵥ dd (v.drop (k + 1))) i := by
    rw [h1]
    simp
  rw [h6, h2]
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [add_comm]
  rfl

end Recursion

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w}

def IsIntegral (v : AddValuation K (WithTop Γ)) (f : Series K X) : Prop :=
  ∀ w, f.coeff w ∈ integer v

def integralPreimage (v : AddValuation K (WithTop Γ)) {m r : ℕ} (P : Mat (Series K X) m r) :
    Set (Fin r → Series K X) :=
  {u | ∀ i, IsIntegral v ((P *ᵥ u) i)}

def ConstantsVanish {r : ℕ} (j : ℕ) (x : Fin r × List X → K) : Prop :=
  ∀ i : Fin r, (i : ℕ) < j → x (i, []) = 0

def IntegralOn (v : AddValuation K (WithTop Γ)) {m r : ℕ} (P : Mat (Series K X) m r)
    (F : Finset (List X × Fin m)) (x : Fin r × List X → K) : Prop :=
  ∀ e ∈ F, evalForm (coeffForm P e.1 e.2) x ∈ integer v

def leadingIdeal (v : AddValuation K (WithTop Γ)) {m r : ℕ} (P : Mat (Series K X) m r)
    (j : Fin r) : Set K :=
  {g | ∃ u ∈ integralPreimage v P, ConstantsVanish j (coeffs u) ∧ (u j).coeff [] = g}

omit [Field K] in
theorem ofCoeffs_coeffs {r : ℕ} (u : Fin r → Series K X) : ofCoeffs (coeffs u) = u := by
  funext j
  ext w
  rfl

theorem evalForm_single {ι : Type z} (a : ι) (x : ι → K) :
    evalForm (Finsupp.single a 1) x = x a := by
  rw [evalForm_apply, Finsupp.linearCombination_single, one_smul]

theorem evalForm_zero {ι : Type z} (x : ι → K) : evalForm (0 : ι →₀ K) x = 0 := by
  rw [evalForm_apply, map_zero]

theorem evalForm_coeffForm_coeffs {m r : ℕ} (P : Mat (Series K X) m r) (w : List X) (i : Fin m)
    (u : Fin r → Series K X) : evalForm (coeffForm P w i) (coeffs u) = ((P *ᵥ u) i).coeff w := by
  rw [evalForm_coeffForm, ofCoeffs_coeffs]
  rfl

theorem evalForm_coeffForm_eq {m r : ℕ} (P : Mat (Series K X) m r) (w : List X) (i : Fin m)
    (x : Fin r × List X → K) :
    evalForm (coeffForm P w i) x = ((P *ᵥ ofCoeffs x) i).coeff w := by
  rw [evalForm_coeffForm]
  rfl

theorem integralOn_coeffs {m r : ℕ} {P : Mat (Series K X) m r} {u : Fin r → Series K X}
    (hu : u ∈ integralPreimage v P) (F : Finset (List X × Fin m)) :
    IntegralOn v P F (coeffs u) := fun e _ => by
  rw [evalForm_coeffForm_coeffs]
  exact hu e.2 e.1

theorem ofCoeffs_mem {m r : ℕ} {P : Mat (Series K X) m r} {x : Fin r × List X → K}
    (h : ∀ w i, evalForm (coeffForm P w i) x ∈ integer v) : ofCoeffs x ∈ integralPreimage v P :=
  fun i w => by
    rw [← evalForm_coeffForm_eq]
    exact h w i

theorem zero_mem_integralPreimage {m r : ℕ} (P : Mat (Series K X) m r) :
    (0 : Fin r → Series K X) ∈ integralPreimage v P := fun i w => by
  rw [Matrix.mulVec_zero]
  exact (integer v).zero_mem

theorem sub_mem_integralPreimage {m r : ℕ} {P : Mat (Series K X) m r} {u u' : Fin r → Series K X}
    (hu : u ∈ integralPreimage v P) (hu' : u' ∈ integralPreimage v P) :
    u - u' ∈ integralPreimage v P := fun i w => by
  rw [Matrix.mulVec_sub, Pi.sub_apply, coeff_sub]
  exact (integer v).sub_mem (hu i w) (hu' i w)

theorem mulVec_mul_C {m r : ℕ} (P : Mat (Series K X) m r) (u : Fin r → Series K X) (a : K) :
    P *ᵥ (fun i => u i * C a) = fun i => (P *ᵥ u) i * C a := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem C_add (a b : K) : (C (a + b) : Series K X) = C a + C b := by
  ext w
  rw [coeff_add, coeff_C, coeff_C, coeff_C]
  split_ifs <;> simp

theorem C_zero : (C 0 : Series K X) = 0 := by
  ext w
  rw [coeff_C]
  split_ifs <;> rfl

theorem C_mul_mul_C_inv {a : K} (ha : a ≠ 0) (f : Series K X) : C a * (f * C a⁻¹) = f := by
  ext w
  rw [coeff_C_mul, coeff_mul_C]
  field_simp

theorem C_inv_mul_C_mul {a : K} (ha : a ≠ 0) (f : Series K X) : C a⁻¹ * (C a * f) = f := by
  ext w
  rw [coeff_C_mul, coeff_C_mul]
  field_simp

theorem rightQuotient_mem {m r : ℕ} {P : Mat (Series K X) m r} {u : Fin r → Series K X}
    (hu : u ∈ integralPreimage v P) (h0 : coeffVec u [] = 0) (x : X) :
    (fun j => rightQuotient x (u j)) ∈ integralPreimage v P := fun i w => by
  have h := rightQuotient_mulVec x P u
  have hC : (fun j => C ((u j).coeff [] : K)) = (0 : Fin r → Series K X) := by
    funext j
    have hj : (u j).coeff [] = 0 := congrFun h0 j
    rw [hj, C_zero]
    rfl
  rw [hC, Matrix.mulVec_zero, add_zero] at h
  rw [← h]
  exact hu i (w ++ [x])

theorem mem_leadingIdeal_zero {m r : ℕ} (P : Mat (Series K X) m r) (j : Fin r) :
    (0 : K) ∈ leadingIdeal v P j :=
  ⟨0, zero_mem_integralPreimage P, fun _ _ => rfl, rfl⟩

theorem val_le_of_mem_leadingIdeal {m r : ℕ} {P : Mat (Series K X) m r} {j : Fin r}
    {F : Finset (List X × Fin m)} {x₀ : Fin r × List X → K}
    (hmin : ∀ x, IntegralOn v P F x → ConstantsVanish j x → v (x₀ (j, [])) ≤ v (x (j, [])))
    {g : K} (hg : g ∈ leadingIdeal v P j) : v (x₀ (j, [])) ≤ v g := by
  obtain ⟨u, hu, hcv, rfl⟩ := hg
  exact hmin _ (integralOn_coeffs hu F) hcv

variable {m r : ℕ} (P : Mat (Series K X) m r)

theorem exists_const_bound (hP : ∀ u, P *ᵥ u = 0 → u = 0) :
    ∃ (F₀ : Finset (List X × Fin m)) (d : K), d ≠ 0 ∧
      ∀ x, IntegralOn v P F₀ x → ∀ j, d * x (j, []) ∈ integer v := by
  classical
  obtain ⟨F, g, hg⟩ := exists_constant_formula P hP
  let e : F × Fin m → F × Fin m → K := fun p q => if p = q then 1 else 0
  obtain ⟨d, hd, hdint⟩ := exists_ne_zero_mul_mem (v := v)
    (fun pj : (F × Fin m) × Fin r => g (e pj.1) pj.2)
  refine ⟨F ×ˢ Finset.univ, d, hd, fun x hx j => ?_⟩
  have h1 : x (j, []) = g (fun p => evalForm (coeffForm P p.1.1 p.2) x) j := by
    have := congrFun (hg (ofCoeffs x)) j
    rw [show coeffVec (ofCoeffs x) [] j = x (j, []) from rfl] at this
    have h2 : (fun p : F × Fin m => coeffVec (P *ᵥ ofCoeffs x) p.1.1 p.2) =
        fun p => evalForm (coeffForm P p.1.1 p.2) x := by
      funext p
      rw [evalForm_coeffForm]
    rw [this, h2]
  rw [h1, LinearMap.pi_apply_eq_sum_univ g, Finset.sum_apply, Finset.mul_sum]
  refine Subring.sum_mem _ fun p _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  refine Subring.mul_mem _ (hx (p.1.1, p.2) ?_) (hdint (p, j))
  exact Finset.mem_product.mpr ⟨p.1.2, Finset.mem_univ _⟩

open scoped Classical

variable {F₀ : Finset (List X × Fin m)} {d₀ : K}

theorem exists_least (hneg : ∃ t : K, v t < 0) (hd₀ : d₀ ≠ 0)
    (hF₀ : ∀ x, IntegralOn v P F₀ x → ∀ j, d₀ * x (j, []) ∈ integer v) (j : Fin r)
    (F : Finset (List X × Fin m)) :
    ∃ x₀ : Fin r × List X → K, (IntegralOn v P (F ∪ F₀) x₀ ∧ ConstantsVanish j x₀) ∧
      ∀ x, IntegralOn v P (F ∪ F₀) x → ConstantsVanish j x → v (x₀ (j, [])) ≤ v (x (j, [])) := by
  classical
  let S := F ∪ F₀
  let e := S.equivFin
  let Λ : Fin S.card → Fin r × List X →₀ K := fun k =>
    coeffForm P (e.symm k).1.1 (e.symm k).1.2
  let Θ : Fin r → Fin r × List X →₀ K := fun i =>
    if (i : ℕ) < j then Finsupp.single (i, []) 1 else 0
  have hΛ : ∀ x, IntegralOn v P S x ↔ ∀ k, evalForm (Λ k) x ∈ integer v := by
    intro x
    constructor
    · intro h k
      exact h _ (e.symm k).2
    · intro h a ha
      have := h (e ⟨a, ha⟩)
      simpa [Λ] using this
  have hΘ : ∀ x, ConstantsVanish j x ↔ ∀ i, evalForm (Θ i) x = 0 := by
    intro x
    constructor
    · intro h i
      by_cases hi : (i : ℕ) < j
      · simp only [Θ, ite_eq_left hi, evalForm_single]
        exact h i hi
      · simp only [Θ, ite_eq_right hi, evalForm_zero]
    · intro h i hi
      have := h i
      simp only [Θ, ite_eq_left hi, evalForm_single] at this
      exact this
  obtain ⟨x₀, ⟨h1, h2⟩, h3⟩ := exists_least_value (v := v) Λ Θ (Finsupp.single (j, []) 1) hneg hd₀
    (fun x hx _ => by
      rw [evalForm_single]
      exact hF₀ x (fun a ha => (hΛ x).mpr hx a (Finset.mem_union_right _ ha)) j)
  refine ⟨x₀, ⟨(hΛ x₀).mpr h1, (hΘ x₀).mpr h2⟩, fun x hx hcv => ?_⟩
  have := h3 x ((hΛ x).mp hx) ((hΘ x).mp hcv)
  simpa [evalForm_single] using this

def constraintForm (j : Fin r) :
    (List X × Fin m) ⊕ (Fin r ⊕ Unit) → Fin r × List X →₀ K
  | Sum.inl e => coeffForm P e.1 e.2
  | Sum.inr (Sum.inl i) => Finsupp.single (i, []) 1
  | Sum.inr (Sum.inr _) => Finsupp.single (j, []) 1

def constraintModule (j : Fin r) (H : AddSubgroup K) :
    (List X × Fin m) ⊕ (Fin r ⊕ Unit) → AddSubgroup K
  | Sum.inl _ => H
  | Sum.inr (Sum.inl i) => if (i : ℕ) < j then ⊥ else ⊤
  | Sum.inr (Sum.inr _) => ⊥

def constraintValue (g : K) : (List X × Fin m) ⊕ (Fin r ⊕ Unit) → K
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => g

theorem isIntegerModule_bot : IsIntegerModule v (⊥ : AddSubgroup K) := by
  intro a _ x hx
  rw [AddSubgroup.mem_bot] at hx ⊢
  rw [hx, mul_zero]

theorem isIntegerModule_top : IsIntegerModule v (⊤ : AddSubgroup K) :=
  fun _ _ _ _ => AddSubgroup.mem_top _

theorem isIntegerModule_constraintModule (j : Fin r) {H : AddSubgroup K}
    (hH : IsIntegerModule v H) (e : (List X × Fin m) ⊕ (Fin r ⊕ Unit)) :
    IsIntegerModule v (constraintModule (X := X) (m := m) j H e) := by
  classical
  rcases e with e | i | _
  · exact hH
  · simp only [constraintModule]
    split_ifs
    · exact isIntegerModule_bot
    · exact isIntegerModule_top
  · exact isIntegerModule_bot

theorem exists_solution_constraints (hsph : IsSphericallyComplete v) (j : Fin r)
    {H : AddSubgroup K} (hH : IsIntegerModule v H) (g : K)
    (h : ∀ F : Finset (List X × Fin m), ∃ x : Fin r × List X → K,
      (∀ e ∈ F, evalForm (coeffForm P e.1 e.2) x ∈ H) ∧ ConstantsVanish j x ∧ x (j, []) = g) :
    ∃ x : Fin r × List X → K, (∀ w i, evalForm (coeffForm P w i) x ∈ H) ∧
      ConstantsVanish j x ∧ x (j, []) = g := by
  classical
  obtain ⟨x, hx⟩ := exists_solution_of_isSphericallyComplete hsph (constraintForm P j)
    (constraintValue g) (constraintModule j H) (isIntegerModule_constraintModule j hH)
    (fun s => by
      obtain ⟨x, hx1, hx2, hx3⟩ := h (s.preimage Sum.inl Sum.inl_injective.injOn)
      refine ⟨x, fun e he => ?_⟩
      rcases e with e | i | _
      · simp only [constraintForm, constraintValue, constraintModule, sub_zero]
        exact hx1 e (Finset.mem_preimage.mpr he)
      · simp only [constraintForm, constraintValue, constraintModule, sub_zero,
          evalForm_single]
        split_ifs with hi
        · rw [AddSubgroup.mem_bot]
          exact hx2 i hi
        · exact AddSubgroup.mem_top _
      · simp only [constraintForm, constraintValue, constraintModule, evalForm_single,
          AddSubgroup.mem_bot, sub_eq_zero]
        exact hx3)
  refine ⟨x, fun w i => ?_, fun i hi => ?_, ?_⟩
  · have := hx (Sum.inl (w, i))
    simpa [constraintForm, constraintValue, constraintModule] using this
  · have := hx (Sum.inr (Sum.inl i))
    simp only [constraintForm, constraintValue, constraintModule, ite_eq_left hi, sub_zero,
      evalForm_single, AddSubgroup.mem_bot] at this
    exact this
  · have := hx (Sum.inr (Sum.inr ()))
    simp only [constraintForm, constraintValue, constraintModule, evalForm_single,
      AddSubgroup.mem_bot, sub_eq_zero] at this
    exact this

theorem mem_leadingIdeal_of_forall (hsph : IsSphericallyComplete v) (j : Fin r) (g : K)
    (h : ∀ F : Finset (List X × Fin m), ∃ x, IntegralOn v P (F ∪ F₀) x ∧ ConstantsVanish j x ∧
      x (j, []) = g) : g ∈ leadingIdeal v P j := by
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_solution_constraints P hsph j (H := (integer v).toAddSubgroup)
    (fun a ha y hy => (integer v).mul_mem ha hy) g (fun F => by
      obtain ⟨x, hx1, hx2, hx3⟩ := h F
      exact ⟨x, fun e he => hx1 e (Finset.mem_union_left _ he), hx2, hx3⟩)
  exact ⟨ofCoeffs x, ofCoeffs_mem hx1, hx2, hx3⟩

theorem exists_lift (hsph : IsSphericallyComplete v) (hneg : ∃ t : K, v t < 0) (hd₀ : d₀ ≠ 0)
    (hF₀ : ∀ x, IntegralOn v P F₀ x → ∀ j, d₀ * x (j, []) ∈ integer v) (j : Fin r)
    (hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0) :
    ∃ σ : Fin r → Series K X, ConstantsVanish j (coeffs σ) ∧ (σ j).coeff [] = 1 ∧
      ∀ a ∈ leadingIdeal v P j, (fun i => σ i * C a) ∈ integralPreimage v P := by
  obtain ⟨g₀, hg₀, hg₀ne⟩ := hj
  let H : AddSubgroup K :=
    { carrier := {y | ∀ a ∈ leadingIdeal v P j, a * y ∈ integer v}
      zero_mem' := fun a _ => by rw [mul_zero]; exact (integer v).zero_mem
      add_mem' := fun {x y} hx hy a ha => by
        rw [mul_add]
        exact (integer v).add_mem (hx a ha) (hy a ha)
      neg_mem' := fun {x} hx a ha => by
        rw [mul_neg]
        exact (integer v).neg_mem (hx a ha) }
  have hmemH : ∀ y, y ∈ H ↔ ∀ a ∈ leadingIdeal v P j, a * y ∈ integer v := fun _ => Iff.rfl
  have hH : IsIntegerModule v H := by
    intro c hc y hy
    rw [hmemH] at hy ⊢
    intro a ha
    rw [mul_left_comm]
    exact (integer v).mul_mem hc (hy a ha)
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_solution_constraints P hsph j hH 1 (fun F => by
    obtain ⟨x₀, ⟨h1, h2⟩, h3⟩ := exists_least P hneg hd₀ hF₀ j F
    have hb : v (x₀ (j, [])) ≤ v g₀ := val_le_of_mem_leadingIdeal h3 hg₀
    have hb0 : x₀ (j, []) ≠ 0 := by
      intro h0
      rw [h0, v.map_zero, top_le_iff, v.top_iff] at hb
      exact hg₀ne hb
    refine ⟨(x₀ (j, []))⁻¹ • x₀, fun e he => ?_, fun i hi => ?_, ?_⟩
    · rw [hmemH]
      intro a ha
      rw [map_smul, smul_eq_mul, ← mul_assoc]
      have hab : a * (x₀ (j, []))⁻¹ ∈ integer v :=
        (mul_inv_mem_integer_iff hb0).mpr (val_le_of_mem_leadingIdeal h3 ha)
      exact (integer v).mul_mem hab (h1 e (Finset.mem_union_left _ he))
    · rw [Pi.smul_apply, h2 i hi, smul_zero]
    · simp [hb0])
  refine ⟨ofCoeffs x, hx2, hx3, fun a ha i w => ?_⟩
  rw [mulVec_mul_C, coeff_mul_C, ← evalForm_coeffForm_eq, mul_comm]
  exact (hmemH _).mp (hx1 w i) a ha

theorem exists_common_divisor (hsph : IsSphericallyComplete v) (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hneg : ∃ t : K, v t < 0) (hd₀ : d₀ ≠ 0)
    (hF₀ : ∀ x, IntegralOn v P F₀ x → ∀ j, d₀ * x (j, []) ∈ integer v) {T : Type z}
    (hI : InterpolationBetween Γ (Finset (List X × Fin m)) (Option T)) (j : Fin r)
    (hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0) (f : T → K) (hf : ∀ t, f t ∈ leadingIdeal v P j) :
    ∃ a ∈ leadingIdeal v P j, a ≠ 0 ∧ ∀ t, v a ≤ v (f t) := by
  classical
  obtain ⟨g₀, hg₀, hg₀ne⟩ := hj
  choose x₀ hx₀ hmin using exists_least P hneg hd₀ hF₀ j
  have hb : ∀ F, ∀ g ∈ leadingIdeal v P j, v (x₀ F (j, [])) ≤ v g :=
    fun F g hg => val_le_of_mem_leadingIdeal (hmin F) hg
  have hb0 : ∀ F, x₀ F (j, []) ≠ 0 := by
    intro F h0
    have h1 := hb F g₀ hg₀
    rw [h0, v.map_zero, top_le_iff, v.top_iff] at h1
    exact hg₀ne h1
  have hα : ∀ F, ∃ γ : Γ, (γ : WithTop Γ) = v (x₀ F (j, [])) :=
    fun F => WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr (hb0 F))
  choose α hα using hα
  obtain ⟨γ₀, hγ₀⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hg₀ne)
  have hβ : ∀ o : Option T, ∃ γ : Γ, (∀ F, v (x₀ F (j, [])) ≤ γ) ∧
      ∀ t, o = some t → f t ≠ 0 → (γ : WithTop Γ) = v (f t) := by
    intro o
    rcases o with _ | t
    · exact ⟨γ₀, fun F => by rw [hγ₀]; exact hb F g₀ hg₀, fun t ht => absurd ht (by simp)⟩
    · by_cases ht : f t = 0
      · refine ⟨γ₀, fun F => by rw [hγ₀]; exact hb F g₀ hg₀, fun t' ht' h => ?_⟩
        rw [Option.some.inj ht'] at ht
        exact absurd ht h
      · obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr ht)
        refine ⟨γ, fun F => by rw [hγ]; exact hb F _ (hf t), fun t' ht' _ => ?_⟩
        rw [Option.some.inj ht'.symm]
        exact hγ
  choose β hβ1 hβ2 using hβ
  obtain ⟨γ, hγ1, hγ2⟩ := hI α β fun F o => by
    have := hβ1 o F
    rw [← hα F] at this
    exact WithTop.coe_le_coe.mp this
  obtain ⟨a, ha⟩ := hsurj γ
  have ha0 : a ≠ 0 := ne_zero_of_val_eq ha
  refine ⟨a, mem_leadingIdeal_of_forall (F₀ := F₀) P hsph j a fun F => ?_, ha0, fun t => ?_⟩
  · have hle : v (x₀ F (j, [])) ≤ v a := by
      rw [← hα F, ha]
      exact WithTop.coe_le_coe.mpr (hγ1 F)
    have hc : a * (x₀ F (j, []))⁻¹ ∈ integer v := (mul_inv_mem_integer_iff (hb0 F)).mpr hle
    refine ⟨(a * (x₀ F (j, []))⁻¹) • x₀ F, fun e he => ?_, fun i hi => ?_, ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact (integer v).mul_mem hc ((hx₀ F).1 e he)
    · rw [Pi.smul_apply, (hx₀ F).2 i hi, smul_zero]
    · simp [hb0 F]
  · by_cases ht : f t = 0
    · rw [ht, v.map_zero]
      exact le_top
    · rw [← hβ2 (some t) t rfl ht, ha]
      exact WithTop.coe_le_coe.mpr (hγ2 (some t))

theorem exists_elimination (σ : Fin r → Fin r → Series K X)
    (hσ0 : ∀ j : Fin r, ConstantsVanish j (coeffs (σ j)))
    (hσ1 : ∀ j, (∃ g ∈ leadingIdeal v P j, g ≠ 0) → (σ j j).coeff [] = 1)
    (hσN : ∀ j, ∀ a ∈ leadingIdeal v P j, (fun i => σ j i * C a) ∈ integralPreimage v P) :
    ∀ n k, k + n = r → ∀ y ∈ integralPreimage v P, ConstantsVanish k (coeffs y) →
      ∃ dd : Fin r → K, (∀ j, dd j ∈ leadingIdeal v P j) ∧ (∀ j : Fin r, (j : ℕ) < k → dd j = 0) ∧
        (y - (Matrix.of fun i j => σ j i) *ᵥ fun j => C (dd j)) ∈ integralPreimage v P ∧
        coeffVec (y - (Matrix.of fun i j => σ j i) *ᵥ fun j => C (dd j)) [] = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro k hk y hy hcv
    refine ⟨0, fun j => mem_leadingIdeal_zero P j, fun _ _ => rfl, ?_, ?_⟩
    · have e : (fun j => C ((0 : Fin r → K) j)) = (0 : Fin r → Series K X) := by
        funext j
        exact C_zero
      rw [e, Matrix.mulVec_zero, sub_zero]
      exact hy
    · have e : (fun j => C ((0 : Fin r → K) j)) = (0 : Fin r → Series K X) := by
        funext j
        exact C_zero
      rw [e, Matrix.mulVec_zero, sub_zero]
      funext i
      exact hcv i (by omega)
  | succ n ih =>
    intro k hk y hy hcv
    let kk : Fin r := ⟨k, by omega⟩
    have hkk : (kk : ℕ) = k := rfl
    obtain ⟨a, ha_def⟩ : ∃ a, (y kk).coeff [] = a := ⟨_, rfl⟩
    have ha : a ∈ leadingIdeal v P kk := ⟨y, hy, hcv, ha_def⟩
    by_cases hnz : ∃ g ∈ leadingIdeal v P kk, g ≠ 0
    · let y' := y - fun i => σ kk i * C a
      have hy' : y' ∈ integralPreimage v P := sub_mem_integralPreimage hy (hσN kk a ha)
      have hcv' : ConstantsVanish (k + 1) (coeffs y') := by
        intro i hi
        show (y i - σ kk i * C a).coeff [] = 0
        rw [coeff_sub, coeff_mul_C]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · rw [show (y i).coeff [] = 0 from hcv i hi,
            show (σ kk i).coeff [] = 0 from hσ0 kk i (by rw [hkk]; exact hi)]
          ring
        · have hik : i = kk := Fin.ext hi
          rw [hik, hσ1 kk hnz, ha_def]
          ring
      obtain ⟨dd, hdd1, hdd2, hdd3, hdd4⟩ := ih (k + 1) (by omega) y' hy' hcv'
      have hddk : dd kk = 0 := hdd2 kk (by rw [hkk]; omega)
      let dd' : Fin r → K := dd + Pi.single kk a
      have hsum : (Matrix.of fun i j => σ j i) *ᵥ (fun j => C (dd' j)) =
          ((Matrix.of fun i j => σ j i) *ᵥ fun j => C (dd j)) + fun i => σ kk i * C a := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, dd', C_add,
          mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single kk]
        · rw [Pi.single_eq_same]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, C_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have heq : y - (Matrix.of fun i j => σ j i) *ᵥ (fun j => C (dd' j)) =
          y' - (Matrix.of fun i j => σ j i) *ᵥ fun j => C (dd j) := by
        rw [hsum]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, y']
        abel
      refine ⟨dd', fun j => ?_, fun j hj => ?_, by rw [heq]; exact hdd3, by rw [heq]; exact hdd4⟩
      · by_cases hjk : j = kk
        · subst hjk
          simp only [dd', Pi.add_apply, hddk, Pi.single_eq_same, zero_add]
          exact ha
        · simp only [dd', Pi.add_apply, Pi.single_eq_of_ne hjk, add_zero]
          exact hdd1 j
      · have hjk : j ≠ kk := fun h => by rw [h, hkk] at hj; omega
        simp only [dd', Pi.add_apply, Pi.single_eq_of_ne hjk, add_zero]
        exact hdd2 j (by omega)
    · have ha0 : a = 0 := by
        by_contra h
        exact hnz ⟨a, ha, h⟩
      have hcv' : ConstantsVanish (k + 1) (coeffs y) := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact hcv i hi
        · have hik : i = kk := Fin.ext hi
          rw [hik]
          show (y kk).coeff [] = 0
          rw [ha_def]
          exact ha0
      obtain ⟨dd, hdd1, hdd2, hdd3, hdd4⟩ := ih (k + 1) (by omega) y hy hcv'
      exact ⟨dd, hdd1, fun j hj => hdd2 j (by omega), hdd3, hdd4⟩

theorem exists_integral_factorization (hsph : IsSphericallyComplete v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hneg : ∃ t : K, v t < 0) (hP : ∀ u, P *ᵥ u = 0 → u = 0)
    {n : ℕ} (hI : InterpolationBetween Γ (Finset (List X × Fin m)) (Option (Fin n × List X)))
    (h : Fin n → Fin r → Series K X) (hh : ∀ k, h k ∈ integralPreimage v P) :
    ∃ (G : Mat (Series K X) r r) (D : Fin n → Fin r → Series K X),
      (∀ j, (fun i => G i j) ∈ integralPreimage v P) ∧ (∀ k, h k = G *ᵥ D k) ∧
      (∀ k j, IsIntegral v (D k j)) ∧
      ∀ g : Fin r → Series K X, G *ᵥ g = 0 → (∀ j, (∀ k, D k j = 0) → g j = 0) → g = 0 := by
  classical
  obtain ⟨F₀, d₀, hd₀, hF₀⟩ := exists_const_bound (v := v) P hP
  have hσ : ∀ j : Fin r, ∃ σ : Fin r → Series K X, ConstantsVanish j (coeffs σ) ∧
      ((∃ g ∈ leadingIdeal v P j, g ≠ 0) → (σ j).coeff [] = 1) ∧
      (¬ (∃ g ∈ leadingIdeal v P j, g ≠ 0) → σ = 0) ∧
      ∀ a ∈ leadingIdeal v P j, (fun i => σ i * C a) ∈ integralPreimage v P := by
    intro j
    by_cases hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0
    · obtain ⟨σ, h1, h2, h3⟩ := exists_lift P hsph hneg hd₀ hF₀ j hj
      exact ⟨σ, h1, fun _ => h2, fun h => absurd hj h, h3⟩
    · refine ⟨0, fun _ _ => rfl, fun h => absurd h hj, fun _ => rfl, fun a _ => ?_⟩
      have e : (fun i => (0 : Fin r → Series K X) i * C a) = 0 := by
        funext i
        exact zero_mul _
      rw [e]
      exact zero_mem_integralPreimage P
  choose σ hσ0 hσ1 hσz hσN using hσ
  let S : Mat (Series K X) r r := Matrix.of fun i j => σ j i
  have hstep : ∀ y ∈ integralPreimage v P, ∃ dd : Fin r → K,
      (∀ j, dd j ∈ leadingIdeal v P j) ∧ coeffVec y [] = coeffMatrix S [] *ᵥ dd ∧
      ∀ x, (fun i => rightQuotient x ((y - S *ᵥ fun j => C (dd j)) i)) ∈ integralPreimage v P := by
    intro y hy
    obtain ⟨dd, hdd1, -, hdd3, hdd4⟩ := exists_elimination P σ hσ0 hσ1 hσN r 0 (by omega) y hy
      (fun _ h => absurd h (Nat.not_lt_zero _))
    refine ⟨dd, hdd1, ?_, fun x => rightQuotient_mem hdd3 hdd4 x⟩
    rw [coeffVec_sub, coeffVec_mulVec_C, sub_eq_zero] at hdd4
    exact hdd4
  have hfk : ∀ k, ∃ f : Fin r → Series K X, h k = S *ᵥ f ∧
      ∀ w, ∀ j, coeffVec f w j ∈ leadingIdeal v P j := fun k =>
    exists_eq_mulVec_of_forall _ S (fun dd => ∀ j, dd j ∈ leadingIdeal v P j) hstep (hh k)
  choose fk hfk1 hfk2 using hfk
  have hzero : ∀ j, ¬ (∃ g ∈ leadingIdeal v P j, g ≠ 0) → ∀ k, fk k j = 0 := by
    intro j hj k
    ext w
    rw [coeff_zero]
    by_contra hne
    exact hj ⟨_, hfk2 k w j, hne⟩
  have ha : ∀ j : Fin r, ∃ a : K, a ≠ 0 ∧ ((∃ g ∈ leadingIdeal v P j, g ≠ 0) →
      a ∈ leadingIdeal v P j) ∧ ∀ k w, v a ≤ v ((fk k j).coeff w) := by
    intro j
    by_cases hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0
    · obtain ⟨a, haI, ha0, hdiv⟩ := exists_common_divisor P hsph hsurj hneg hd₀ hF₀ hI j hj
        (fun t : Fin n × List X => (fk t.1 j).coeff t.2) (fun t => hfk2 t.1 t.2 j)
      exact ⟨a, ha0, fun _ => haI, fun k w => hdiv (k, w)⟩
    · refine ⟨1, one_ne_zero, fun h => absurd h hj, fun k w => ?_⟩
      rw [hzero j hj k, coeff_zero, v.map_zero]
      exact le_top
  choose a ha0 haI hadiv using ha
  let G : Mat (Series K X) r r := Matrix.of fun i j => σ j i * C (a j)
  let D : Fin n → Fin r → Series K X := fun k j => fk k j * C (a j)⁻¹
  refine ⟨G, D, fun j => ?_, fun k => ?_, fun k j w => ?_, fun g hg hsupp => ?_⟩
  · by_cases hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0
    · exact hσN j (a j) (haI j hj)
    · have e : (fun i => G i j) = 0 := by
        funext i
        simp [G, hσz j hj]
      rw [e]
      exact zero_mem_integralPreimage P
  · rw [hfk1 k]
    funext i
    simp only [Matrix.mulVec, dotProduct, G, D, S, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, C_mul_mul_C_inv (ha0 j)]
  · show (fk k j * C (a j)⁻¹).coeff w ∈ integer v
    rw [coeff_mul_C]
    by_cases hc : (fk k j).coeff w = 0
    · rw [hc, zero_mul]
      exact (integer v).zero_mem
    · exact (mul_inv_mem_integer_iff (ha0 j)).mpr (hadiv j k w)
  · have hgz : ∀ j, ¬ (∃ g ∈ leadingIdeal v P j, g ≠ 0) → g j = 0 := by
      intro j hj
      refine hsupp j fun k => ?_
      simp [D, hzero j hj k]
    let S' : Mat (Series K X) r r := Matrix.of fun i j =>
      if ∃ g ∈ leadingIdeal v P j, g ≠ 0 then σ j i else if i = j then 1 else 0
    let g' : Fin r → Series K X := fun j => C (a j) * g j
    have hS'G : S' *ᵥ g' = G *ᵥ g := by
      funext i
      simp only [Matrix.mulVec, dotProduct, S', G, g', Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0
      · rw [ite_eq_left hj, mul_assoc]
      · rw [ite_eq_right hj]
        simp [hgz j hj]
    have hS' : S' *ᵥ g' = 0 := by rw [hS'G, hg]
    have hdiag : ∀ i, coeffMatrix S' [] i i = 1 := by
      intro i
      simp only [coeffMatrix, S', Matrix.of_apply]
      by_cases hi : ∃ g ∈ leadingIdeal v P i, g ≠ 0
      · rw [ite_eq_left hi]
        exact hσ1 i hi
      · rw [ite_eq_right hi]
        simp [coeff_one]
    have htri : (coeffMatrix S' []).IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp only [coeffMatrix, S', Matrix.of_apply]
      by_cases hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0
      · rw [ite_eq_left hj]
        exact hσ0 j i hij'
      · rw [ite_eq_right hj, ite_eq_right (ne_of_lt hij'), coeff_zero]
    have hdet : (coeffMatrix S' []).det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular _ htri]
      simp [hdiag]
    have hg' : g' = 0 := Series.eq_zero_of_mulVec_eq_zero S'
      (fun dd hdd => Matrix.eq_zero_of_mulVec_eq_zero hdet hdd) hS'
    funext j
    have := congrFun hg' j
    simp only [g', Pi.zero_apply] at this
    rw [Pi.zero_apply, ← C_inv_mul_C_mul (ha0 j) (g j), this, mul_zero]

end Series

end B0176
