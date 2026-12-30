module

public import B0192.Coproduct.NormalForm

@[expose] public section

noncomputable section

namespace B0192

universe u

open Finsupp

variable {E D : Type u} [Ring E] [Ring D]

inductive HNNRel (f₁ f₂ : E →+* D) : FreeAlgebra ℤ (D ⊕ Bool) → FreeAlgebra ℤ (D ⊕ Bool) → Prop
  | zero : HNNRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl 0)) 0
  | one : HNNRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl 1)) 1
  | add (a b : D) : HNNRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl (a + b)))
      (FreeAlgebra.ι ℤ (.inl a) + FreeAlgebra.ι ℤ (.inl b))
  | mul (a b : D) : HNNRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl (a * b)))
      (FreeAlgebra.ι ℤ (.inl a) * FreeAlgebra.ι ℤ (.inl b))
  | mul_inv : HNNRel f₁ f₂ (FreeAlgebra.ι ℤ (.inr true) * FreeAlgebra.ι ℤ (.inr false)) 1
  | inv_mul : HNNRel f₁ f₂ (FreeAlgebra.ι ℤ (.inr false) * FreeAlgebra.ι ℤ (.inr true)) 1
  | conj (e : E) : HNNRel f₁ f₂ (FreeAlgebra.ι ℤ (.inr true) * FreeAlgebra.ι ℤ (.inl (f₁ e)))
      (FreeAlgebra.ι ℤ (.inl (f₂ e)) * FreeAlgebra.ι ℤ (.inr true))

def RingHNNExtension (f₁ f₂ : E →+* D) : Type u :=
  RingQuot (HNNRel f₁ f₂)

instance (f₁ f₂ : E →+* D) : Ring (RingHNNExtension f₁ f₂) :=
  inferInstanceAs (Ring (RingQuot (HNNRel f₁ f₂)))

namespace RingHNNExtension

variable (f₁ f₂ : E →+* D)

def of : D →+* RingHNNExtension f₁ f₂ where
  toFun a := RingQuot.mkRingHom (HNNRel f₁ f₂) (FreeAlgebra.ι ℤ (.inl a))
  map_zero' := (RingQuot.mkRingHom_rel HNNRel.zero).trans (map_zero _)
  map_one' := (RingQuot.mkRingHom_rel HNNRel.one).trans (map_one _)
  map_add' a b := (RingQuot.mkRingHom_rel (HNNRel.add a b)).trans (map_add _ _ _)
  map_mul' a b := (RingQuot.mkRingHom_rel (HNNRel.mul a b)).trans (map_mul _ _ _)

def t : RingHNNExtension f₁ f₂ := RingQuot.mkRingHom (HNNRel f₁ f₂) (FreeAlgebra.ι ℤ (.inr true))

def tInv : RingHNNExtension f₁ f₂ :=
  RingQuot.mkRingHom (HNNRel f₁ f₂) (FreeAlgebra.ι ℤ (.inr false))

theorem t_mul_tInv : t f₁ f₂ * tInv f₁ f₂ = 1 :=
  (map_mul (RingQuot.mkRingHom (HNNRel f₁ f₂)) _ _).symm.trans
    ((RingQuot.mkRingHom_rel HNNRel.mul_inv).trans (map_one _))

theorem tInv_mul_t : tInv f₁ f₂ * t f₁ f₂ = 1 :=
  (map_mul (RingQuot.mkRingHom (HNNRel f₁ f₂)) _ _).symm.trans
    ((RingQuot.mkRingHom_rel HNNRel.inv_mul).trans (map_one _))

theorem t_mul_of (e : E) : t f₁ f₂ * of f₁ f₂ (f₁ e) = of f₁ f₂ (f₂ e) * t f₁ f₂ := by
  show RingQuot.mkRingHom (HNNRel f₁ f₂) _ * RingQuot.mkRingHom (HNNRel f₁ f₂) _ =
    RingQuot.mkRingHom (HNNRel f₁ f₂) _ * RingQuot.mkRingHom (HNNRel f₁ f₂) _
  rw [← map_mul, ← map_mul]
  exact RingQuot.mkRingHom_rel (HNNRel.conj e)

theorem tInv_mul_of (e : E) : tInv f₁ f₂ * of f₁ f₂ (f₂ e) = of f₁ f₂ (f₁ e) * tInv f₁ f₂ := by
  calc tInv f₁ f₂ * of f₁ f₂ (f₂ e)
      = tInv f₁ f₂ * (of f₁ f₂ (f₂ e) * t f₁ f₂) * tInv f₁ f₂ := by
        rw [mul_assoc (tInv f₁ f₂), mul_assoc, t_mul_tInv, mul_one]
    _ = tInv f₁ f₂ * t f₁ f₂ * of f₁ f₂ (f₁ e) * tInv f₁ f₂ := by
        rw [← t_mul_of]
        simp only [mul_assoc]
    _ = of f₁ f₂ (f₁ e) * tInv f₁ f₂ := by rw [tInv_mul_t, one_mul]

variable {f₁ f₂}

def lift {S : Type*} [Ring S] (g : D →+* S) (a b : S) (hab : a * b = 1) (hba : b * a = 1)
    (h : ∀ e, a * g (f₁ e) = g (f₂ e) * a) : RingHNNExtension f₁ f₂ →+* S :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ (Sum.elim g fun x : Bool => cond x a b)).toRingHom, by
    intro x y r
    cases r <;> simp [hab, hba, h]⟩

section Lift

variable {S : Type*} [Ring S] (g : D →+* S) (a b : S) (hab : a * b = 1) (hba : b * a = 1)
  (h : ∀ e, a * g (f₁ e) = g (f₂ e) * a)

@[simp]
theorem lift_of (d : D) : lift g a b hab hba h (of f₁ f₂ d) = g d := by
  show RingQuot.lift _ (RingQuot.mkRingHom (HNNRel f₁ f₂) (FreeAlgebra.ι ℤ (.inl d))) = _
  rw [RingQuot.lift_mkRingHom_apply]
  simp

@[simp]
theorem lift_t : lift g a b hab hba h (t f₁ f₂) = a := by
  show RingQuot.lift _ (RingQuot.mkRingHom (HNNRel f₁ f₂) (FreeAlgebra.ι ℤ (.inr true))) = _
  rw [RingQuot.lift_mkRingHom_apply]
  simp

@[simp]
theorem lift_tInv : lift g a b hab hba h (tInv f₁ f₂) = b := by
  show RingQuot.lift _ (RingQuot.mkRingHom (HNNRel f₁ f₂) (FreeAlgebra.ι ℤ (.inr false))) = _
  rw [RingQuot.lift_mkRingHom_apply]
  simp

end Lift

theorem induction {motive : RingHNNExtension f₁ f₂ → Prop}
    (of : ∀ a, motive (of f₁ f₂ a)) (t : motive (t f₁ f₂)) (tInv : motive (tInv f₁ f₂))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) (x : RingHNNExtension f₁ f₂) :
    motive x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkRingHom_surjective (HNNRel f₁ f₂) x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    have h : RingQuot.mkRingHom (HNNRel f₁ f₂)
        (algebraMap ℤ (FreeAlgebra ℤ (D ⊕ Bool)) r) = RingHNNExtension.of f₁ f₂ (r : D) := by
      simp only [eq_intCast, map_intCast]
      rfl
    rw [h]
    exact of _
  | grade1 a =>
    rcases a with a | (_ | _)
    · exact of a
    · exact tInv
    · exact t
  | mul a b ha hb =>
    rw [map_mul]
    exact mul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb

end RingHNNExtension

namespace HNNWord

variable {B₁ B₂ : Type u}

def Allowed : Option B₁ ⊕ Option B₂ → Option B₁ ⊕ Option B₂ → Prop
  | a, .inl _ => a ≠ .inr Option.none
  | a, .inr _ => a ≠ .inl Option.none

def IsReduced : List (Option B₁ ⊕ Option B₂) → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => Allowed a b ∧ IsReduced (b :: l)

theorem IsReduced.tail {a : Option B₁ ⊕ Option B₂} {l : List (Option B₁ ⊕ Option B₂)}
    (h : IsReduced (a :: l)) : IsReduced l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

def mulLeft :
    List (Option B₁ ⊕ Option B₂) × Option B₁ → List (Option B₁ ⊕ Option B₂) × Option B₂
  | ([], o) => ([.inl o], Option.none)
  | (.inl x :: l, o) => (.inl o :: .inl x :: l, Option.none)
  | (.inr x :: l, Option.none) => (l, x)
  | (.inr x :: l, Option.some y) => (.inl (Option.some y) :: .inr x :: l, Option.none)

def mulRight :
    List (Option B₁ ⊕ Option B₂) × Option B₂ → List (Option B₁ ⊕ Option B₂) × Option B₁
  | ([], o) => ([.inr o], Option.none)
  | (.inr x :: l, o) => (.inr o :: .inr x :: l, Option.none)
  | (.inl x :: l, Option.none) => (l, x)
  | (.inl x :: l, Option.some y) => (.inr (Option.some y) :: .inl x :: l, Option.none)

theorem isReduced_mulLeft {l : List (Option B₁ ⊕ Option B₂)} (o : Option B₁)
    (h : IsReduced l) : IsReduced (mulLeft (l, o)).1 := by
  rcases l with _ | ⟨x | x, l⟩
  · trivial
  · exact ⟨Sum.inl_ne_inr, h⟩
  · rcases o with _ | y
    · exact h.tail
    · exact ⟨by simp [Allowed], h⟩

theorem isReduced_mulRight {l : List (Option B₁ ⊕ Option B₂)} (o : Option B₂)
    (h : IsReduced l) : IsReduced (mulRight (l, o)).1 := by
  rcases l with _ | ⟨x | x, l⟩
  · trivial
  · rcases o with _ | y
    · exact h.tail
    · exact ⟨by simp [Allowed], h⟩
  · exact ⟨Sum.inr_ne_inl, h⟩

theorem mulRight_mulLeft {l : List (Option B₁ ⊕ Option B₂)} (o : Option B₁)
    (h : IsReduced l) : mulRight (mulLeft (l, o)) = (l, o) := by
  rcases l with _ | ⟨x | x, l⟩
  · rfl
  · rfl
  · rcases o with _ | y
    · rcases x with _ | x
      · rcases l with _ | ⟨z | z, l⟩
        · rfl
        · exact absurd rfl h.1
        · rfl
      · rcases l with _ | ⟨z | z, l⟩ <;> rfl
    · rfl

theorem mulLeft_mulRight {l : List (Option B₁ ⊕ Option B₂)} (o : Option B₂)
    (h : IsReduced l) : mulLeft (mulRight (l, o)) = (l, o) := by
  rcases l with _ | ⟨x | x, l⟩
  · rfl
  · rcases o with _ | y
    · rcases x with _ | x
      · rcases l with _ | ⟨z | z, l⟩
        · rfl
        · rfl
        · exact absurd rfl h.1
      · rcases l with _ | ⟨z | z, l⟩ <;> rfl
    · rfl
  · rfl

theorem mulLeft_eq {l : List (Option B₁ ⊕ Option B₂)} {o : Option B₁}
    (h : IsReduced (.inl o :: l)) : mulLeft (l, o) = (.inl o :: l, Option.none) := by
  rcases l with _ | ⟨x | x, l⟩
  · rfl
  · rfl
  · rcases o with _ | y
    · exact absurd rfl h.1
    · rfl

theorem mulRight_eq {l : List (Option B₁ ⊕ Option B₂)} {o : Option B₂}
    (h : IsReduced (.inr o :: l)) : mulRight (l, o) = (.inr o :: l, Option.none) := by
  rcases l with _ | ⟨x | x, l⟩
  · rfl
  · rcases o with _ | y
    · exact absurd rfl h.1
    · rfl
  · rfl

variable (B₁ B₂) in
abbrev Reduced : Type u := {l : List (Option B₁ ⊕ Option B₂) // IsReduced l}

def letterEquiv : Reduced B₁ B₂ × Option B₁ ≃ Reduced B₁ B₂ × Option B₂ where
  toFun p := (⟨(mulLeft (p.1.1, p.2)).1, isReduced_mulLeft p.2 p.1.2⟩, (mulLeft (p.1.1, p.2)).2)
  invFun q :=
    (⟨(mulRight (q.1.1, q.2)).1, isReduced_mulRight q.2 q.1.2⟩, (mulRight (q.1.1, q.2)).2)
  left_inv p := by
    have := mulRight_mulLeft p.2 p.1.2
    exact Prod.ext (Subtype.ext (congrArg (fun r => r.1) this)) (congrArg (fun r => r.2) this)
  right_inv q := by
    have := mulLeft_mulRight q.2 q.1.2
    exact Prod.ext (Subtype.ext (congrArg (fun r => r.1) this)) (congrArg (fun r => r.2) this)

end HNNWord

namespace RingHNNExtension

open HNNWord

variable {f₁ f₂ : E →+* D} (β₁ : LeftBasis f₁) (β₂ : LeftBasis f₂)

def wordProd : List (Option β₁.B ⊕ Option β₂.B) → RingHNNExtension f₁ f₂
  | [] => 1
  | .inl o :: l => t f₁ f₂ * of f₁ f₂ (β₁.vec o) * wordProd l
  | .inr o :: l => tInv f₁ f₂ * of f₁ f₂ (β₂.vec o) * wordProd l

theorem t_mul_wordProd (l : List (Option β₁.B ⊕ Option β₂.B)) (o : Option β₁.B) :
    t f₁ f₂ * of f₁ f₂ (β₁.vec o) * wordProd β₁ β₂ l =
      of f₁ f₂ (β₂.vec (mulLeft (l, o)).2) * wordProd β₁ β₂ (mulLeft (l, o)).1 := by
  rcases l with _ | ⟨x | x, l⟩
  · simp [mulLeft, wordProd, LeftBasis.vec_none]
  · simp [mulLeft, wordProd, LeftBasis.vec_none]
  · rcases o with _ | y
    · simp only [mulLeft, wordProd, LeftBasis.vec_none, map_one, mul_one]
      rw [← mul_assoc, ← mul_assoc, t_mul_tInv, one_mul]
    · simp [mulLeft, wordProd, LeftBasis.vec_none]

theorem tInv_mul_wordProd (l : List (Option β₁.B ⊕ Option β₂.B)) (o : Option β₂.B) :
    tInv f₁ f₂ * of f₁ f₂ (β₂.vec o) * wordProd β₁ β₂ l =
      of f₁ f₂ (β₁.vec (mulRight (l, o)).2) * wordProd β₁ β₂ (mulRight (l, o)).1 := by
  rcases l with _ | ⟨x | x, l⟩
  · simp [mulRight, wordProd, LeftBasis.vec_none]
  · rcases o with _ | y
    · simp only [mulRight, wordProd, LeftBasis.vec_none, map_one, mul_one]
      rw [← mul_assoc, ← mul_assoc, tInv_mul_t, one_mul]
    · simp [mulRight, wordProd, LeftBasis.vec_none]
  · simp [mulRight, wordProd, LeftBasis.vec_none]

section Coordinates

variable {f : E →+* D} (β : LeftBasis f) (W : Type u)

def coordEquiv : (W →₀ D) ≃+ (W × Option β.B →₀ E) :=
  (Finsupp.mapRange.addEquiv β.repr).trans Finsupp.curryAddEquiv.symm

variable {W}

theorem coordEquiv_symm_single (w : W) (o : Option β.B) (e : E) :
    (coordEquiv β W).symm (single (w, o) e) = single w (f e * β.vec o) := by
  rw [AddEquiv.symm_apply_eq, coordEquiv, AddEquiv.trans_apply, AddEquiv.eq_symm_apply]
  simp [curry_single, ← LeftBasis.repr_symm_single]

theorem coordEquiv_symm_smul (e : E) (u : W × Option β.B →₀ E) :
    (coordEquiv β W).symm (e • u) = mapRange (f e * ·) (mul_zero _) ((coordEquiv β W).symm u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [smul_add, map_add, map_add, hu, hu', Finsupp.mapRange_add (fun x y => mul_add _ x y)]
  | single p e' =>
    rw [smul_single, smul_eq_mul, coordEquiv_symm_single, coordEquiv_symm_single, mapRange_single,
      map_mul, mul_assoc]

end Coordinates

def leftMul (W : Type u) : D →+* Module.End ℤ (W →₀ D) where
  toFun d := (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft d)).toIntLinearMap
  map_one' := by
    refine LinearMap.ext fun v => ?_
    ext w
    simp
  map_mul' d d' := by
    refine LinearMap.ext fun v => ?_
    ext w
    simp [mul_assoc]
  map_zero' := by
    refine LinearMap.ext fun v => ?_
    ext w
    simp
  map_add' d d' := by
    refine LinearMap.ext fun v => ?_
    ext w
    simp [add_mul]

theorem leftMul_apply (W : Type u) (d : D) (v : W →₀ D) :
    (leftMul W d : Module.End ℤ (W →₀ D)) v = mapRange (d * ·) (mul_zero d) v :=
  rfl

def shift : (Reduced β₁.B β₂.B →₀ D) ≃+ (Reduced β₁.B β₂.B →₀ D) :=
  (coordEquiv β₁ _).trans ((Finsupp.domCongr letterEquiv).trans (coordEquiv β₂ _).symm)

theorem shift_coordEquiv_symm (p : Reduced β₁.B β₂.B × Option β₁.B) (e : E) :
    shift β₁ β₂ ((coordEquiv β₁ _).symm (single p e)) =
      (coordEquiv β₂ _).symm (single (letterEquiv p) e) := by
  simp [shift]

theorem shift_mapRange (e : E) (v : Reduced β₁.B β₂.B →₀ D) :
    shift β₁ β₂ (mapRange (f₁ e * ·) (mul_zero _) v) =
      mapRange (f₂ e * ·) (mul_zero _) (shift β₁ β₂ v) := by
  obtain ⟨u, rfl⟩ := (coordEquiv β₁ (Reduced β₁.B β₂.B)).symm.surjective v
  rw [← coordEquiv_symm_smul]
  simp only [shift, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rw [← coordEquiv_symm_smul]
  congr 1
  ext q
  simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

def representation :
    RingHNNExtension f₁ f₂ →+* Module.End ℤ (Reduced β₁.B β₂.B →₀ D) :=
  lift (S := Module.End ℤ (Reduced β₁.B β₂.B →₀ D)) (leftMul _)
    (shift β₁ β₂).toAddMonoidHom.toIntLinearMap (shift β₁ β₂).symm.toAddMonoidHom.toIntLinearMap
    (LinearMap.ext fun v => (shift β₁ β₂).apply_symm_apply v)
    (LinearMap.ext fun v => (shift β₁ β₂).symm_apply_apply v)
    fun e => LinearMap.ext fun v => shift_mapRange β₁ β₂ e v

def normalSum (v : Reduced β₁.B β₂.B →₀ D) : RingHNNExtension f₁ f₂ :=
  v.sum fun w d => of f₁ f₂ d * wordProd β₁ β₂ w.1

theorem normalSum_add (v v' : Reduced β₁.B β₂.B →₀ D) :
    normalSum β₁ β₂ (v + v') = normalSum β₁ β₂ v + normalSum β₁ β₂ v' :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])

theorem normalSum_single (w : Reduced β₁.B β₂.B) (d : D) :
    normalSum β₁ β₂ (single w d) = of f₁ f₂ d * wordProd β₁ β₂ w.1 :=
  Finsupp.sum_single_index (by simp)

theorem normalSum_mapRange (d : D) (v : Reduced β₁.B β₂.B →₀ D) :
    normalSum β₁ β₂ (mapRange (d * ·) (mul_zero d) v) = of f₁ f₂ d * normalSum β₁ β₂ v := by
  rw [normalSum, Finsupp.sum_mapRange_index (fun s => by simp), normalSum]
  simp only [Finsupp.sum, Finset.mul_sum, map_mul, mul_assoc]

theorem normalSum_shift (v : Reduced β₁.B β₂.B →₀ D) :
    normalSum β₁ β₂ (shift β₁ β₂ v) = t f₁ f₂ * normalSum β₁ β₂ v := by
  obtain ⟨u, rfl⟩ := (coordEquiv β₁ (Reduced β₁.B β₂.B)).symm.surjective v
  induction u using Finsupp.induction_linear with
  | zero => simp [normalSum]
  | add u u' hu hu' => rw [map_add, map_add, normalSum_add, normalSum_add, hu, hu', mul_add]
  | single p e =>
    rw [shift_coordEquiv_symm, coordEquiv_symm_single, coordEquiv_symm_single, normalSum_single,
      normalSum_single, map_mul, map_mul]
    have key := t_mul_wordProd β₁ β₂ p.1.1 p.2
    calc of f₁ f₂ (f₂ e) * of f₁ f₂ (β₂.vec (letterEquiv p).2) * wordProd β₁ β₂ (letterEquiv p).1.1
        = of f₁ f₂ (f₂ e) * (of f₁ f₂ (β₂.vec (mulLeft (p.1.1, p.2)).2) *
            wordProd β₁ β₂ (mulLeft (p.1.1, p.2)).1) := mul_assoc _ _ _
      _ = of f₁ f₂ (f₂ e) * (t f₁ f₂ * of f₁ f₂ (β₁.vec p.2) * wordProd β₁ β₂ p.1.1) := by
          rw [key]
      _ = t f₁ f₂ * (of f₁ f₂ (f₁ e) * of f₁ f₂ (β₁.vec p.2) * wordProd β₁ β₂ p.1.1) := by
          simp only [← mul_assoc, t_mul_of]

theorem normalSum_shift_symm (v : Reduced β₁.B β₂.B →₀ D) :
    normalSum β₁ β₂ ((shift β₁ β₂).symm v) = tInv f₁ f₂ * normalSum β₁ β₂ v := by
  obtain ⟨u, rfl⟩ := (coordEquiv β₂ (Reduced β₁.B β₂.B)).symm.surjective v
  induction u using Finsupp.induction_linear with
  | zero => simp [normalSum]
  | add u u' hu hu' => rw [map_add, map_add, normalSum_add, normalSum_add, hu, hu', mul_add]
  | single q e =>
    obtain ⟨p, rfl⟩ := letterEquiv.surjective q
    have hq : (shift β₁ β₂).symm ((coordEquiv β₂ _).symm (single (letterEquiv p) e)) =
        (coordEquiv β₁ _).symm (single p e) := by
      rw [← shift_coordEquiv_symm, AddEquiv.symm_apply_apply]
    rw [hq, coordEquiv_symm_single,
      coordEquiv_symm_single, normalSum_single, normalSum_single, map_mul, map_mul]
    have key := tInv_mul_wordProd β₁ β₂ (letterEquiv p).1.1 (letterEquiv p).2
    have hp : mulRight ((letterEquiv p).1.1, (letterEquiv p).2) = (p.1.1, p.2) :=
      mulRight_mulLeft p.2 p.1.2
    rw [hp] at key
    calc of f₁ f₂ (f₁ e) * of f₁ f₂ (β₁.vec p.2) * wordProd β₁ β₂ p.1.1
        = of f₁ f₂ (f₁ e) * (tInv f₁ f₂ * of f₁ f₂ (β₂.vec (letterEquiv p).2) *
            wordProd β₁ β₂ (letterEquiv p).1.1) := by
          rw [key, mul_assoc]
      _ = tInv f₁ f₂ * (of f₁ f₂ (f₂ e) * of f₁ f₂ (β₂.vec (letterEquiv p).2) *
            wordProd β₁ β₂ (letterEquiv p).1.1) := by
          simp only [← mul_assoc, tInv_mul_of]

theorem normalSum_representation (x : RingHNNExtension f₁ f₂) (v : Reduced β₁.B β₂.B →₀ D) :
    normalSum β₁ β₂ (representation β₁ β₂ x v) = x * normalSum β₁ β₂ v := by
  induction x using RingHNNExtension.induction generalizing v with
  | of a =>
    rw [representation, lift_of, leftMul_apply, normalSum_mapRange]
  | t =>
    rw [representation, lift_t]
    exact normalSum_shift β₁ β₂ v
  | tInv =>
    rw [representation, lift_tInv]
    exact normalSum_shift_symm β₁ β₂ v
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, normalSum_add, hx, hy, add_mul]
  | mul x y hx hy =>
    rw [map_mul, mul_apply_eq_comp, hx, hy, mul_assoc]

def base : Reduced β₁.B β₂.B := ⟨[], trivial⟩

theorem normalSum_base : normalSum β₁ β₂ (single (base β₁ β₂) (1 : D)) = 1 := by
  rw [normalSum_single, map_one, one_mul]
  rfl

theorem representation_wordProd :
    ∀ (l : List (Option β₁.B ⊕ Option β₂.B)) (h : IsReduced l),
      representation β₁ β₂ (wordProd β₁ β₂ l) (single (base β₁ β₂) (1 : D)) = single ⟨l, h⟩ 1
  | [], _ => by
    show representation β₁ β₂ 1 _ = _
    rw [map_one]
    rfl
  | .inl o :: l, h => by
    show representation β₁ β₂ (t f₁ f₂ * of f₁ f₂ (β₁.vec o) * wordProd β₁ β₂ l) _ = _
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      representation_wordProd l h.tail, representation, lift_t, lift_of, leftMul_apply,
      mapRange_single, mul_one]
    have h1 : (single ⟨l, h.tail⟩ (β₁.vec o) : Reduced β₁.B β₂.B →₀ D) =
        (coordEquiv β₁ _).symm (single (⟨l, h.tail⟩, o) 1) := by
      rw [coordEquiv_symm_single, map_one, one_mul]
    show shift β₁ β₂ _ = _
    rw [h1, shift_coordEquiv_symm, coordEquiv_symm_single, map_one, one_mul]
    have h2 : letterEquiv (⟨l, h.tail⟩, o) = (⟨.inl o :: l, h⟩, Option.none) := by
      exact Prod.ext (Subtype.ext (congrArg (fun r => r.1) (mulLeft_eq h)))
        (congrArg (fun r => r.2) (mulLeft_eq h))
    rw [h2, LeftBasis.vec_none]
  | .inr o :: l, h => by
    show representation β₁ β₂ (tInv f₁ f₂ * of f₁ f₂ (β₂.vec o) * wordProd β₁ β₂ l) _ = _
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      representation_wordProd l h.tail, representation, lift_tInv, lift_of, leftMul_apply,
      mapRange_single, mul_one]
    have h1 : (single ⟨l, h.tail⟩ (β₂.vec o) : Reduced β₁.B β₂.B →₀ D) =
        (coordEquiv β₂ _).symm (single (⟨l, h.tail⟩, o) 1) := by
      rw [coordEquiv_symm_single, map_one, one_mul]
    have h2 : letterEquiv.symm (⟨l, h.tail⟩, o) = (⟨.inr o :: l, h⟩, Option.none) := by
      exact Prod.ext (Subtype.ext (congrArg (fun r => r.1) (mulRight_eq h)))
        (congrArg (fun r => r.2) (mulRight_eq h))
    have h3 : (single ⟨.inr o :: l, h⟩ 1 : Reduced β₁.B β₂.B →₀ D) =
        (coordEquiv β₁ _).symm (single (letterEquiv.symm (⟨l, h.tail⟩, o)) 1) := by
      rw [h2, coordEquiv_symm_single, map_one, one_mul, LeftBasis.vec_none]
    show (shift β₁ β₂).symm _ = _
    rw [h1, h3, AddEquiv.symm_apply_eq, shift_coordEquiv_symm, Equiv.apply_symm_apply]

theorem representation_normalSum (v : Reduced β₁.B β₂.B →₀ D) :
    representation β₁ β₂ (normalSum β₁ β₂ v) (single (base β₁ β₂) (1 : D)) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [normalSum]
  | add v v' hv hv' => rw [normalSum_add, map_add, LinearMap.add_apply, hv, hv']
  | single w d =>
    rw [normalSum_single, map_mul, mul_apply_eq_comp, representation_wordProd β₁ β₂ w.1 w.2,
      representation, lift_of, leftMul_apply, mapRange_single, mul_one]

theorem normalSum_bijective : Function.Bijective (normalSum β₁ β₂) := by
  refine ⟨fun v v' h => ?_, fun x => ⟨representation β₁ β₂ x (single (base β₁ β₂) 1), ?_⟩⟩
  · rw [← representation_normalSum β₁ β₂ v, h, representation_normalSum]
  · rw [normalSum_representation, normalSum_base, mul_one]

include β₁ β₂ in
theorem of_injective_of_leftBasis : Function.Injective (of f₁ f₂) := by
  intro a b h
  have key : ∀ c : D, of f₁ f₂ c = normalSum β₁ β₂ (single (base β₁ β₂) c) := fun c => by
    rw [normalSum_single]
    exact (mul_one _).symm
  exact Finsupp.single_injective _ ((normalSum_bijective β₁ β₂).1
    ((key a).symm.trans (h.trans (key b))))

end RingHNNExtension

theorem RingHNNExtension.of_injective {E D : Type u} [DivisionRing E] [Ring D] [Nontrivial D]
    (f₁ f₂ : E →+* D) : Function.Injective (RingHNNExtension.of f₁ f₂) :=
  RingHNNExtension.of_injective_of_leftBasis (nonempty_leftBasis f₁).some
    (nonempty_leftBasis f₂).some

end B0192
