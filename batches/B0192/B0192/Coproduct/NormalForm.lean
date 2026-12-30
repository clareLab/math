module

public import B0192.Coproduct.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

namespace B0192

universe u

open Finsupp

structure LeftBasis {E D : Type u} [Ring E] [Ring D] (f : E →+* D) where
  B : Type u
  repr : D ≃+ (Option B →₀ E)
  repr_mul (e : E) (d : D) : repr (f e * d) = e • repr d
  repr_one : repr 1 = single none 1

namespace LeftBasis

variable {E D : Type u} [Ring E] [Ring D] {f : E →+* D} (β : LeftBasis f)

def vec (o : Option β.B) : D := β.repr.symm (single o 1)

theorem vec_none : β.vec none = 1 := by
  rw [vec, ← β.repr_one, AddEquiv.symm_apply_apply]

theorem repr_symm_single (o : Option β.B) (e : E) : β.repr.symm (single o e) = f e * β.vec o := by
  apply β.repr.injective
  rw [AddEquiv.apply_symm_apply, β.repr_mul, vec, AddEquiv.apply_symm_apply, smul_single,
    smul_eq_mul, mul_one]

end LeftBasis

theorem nonempty_leftBasis {E D : Type u} [DivisionRing E] [Ring D] [Nontrivial D]
    (f : E →+* D) : Nonempty (LeftBasis f) := by
  classical
  let _ : Module E D := Module.compHom D f
  have hs : LinearIndepOn E id ({1} : Set D) :=
    (linearIndepOn_singleton_iff E).2 one_ne_zero
  let a : hs.extend (Set.subset_univ _) :=
    ⟨1, Module.Basis.subset_extend hs (Set.mem_singleton 1)⟩
  let b := (Module.Basis.extend hs).reindex (Equiv.optionSubtypeNe a).symm
  have hb : b none = 1 := by
    simp [b, a]
  refine ⟨⟨{x // x ≠ a}, b.repr.toAddEquiv, fun e d => b.repr.map_smul e d, ?_⟩⟩
  have h1 := b.repr_self none
  rw [hb] at h1
  exact h1

section Action

variable {E D W S : Type u} [Ring E] [Ring D] {f : E →+* D} (β : LeftBasis f)
  (σ : W ≃ S × Option β.B)

namespace LeftBasis

def coordEquiv : (W →₀ E) ≃+ (S →₀ D) :=
  (Finsupp.domCongr σ).trans (Finsupp.curryAddEquiv.trans (Finsupp.mapRange.addEquiv β.repr.symm))

theorem coordEquiv_single (w : W) (e : E) :
    β.coordEquiv σ (single w e) = single (σ w).1 (f e * β.vec (σ w).2) := by
  rw [← β.repr_symm_single]
  simp [coordEquiv, curry_single]

theorem coordEquiv_smul (e : E) (v : W →₀ E) :
    β.coordEquiv σ (e • v) = mapRange (f e * ·) (mul_zero _) (β.coordEquiv σ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' =>
    rw [smul_add, map_add, map_add, hv, hv', Finsupp.mapRange_add (fun x y => mul_add _ x y)]
  | single w e' =>
    rw [smul_single, smul_eq_mul, coordEquiv_single, coordEquiv_single, mapRange_single, map_mul,
      mul_assoc]

def act (d : D) : Module.End ℤ (W →₀ E) :=
  ((β.coordEquiv σ).symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft d)).comp
      (β.coordEquiv σ).toAddMonoidHom)).toIntLinearMap

theorem act_apply (d : D) (v : W →₀ E) :
    β.act σ d v = (β.coordEquiv σ).symm (mapRange (d * ·) (mul_zero d) (β.coordEquiv σ v)) :=
  rfl

def actHom : D →+* Module.End ℤ (W →₀ E) where
  toFun := β.act σ
  map_one' := by
    refine LinearMap.ext fun v => ?_
    show β.act σ 1 v = v
    rw [act_apply]
    have : mapRange (fun x : D => 1 * x) (mul_zero 1) (β.coordEquiv σ v) = β.coordEquiv σ v := by
      ext s
      simp
    rw [this, AddEquiv.symm_apply_apply]
  map_mul' d d' := by
    refine LinearMap.ext fun v => ?_
    show β.act σ (d * d') v = β.act σ d (β.act σ d' v)
    rw [act_apply, act_apply, act_apply, AddEquiv.apply_symm_apply]
    congr 1
    ext s
    simp [mul_assoc]
  map_zero' := by
    refine LinearMap.ext fun v => ?_
    show β.act σ 0 v = 0
    rw [act_apply]
    have : mapRange (fun x : D => 0 * x) (mul_zero 0) (β.coordEquiv σ v) = 0 := by
      ext s
      simp
    rw [this, map_zero]
  map_add' d d' := by
    refine LinearMap.ext fun v => ?_
    show β.act σ (d + d') v = β.act σ d v + β.act σ d' v
    rw [act_apply, act_apply, act_apply, ← map_add]
    congr 1
    ext s
    simp [add_mul]

theorem actHom_apply (d : D) (v : W →₀ E) :
    (β.actHom σ d : Module.End ℤ (W →₀ E)) v = β.act σ d v :=
  rfl

theorem act_scalar (e : E) (v : W →₀ E) : β.act σ (f e) v = e • v := by
  rw [act_apply, ← coordEquiv_smul, AddEquiv.symm_apply_apply]

theorem act_vec_single {w w' : W} {s : S} {o : Option β.B} (hw : σ w = (s, none))
    (hw' : σ w' = (s, o)) : β.act σ (β.vec o) (single w 1) = single w' 1 := by
  rw [act_apply, AddEquiv.symm_apply_eq, coordEquiv_single, coordEquiv_single, hw, hw',
    mapRange_single]
  simp [vec_none]

variable {A : Type u} [Ring A] (g : D →+* A) (Q : S → A)

theorem sum_mapRange_mul (d : D) (u : S →₀ D) :
    (mapRange (d * ·) (mul_zero d) u).sum (fun s x => g x * Q s) =
      g d * u.sum (fun s x => g x * Q s) := by
  rw [Finsupp.sum_mapRange_index (fun s => by simp)]
  simp only [Finsupp.sum, Finset.mul_sum, map_mul, mul_assoc]

theorem sum_eq_sum_coordEquiv (P : W → A) (hP : ∀ w, P w = g (β.vec (σ w).2) * Q (σ w).1)
    (v : W →₀ E) :
    v.sum (fun w e => g (f e) * P w) = (β.coordEquiv σ v).sum (fun s x => g x * Q s) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' =>
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, map_add, add_mul]),
      map_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
      hv, hv']
  | single w e =>
    rw [Finsupp.sum_single_index (by simp), coordEquiv_single,
      Finsupp.sum_single_index (by simp), hP, map_mul, mul_assoc]

theorem sum_act (P : W → A) (hP : ∀ w, P w = g (β.vec (σ w).2) * Q (σ w).1) (d : D)
    (v : W →₀ E) :
    (β.act σ d v).sum (fun w e => g (f e) * P w) = g d * v.sum (fun w e => g (f e) * P w) := by
  rw [sum_eq_sum_coordEquiv β σ g Q P hP, sum_eq_sum_coordEquiv β σ g Q P hP, act_apply,
    AddEquiv.apply_symm_apply, sum_mapRange_mul]

end LeftBasis

end Action

inductive ReducedWord (B₁ B₂ : Type u) : Bool → Type u
  | nil (b : Bool) : ReducedWord B₁ B₂ b
  | consLeft (x : B₁) (w : ReducedWord B₁ B₂ false) : ReducedWord B₁ B₂ true
  | consRight (y : B₂) (w : ReducedWord B₁ B₂ true) : ReducedWord B₁ B₂ false

namespace ReducedWord

variable {B₁ B₂ : Type u}

def splitRight : ReducedWord B₁ B₂ false → ReducedWord B₁ B₂ true × Option B₂
  | .nil _ => (.nil _, Option.none)
  | .consRight y w => (w, Option.some y)

def splitLeft : ReducedWord B₁ B₂ true → ReducedWord B₁ B₂ false × Option B₁
  | .nil _ => (.nil _, Option.none)
  | .consLeft x w => (w, Option.some x)

def rightIndex : ReducedWord B₁ B₂ false × Option B₁ ≃ ReducedWord B₁ B₂ true × Option B₂ where
  toFun p := p.2.elim (splitRight p.1) fun x => (.consLeft x p.1, Option.none)
  invFun q := q.2.elim (splitLeft q.1) fun y => (.consRight y q.1, Option.none)
  left_inv := by
    rintro ⟨w, _ | x⟩
    · cases w <;> rfl
    · rfl
  right_inv := by
    rintro ⟨w, _ | y⟩
    · cases w <;> rfl
    · rfl

def embed : (b : Bool) → ReducedWord B₁ B₂ b → ReducedWord B₁ B₂ false × Option B₁
  | false, s => (s, none)
  | true, s => rightIndex.symm (s, none)

end ReducedWord

namespace AmalgamatedProduct

open ReducedWord

variable {E D₁ D₂ : Type u} [Ring E] [Ring D₁] [Ring D₂] {f₁ : E →+* D₁} {f₂ : E →+* D₂}
  (β₁ : LeftBasis f₁) (β₂ : LeftBasis f₂)

def wordProd : {b : Bool} → ReducedWord β₁.B β₂.B b → AmalgamatedProduct f₁ f₂
  | _, .nil _ => 1
  | _, .consLeft x w => inl f₁ f₂ (β₁.vec (some x)) * wordProd w
  | _, .consRight y w => inr f₁ f₂ (β₂.vec (some y)) * wordProd w

def basisWord (w : ReducedWord β₁.B β₂.B false × Option β₁.B) : AmalgamatedProduct f₁ f₂ :=
  inl f₁ f₂ (β₁.vec w.2) * wordProd β₁ β₂ w.1

theorem basisWord_eq_right (w : ReducedWord β₁.B β₂.B false × Option β₁.B) :
    basisWord β₁ β₂ w =
      inr f₁ f₂ (β₂.vec (rightIndex w).2) * wordProd β₁ β₂ (rightIndex w).1 := by
  obtain ⟨w, _ | x⟩ := w
  · cases w with
    | nil => simp [basisWord, rightIndex, splitRight, wordProd, LeftBasis.vec_none]
    | consRight y w => simp [basisWord, rightIndex, splitRight, wordProd, LeftBasis.vec_none]
  · simp [basisWord, rightIndex, splitRight, wordProd, LeftBasis.vec_none]

def normalSum (v : ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E) : AmalgamatedProduct f₁ f₂ :=
  v.sum fun w e => inl f₁ f₂ (f₁ e) * basisWord β₁ β₂ w

theorem normalSum_add (v v' : ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E) :
    normalSum β₁ β₂ (v + v') = normalSum β₁ β₂ v + normalSum β₁ β₂ v' :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, map_add, add_mul])

theorem normalSum_eq_right (v : ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E) :
    normalSum β₁ β₂ v = v.sum fun w e => inr f₁ f₂ (f₂ e) * basisWord β₁ β₂ w := by
  simp only [normalSum, inl_apply_eq]

def representation :
    AmalgamatedProduct f₁ f₂ →+* Module.End ℤ (ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E) :=
  lift (S := Module.End ℤ (ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E))
    (β₁.actHom (Equiv.refl _)) (β₂.actHom rightIndex) fun e => by
    refine LinearMap.ext fun v => ?_
    rw [LeftBasis.actHom_apply, LeftBasis.actHom_apply, LeftBasis.act_scalar,
      LeftBasis.act_scalar]

theorem normalSum_inl (a : D₁) (v : ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E) :
    normalSum β₁ β₂ (representation β₁ β₂ (inl f₁ f₂ a) v) = inl f₁ f₂ a * normalSum β₁ β₂ v := by
  rw [representation, lift_inl, LeftBasis.actHom_apply]
  exact LeftBasis.sum_act β₁ (Equiv.refl _) (inl f₁ f₂) (wordProd β₁ β₂) (basisWord β₁ β₂)
    (fun _ => rfl) a v

theorem normalSum_inr (a : D₂) (v : ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E) :
    normalSum β₁ β₂ (representation β₁ β₂ (inr f₁ f₂ a) v) = inr f₁ f₂ a * normalSum β₁ β₂ v := by
  rw [representation, lift_inr, LeftBasis.actHom_apply, normalSum_eq_right, normalSum_eq_right]
  exact LeftBasis.sum_act β₂ rightIndex (inr f₁ f₂) (wordProd β₁ β₂) (basisWord β₁ β₂)
    (basisWord_eq_right β₁ β₂) a v

theorem normalSum_representation (x : AmalgamatedProduct f₁ f₂)
    (v : ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E) :
    normalSum β₁ β₂ (representation β₁ β₂ x v) = x * normalSum β₁ β₂ v := by
  induction x using AmalgamatedProduct.induction generalizing v with
  | inl a => exact normalSum_inl β₁ β₂ a v
  | inr a => exact normalSum_inr β₁ β₂ a v
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, normalSum_add, hx, hy, add_mul]
  | mul x y hx hy =>
    rw [map_mul, mul_apply_eq_comp, hx, hy, mul_assoc]

def baseWord : ReducedWord β₁.B β₂.B false × Option β₁.B := (.nil false, none)

theorem normalSum_base : normalSum β₁ β₂ (single (baseWord β₁ β₂) (1 : E)) = 1 := by
  simp [normalSum, basisWord, baseWord, wordProd, LeftBasis.vec_none]

theorem representation_wordProd :
    ∀ {b : Bool} (s : ReducedWord β₁.B β₂.B b),
      representation β₁ β₂ (wordProd β₁ β₂ s) (single (baseWord β₁ β₂) (1 : E)) =
        single (embed b s) 1
  | false, .nil _ => by
    show representation β₁ β₂ 1 _ = _
    rw [map_one]
    rfl
  | true, .nil _ => by
    show representation β₁ β₂ 1 _ = _
    rw [map_one]
    rfl
  | _, .consLeft x w => by
    show representation β₁ β₂ (inl f₁ f₂ (β₁.vec (Option.some x)) * wordProd β₁ β₂ w) _ = _
    rw [map_mul, mul_apply_eq_comp, representation_wordProd w, representation,
      lift_inl, LeftBasis.actHom_apply]
    exact LeftBasis.act_vec_single β₁ (Equiv.refl _) (s := w) rfl rfl
  | _, .consRight y w => by
    show representation β₁ β₂ (inr f₁ f₂ (β₂.vec (Option.some y)) * wordProd β₁ β₂ w) _ = _
    rw [map_mul, mul_apply_eq_comp, representation_wordProd w, representation,
      lift_inr, LeftBasis.actHom_apply]
    exact LeftBasis.act_vec_single β₂ rightIndex (s := w) (Equiv.apply_symm_apply _ _) rfl

theorem representation_basisWord (w : ReducedWord β₁.B β₂.B false × Option β₁.B) :
    representation β₁ β₂ (basisWord β₁ β₂ w) (single (baseWord β₁ β₂) (1 : E)) = single w 1 := by
  rw [basisWord, map_mul, mul_apply_eq_comp, representation_wordProd, representation,
    lift_inl, LeftBasis.actHom_apply]
  exact LeftBasis.act_vec_single β₁ (Equiv.refl _) (s := w.1) rfl rfl

theorem representation_normalSum (v : ReducedWord β₁.B β₂.B false × Option β₁.B →₀ E) :
    representation β₁ β₂ (normalSum β₁ β₂ v) (single (baseWord β₁ β₂) (1 : E)) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [normalSum]
  | add v v' hv hv' => rw [normalSum_add, map_add, LinearMap.add_apply, hv, hv']
  | single w e =>
    rw [normalSum, Finsupp.sum_single_index (by simp), map_mul, mul_apply_eq_comp,
      representation_basisWord, representation, lift_inl, LeftBasis.actHom_apply,
      LeftBasis.act_scalar, smul_single, smul_eq_mul, mul_one]

theorem normalSum_bijective : Function.Bijective (normalSum β₁ β₂) := by
  refine ⟨fun v v' h => ?_, fun x => ⟨representation β₁ β₂ x (single (baseWord β₁ β₂) 1), ?_⟩⟩
  · rw [← representation_normalSum β₁ β₂ v, h, representation_normalSum]
  · rw [normalSum_representation, normalSum_base, mul_one]

theorem bijective_sum_inl_mul :
    Function.Bijective fun u : ReducedWord β₁.B β₂.B false →₀ D₁ =>
      u.sum fun s d => inl f₁ f₂ d * wordProd β₁ β₂ s := by
  have h : (fun u : ReducedWord β₁.B β₂.B false →₀ D₁ =>
      u.sum fun s d => inl f₁ f₂ d * wordProd β₁ β₂ s) =
      normalSum β₁ β₂ ∘ (β₁.coordEquiv (Equiv.refl _)).symm := by
    funext u
    simp only [Function.comp_apply, normalSum]
    rw [LeftBasis.sum_eq_sum_coordEquiv β₁ (Equiv.refl _) (inl f₁ f₂) (wordProd β₁ β₂)
      (basisWord β₁ β₂) (fun _ => rfl), AddEquiv.apply_symm_apply]
  rw [h]
  exact (normalSum_bijective β₁ β₂).comp (AddEquiv.bijective _)

theorem bijective_sum_inr_mul :
    Function.Bijective fun u : ReducedWord β₁.B β₂.B true →₀ D₂ =>
      u.sum fun s d => inr f₁ f₂ d * wordProd β₁ β₂ s := by
  have h : (fun u : ReducedWord β₁.B β₂.B true →₀ D₂ =>
      u.sum fun s d => inr f₁ f₂ d * wordProd β₁ β₂ s) =
      normalSum β₁ β₂ ∘ (β₂.coordEquiv rightIndex).symm := by
    funext u
    simp only [Function.comp_apply]
    rw [normalSum_eq_right, LeftBasis.sum_eq_sum_coordEquiv β₂ rightIndex (inr f₁ f₂)
      (wordProd β₁ β₂) (basisWord β₁ β₂) (basisWord_eq_right β₁ β₂), AddEquiv.apply_symm_apply]
  rw [h]
  exact (normalSum_bijective β₁ β₂).comp (AddEquiv.bijective _)

include β₁ β₂ in
theorem inl_injective_of_leftBasis : Function.Injective (inl f₁ f₂) := by
  intro a b h
  have key : ∀ c : D₁, inl f₁ f₂ c =
      (single (ReducedWord.nil false) c : ReducedWord β₁.B β₂.B false →₀ D₁).sum
        fun s d => inl f₁ f₂ d * wordProd β₁ β₂ s := fun c => by
    rw [Finsupp.sum_single_index (by simp)]
    exact (mul_one _).symm
  have := (bijective_sum_inl_mul β₁ β₂).1 ((key a).symm.trans (h.trans (key b)))
  exact Finsupp.single_injective _ this

include β₁ β₂ in
theorem inr_injective_of_leftBasis : Function.Injective (inr f₁ f₂) := by
  intro a b h
  have key : ∀ c : D₂, inr f₁ f₂ c =
      (single (ReducedWord.nil true) c : ReducedWord β₁.B β₂.B true →₀ D₂).sum
        fun s d => inr f₁ f₂ d * wordProd β₁ β₂ s := fun c => by
    rw [Finsupp.sum_single_index (by simp)]
    exact (mul_one _).symm
  have := (bijective_sum_inr_mul β₁ β₂).1 ((key a).symm.trans (h.trans (key b)))
  exact Finsupp.single_injective _ this

end AmalgamatedProduct

section DivisionRing

variable {E D₁ D₂ : Type u} [DivisionRing E] [Ring D₁] [Ring D₂] [Nontrivial D₁] [Nontrivial D₂]
  (f₁ : E →+* D₁) (f₂ : E →+* D₂)

theorem AmalgamatedProduct.inl_injective :
    Function.Injective (AmalgamatedProduct.inl f₁ f₂) :=
  AmalgamatedProduct.inl_injective_of_leftBasis (nonempty_leftBasis f₁).some
    (nonempty_leftBasis f₂).some

theorem AmalgamatedProduct.inr_injective :
    Function.Injective (AmalgamatedProduct.inr f₁ f₂) :=
  AmalgamatedProduct.inr_injective_of_leftBasis (nonempty_leftBasis f₁).some
    (nonempty_leftBasis f₂).some

instance : Nontrivial (AmalgamatedProduct f₁ f₂) :=
  (AmalgamatedProduct.inl_injective f₁ f₂).nontrivial

end DivisionRing

end B0192
