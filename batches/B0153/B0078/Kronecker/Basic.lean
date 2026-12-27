module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

open Module

namespace B0078

noncomputable section

structure KMod where
  V₀ : Type
  V₁ : Type
  [acg₀ : AddCommGroup V₀]
  [mod₀ : Module ℂ V₀]
  [fin₀ : FiniteDimensional ℂ V₀]
  [acg₁ : AddCommGroup V₁]
  [mod₁ : Module ℂ V₁]
  [fin₁ : FiniteDimensional ℂ V₁]
  arr : Fin 3 → V₀ →ₗ[ℂ] V₁

attribute [instance] KMod.acg₀ KMod.mod₀ KMod.fin₀ KMod.acg₁ KMod.mod₁ KMod.fin₁

namespace KMod

variable {U V W X : KMod}

@[ext]
structure Mor (V W : KMod) where
  f₀ : V.V₀ →ₗ[ℂ] W.V₀
  f₁ : V.V₁ →ₗ[ℂ] W.V₁
  comm : ∀ j, f₁ ∘ₗ V.arr j = W.arr j ∘ₗ f₀

def Mor.comp (g : Mor V W) (f : Mor U V) : Mor U W where
  f₀ := g.f₀ ∘ₗ f.f₀
  f₁ := g.f₁ ∘ₗ f.f₁
  comm j := by
    rw [LinearMap.comp_assoc, f.comm j, ← LinearMap.comp_assoc, g.comm j, LinearMap.comp_assoc]

def homSpace (V W : KMod) : Submodule ℂ ((V.V₀ →ₗ[ℂ] W.V₀) × (V.V₁ →ₗ[ℂ] W.V₁)) where
  carrier := {f | ∀ j, f.2 ∘ₗ V.arr j = W.arr j ∘ₗ f.1}
  add_mem' {f g} hf hg j := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *
    rw [LinearMap.add_comp, LinearMap.comp_add, hf j, hg j]
  zero_mem' j := by simp
  smul_mem' c f hf j := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd] at *
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf j]

def hdim (V W : KMod) : ℕ := finrank ℂ (homSpace V W)

def Mor.toHom (f : Mor V W) : homSpace V W := ⟨(f.f₀, f.f₁), f.comm⟩

def ofHom (f : homSpace V W) : Mor V W := ⟨f.1.1, f.1.2, f.2⟩

def postcomp (g : Mor V W) (X : KMod) : homSpace X V →ₗ[ℂ] homSpace X W where
  toFun f := (g.comp (ofHom f)).toHom
  map_add' f f' := by
    apply Subtype.ext; simp [Mor.toHom, Mor.comp, ofHom, LinearMap.comp_add]
  map_smul' c f := by
    apply Subtype.ext; simp [Mor.toHom, Mor.comp, ofHom, LinearMap.comp_smul]

def precomp (g : Mor U V) (X : KMod) : homSpace V X →ₗ[ℂ] homSpace U X where
  toFun f := ((ofHom f).comp g).toHom
  map_add' f f' := by
    apply Subtype.ext; simp [Mor.toHom, Mor.comp, ofHom, LinearMap.add_comp]
  map_smul' c f := by
    apply Subtype.ext; simp [Mor.toHom, Mor.comp, ofHom, LinearMap.smul_comp]

structure SES (U V W : KMod) where
  i : Mor U V
  p : Mor V W
  inj₀ : Function.Injective i.f₀
  inj₁ : Function.Injective i.f₁
  surj₀ : Function.Surjective p.f₀
  surj₁ : Function.Surjective p.f₁
  exact₀ : Function.Exact i.f₀ p.f₀
  exact₁ : Function.Exact i.f₁ p.f₁

lemma exists_factor_inj {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] {i : B →ₗ[ℂ] C} (hi : Function.Injective i)
    {f : A →ₗ[ℂ] C} (hf : ∀ a, f a ∈ LinearMap.range i) : ∃ g : A →ₗ[ℂ] B, i ∘ₗ g = f := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨r ∘ₗ f, LinearMap.ext fun a => ?_⟩
  obtain ⟨b, hb⟩ := hf a
  simp only [LinearMap.comp_apply, ← hb]
  rw [← LinearMap.comp_apply r i, hr, LinearMap.id_apply]

lemma exists_factor_surj {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] {p : A →ₗ[ℂ] B} (hp : Function.Surjective p)
    {f : A →ₗ[ℂ] C} (hf : ∀ a, p a = 0 → f a = 0) : ∃ g : B →ₗ[ℂ] C, g ∘ₗ p = f := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨f ∘ₗ s, LinearMap.ext fun a => ?_⟩
  have h1 : p (s (p a) - a) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply p s, hs, LinearMap.id_apply, sub_self]
  have h2 := hf _ h1
  rw [map_sub, sub_eq_zero] at h2
  simpa using h2

theorem hdim_le_of_ses (X : KMod) (s : SES U V W) : hdim X V ≤ hdim X U + hdim X W := by
  have hker : LinearMap.ker (postcomp s.p X) ≤ LinearMap.range (postcomp s.i X) := by
    intro f hf
    have hf0 : s.p.f₀ ∘ₗ f.1.1 = 0 := congrArg (fun g => g.1.1) hf
    have hf1 : s.p.f₁ ∘ₗ f.1.2 = 0 := congrArg (fun g => g.1.2) hf
    obtain ⟨g₀, hg₀⟩ := exists_factor_inj s.inj₀ (f := f.1.1) fun a =>
      (s.exact₀ (f.1.1 a)).mp (by simpa using congrArg (fun g => g a) hf0)
    obtain ⟨g₁, hg₁⟩ := exists_factor_inj s.inj₁ (f := f.1.2) fun a =>
      (s.exact₁ (f.1.2 a)).mp (by simpa using congrArg (fun g => g a) hf1)
    have hcomm : ∀ j, g₁ ∘ₗ X.arr j = U.arr j ∘ₗ g₀ := by
      intro j
      apply (LinearMap.cancel_left s.inj₁).mp
      conv_rhs => rw [← LinearMap.comp_assoc, s.i.comm j, LinearMap.comp_assoc, hg₀]
      rw [← LinearMap.comp_assoc, hg₁, f.2 j]
    refine ⟨⟨(g₀, g₁), hcomm⟩, Subtype.ext ?_⟩
    simp [postcomp, Mor.toHom, Mor.comp, ofHom, hg₀, hg₁]
  have h1 := LinearMap.finrank_range_add_finrank_ker (postcomp s.p X)
  have h2 : finrank ℂ (LinearMap.ker (postcomp s.p X)) ≤ hdim X U :=
    (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le _)
  have h3 : finrank ℂ (LinearMap.range (postcomp s.p X)) ≤ hdim X W :=
    Submodule.finrank_le _
  unfold hdim at *
  omega

theorem hdim_le_of_ses' (X : KMod) (s : SES U V W) : hdim V X ≤ hdim U X + hdim W X := by
  have hker : LinearMap.ker (precomp s.i X) ≤ LinearMap.range (precomp s.p X) := by
    intro f hf
    have hf0 : f.1.1 ∘ₗ s.i.f₀ = 0 := congrArg (fun g => g.1.1) hf
    have hf1 : f.1.2 ∘ₗ s.i.f₁ = 0 := congrArg (fun g => g.1.2) hf
    obtain ⟨g₀, hg₀⟩ := exists_factor_surj s.surj₀ (f := f.1.1) fun a ha => by
      obtain ⟨u, rfl⟩ := (s.exact₀ a).mp ha
      simpa using congrArg (fun g => g u) hf0
    obtain ⟨g₁, hg₁⟩ := exists_factor_surj s.surj₁ (f := f.1.2) fun a ha => by
      obtain ⟨u, rfl⟩ := (s.exact₁ a).mp ha
      simpa using congrArg (fun g => g u) hf1
    have hcomm : ∀ j, g₁ ∘ₗ W.arr j = X.arr j ∘ₗ g₀ := by
      intro j
      apply (LinearMap.cancel_right s.surj₀).mp
      rw [LinearMap.comp_assoc, ← s.p.comm j, ← LinearMap.comp_assoc, hg₁, f.2 j,
        LinearMap.comp_assoc, hg₀]
    refine ⟨⟨(g₀, g₁), hcomm⟩, Subtype.ext ?_⟩
    simp [precomp, Mor.toHom, Mor.comp, ofHom, hg₀, hg₁]
  have h1 := LinearMap.finrank_range_add_finrank_ker (precomp s.i X)
  have h2 : finrank ℂ (LinearMap.ker (precomp s.i X)) ≤ hdim W X :=
    (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le _)
  have h3 : finrank ℂ (LinearMap.range (precomp s.i X)) ≤ hdim U X :=
    Submodule.finrank_le _
  unfold hdim at *
  omega

abbrev sum (V W : KMod) : KMod where
  V₀ := V.V₀ × W.V₀
  V₁ := V.V₁ × W.V₁
  arr j := LinearMap.prodMap (V.arr j) (W.arr j)

def homSumRight (X V W : KMod) : homSpace X (sum V W) ≃ₗ[ℂ] homSpace X V × homSpace X W where
  toFun f := (⟨(LinearMap.fst ℂ _ _ ∘ₗ f.1.1, LinearMap.fst ℂ _ _ ∘ₗ f.1.2), fun j =>
      LinearMap.ext fun x => by
        have h := congrArg (fun g => (g x).1) (f.2 j)
        exact h⟩,
    ⟨(LinearMap.snd ℂ _ _ ∘ₗ f.1.1, LinearMap.snd ℂ _ _ ∘ₗ f.1.2), fun j =>
      LinearMap.ext fun x => by
        have h := congrArg (fun g => (g x).2) (f.2 j)
        exact h⟩)
  invFun g := ⟨(LinearMap.prod g.1.1.1 g.2.1.1, LinearMap.prod g.1.1.2 g.2.1.2), fun j =>
      LinearMap.ext fun x => by
        have h1 := congrArg (fun h => h x) (g.1.2 j)
        have h2 := congrArg (fun h => h x) (g.2.2 j)
        exact Prod.ext h1 h2⟩
  map_add' f f' := by ext x <;> rfl
  map_smul' c f := by ext x <;> rfl
  left_inv f := by ext x <;> rfl
  right_inv g := by ext x <;> rfl

def homSumLeft (V W X : KMod) : homSpace (sum V W) X ≃ₗ[ℂ] homSpace V X × homSpace W X where
  toFun f := (⟨(f.1.1 ∘ₗ LinearMap.inl ℂ _ _, f.1.2 ∘ₗ LinearMap.inl ℂ _ _), fun j =>
      LinearMap.ext fun x => by
        have h := congrArg (fun g => g (x, 0)) (f.2 j)
        simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, map_zero] at h
        simpa only [LinearMap.comp_apply, LinearMap.inl_apply] using h⟩,
    ⟨(f.1.1 ∘ₗ LinearMap.inr ℂ _ _, f.1.2 ∘ₗ LinearMap.inr ℂ _ _), fun j =>
      LinearMap.ext fun x => by
        have h := congrArg (fun g => g (0, x)) (f.2 j)
        simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, map_zero] at h
        simpa only [LinearMap.comp_apply, LinearMap.inr_apply] using h⟩)
  invFun g := ⟨(LinearMap.coprod g.1.1.1 g.2.1.1, LinearMap.coprod g.1.1.2 g.2.1.2), fun j =>
      LinearMap.ext fun p => by
        have h1 := congrArg (fun h => h p.1) (g.1.2 j)
        have h2 := congrArg (fun h => h p.2) (g.2.2 j)
        simp only [LinearMap.comp_apply] at h1 h2
        simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.coprod_apply,
          map_add, h1, h2]⟩
  map_add' f f' := by ext x <;> rfl
  map_smul' c f := by ext x <;> rfl
  left_inv f := by
    refine Subtype.ext (Prod.ext (LinearMap.ext fun p => ?_) (LinearMap.ext fun p => ?_))
    · simp only [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    · simp only [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv g := by
    refine Prod.ext (Subtype.ext (Prod.ext (LinearMap.ext fun x => ?_)
      (LinearMap.ext fun x => ?_))) (Subtype.ext (Prod.ext (LinearMap.ext fun x => ?_)
      (LinearMap.ext fun x => ?_))) <;>
    simp only [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, map_zero, add_zero, zero_add]

theorem hdim_sum_right (X V W : KMod) : hdim X (sum V W) = hdim X V + hdim X W := by
  unfold hdim
  rw [(homSumRight X V W).finrank_eq, finrank_prod]

theorem hdim_sum_left (V W X : KMod) : hdim (sum V W) X = hdim V X + hdim W X := by
  unfold hdim
  rw [(homSumLeft V W X).finrank_eq, finrank_prod]

structure Iso (V W : KMod) where
  e₀ : V.V₀ ≃ₗ[ℂ] W.V₀
  e₁ : V.V₁ ≃ₗ[ℂ] W.V₁
  comm : ∀ j, (e₁ : V.V₁ →ₗ[ℂ] W.V₁) ∘ₗ V.arr j = W.arr j ∘ₗ (e₀ : V.V₀ →ₗ[ℂ] W.V₀)

lemma Iso.comm_apply (e : Iso V W) (j : Fin 3) (v : V.V₀) :
    e.e₁ (V.arr j v) = W.arr j (e.e₀ v) := by
  simpa using congrArg (fun g => g v) (e.comm j)

lemma Iso.symm_comm_apply (e : Iso V W) (j : Fin 3) (w : W.V₀) :
    e.e₁.symm (W.arr j w) = V.arr j (e.e₀.symm w) := by
  rw [LinearEquiv.symm_apply_eq, e.comm_apply, LinearEquiv.apply_symm_apply]

def Iso.symm (e : Iso V W) : Iso W V where
  e₀ := e.e₀.symm
  e₁ := e.e₁.symm
  comm j := LinearMap.ext fun w => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact e.symm_comm_apply j w

def Iso.homRight (e : Iso V W) (X : KMod) : homSpace X V ≃ₗ[ℂ] homSpace X W where
  toFun f := ⟨((e.e₀ : V.V₀ →ₗ[ℂ] W.V₀) ∘ₗ f.1.1, (e.e₁ : V.V₁ →ₗ[ℂ] W.V₁) ∘ₗ f.1.2), fun j =>
    LinearMap.ext fun x => by
      have h1 := congrArg (fun g => g x) (f.2 j)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
      rw [h1, e.comm_apply]⟩
  invFun f := ⟨((e.e₀.symm : W.V₀ →ₗ[ℂ] V.V₀) ∘ₗ f.1.1,
      (e.e₁.symm : W.V₁ →ₗ[ℂ] V.V₁) ∘ₗ f.1.2), fun j =>
    LinearMap.ext fun x => by
      have h1 := congrArg (fun g => g x) (f.2 j)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
      rw [h1, e.symm_comm_apply]⟩
  map_add' f g := by ext <;> simp
  map_smul' c f := by ext <;> simp
  left_inv f := by ext <;> simp
  right_inv f := by ext <;> simp

def Iso.homLeft (e : Iso V W) (X : KMod) : homSpace V X ≃ₗ[ℂ] homSpace W X where
  toFun f := ⟨(f.1.1 ∘ₗ (e.e₀.symm : W.V₀ →ₗ[ℂ] V.V₀),
      f.1.2 ∘ₗ (e.e₁.symm : W.V₁ →ₗ[ℂ] V.V₁)), fun j =>
    LinearMap.ext fun x => by
      have h1 := congrArg (fun g => g (e.e₀.symm x)) (f.2 j)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
      rw [e.symm_comm_apply, h1]⟩
  invFun f := ⟨(f.1.1 ∘ₗ (e.e₀ : V.V₀ →ₗ[ℂ] W.V₀), f.1.2 ∘ₗ (e.e₁ : V.V₁ →ₗ[ℂ] W.V₁)),
    fun j => LinearMap.ext fun x => by
      have h1 := congrArg (fun g => g (e.e₀ x)) (f.2 j)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
      rw [e.comm_apply, h1]⟩
  map_add' f g := by ext <;> simp
  map_smul' c f := by ext <;> simp
  left_inv f := by ext <;> simp
  right_inv f := by ext <;> simp

theorem Iso.hdim_right (e : Iso V W) (X : KMod) : hdim X V = hdim X W :=
  (e.homRight X).finrank_eq

theorem Iso.hdim_left (e : Iso V W) (X : KMod) : hdim V X = hdim W X :=
  (e.homLeft X).finrank_eq

def zero : KMod where
  V₀ := Fin 0 → ℂ
  V₁ := Fin 0 → ℂ
  arr _ := 0

instance : Subsingleton zero.V₀ := inferInstanceAs (Subsingleton (Fin 0 → ℂ))

instance : Subsingleton zero.V₁ := inferInstanceAs (Subsingleton (Fin 0 → ℂ))

def copies : ℕ → KMod → KMod
  | 0, _ => zero
  | k + 1, V => sum (copies k V) V

def Iso.zeroSum (Z V : KMod) [Subsingleton Z.V₀] [Subsingleton Z.V₁] : Iso (sum Z V) V where
  e₀ := LinearEquiv.ofLinearMap (LinearMap.snd ℂ _ _) (LinearMap.inr ℂ _ _) (by ext; rfl)
    (LinearMap.ext fun x => Prod.ext (Subsingleton.elim _ _) rfl)
  e₁ := LinearEquiv.ofLinearMap (LinearMap.snd ℂ _ _) (LinearMap.inr ℂ _ _) (by ext; rfl)
    (LinearMap.ext fun x => Prod.ext (Subsingleton.elim _ _) rfl)
  comm j := LinearMap.ext fun x => rfl

theorem hdim_le (X V : KMod) :
    hdim X V ≤ finrank ℂ X.V₀ * finrank ℂ V.V₀ + finrank ℂ X.V₁ * finrank ℂ V.V₁ := by
  unfold hdim
  calc finrank ℂ (homSpace X V) ≤ finrank ℂ ((X.V₀ →ₗ[ℂ] V.V₀) × (X.V₁ →ₗ[ℂ] V.V₁)) :=
        Submodule.finrank_le _
    _ = _ := by rw [finrank_prod, finrank_linearMap, finrank_linearMap]

theorem le_of_forall_mul_le (a b C : ℕ) (h : ∀ k : ℕ, 1 ≤ k → k * a ≤ k * b + C) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have := h (C + 1) (by omega)
  nlinarith

end KMod

end

end B0078
