module

public import B0078.Bundles.LineChi
public import B0078.Modules.Sections

@[expose] public section

open Module

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain KMod

def ΩV (V : KMod) : Submodule K ((V.V₀ →ₗ[ℂ] K) × (V.V₁ →ₗ[ℂ] K)) where
  carrier := {ω | ∀ j, ω.2 ∘ₗ V.arr j = sec j • ω.1}
  add_mem' {ω ω'} h h' j := by
    change (ω.2 + ω'.2) ∘ₗ V.arr j = sec j • (ω.1 + ω'.1)
    rw [LinearMap.add_comp, h j, h' j, smul_add]
  zero_mem' j := by simp
  smul_mem' c ω h j := by
    change (c • ω.2) ∘ₗ V.arr j = sec j • (c • ω.1)
    rw [LinearMap.smul_comp, h j, smul_comm]

def PV (V : KMod) : Submodule ℂ (ΩV V) where
  carrier := {ω | (∀ v, ω.1.1 v ∈ Paff 0) ∧ ∀ w, ω.1.2 w ∈ Paff 0}
  add_mem' {_ω _ω'} h h' := ⟨fun v => Submodule.add_mem _ (h.1 v) (h'.1 v),
    fun w => Submodule.add_mem _ (h.2 w) (h'.2 w)⟩
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  smul_mem' c _ω h := ⟨fun v => Submodule.smul_mem _ c (h.1 v),
      fun w => Submodule.smul_mem _ c (h.2 w)⟩

def ΛV (V : KMod) : Submodule ℂ (ΩV V) where
  carrier := {ω | (∀ v, ω.1.1 v ∈ Λinf (6 • oD)) ∧ ∀ w, ω.1.2 w ∈ Λinf (9 • oD)}
  add_mem' {_ω _ω'} h h' := ⟨fun v => Submodule.add_mem _ (h.1 v) (h'.1 v),
    fun w => Submodule.add_mem _ (h.2 w) (h'.2 w)⟩
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  smul_mem' c _ω h := ⟨fun v => Submodule.smul_mem _ c (h.1 v),
      fun w => Submodule.smul_mem _ c (h.2 w)⟩

def ΩMap {V W : KMod} (f : Mor V W) : ΩV W →ₗ[K] ΩV V where
  toFun ω := ⟨(ω.1.1 ∘ₗ f.f₀, ω.1.2 ∘ₗ f.f₁), fun j => by
    change ω.1.2 ∘ₗ f.f₁ ∘ₗ V.arr j = sec j • (ω.1.1 ∘ₗ f.f₀)
    rw [f.comm j, ← LinearMap.comp_assoc, ω.2 j, LinearMap.smul_comp]⟩
  map_add' ω ω' := rfl
  map_smul' c ω := rfl

lemma ΩMap_PV {V W : KMod} (f : Mor V W) {ω : ΩV W} (h : ω ∈ PV W) :
    ΩMap f ω ∈ PV V :=
  ⟨fun v => h.1 (f.f₀ v), fun w => h.2 (f.f₁ w)⟩

lemma ΩMap_ΛV {V W : KMod} (f : Mor V W) {ω : ΩV W} (h : ω ∈ ΛV W) :
    ΩMap f ω ∈ ΛV V :=
  ⟨fun v => h.1 (f.f₀ v), fun w => h.2 (f.f₁ w)⟩

lemma mem_PV_of_surjective {V W : KMod} (f : Mor V W) (h₀ : Function.Surjective f.f₀)
    (h₁ : Function.Surjective f.f₁) {ω : ΩV W} (h : ΩMap f ω ∈ PV V) : ω ∈ PV W := by
  refine ⟨fun v => ?_, fun w => ?_⟩
  · obtain ⟨u, rfl⟩ := h₀ v; exact h.1 u
  · obtain ⟨u, rfl⟩ := h₁ w; exact h.2 u

lemma mem_ΛV_of_surjective {V W : KMod} (f : Mor V W) (h₀ : Function.Surjective f.f₀)
    (h₁ : Function.Surjective f.f₁) {ω : ΩV W} (h : ΩMap f ω ∈ ΛV V) : ω ∈ ΛV W := by
  refine ⟨fun v => ?_, fun w => ?_⟩
  · obtain ⟨u, rfl⟩ := h₀ v; exact h.1 u
  · obtain ⟨u, rfl⟩ := h₁ w; exact h.2 u

lemma ΩMap_injective {V W : KMod} (f : Mor V W) (h₀ : Function.Surjective f.f₀)
    (h₁ : Function.Surjective f.f₁) : Function.Injective (ΩMap f) := by
  intro ω ω' h
  have e1 := congrArg (fun x => x.1.1) h
  have e2 := congrArg (fun x => x.1.2) h
  apply Subtype.ext
  apply Prod.ext
  · exact (LinearMap.cancel_right h₀).mp e1
  · exact (LinearMap.cancel_right h₁).mp e2

end Curve

end

end B0078
