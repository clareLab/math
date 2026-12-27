module

public import B0078.Kronecker.Basic

@[expose] public section

open Module Function

namespace B0078

noncomputable section

theorem alt_sum_six {A₁ A₂ A₃ A₄ A₅ A₆ : Type*} [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup A₂] [Module ℂ A₂] [AddCommGroup A₃] [Module ℂ A₃] [AddCommGroup A₄] [Module ℂ A₄]
    [AddCommGroup A₅] [Module ℂ A₅] [AddCommGroup A₆] [Module ℂ A₆]
    [FiniteDimensional ℂ A₁] [FiniteDimensional ℂ A₂] [FiniteDimensional ℂ A₃]
    [FiniteDimensional ℂ A₄] [FiniteDimensional ℂ A₅] [FiniteDimensional ℂ A₆]
    (a₁ : A₁ →ₗ[ℂ] A₂) (a₂ : A₂ →ₗ[ℂ] A₃) (a₃ : A₃ →ₗ[ℂ] A₄) (a₄ : A₄ →ₗ[ℂ] A₅)
    (a₅ : A₅ →ₗ[ℂ] A₆) (h₁ : Injective a₁) (h₁₂ : Exact a₁ a₂) (h₂₃ : Exact a₂ a₃)
    (h₃₄ : Exact a₃ a₄) (h₄₅ : Exact a₄ a₅) (h₅ : Surjective a₅) :
    (finrank ℂ A₁ : ℤ) - finrank ℂ A₂ + finrank ℂ A₃ - finrank ℂ A₄ + finrank ℂ A₅ -
      finrank ℂ A₆ = 0 := by
  have e2 := LinearMap.finrank_range_add_finrank_ker a₂
  have e3 := LinearMap.finrank_range_add_finrank_ker a₃
  have e4 := LinearMap.finrank_range_add_finrank_ker a₄
  have e5 := LinearMap.finrank_range_add_finrank_ker a₅
  rw [LinearMap.exact_iff.mp h₁₂, LinearMap.finrank_range_of_inj h₁] at e2
  rw [LinearMap.exact_iff.mp h₂₃] at e3
  rw [LinearMap.exact_iff.mp h₃₄] at e4
  rw [LinearMap.exact_iff.mp h₄₅, LinearMap.range_eq_top.mpr h₅, finrank_top] at e5
  omega

structure TwoTerm where
  X : Type
  Y : Type
  [acgX : AddCommGroup X]
  [modX : Module ℂ X]
  [acgY : AddCommGroup Y]
  [modY : Module ℂ Y]
  d : X →ₗ[ℂ] Y
  [fin₀ : FiniteDimensional ℂ (LinearMap.ker d)]
  [fin₁ : FiniteDimensional ℂ (Y ⧸ LinearMap.range d)]

attribute [instance] TwoTerm.acgX TwoTerm.modX TwoTerm.acgY TwoTerm.modY TwoTerm.fin₀
  TwoTerm.fin₁

namespace TwoTerm

def χ (C : TwoTerm) : ℤ := finrank ℂ (LinearMap.ker C.d) - finrank ℂ (C.Y ⧸ LinearMap.range C.d)

structure SES (C' C C'' : TwoTerm) where
  f₁ : C'.X →ₗ[ℂ] C.X
  f₂ : C.X →ₗ[ℂ] C''.X
  g₁ : C'.Y →ₗ[ℂ] C.Y
  g₂ : C.Y →ₗ[ℂ] C''.Y
  hf₁ : Injective f₁
  hf : Exact f₁ f₂
  hf₂ : Surjective f₂
  hg₁ : Injective g₁
  hg : Exact g₁ g₂
  hg₂ : Surjective g₂
  comm₁ : C.d ∘ₗ f₁ = g₁ ∘ₗ C'.d
  comm₂ : C''.d ∘ₗ f₂ = g₂ ∘ₗ C.d

variable {C' C C'' : TwoTerm} (s : SES C' C C'')

def SES.Qsub : Submodule ℂ C.X := (LinearMap.ker C''.d).comap s.f₂

lemma SES.d_mem_range (x : s.Qsub) : C.d x ∈ LinearMap.range s.g₁ := by
  have hx : C''.d (s.f₂ x) = 0 := x.2
  have : s.g₂ (C.d x) = 0 := by
    rw [← LinearMap.comp_apply, ← s.comm₂, LinearMap.comp_apply, hx]
  exact (s.hg _).mp this

def SES.toKer : s.Qsub →ₗ[ℂ] LinearMap.ker C''.d :=
  (s.f₂.comp s.Qsub.subtype).codRestrict _ fun x => x.2

lemma SES.toKer_surjective : Surjective s.toKer := by
  intro y
  obtain ⟨x, hx⟩ := s.hf₂ y.1
  exact ⟨⟨x, by change C''.d (s.f₂ x) = 0; rw [hx]; exact y.2⟩, Subtype.ext hx⟩

theorem SES.liftY : ∃ φ : s.Qsub →ₗ[ℂ] C'.Y, s.g₁ ∘ₗ φ = C.d ∘ₗ s.Qsub.subtype :=
  KMod.exists_factor_inj s.hg₁ fun x => s.d_mem_range x

theorem SES.δexists : ∃ δ : LinearMap.ker C''.d →ₗ[ℂ] C'.Y ⧸ LinearMap.range C'.d,
    δ ∘ₗ s.toKer = (LinearMap.range C'.d).mkQ ∘ₗ s.liftY.choose := by
  apply KMod.exists_factor_surj s.toKer_surjective
  intro x hx
  have hx0 : s.f₂ x = 0 := congrArg Subtype.val hx
  obtain ⟨x', hx'⟩ := (s.hf x.1).mp hx0
  have hφ := congrArg (fun φ => φ x) s.liftY.choose_spec
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hφ
  have : s.liftY.choose x = C'.d x' := by
    apply s.hg₁
    rw [hφ, ← hx', ← LinearMap.comp_apply, s.comm₁, LinearMap.comp_apply]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, this]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x', rfl⟩

def SES.kerMap₁ : LinearMap.ker C'.d →ₗ[ℂ] LinearMap.ker C.d :=
  (s.f₁.comp (LinearMap.ker C'.d).subtype).codRestrict _ fun x => by
    change C.d (s.f₁ x) = 0
    rw [← LinearMap.comp_apply, s.comm₁, LinearMap.comp_apply, x.2, map_zero]

def SES.kerMap₂ : LinearMap.ker C.d →ₗ[ℂ] LinearMap.ker C''.d :=
  (s.f₂.comp (LinearMap.ker C.d).subtype).codRestrict _ fun x => by
    change C''.d (s.f₂ x) = 0
    rw [← LinearMap.comp_apply, s.comm₂, LinearMap.comp_apply, x.2, map_zero]

def SES.cokMap₁ : (C'.Y ⧸ LinearMap.range C'.d) →ₗ[ℂ] (C.Y ⧸ LinearMap.range C.d) :=
  (LinearMap.range C'.d).mapQ (LinearMap.range C.d) s.g₁ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨s.f₁ x, by rw [← LinearMap.comp_apply, s.comm₁, LinearMap.comp_apply]⟩)

def SES.cokMap₂ : (C.Y ⧸ LinearMap.range C.d) →ₗ[ℂ] (C''.Y ⧸ LinearMap.range C''.d) :=
  (LinearMap.range C.d).mapQ (LinearMap.range C''.d) s.g₂ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨s.f₂ x, by rw [← LinearMap.comp_apply, s.comm₂, LinearMap.comp_apply]⟩)

theorem χ_add (s : SES C' C C'') : C.χ = C'.χ + C''.χ := by
  obtain ⟨φ, hφ⟩ := s.liftY
  obtain ⟨δ, hδ⟩ := s.δexists
  have hφ' : s.liftY.choose = φ := by
    ext x
    apply s.hg₁
    rw [← LinearMap.comp_apply, s.liftY.choose_spec, ← LinearMap.comp_apply, hφ]
  rw [hφ'] at hδ
  have hδx (x : s.Qsub) : δ (s.toKer x) = Submodule.Quotient.mk (φ x) := by
    simpa using congrArg (fun F => F x) hδ
  have hφx (x : s.Qsub) : s.g₁ (φ x) = C.d x := by
    simpa using congrArg (fun F => F x) hφ
  have key := alt_sum_six s.kerMap₁ s.kerMap₂ δ s.cokMap₁ s.cokMap₂ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold χ; linarith
  · intro a b hab
    exact Subtype.ext (s.hf₁ (congrArg Subtype.val hab))
  · intro y
    constructor
    · intro hy
      obtain ⟨x', hx'⟩ := (s.hf y.1).mp (congrArg Subtype.val hy)
      have hx'd : C'.d x' = 0 := by
        apply s.hg₁
        rw [← LinearMap.comp_apply, ← s.comm₁, LinearMap.comp_apply, hx', y.2, map_zero]
      exact ⟨⟨x', hx'd⟩, Subtype.ext hx'⟩
    · rintro ⟨x', rfl⟩
      exact Subtype.ext ((s.hf _).mpr ⟨x'.1, rfl⟩)
  · intro y
    obtain ⟨x, rfl⟩ := s.toKer_surjective y
    rw [hδx, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x', hx'⟩
      refine ⟨⟨x.1 - s.f₁ x', ?_⟩, ?_⟩
      · change C.d (x.1 - s.f₁ x') = 0
        rw [map_sub, ← LinearMap.comp_apply C.d s.f₁, s.comm₁, LinearMap.comp_apply, hx',
          hφx, sub_self]
      · apply Subtype.ext
        change s.f₂ (x.1 - s.f₁ x') = s.f₂ x.1
        rw [map_sub, (s.hf _).mpr ⟨x', rfl⟩, sub_zero]
    · rintro ⟨z, hz⟩
      have hz' : s.f₂ (x.1 - z.1) = 0 := by
        rw [map_sub, sub_eq_zero]; exact (congrArg Subtype.val hz).symm
      obtain ⟨x', hx'⟩ := (s.hf _).mp hz'
      refine ⟨x', s.hg₁ ?_⟩
      rw [hφx, ← LinearMap.comp_apply, ← s.comm₁, LinearMap.comp_apply, hx', map_sub, z.2,
        sub_zero]
  · intro c
    obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ c
    constructor
    · intro hc
      change Submodule.Quotient.mk (s.g₁ y') = (0 : C.Y ⧸ LinearMap.range C.d) at hc
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
      have hxQ : C''.d (s.f₂ x) = 0 := by
        rw [← LinearMap.comp_apply, s.comm₂, LinearMap.comp_apply, hx]
        exact (s.hg _).mpr ⟨y', rfl⟩
      refine ⟨s.toKer ⟨x, hxQ⟩, ?_⟩
      rw [hδx]
      congr 1
      apply s.hg₁
      rw [hφx]; exact hx
    · rintro ⟨y, hy⟩
      rw [← hy]
      obtain ⟨x, rfl⟩ := s.toKer_surjective y
      rw [hδx]
      change Submodule.Quotient.mk (s.g₁ (φ x)) = (0 : C.Y ⧸ LinearMap.range C.d)
      rw [hφx]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  · intro c
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    constructor
    · intro hc
      change Submodule.Quotient.mk (s.g₂ y) = (0 : C''.Y ⧸ LinearMap.range C''.d) at hc
      obtain ⟨x'', hx''⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
      obtain ⟨x, rfl⟩ := s.hf₂ x''
      have : s.g₂ (y - C.d x) = 0 := by
        rw [map_sub, ← hx'', ← LinearMap.comp_apply, s.comm₂, LinearMap.comp_apply, sub_self]
      obtain ⟨y', hy'⟩ := (s.hg _).mp this
      refine ⟨Submodule.Quotient.mk y', ?_⟩
      change Submodule.Quotient.mk (s.g₁ y') = Submodule.Quotient.mk y
      rw [hy', Submodule.Quotient.eq]
      simp
    · rintro ⟨c', hc'⟩
      rw [← hc']
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ c'
      change Submodule.Quotient.mk (s.g₂ (s.g₁ y')) = (0 : C''.Y ⧸ LinearMap.range C''.d)
      rw [(s.hg _).mpr ⟨y', rfl⟩]
      rfl
  · intro c
    obtain ⟨y'', rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨y, rfl⟩ := s.hg₂ y''
    exact ⟨Submodule.Quotient.mk y, rfl⟩

end TwoTerm

end

end B0078
