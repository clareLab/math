module

public import B0193.Algebra.FiniteImage

public section

namespace B0193

open LinearMap

theorem cokernel_comparison : Statements.CokernelComparison := by
  intro p hp X Y _ _ _ _ α f g hker hcoker hcomm h₁ h₂
  obtain ⟨a, ha, hka⟩ := h₁
  obtain ⟨b, c, _, hc, hbc⟩ := h₂
  let R := PadicInt p
  let A := range α
  let F := range f
  let G := range g
  constructor
  · intro hfin
    let V := A ⊔ G
    have hl : A ≤ V := le_sup_left
    have : Module.Finite R (Y ⧸ V) :=
      Module.Finite.of_surjective _ (Submodule.factor_surjective hl)
    have : Finite (Y ⧸ V) := by
      apply finite_of_scalar p _ c hc
      intro z
      obtain ⟨y, rfl⟩ := V.mkQ_surjective z
      rw [← map_smul]
      apply (Submodule.Quotient.mk_eq_zero V).mpr
      have hb : b • g y ∈ V := Submodule.mem_sup_right (G.smul_mem b (mem_range_self g y))
      simpa using V.sub_mem hb (hl (hbc y))
    let u := G.mkQ.comp α
    have : Finite (range u) := by
      apply finite_range_of_quotient u F
      rintro _ ⟨x, rfl⟩
      change G.mkQ (α (f x)) = 0
      rw [hcomm]
      exact (Submodule.Quotient.mk_eq_zero G).mpr (mem_range_self _ _)
    have : Finite (range V.mkQ) := inferInstanceAs (Finite {x // x ∈ range V.mkQ})
    have : Finite (range G.mkQ) := by
      apply finite_range_of_ker G.mkQ V.mkQ (range u)
      intro y hy
      obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ :=
        Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero V).mp hy)
      refine ⟨x, ?_⟩
      rw [map_add, show G.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero G).mpr hz, add_zero]
      rfl
    exact finite_of_range _ G.mkQ_surjective
  · intro hfin
    let D := ker ((α.comp (LinearMap.fst R X Y)) - (g.comp (LinearMap.snd R X Y)))
    let u := (LinearMap.fst R X Y).comp D.subtype
    let v := (LinearMap.snd R X Y).comp D.subtype
    have he (z : D) : α (u z) = g (v z) := sub_eq_zero.mp z.property
    let q := A.mkQ.comp v
    have : Module.Finite R (range q) := by
      have : IsNoetherian R (Y ⧸ A) := inferInstance
      exact Module.Finite.of_fg (IsNoetherian.noetherian _)
    have : Finite (range q) := by
      apply finite_of_scalar p _ c hc
      rintro ⟨_, z, rfl⟩
      apply Subtype.ext
      change c • A.mkQ (v z) = 0
      rw [← map_smul]
      apply (Submodule.Quotient.mk_eq_zero A).mpr
      have hb : b • g (v z) ∈ A := A.smul_mem b ⟨u z, he z⟩
      simpa using A.sub_mem hb (hbc (v z))
    let w := F.mkQ.comp (ker α).subtype
    have : Finite (range w) := by
      apply finite_of_scalar p _ a ha
      rintro ⟨_, z, rfl⟩
      apply Subtype.ext
      change a • F.mkQ z.val = 0
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero F).mpr (hka z.val z.property)
    let t := F.mkQ.comp u
    have : Finite (range t) := by
      apply finite_range_of_ker t q (range w)
      intro z hz
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero A).mp hz
      have hk : u z - f x ∈ ker α := by
        rw [mem_ker, map_sub, he, hcomm, hx, sub_self]
      refine ⟨⟨_, hk⟩, ?_⟩
      change F.mkQ (u z - f x) = F.mkQ (u z)
      rw [map_sub, show F.mkQ (f x) = 0 from
        (Submodule.Quotient.mk_eq_zero F).mpr (mem_range_self _ _), sub_zero]
    let r := G.mkQ.comp α
    have : Finite (range r) := inferInstanceAs (Finite {x // x ∈ range r})
    have : Finite (range F.mkQ) := by
      apply finite_range_of_ker F.mkQ r (range t)
      intro x hx
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero G).mp hx
      have hd : (x, y) ∈ D := sub_eq_zero.mpr hy.symm
      exact ⟨⟨_, hd⟩, rfl⟩
    exact finite_of_range _ F.mkQ_surjective

end B0193
