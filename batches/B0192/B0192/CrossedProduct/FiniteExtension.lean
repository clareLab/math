module

public import B0192.CrossedProduct.VirtualFreeness

public section

namespace B0192

variable {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]

theorem fg_inter_ker_of_isLeftCoherent (h : IsLeftCoherent R)
    {V : Submodule R M} (hv : V.FG) (f : M →ₗ[R] R) : (V ⊓ f.ker).FG := by
  have : Module.Finite R V := Module.Finite.of_fg hv
  have he : (f.comp V.subtype).ker.map V.subtype = V ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  rw [← he]
  exact (fg_ker_of_isLeftCoherent h _).map _

theorem fg_ker_of_finite_family {ι : Type*} [Finite ι] [Module.Finite R M]
    (h : IsLeftCoherent R) (f : ι → M →ₗ[R] R) (V : Submodule R M)
    (hv : ∀ x, x ∈ V ↔ ∀ i, f i x = 0) : V.FG := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) :
      ∃ W : Submodule R M, W.FG ∧ ∀ x, x ∈ W ↔ ∀ i ∈ s, f i x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, Module.Finite.fg_top, by simp⟩
    | insert i s _ ih =>
      obtain ⟨W, hw, he⟩ := ih
      refine ⟨_, fg_inter_ker_of_isLeftCoherent h hw (f i), fun x => ?_⟩
      simp only [Submodule.mem_inf, LinearMap.mem_ker, he, Finset.forall_mem_insert, and_comm]
  obtain ⟨W, hw, he⟩ := aux Finset.univ
  have : V = W := by ext x; simp [hv, he]
  exact this.symm ▸ hw

theorem isLeftCoherent_of_finite_extension [Module R S] [IsScalarTower R S S]
    [Module.Finite R S] (h : IsLeftCoherent R)
    {ι : Type*} [Finite ι] (p : ι → S →ₗ[R] R)
    (hp : ∀ x : S, (∀ i, p i x = 0) → x = 0) : IsLeftCoherent S := by
  intro I hI
  have : Module.Finite S I := Module.Finite.of_fg hI
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S I
  apply Module.finitePresentation_of_free_of_surjective f hf
  have : Module.Finite R (Fin n → S) := Module.Finite.trans S _
  let g := (I.subtype.comp f).restrictScalars R
  apply Submodule.FG.of_restrictScalars R
  apply fg_ker_of_finite_family h (fun i => (p i).comp g)
  intro x
  change f x = 0 ↔ ∀ i, p i (f x).val = 0
  exact ⟨fun hx i => by rw [hx, Submodule.coe_zero, map_zero],
    fun hx => Subtype.ext (hp _ hx)⟩

end B0192
