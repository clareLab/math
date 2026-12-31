module

public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Topology Filter
open scoped Pointwise

section Kernel

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

theorem cocycle_one_mem (σ : G → V →ₗ[K] V) (h1 : ∀ y, σ 1 y = y) (N : AddSubgroup V)
    (e : G → V) (he : ∀ g h, e (g * h) - e g - σ g (e h) ∈ N) : e 1 ∈ N := by
  have h := he 1 1
  rw [mul_one, h1, sub_self, zero_sub] at h
  exact neg_mem_iff.mp h

def cocycleKernel (σ : G → V →ₗ[K] V) (h1 : ∀ y, σ 1 y = y)
    (hmul : ∀ g h y, σ (g * h) y = σ g (σ h y)) (N : AddSubgroup V)
    (hN : ∀ g, ∀ y ∈ N, σ g y ∈ N) (e : G → V)
    (he : ∀ g h, e (g * h) - e g - σ g (e h) ∈ N) : Subgroup G where
  carrier := {g | e g ∈ N}
  one_mem' := cocycle_one_mem σ h1 N e he
  mul_mem' := by
    intro a b ha hb
    show e (a * b) ∈ N
    have h := N.add_mem (N.add_mem (he a b) ha) (hN a _ hb)
    convert h using 1
    abel
  inv_mem' := by
    intro a ha
    show e a⁻¹ ∈ N
    have h := he a a⁻¹
    rw [mul_inv_cancel] at h
    have h' : σ a (e a⁻¹) ∈ N := by
      have := N.sub_mem (N.sub_mem (cocycle_one_mem σ h1 N e he) ha) h
      convert this using 1
      abel
    have h'' := hN a⁻¹ _ h'
    rwa [← hmul, inv_mul_cancel, h1] at h''

theorem mem_cocycleKernel (σ : G → V →ₗ[K] V) (h1 : ∀ y, σ 1 y = y)
    (hmul : ∀ g h y, σ (g * h) y = σ g (σ h y)) (N : AddSubgroup V)
    (hN : ∀ g, ∀ y ∈ N, σ g y ∈ N) (e : G → V)
    (he : ∀ g h, e (g * h) - e g - σ g (e h) ∈ N) (g : G) :
    g ∈ cocycleKernel σ h1 hmul N hN e he ↔ e g ∈ N := Iff.rfl

end Kernel

section Decomposition

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem frobenius_mem_stabilizer (p : PrimeIdeal F) (P : Ideal (𝓞 L)) (hP : P.IsPrime)
    (hl : P.LiesOver p.asIdeal) (φ : Gal(L/F))
    (hφ : ∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) :
    φ ∈ MulAction.stabilizer Gal(L/F) P :=
  MulAction.mem_stabilizer_iff.mpr ((decomposition_by_frobenius F L p P hP hl φ hφ φ).mpr
    ⟨1, one_mem _, φ, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers φ),
      (one_mul φ).symm⟩)

theorem decomposition_mem_of_closed (p : PrimeIdeal F) (P : Ideal (𝓞 L)) (hP : P.IsPrime)
    (hl : P.LiesOver p.asIdeal) (φ : Gal(L/F))
    (hφ : ∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P)
    (H : Subgroup (MulAction.stabilizer Gal(L/F) P))
    (hH : IsClosed (H : Set (MulAction.stabilizer Gal(L/F) P)))
    (hφH : (⟨φ, frobenius_mem_stabilizer p P hP hl φ hφ⟩ :
      MulAction.stabilizer Gal(L/F) P) ∈ H)
    (hI : ∀ g : MulAction.stabilizer Gal(L/F) P, g.1 ∈ P.inertia Gal(L/F) → g ∈ H)
    (g : MulAction.stabilizer Gal(L/F) P) : g ∈ H := by
  have hφD := frobenius_mem_stabilizer p P hP hl φ hφ
  obtain ⟨s, hs, t, ht, e⟩ :=
    (decomposition_by_frobenius F L p P hP hl φ hφ g.1).mp (MulAction.mem_stabilizer_iff.mp g.2)
  have hsD : s ∈ MulAction.stabilizer Gal(L/F) P :=
    MulAction.mem_stabilizer_iff.mpr ((decomposition_by_frobenius F L p P hP hl φ hφ s).mpr
      ⟨s, hs, 1, one_mem _, (mul_one s).symm⟩)
  have htD : t ∈ MulAction.stabilizer Gal(L/F) P := by
    have h : t = s⁻¹ * g.1 := by rw [e, inv_mul_cancel_left]
    rw [h]
    exact mul_mem (inv_mem hsD) g.2
  have hg : g = ⟨s, hsD⟩ * ⟨t, htD⟩ := Subtype.ext e
  rw [hg]
  refine mul_mem (hI _ hs) ?_
  have himg : ((↑) : MulAction.stabilizer Gal(L/F) P → Gal(L/F)) ''
      ((Subgroup.zpowers (⟨φ, hφD⟩ : MulAction.stabilizer Gal(L/F) P)) : Set _) =
      ((Subgroup.zpowers φ : Subgroup Gal(L/F)) : Set Gal(L/F)) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨φ, hφD⟩ ^ k, ⟨k, rfl⟩, by simp⟩
  have hcl : (⟨t, htD⟩ : MulAction.stabilizer Gal(L/F) P) ∈
      closure ((Subgroup.zpowers (⟨φ, hφD⟩ : MulAction.stabilizer Gal(L/F) P)) : Set _) := by
    rw [closure_subtype, himg, ← Subgroup.topologicalClosure_coe]
    exact ht
  exact closure_minimal (SetLike.coe_subset_coe.mpr (Subgroup.zpowers_le.mpr hφH)) hH hcl

end Decomposition

theorem solve_fixed {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] V) (hf : ∀ y, f y = y → y = 0) (b : V) : ∃ x, f x - x = b := by
  have inj : Function.Injective (f - (LinearMap.id : V →ₗ[K] V)) := by
    intro a c hac
    simp only [LinearMap.sub_apply, LinearMap.id_apply] at hac
    have h : f (a - c) = a - c := by
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
      exact hac
    exact sub_eq_zero.mp (hf _ h)
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp inj b
  exact ⟨x, by simpa using hx⟩

theorem unramified_coboundary : Statements.UnramifiedCoboundary := by
  intro F L _ _ _ _ _ p P hP hl D φ hφ K V _ _ _ _ _ _ _ σ h1 hmul hcont hI hfix u hu hcoc
  constructor
  · rintro ⟨x, hx⟩ g hg
    rw [hx g, hI g.1 hg x, sub_self]
  · intro hu0
    have hφD := frobenius_mem_stabilizer p P hP hl φ hφ
    obtain ⟨x, hx⟩ := solve_fixed (σ φ) hfix (u ⟨φ, hφD⟩)
    let e : D → V := fun g => u g - (σ g.1 x - x)
    have he : ∀ g h : D, e (g * h) - e g - σ g.1 (e h) ∈ (⊥ : AddSubgroup V) := by
      intro g h
      rw [AddSubgroup.mem_bot]
      simp only [e, map_sub, hcoc, Subgroup.coe_mul, hmul]
      abel
    have hN : ∀ g : D, ∀ y ∈ (⊥ : AddSubgroup V), σ g.1 y ∈ (⊥ : AddSubgroup V) := by
      intro g y hy
      rw [AddSubgroup.mem_bot] at hy ⊢
      rw [hy, map_zero]
    let H := cocycleKernel (fun g : D => σ g.1) h1 (fun g h y => hmul g.1 h.1 y) ⊥ hN e he
    have econt : Continuous e :=
      hu.sub (((hcont x).comp continuous_subtype_val).sub continuous_const)
    have hH : IsClosed (H : Set D) := by
      have h : (H : Set D) = {g | e g = 0} := by
        ext g
        exact AddSubgroup.mem_bot
      rw [h]
      exact isClosed_eq econt continuous_const
    have hφH : (⟨φ, hφD⟩ : D) ∈ H := by
      show e ⟨φ, hφD⟩ ∈ (⊥ : AddSubgroup V)
      rw [AddSubgroup.mem_bot]
      simp only [e, hx, sub_self]
    have hIH : ∀ g : D, g.1 ∈ P.inertia Gal(L/F) → g ∈ H := by
      intro g hg
      show e g ∈ (⊥ : AddSubgroup V)
      rw [AddSubgroup.mem_bot]
      simp only [e, hu0 g hg, hI g.1 hg x, sub_self]
    refine ⟨x, fun g => ?_⟩
    have h : e g ∈ (⊥ : AddSubgroup V) := decomposition_mem_of_closed p P hP hl φ hφ H hH hφH hIH g
    rw [AddSubgroup.mem_bot] at h
    exact sub_eq_zero.mp h

theorem unramified_lifting : Statements.UnramifiedLifting := by
  intro F L _ _ _ _ _ p P hP hl D φ hφ K V _ _ _ _ _ _ σ h1 hmul hcont hI hfix T N hNT hNo hT
    hNs w hwT hw hwl hwI
  have hφD := frobenius_mem_stabilizer p P hP hl φ hφ
  obtain ⟨x, hx⟩ := solve_fixed (σ φ) hfix (w ⟨φ, hφD⟩)
  let u : D → V := fun g => σ g.1 x - x
  have ucont : Continuous u := ((hcont x).comp continuous_subtype_val).sub continuous_const
  have hu : ∀ g h : D, u (g * h) - u g - σ g.1 (u h) = 0 := by
    intro g h
    simp only [u, map_sub, Subgroup.coe_mul, hmul]
    abel
  have huT : ∀ g h : D, u (g * h) - u g - σ g.1 (u h) ∈ T := fun g h => by
    rw [hu g h]
    exact T.zero_mem
  let H₁ := cocycleKernel (fun g : D => σ g.1) h1 (fun g h y => hmul g.1 h.1 y) T hT u huT
  have hTo : IsOpen (T : Set V) := AddSubgroup.isOpen_mono hNT hNo
  have hH₁ : IsClosed (H₁ : Set D) := Subgroup.isClosed_of_isOpen _ (hTo.preimage ucont)
  have hφ₁ : (⟨φ, hφD⟩ : D) ∈ H₁ := by
    show u ⟨φ, hφD⟩ ∈ T
    simp only [u, hx]
    exact hwT _
  have hI₁ : ∀ g : D, g.1 ∈ P.inertia Gal(L/F) → g ∈ H₁ := by
    intro g hg
    show u g ∈ T
    simp only [u, hI g.1 hg x, sub_self]
    exact T.zero_mem
  let e : D → V := fun g => w g - u g
  have he : ∀ g h : D, e (g * h) - e g - σ g.1 (e h) ∈ N := by
    intro g h
    have h' : e (g * h) - e g - σ g.1 (e h) =
        (w (g * h) - w g - σ g.1 (w h)) - (u (g * h) - u g - σ g.1 (u h)) := by
      simp only [e, map_sub]
      abel
    rw [h', hu g h, sub_zero]
    exact hw g h
  let H₂ := cocycleKernel (fun g : D => σ g.1) h1 (fun g h y => hmul g.1 h.1 y) N hNs e he
  have hH₂o : IsOpen (H₂ : Set D) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hg' : e g ∈ N := hg
    have lim : Tendsto (fun h => u h - u g) (𝓝 g) (𝓝 0) := by
      simpa using (ucont.tendsto g).sub_const (u g)
    filter_upwards [hwl g, lim.eventually_mem (hNo.mem_nhds N.zero_mem)] with h h₁ h₂
    show e h ∈ N
    have h₃ : e h = e g + (w h - w g) - (u h - u g) := by
      simp only [e]
      abel
    rw [h₃]
    exact N.sub_mem (N.add_mem hg' h₁) h₂
  have hH₂ : IsClosed (H₂ : Set D) := Subgroup.isClosed_of_isOpen _ hH₂o
  have hφ₂ : (⟨φ, hφD⟩ : D) ∈ H₂ := by
    show e ⟨φ, hφD⟩ ∈ N
    simp only [e, u, hx, sub_self]
    exact N.zero_mem
  have hI₂ : ∀ g : D, g.1 ∈ P.inertia Gal(L/F) → g ∈ H₂ := by
    intro g hg
    show e g ∈ N
    simp only [e, u, hI g.1 hg x, sub_self, sub_zero]
    exact hwI g hg
  exact ⟨x, fun g => decomposition_mem_of_closed p P hP hl φ hφ H₁ hH₁ hφ₁ hI₁ g,
    fun g => decomposition_mem_of_closed p P hP hl φ hφ H₂ hH₂ hφ₂ hI₂ g⟩

end B0198.RamifiedCharacters
