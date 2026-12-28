module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0175

open Module

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

def vanishingOutside (S : Finset ι) : Submodule 𝕜 (ι → 𝕜) where
  carrier := {f | ∀ x ∉ S, f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  smul_mem' a f hf x hx := by simp [hf x hx]

omit [Fintype ι] [DecidableEq ι] in
theorem pi_single_eq_smul {I : Type*} [DecidableEq I] (x : I) (a : 𝕜) :
    (Pi.single x a : I → 𝕜) = a • Pi.single x 1 := by
  funext y
  by_cases h : y = x
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

omit [DecidableEq ι] in
theorem finrank_le_card_of_vanishing (M : Submodule 𝕜 (ι → 𝕜)) (T : Finset ι)
    (h : ∀ f ∈ M, (∀ x ∈ T, f x = 0) → f = 0) : finrank 𝕜 M ≤ T.card := by
  let R : M →ₗ[𝕜] (T → 𝕜) :=
    { toFun := fun f x => (f : ι → 𝕜) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (h f f.2 fun x hx => congrFun hf ⟨x, hx⟩)
  have := LinearMap.finrank_le_finrank_of_injective hR
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

theorem exists_informationSet (K : Submodule 𝕜 (ι → 𝕜)) :
    ∃ I : Finset ι, I.card = finrank 𝕜 K ∧ ∀ f ∈ K, (∀ x ∈ I, f x = 0) → f = 0 := by
  classical
  have hex : ∃ n, ∃ I : Finset ι, I.card = n ∧ ∀ f ∈ K, (∀ x ∈ I, f x = 0) → f = 0 :=
    ⟨_, Finset.univ, rfl, fun f _ hf => funext fun x => hf x (Finset.mem_univ x)⟩
  obtain ⟨I, hI, hP⟩ := Nat.find_spec hex
  refine ⟨I, le_antisymm ?_ (finrank_le_card_of_vanishing K I hP), hP⟩
  by_contra hlt
  push Not at hlt
  let R : K →ₗ[𝕜] (I → 𝕜) :=
    { toFun := fun f x => (f : ι → 𝕜) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range R < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 := LinearMap.finrank_range_le R
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    omega
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ hrange
  have hx0 : ∃ x : I, g (Pi.single x 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hg0
    refine LinearMap.pi_ext fun x a => ?_
    rw [pi_single_eq_smul, map_smul, hc x]
    simp
  obtain ⟨x₀, hx₀⟩ := hx0
  have hP' : ∀ f ∈ K, (∀ x ∈ I.erase x₀, f x = 0) → f = 0 := by
    intro f hf hvan
    apply hP f hf
    have hRf : R ⟨f, hf⟩ = Pi.single x₀ (f x₀) := by
      funext x
      by_cases hx : x = x₀
      · subst hx
        simp [R]
      · rw [Pi.single_eq_of_ne hx]
        exact hvan x (Finset.mem_erase.2 ⟨fun h => hx (Subtype.ext h), x.2⟩)
    have hker : g (R ⟨f, hf⟩) = 0 := hg (LinearMap.mem_range_self R ⟨f, hf⟩)
    rw [hRf, pi_single_eq_smul, map_smul, smul_eq_mul] at hker
    have hfx : f x₀ = 0 := (mul_eq_zero.1 hker).resolve_right hx₀
    intro x hx
    by_cases h : x = x₀
    · subst h
      exact hfx
    · exact hvan x (Finset.mem_erase.2 ⟨h, hx⟩)
  have hmin := Nat.find_min' hex ⟨I.erase x₀, rfl, hP'⟩
  rw [Finset.card_erase_of_mem x₀.2, ← hI] at hmin
  have hpos : 0 < I.card := Finset.card_pos.2 ⟨x₀, x₀.2⟩
  omega

theorem card_mul_finrank_vanishingOutside_le {Q : Type*} [Fintype Q] (e : Q → ι ≃ ι)
    (K : Submodule 𝕜 (ι → 𝕜)) (hK : ∀ c, ∀ f ∈ K, (fun x => f (e c x)) ∈ K) (S : Finset ι)
    (k : ℕ) (hk : ∀ x, (Finset.univ.filter fun c => e c x ∈ S).card = k) :
    Fintype.card Q * finrank 𝕜 (K ⊓ vanishingOutside S : Submodule 𝕜 (ι → 𝕜)) ≤
      k * finrank 𝕜 K := by
  classical
  obtain ⟨I, hI, hP⟩ := exists_informationSet K
  have hc : ∀ c, finrank 𝕜 (K ⊓ vanishingOutside S : Submodule 𝕜 (ι → 𝕜)) ≤
      (I.filter fun x => e c x ∈ S).card := by
    intro c
    have hv : ∀ f ∈ (K ⊓ vanishingOutside S : Submodule 𝕜 (ι → 𝕜)),
        (∀ x ∈ (I.filter fun x => e c x ∈ S).image (e c), f x = 0) → f = 0 := by
      intro f hf hvan
      have hf1 := (Submodule.mem_inf.1 hf).1
      have hf2 := (Submodule.mem_inf.1 hf).2
      have hf' : (fun x => f (e c x)) = 0 := by
        refine hP _ (hK c f hf1) fun x hx => ?_
        by_cases hxS : e c x ∈ S
        · exact hvan _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hxS⟩))
        · exact hf2 _ hxS
      funext y
      have := congrFun hf' ((e c).symm y)
      simpa using this
    have h := finrank_le_card_of_vanishing _ _ hv
    rwa [Finset.card_image_of_injective _ (e c).injective] at h
  have hsum : ∑ c : Q, (I.filter fun x => e c x ∈ S).card = I.card * k := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter, hk, Finset.sum_const, smul_eq_mul]
  calc Fintype.card Q * finrank 𝕜 (K ⊓ vanishingOutside S : Submodule 𝕜 (ι → 𝕜))
      = ∑ _c : Q, finrank 𝕜 (K ⊓ vanishingOutside S : Submodule 𝕜 (ι → 𝕜)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ ∑ c : Q, (I.filter fun x => e c x ∈ S).card := Finset.sum_le_sum fun c _ => hc c
    _ = k * finrank 𝕜 K := by rw [hsum, hI, mul_comm]

end B0175
