module

public import B0136.Free
public import B0136.Isomorphism
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

namespace B0136

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_character_eq (χ : Multiplicative (Fin 3 → ZMod 2) →* ℤˣ) :
    ∃ l : Space, ∀ g, (χ g : ℤ) = sign (dot l (toSpace g)) := by
  let toZModTwo : ℤˣ → ZMod 2 := fun u => if u = 1 then 0 else 1
  have htoZModTwo : ∀ u : ℤˣ, sign (toZModTwo u) = u := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · decide
  have hsingle : ∀ (j : Fin 3) (c : ZMod 2),
      (χ (Multiplicative.ofAdd (Pi.single j c)) : ℤ) =
        sign (toZModTwo (χ (Multiplicative.ofAdd (Pi.single j 1))) * c) := by
    intro j c
    rcases zmod_two_cases c with rfl | rfl
    · simp [sign_zero]
    · rw [mul_one, htoZModTwo]
  refine ⟨(toZModTwo (χ (Multiplicative.ofAdd (Pi.single 0 1))),
    toZModTwo (χ (Multiplicative.ofAdd (Pi.single 1 1))),
    toZModTwo (χ (Multiplicative.ofAdd (Pi.single 2 1)))), fun g => ?_⟩
  have hg : g = Multiplicative.ofAdd (Pi.single 0 (Multiplicative.toAdd g 0) : Fin 3 → ZMod 2) *
      Multiplicative.ofAdd (Pi.single 1 (Multiplicative.toAdd g 1) : Fin 3 → ZMod 2) *
      Multiplicative.ofAdd (Pi.single 2 (Multiplicative.toAdd g 2) : Fin 3 → ZMod 2) := by
    apply Multiplicative.toAdd.injective
    funext j
    fin_cases j <;> simp
  conv_lhs => rw [hg]
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hsingle, hsingle, hsingle]
  simp only [dot, toSpace, sign_add]

theorem mem_iInf_eigenspace_latticeRepresentation (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2))
    (l : Space) (Z : latticeOfMatrix A) :
    Z ∈ ⨅ g, Module.End.eigenspace (latticeRepresentation A g) (sign (dot l (toSpace g))) ↔
      ∀ k : Space × ι, k.1 ≠ l → (Z : Space × ι → ℤ) k = 0 := by
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  constructor
  · intro h k hk
    obtain ⟨t, ht⟩ := exists_dot_ne k.1 l hk
    obtain ⟨g, rfl⟩ := toSpace_surjective t
    have h1 := congrFun (congrArg Subtype.val (h g)) k
    rw [latticeRepresentation_apply_coe, Submodule.coe_smul, signRepresentation_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    have hs : sign (dot k.1 (toSpace g)) = -sign (dot l (toSpace g)) := by
      revert ht
      generalize dot k.1 (toSpace g) = a
      generalize dot l (toSpace g) = b
      revert a b
      decide
    rw [hs] at h1
    have h2 : sign (dot l (toSpace g)) = 1 ∨ sign (dot l (toSpace g)) = -1 := by
      unfold sign
      split_ifs <;> simp
    rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> omega
  · intro h g
    apply Subtype.ext
    funext k
    rw [latticeRepresentation_apply_coe, Submodule.coe_smul, signRepresentation_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hk : k.1 = l
    · rw [hk]
    · rw [h k hk, mul_zero, mul_zero]

theorem finrank_iInf_eigenspace_latticeRepresentation
    (A : Matrix (Plane × ι) (Plane × ι) (ZMod 2)) (l : Space) :
    Module.finrank ℤ
      ↥(⨅ g, Module.End.eigenspace (latticeRepresentation A g) (sign (dot l (toSpace g)))) =
      Fintype.card ι := by
  set E := ⨅ g, Module.End.eigenspace (latticeRepresentation A g) (sign (dot l (toSpace g)))
  let ψ : E →ₗ[ℤ] (ι → ℤ) :=
    { toFun := fun Z => blockProj l ((Z : latticeOfMatrix A) : Space × ι → ℤ)
      map_add' := fun Z W => rfl
      map_smul' := fun c Z => rfl }
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ
    have hmem := (mem_iInf_eigenspace_latticeRepresentation A l Z).1 Z.2
    apply Subtype.ext
    apply Subtype.ext
    funext k
    by_cases hk : k.1 = l
    · have := congrFun hZ k.2
      simp only [ψ, Pi.zero_apply] at this
      rw [show k = (l, k.2) by rw [← hk]]
      exact this
    · exact hmem k hk
  let vec : (ι → ℤ) →ₗ[ℤ] (Space × ι → ℤ) :=
    { toFun := fun c k => if k.1 = l then 2 * c k.2 else 0
      map_add' := fun c d => by
        funext k
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c d => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hvecA : ∀ c, vec c ∈ latticeOfMatrix A := by
    intro c
    have : vec c = (2 : ℤ) • (fun k => if k.1 = l then c k.2 else 0) := by
      funext k
      simp only [vec, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [this]
    exact two_smul_mem A _
  have hvecE : ∀ c, (⟨vec c, hvecA c⟩ : latticeOfMatrix A) ∈ E := by
    intro c
    refine (mem_iInf_eigenspace_latticeRepresentation A l _).2 fun k hk => ?_
    simp [vec, hk]
  let φ : (ι → ℤ) →ₗ[ℤ] E :=
    { toFun := fun c => ⟨⟨vec c, hvecA c⟩, hvecE c⟩
      map_add' := fun c d => by
        apply Subtype.ext
        apply Subtype.ext
        exact map_add vec c d
      map_smul' := fun c d => by
        apply Subtype.ext
        apply Subtype.ext
        exact map_smul vec c d }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i
    have := congrFun (congrArg (fun Z : E => ((Z : latticeOfMatrix A) : Space × ι → ℤ)) hc)
      (l, i)
    simpa [φ, vec] using this
  apply le_antisymm
  · have := LinearMap.finrank_le_finrank_of_injective hψ
    rwa [Module.finrank_fintype_fun_eq_card] at this
  · have := LinearMap.finrank_le_finrank_of_injective hφ
    rwa [Module.finrank_fintype_fun_eq_card] at this

end B0136
