module

public import B0081.Galois.FiniteSets

@[expose] public noncomputable section

namespace B0081

universe u

open IntermediateField MulAction

variable (k D : Type u) [Field k] [Field D] [Algebra k D]

section Transitive

variable (S : Type u) [MulAction (D ≃ₐ[k] D) S]

variable {k D S} in
theorem apply_eq_of_smul_eq {s : S} {c : D} (hc : c ∈ fixedField (stabilizer (D ≃ₐ[k] D) s))
    {g g' : D ≃ₐ[k] D} (h : g • s = g' • s) : g c = g' c := by
  have hm : g⁻¹ * g' ∈ stabilizer (D ≃ₐ[k] D) s := by
    rw [mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
  have h1 := congrArg g ((mem_fixedField_iff _ c).mp hc _ hm)
  rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h1
  exact h1.symm

def equivariantMapsEvalHom (s : S) :
    equivariantMaps k D S →ₐ[k] fixedField (stabilizer (D ≃ₐ[k] D) s) where
  toFun f := ⟨f.1 s, (mem_fixedField_iff _ _).mpr fun h hh ↦ by
    rw [← f.2 h s, mem_stabilizer_iff.mp hh]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem equivariantMapsEvalHom_bijective (s : S)
    (hS : ∀ t : S, ∃ g : D ≃ₐ[k] D, g • s = t) :
    Function.Bijective (equivariantMapsEvalHom k D S s) := by
  constructor
  · intro f f' h
    have h' : f.1 s = f'.1 s := congrArg Subtype.val h
    refine Subtype.ext (funext fun t ↦ ?_)
    obtain ⟨g, rfl⟩ := hS t
    rw [f.2 g, f'.2 g, h']
  · intro c
    let F : S → D := fun t ↦ (hS t).choose c
    have hF : F ∈ equivariantMaps k D S := by
      intro h t
      have e1 := (hS (h • t)).choose_spec
      have e2 := (hS t).choose_spec
      have : (hS (h • t)).choose • s = (h * (hS t).choose) • s := by rw [mul_smul, e2, e1]
      exact apply_eq_of_smul_eq c.2 this
    refine ⟨⟨F, hF⟩, Subtype.ext ?_⟩
    change (hS s).choose c = c
    have : (hS s).choose • s = (1 : D ≃ₐ[k] D) • s := by rw [(hS s).choose_spec, one_smul]
    rw [apply_eq_of_smul_eq c.2 this, AlgEquiv.one_apply]

def equivariantMapsTransitiveEquiv (s : S) (hS : ∀ t : S, ∃ g : D ≃ₐ[k] D, g • s = t) :
    equivariantMaps k D S ≃ₐ[k] fixedField (stabilizer (D ≃ₐ[k] D) s) :=
  AlgEquiv.ofBijective _ (equivariantMapsEvalHom_bijective k D S s hS)

def equivariantMapsQuotientEquiv (H : Subgroup (D ≃ₐ[k] D)) :
    equivariantMaps k D ((D ≃ₐ[k] D) ⧸ H) ≃ₐ[k] fixedField H :=
  (equivariantMapsTransitiveEquiv k D _ ((1 : D ≃ₐ[k] D) : (D ≃ₐ[k] D) ⧸ H)
    (fun t ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
      exact ⟨g, by rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]⟩)).trans
    (equivOfEq (by rw [stabilizer_quotient]))

end Transitive

end B0081
