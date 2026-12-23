module

public import B0040.Analysis.Operator
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0064

open B0040

theorem exists_finite_orderOf {G : Type*} [Group G] [Group.FG G] {m : ℕ} (hm : 0 < m) {g : G}
    (hg : g ^ m = 1) {d : ℕ} (ψ : G →* GL (Fin d) ℂ) (hψ : orderOf (ψ g) = m) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (χ : G →* F), orderOf (χ g) = m := by
  have hne : ∀ q : m.primeFactors, ψ (g ^ (m / (q : ℕ))) ≠ 1 := fun q => by
    have hq := Nat.mem_primeFactors.mp q.2
    rw [map_pow]
    exact pow_ne_one_of_lt_orderOf (Nat.div_pos (Nat.le_of_dvd hm hq.2.1) hq.1.pos).ne'
      (by rw [hψ]; exact Nat.div_lt_self hm hq.1.one_lt)
  choose F iG iF χ hχ using fun q : m.primeFactors => malcev ψ (hne q)
  let _ : ∀ q, Group (F q) := iG
  have _ : ∀ q, Finite (F q) := iF
  refine ⟨(q : m.primeFactors) → F q, inferInstance, inferInstance, MonoidHom.pi χ, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by rw [← map_pow, hg, map_one]) ?_
  intro q hq hqm h
  have hmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩
  apply hχ ⟨q, hmem⟩
  have e := congrFun h ⟨q, hmem⟩
  rw [← map_pow] at e
  exact e

theorem exists_units_injective (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] :
    ∃ (d : ℕ) (f : Aˣ →* GL (Fin d) ℂ), Function.Injective f := by
  let b := Module.finBasis ℂ A
  refine ⟨Module.finrank ℂ A, Units.map (Algebra.leftMulMatrix b).toMonoidHom, fun u v h => ?_⟩
  exact Units.ext (Algebra.leftMulMatrix_injective b
    (congrArg (fun x : GL (Fin (Module.finrank ℂ A)) ℂ =>
      (x : Matrix (Fin (Module.finrank ℂ A)) (Fin (Module.finrank ℂ A)) ℂ)) h))

theorem exists_unitary_orderOf {G : Type*} [Group G] {F : Type} [Group F] [Finite F]
    (χ : G →* F) {g : G} {m : ℕ} (h : orderOf (χ g) = m) :
    ∃ (d : ℕ) (φ : G →* Matrix.unitaryGroup (Fin d) ℂ), orderOf (φ g) = m := by
  classical
  have := Fintype.ofFinite F
  have hinj : Function.Injective (permRep (F := F)) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    by_contra h1
    exact permRep_ne_one h1 ha
  refine ⟨Fintype.card F, permRep.comp χ, ?_⟩
  rw [MonoidHom.comp_apply, orderOf_injective _ hinj, h]

end B0064
