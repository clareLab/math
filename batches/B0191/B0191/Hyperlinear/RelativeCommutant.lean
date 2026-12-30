module

public import B0191.Hyperlinear.ScalarCommutant
public import B0191.Hyperlinear.KazhdanGenerators

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Statements Filter Topology

variable {G : Type} [Group G] {H : Subgroup G}

namespace UnitaryModel

variable (U : UnitaryModel G)

def restrict (H : Subgroup G) : UnitaryModel H where
  size := U.size
  positive := U.positive
  unitary n g := U.unitary n g
  identity := U.identity
  multiplicative g h := U.multiplicative g h

def commutant (H : Subgroup G) : Subgroup (UnitaryUltraproduct U.size) :=
  Subgroup.centralizer (U.toMonoidHom '' (H : Set G))

theorem mem_commutant {x : UnitaryUltraproduct U.size} :
    x ∈ U.commutant H ↔ ∀ a ∈ H, Commute (U.toMonoidHom a) x := by
  rw [commutant, Subgroup.mem_centralizer_iff]
  exact ⟨fun h a ha => h _ ⟨a, ha, rfl⟩, fun h _ ⟨a, ha, he⟩ => he ▸ (h a ha).eq⟩

theorem inv_conj_mem_commutant {t : G} (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H)
    {x : UnitaryUltraproduct U.size} (hx : x ∈ U.commutant H) :
    (U.toMonoidHom t)⁻¹ * x * U.toMonoidHom t ∈ U.commutant H := by
  apply (U.mem_commutant).mpr
  intro a ha
  have he := ((U.mem_commutant.mp hx) _ (ht a ha)).eq
  rw [map_mul, map_mul, map_inv] at he
  have hh := congrArg (fun y => (U.toMonoidHom t)⁻¹ * y * U.toMonoidHom t) he
  simpa only [Commute, SemiconjBy, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one] using hh

theorem mem_commutant_iff {x : UnitarySequence U.size} :
    unitaryClass x ∈ U.commutant H ↔ ∀ a : H,
      Filter.Tendsto (fun n => unitaryDistance (U.unitary n a * x n)
        (x n * U.unitary n a)) (hyperfilter ℕ) (nhds 0) := by
  rw [U.mem_commutant]
  have he (a : G) : Commute (U.toMonoidHom a) (unitaryClass x) ↔
      Filter.Tendsto (fun n => unitaryDistance (U.unitary n a * x n)
        (x n * U.unitary n a)) (hyperfilter ℕ) (nhds 0) := by
    let y : UnitarySequence U.size := fun n => U.unitary n a
    change unitaryClass y * unitaryClass x = unitaryClass x * unitaryClass y ↔ _
    rw [← map_mul, ← map_mul, unitaryClass_eq_iff]
    rfl
  exact ⟨fun h a => (he a).mp (h a a.property), fun h a ha => (he a).mpr (h ⟨a, ha⟩)⟩

end UnitaryModel

theorem exists_strict_inclusion [Countable G] (hT : B0062.Statements.HasPropertyT G)
    (hH : IsInfranormal H) (hG : IsHyperlinear G)
    (hn : ¬ (Subgroup.centralizer (H : Set G)).Normal) :
    ∃ (U : UnitaryModel G) (S : Finset G), U.HasScalarCommutant ∧
      Subgroup.closure (S : Set G) = ⊤ ∧ (∀ t ∈ S, ∀ a ∈ H, t * a * t⁻¹ ∈ H) ∧
      (∀ t ∈ S, ∀ x ∈ U.commutant H,
        (U.toMonoidHom t)⁻¹ * x * U.toMonoidHom t ∈ U.commutant H) ∧
      ∃ t ∈ S, ∃ x ∈ U.commutant H,
        U.toMonoidHom t * x * (U.toMonoidHom t)⁻¹ ∉ U.commutant H := by
  classical
  obtain ⟨t, z, a, ht, hz, ha, he⟩ := exists_noncommuting_conjugate hH hn
  obtain ⟨F, hf, hc⟩ := exists_infranormal_generators hT hH
  let S := insert t F
  have hs : Subgroup.closure (S : Set G) = ⊤ :=
    top_unique (hc.ge.trans (Subgroup.closure_mono (show (F : Set G) ⊆ S from
      Finset.subset_insert _ _)))
  have hi (g) (hg : g ∈ S) : ∀ b ∈ H, g * b * g⁻¹ ∈ H := by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ht
    exact hf _ hg
  let y := t * z * t⁻¹
  have hb : a * y * (y * a)⁻¹ ≠ 1 := fun h => he (mul_inv_eq_one.mp h)
  obtain ⟨U, hu, hb'⟩ := exists_scalar_model hT hG hb
  refine ⟨U, S, hu, hs, hi, fun g hg _ hx => U.inv_conj_mem_commutant (hi g hg) hx,
    t, Finset.mem_insert_self _ _, U.toMonoidHom z, U.mem_commutant.mpr ?_, ?_⟩
  · intro b h
    exact (show Commute b z from Subgroup.mem_centralizer_iff.mp hz b h).map U.toMonoidHom
  · intro h
    apply hb'
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
    simp only [y, map_mul, map_inv]
    exact ((U.mem_commutant.mp h) a ha).eq

end

end B0191
