module

public import B0196.Wreath.Derived
public import B0196.Wreath.Linear
public import B0196.Wreath.ResiduallyFinite
public import Mathlib.GroupTheory.Solvable

@[expose] public section

namespace B0196

open Statements Matrix

universe w

noncomputable section

instance iteratedWreath.instSubsingleton : Subsingleton (iteratedWreath 0).1 :=
  inferInstanceAs (Subsingleton PUnit)

def iteratedWreathSuccEquiv (n : ℕ) :
    (iteratedWreath (n + 1)).1 ≃* restrictedWreath (iteratedWreath n).1 :=
  MulEquiv.refl _

namespace restrictedWreath

variable {A : Type*} [Group A]

theorem shift_ne_one : (shift : restrictedWreath A) ≠ 1 := by
  intro h
  have := congrArg (fun g : restrictedWreath A => (g : A ≀ᵣ Multiplicative ℤ).right) h
  simp only [shift, shiftHom_right, one_right] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by simp)

theorem exists_noncomm {a : A} (ha : a ≠ 1) :
    ∃ g h : restrictedWreath A, g * h ≠ h * g := by
  refine ⟨shift, single 1 a, fun hc => ha ?_⟩
  have hconj : shift * single 1 a * shift⁻¹ = single (Multiplicative.ofAdd 1) a := by
    rw [shift, shiftHom_conj, mul_one]
  rw [hc, mul_inv_cancel_right] at hconj
  have := congrArg (fun g : restrictedWreath A => (g : A ≀ᵣ Multiplicative ℤ).left 1) hconj
  simp only [single_left, Pi.mulSingle_eq_same] at this
  rw [this, Pi.mulSingle_eq_of_ne]
  intro h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by simp)

end restrictedWreath

theorem iteratedWreath_ne_one {n : ℕ} (hn : 1 ≤ n) : ∃ g : (iteratedWreath n).1, g ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨restrictedWreath.shift, restrictedWreath.shift_ne_one⟩

theorem iteratedWreath_noncomm {n : ℕ} (hn : 2 ≤ n) :
    ∃ g h : (iteratedWreath n).1, g * h ≠ h * g := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, ha⟩ := iteratedWreath_ne_one (n := m) (by omega)
  exact restrictedWreath.exists_noncomm ha

theorem derivedSeries_iteratedWreath (n : ℕ) :
    Subgroup.derivedSeries (iteratedWreath n).1 n = ⊥ := by
  induction n with
  | zero =>
    exact Subgroup.eq_bot_of_subsingleton _
  | succ n ih => exact restrictedWreath.derivedSeries_succ_eq_bot ih

theorem derivedSeries_iteratedWreath_ne_bot (n : ℕ) :
    Subgroup.derivedSeries (iteratedWreath (n + 1)).1 n ≠ ⊥ := by
  induction n with
  | zero =>
    intro h
    obtain ⟨g, hg⟩ := iteratedWreath_ne_one (n := 1) le_rfl
    have hm : g ∈ Subgroup.derivedSeries (iteratedWreath 1).1 0 := Subgroup.mem_top g
    rw [h, Subgroup.mem_bot] at hm
    exact hg hm
  | succ n ih => exact restrictedWreath.derivedSeries_succ_ne_bot ih

theorem exists_generating_iteratedWreath (n : ℕ) :
    ∃ S : Finset (iteratedWreath n).1, S.card ≤ n ∧
      Subgroup.closure (S : Set (iteratedWreath n).1) = ⊤ := by
  induction n with
  | zero =>
    exact ⟨∅, le_rfl, eq_top_iff.mpr fun g _ => by
      rw [Subsingleton.elim g 1]; exact one_mem _⟩
  | succ n ih =>
    obtain ⟨S, hS, hc⟩ := ih
    exact restrictedWreath.exists_generating_finset S hS hc

instance isSolvable_iteratedWreath (n : ℕ) : Group.IsSolvable (iteratedWreath n).1 :=
  ⟨⟨n, derivedSeries_iteratedWreath n⟩⟩

def IteratedWreathProperties : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    (∃ S : Finset (iteratedDiagramGroup n), S.card ≤ n ∧
      Subgroup.closure (↑S : Set (iteratedDiagramGroup n)) = ⊤) ∧
    Subgroup.derivedSeries (iteratedDiagramGroup n) n = ⊥ ∧
    Subgroup.derivedSeries (iteratedDiagramGroup n) (n - 1) ≠ ⊥ ∧
    (∀ f : thompsonF →* iteratedDiagramGroup n, ¬ Function.Injective f) ∧
    (3 ≤ n → ¬ Group.ResiduallyFinite (iteratedDiagramGroup n) ∧
      ∀ (k : Type w) [Field k] (d : ℕ) (ρ : iteratedDiagramGroup n →* GL (Fin d) k),
        ¬ Function.Injective ρ)) ∧
  Nonempty (iteratedDiagramGroup 1 ≃* Multiplicative ℤ) ∧
  Nonempty (iteratedDiagramGroup 2 ≃* restrictedWreath (Multiplicative ℤ)) ∧
  Nonempty (iteratedDiagramGroup 3 ≃* restrictedWreath (restrictedWreath (Multiplicative ℤ)))

theorem iteratedWreathDiagramGroups_of
    (hT : ∀ n, 1 ≤ n → Nonempty (iteratedDiagramGroup n ≃* (iteratedWreath n).1))
    (hF : ¬ Group.IsSolvable thompsonF) : IteratedWreathProperties.{w} := by
  refine ⟨fun n hn => ?_, ?_, ?_, ?_⟩
  · obtain ⟨e⟩ := hT n hn
    classical
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨S, hS, hc⟩ := exists_generating_iteratedWreath n
      refine ⟨S.image e.symm, Finset.card_image_le.trans hS, ?_⟩
      have hm := MonoidHom.map_closure e.symm.toMonoidHom (S : Set (iteratedWreath n).1)
      rw [hc, Subgroup.map_top_of_surjective _ e.symm.surjective] at hm
      rw [Finset.coe_image]
      exact hm.symm
    · have h := Subgroup.map_derivedSeries_le_derivedSeries e.toMonoidHom n
      rw [derivedSeries_iteratedWreath, le_bot_iff,
        Subgroup.map_eq_bot_iff_of_injective _ e.injective] at h
      exact h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      intro h
      have k := Subgroup.derivedSeries_le_map_derivedSeries (f := e.toMonoidHom) e.surjective m
      rw [Nat.add_sub_cancel] at h
      rw [h, Subgroup.map_bot, le_bot_iff] at k
      exact derivedSeries_iteratedWreath_ne_bot m k
    · intro f hf
      exact hF (Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom.comp f)
        (e.injective.comp hf))
    · intro h3
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨a, b, hab⟩ := iteratedWreath_noncomm (n := m) (by omega)
      let e' := e.trans (iteratedWreathSuccEquiv m)
      refine ⟨fun hR => ?_, fun k _ d ρ hρ => ?_⟩
      · rw [residuallyFinite_congr e', restrictedWreath_residuallyFinite_iff] at hR
        exact hab (hR.2 a b)
      · exact restrictedWreath_not_linear ⟨a, b, hab⟩ k d (ρ.comp e'.symm.toMonoidHom)
          (hρ.comp e'.symm.injective)
  · obtain ⟨e⟩ := hT 1 le_rfl
    exact ⟨(e.trans (iteratedWreathSuccEquiv 0)).trans restrictedWreath.equivOfSubsingleton⟩
  · obtain ⟨e⟩ := hT 2 (by omega)
    exact ⟨(e.trans (iteratedWreathSuccEquiv 1)).trans
      (restrictedWreath.congr ((iteratedWreathSuccEquiv 0).trans
        restrictedWreath.equivOfSubsingleton))⟩
  · obtain ⟨e⟩ := hT 3 (by omega)
    exact ⟨(e.trans (iteratedWreathSuccEquiv 2)).trans
      (restrictedWreath.congr ((iteratedWreathSuccEquiv 1).trans
        (restrictedWreath.congr ((iteratedWreathSuccEquiv 0).trans
          restrictedWreath.equivOfSubsingleton))))⟩

end

end B0196
