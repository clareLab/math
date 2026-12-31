module

public import B0196.Wreath.Congr
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.NoncommCoprod

@[expose] public section

namespace B0196

open Statements
open scoped commutatorElement

noncomputable section

namespace restrictedWreath

variable {A : Type*} [Group A]

def baseSubgroup (K : Subgroup A) : Subgroup (restrictedWreath A) where
  carrier := {g | (g : A ≀ᵣ Multiplicative ℤ).right = 1 ∧
    ∀ i, (g : A ≀ᵣ Multiplicative ℤ).left i ∈ K}
  one_mem' := ⟨rfl, fun _ => K.one_mem⟩
  mul_mem' {g h} hg hh := by
    refine ⟨?_, fun i => ?_⟩
    · rw [mul_right, hg.1, hh.1, one_mul]
    · rw [mul_left]
      simp only [hg.1, inv_one, one_mul]
      exact K.mul_mem (hg.2 i) (hh.2 i)
  inv_mem' {g} hg := by
    refine ⟨?_, fun i => ?_⟩
    · rw [inv_right, hg.1, inv_one]
    · rw [inv_left]
      simp only [hg.1, one_mul]
      exact K.inv_mem (hg.2 i)

theorem derivedSeries_succ_le (n : ℕ) :
    Subgroup.derivedSeries (restrictedWreath A) (n + 1) ≤
      baseSubgroup (Subgroup.derivedSeries A n) := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero,
      Subgroup.commutator_le]
    intro g _ h _
    refine ⟨?_, fun _ => Subgroup.mem_top _⟩
    simp only [commutatorElement_def, mul_right, inv_right]
    rw [mul_comm ((g : A ≀ᵣ Multiplicative ℤ).right) ((h : A ≀ᵣ Multiplicative ℤ).right)]
    group
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ A n]
    refine (Subgroup.commutator_mono ih ih).trans ?_
    rw [Subgroup.commutator_le]
    intro g hg h hh
    refine ⟨?_, fun i => ?_⟩
    · simp [commutatorElement_def, hg.1, hh.1]
    · have hc := Subgroup.commutator_mem_commutator (hg.2 i) (hh.2 i)
      simpa [commutatorElement_def, hg.1, hh.1] using hc

theorem derivedSeries_succ_eq_bot {n : ℕ} (h : Subgroup.derivedSeries A n = ⊥) :
    Subgroup.derivedSeries (restrictedWreath A) (n + 1) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  have hm := derivedSeries_succ_le n hg
  rw [h] at hm
  exact restrictedWreath.ext (funext fun i => Subgroup.mem_bot.mp (hm.2 i)) hm.1

def pairHom : A × A →* restrictedWreath A :=
  MonoidHom.noncommCoprod (single (Multiplicative.ofAdd 1)) (single 1)
    (fun a b => commute_single (by decide) a b)

theorem pairHom_left_one (c d : A) :
    ((pairHom (c, d) : restrictedWreath A) : A ≀ᵣ Multiplicative ℤ).left
      (Multiplicative.ofAdd 1) = c := by
  simp [pairHom, MonoidHom.noncommCoprod_apply]

theorem derivedSeries_le_map (n : ℕ) :
    Subgroup.derivedSeries A n ≤
      ((Subgroup.derivedSeries (restrictedWreath A) (n + 1)).comap pairHom).map
        (MonoidHom.fst A A) := by
  induction n with
  | zero =>
    intro c _
    refine ⟨(c, c⁻¹), ?_, rfl⟩
    change pairHom (c, c⁻¹) ∈ Subgroup.derivedSeries (restrictedWreath A) (0 + 1)
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
    have he : pairHom (c, c⁻¹) = ⁅(shift : restrictedWreath A), single 1 c⁆ := by
      rw [commutatorElement_def, shift, shiftHom_conj, mul_one]
      simp [pairHom, MonoidHom.noncommCoprod_apply]
    rw [he]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
    rintro c hc c' hc'
    obtain ⟨⟨c₁, d⟩, hd, rfl⟩ := ih hc
    obtain ⟨⟨c₁', d'⟩, hd', rfl⟩ := ih hc'
    refine ⟨(c₁, d) * (c₁', d') * (c₁, d)⁻¹ * (c₁', d')⁻¹, ?_, by simp [commutatorElement_def]⟩
    change pairHom ((c₁, d) * (c₁', d') * (c₁, d)⁻¹ * (c₁', d')⁻¹) ∈
      Subgroup.derivedSeries (restrictedWreath A) (n + 1 + 1)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← commutatorElement_def,
      Subgroup.derivedSeries_succ _ (n + 1)]
    exact Subgroup.commutator_mem_commutator hd hd'

theorem derivedSeries_succ_ne_bot {n : ℕ} (h : Subgroup.derivedSeries A n ≠ ⊥) :
    Subgroup.derivedSeries (restrictedWreath A) (n + 1) ≠ ⊥ := by
  obtain ⟨c, hc, hc1⟩ : ∃ c ∈ Subgroup.derivedSeries A n, c ≠ 1 := by
    by_contra hcon
    exact h ((Subgroup.eq_bot_iff_forall _).mpr fun c hc =>
      by_contra fun h1 => hcon ⟨c, hc, h1⟩)
  obtain ⟨⟨c', d⟩, hd, he⟩ := derivedSeries_le_map n hc
  simp only [MonoidHom.coe_fst] at he
  subst he
  intro hb
  change pairHom (c', d) ∈ Subgroup.derivedSeries (restrictedWreath A) (n + 1) at hd
  rw [hb, Subgroup.mem_bot] at hd
  apply hc1
  have := pairHom_left_one (A := A) c' d
  rw [hd] at this
  exact this.symm

theorem exists_generating_finset {m : ℕ} (S : Finset A) (hS : S.card ≤ m)
    (hA : Subgroup.closure (S : Set A) = ⊤) :
    ∃ T : Finset (restrictedWreath A), T.card ≤ m + 1 ∧
      Subgroup.closure (T : Set (restrictedWreath A)) = ⊤ := by
  classical
  refine ⟨insert shift (S.image (single 1)), ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hS))
  · refine eq_top_iff.mpr ?_
    rw [← closure_single_shift, Subgroup.closure_le]
    rintro x (⟨a, rfl⟩ | hx)
    · have ha : a ∈ Subgroup.closure (S : Set A) := by
        rw [hA]
        exact Subgroup.mem_top a
      have hmap : single 1 a ∈ (Subgroup.closure (S : Set A)).map (single 1) := ⟨a, ha, rfl⟩
      rw [MonoidHom.map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      intro y ⟨b, hb, hy⟩
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb, hy⟩))
    · rw [Set.mem_singleton_iff.mp hx]
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))

end restrictedWreath

end

end B0196
