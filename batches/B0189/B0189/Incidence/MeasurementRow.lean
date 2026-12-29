module

public import B0189.Incidence.Padding

@[expose] public section

noncomputable section

namespace B0189.Incidence

open Statements Matrix PlaneConfiguration
open scoped ComplexOrder Classical

structure MeasurementRow where
  n : ℕ
  effect : Fin n → Effect
  positive : ∀ i, (effect i).PosSemidef
  total : ∑ i, effect i = 1
  X : Fin n → Fin 5 → ℂ
  Y : Fin n → Fin 5 → ℂ
  diagonal : ∀ i, X i ⬝ᵥ Y i ≠ 0

namespace MeasurementRow

def Projective (t : MeasurementRow) : Prop := ∀ i, IsIdempotentElem (t.effect i)

def FourOutcomes (t : MeasurementRow) : Prop :=
  t.n = 4 ∧ ∀ i, t.effect i ≠ 0 ∧ t.effect i * t.effect i = (3 / 4 : ℂ) • t.effect i

def Disjoint (t u : MeasurementRow) : Prop :=
  ∀ i j, t.effect i * u.effect j ≠ 0 → t.X i ⬝ᵥ u.Y j = 0 ∧ u.X j ⬝ᵥ t.Y i = 0

theorem Disjoint.symm {t u : MeasurementRow} (h : Disjoint t u) : Disjoint u t := by
  intro i j he
  have hn : t.effect j * u.effect i ≠ 0 := by
    intro hz
    have H := congrArg Matrix.conjTranspose hz
    rw [Matrix.conjTranspose_mul, (u.positive i).isHermitian.eq,
      (t.positive j).isHermitian.eq, Matrix.conjTranspose_zero] at H
    exact he H
  exact (h _ _ hn).symm

theorem not_disjoint (t : MeasurementRow) : ¬ t.Disjoint t := by
  intro h
  have he (i) : t.effect i * t.effect i = 0 :=
    Classical.byContradiction fun hn => t.diagonal i (h i i hn).1
  have hz (i) : t.effect i = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [(t.positive i).isHermitian.eq, he]
  have h1 := t.total
  simp [hz] at h1

theorem pos (t : MeasurementRow) : 0 < t.n := by
  by_contra! h
  have : IsEmpty (Fin t.n) := ⟨fun i => (not_lt.mpr h) (Fin.pos i)⟩
  have he := t.total
  simp at he

variable {I : Type} [Fintype I] (t : I → MeasurementRow)

abbrev Label := Σ v, Fin (t v).n

structure Family (t : I → MeasurementRow) where
  axis : Fin 5 → Label t
  off : ∀ i j, i ≠ j →
    (t (axis i).1).X (axis i).2 ⬝ᵥ (t (axis j).1).Y (axis j).2 = 0
  exceptional : I
  projective : ∀ v, v ≠ exceptional → (t v).Projective
  four : (t exceptional).FourOutcomes

variable {t} (a : Family t)

def Family.table : MeasurementTable I (Label t) where
  row i := i.1
  effect i := (t i.1).effect i.2
  positive i := (t i.1).positive i.2
  total v := by
    rw [Fintype.sum_sigma]
    simp [Finset.sum_ite_irrel, MeasurementRow.total]
  X i := (t i.1).X i.2
  Y i := (t i.1).Y i.2
  diagonal i := (t i.1).diagonal i.2
  axis := a.axis
  off := a.off
  exceptional := a.exceptional
  projective i hi := a.projective _ hi _
  outcome :=
    ⟨fun i => ⟨a.exceptional, Fin.cast a.four.1.symm i⟩, by
      intro i j hij
      have h := congrArg (fun v : Label t => v.2.val) hij
      exact Fin.ext h⟩
  support := by
    rintro ⟨v, i⟩
    constructor
    · rintro ⟨hv, _⟩
      change v = a.exceptional at hv
      subst v
      exact ⟨Fin.cast a.four.1 i, rfl⟩
    · rintro ⟨j, hj⟩
      rw [← hj]
      exact ⟨rfl, (a.four.2 _).1⟩
  square i := (a.four.2 _).2

theorem Family.disjoint {v w : I} (h : (t v).Disjoint (t w)) : a.table.Disjoint v w := by
  refine ⟨fun e => (t w).not_disjoint (e ▸ h), ?_⟩
  rintro ⟨x, i⟩ ⟨y, j⟩ hx hy
  change x = v at hx
  change y = w at hy
  subst x y
  exact h i j

include a in
theorem Family.separation {ι J : Type} {D : ι → ι → Prop} {c : PlaneConfiguration D}
    (b : Configuration c J) (u : ι → I) (hu : ∀ i j, D i j → (t (u i)).Disjoint (t (u j)))
    (hi : Fintype.card I ≤ 9630) (hl : ∑ v, ((t v).n - 1) ≤ 17864) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  apply a.table.separation_of_le b u (fun i j h => a.disjoint (hu i j h)) hi
  have h : Fintype.card (Label t) = (∑ v, ((t v).n - 1)) + Fintype.card I := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ = ∑ v, ((t v).n - 1 + 1) :=
        Finset.sum_congr rfl fun v _ => (Nat.sub_add_cancel (t v).pos).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  omega

end MeasurementRow

end B0189.Incidence

end
