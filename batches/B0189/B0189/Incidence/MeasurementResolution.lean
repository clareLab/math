module

public import B0189.Incidence.ComplementMeasurement

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow

open Matrix
open scoped ComplexOrder

structure Resolution (n : ℕ) where
  effect : Fin n → Effect
  positive : ∀ i, (effect i).PosSemidef
  total : ∑ i, effect i = 1
  square : ∀ i, effect i * effect i = effect i
  orthogonal : ∀ i j, i ≠ j → effect i * effect j = 0

namespace Resolution

variable {n : ℕ} (p : Resolution n)

def row (X Y : Fin n → Vector) (h : ∀ i, X i ⬝ᵥ Y i ≠ 0) : MeasurementRow :=
  ⟨n, p.effect, p.positive, p.total, X, Y, h⟩

theorem projective (X Y : Fin n → Vector) (h : ∀ i, X i ⬝ᵥ Y i ≠ 0) :
    (p.row X Y h).Projective := p.square

def Represents (t : MeasurementRow) (X Y : Fin n → Vector) : Prop :=
  ∀ i j, p.effect i * t.effect j ≠ 0 → ∃ a b : ℂ, t.X j = a • X i ∧ t.Y j = b • Y i

variable {p} {s t : MeasurementRow} {X Y U V : Fin n → Vector}

theorem Represents.disjoint (hs : p.Represents s X Y) (ht : p.Represents t U V)
    (h : ∀ i, p.effect i ≠ 0 → X i ⬝ᵥ V i = 0 ∧ U i ⬝ᵥ Y i = 0) : s.Disjoint t := by
  intro j k hjk
  obtain ⟨i, hi⟩ : ∃ i, s.effect j * p.effect i * t.effect k ≠ 0 := by
    by_contra! hz
    apply hjk
    have e := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => hz i)
    rwa [← Finset.sum_mul, ← Finset.mul_sum, p.total, Matrix.mul_one] at e
  have ha : p.effect i * s.effect j ≠ 0 := by
    intro he
    have he' := congrArg Matrix.conjTranspose he
    rw [Matrix.conjTranspose_mul, (s.positive j).isHermitian.eq, (p.positive i).isHermitian.eq,
      Matrix.conjTranspose_zero] at he'
    exact hi (by rw [he', zero_mul])
  have hb : p.effect i * t.effect k ≠ 0 := by
    intro he
    exact hi (by rw [mul_assoc, he, mul_zero])
  obtain ⟨a, b, hx, hy⟩ := hs i j ha
  obtain ⟨c, d, hu, hv⟩ := ht i k hb
  obtain ⟨h₁, h₂⟩ := h i (fun he => ha (by rw [he, zero_mul]))
  rw [hx, hy, hu, hv, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    h₁, h₂]
  simp

theorem represents (p : Resolution n) (X Y : Fin n → Vector) (h : ∀ i, X i ⬝ᵥ Y i ≠ 0) :
    p.Represents (p.row X Y h) X Y := by
  intro i j he
  change Fin n at j
  have e : i = j := by
    by_contra hn
    exact he (p.orthogonal i j hn)
  subst j
  exact ⟨1, 1, (one_smul ℂ _).symm, (one_smul ℂ _).symm⟩

theorem represents_axis (p : Resolution n) (k : Fin 5) :
    p.Represents (axis k) (fun _ => basis k) (fun _ => basis k) :=
  fun _ _ _ => ⟨1, 1, (one_smul ℂ _).symm, (one_smul ℂ _).symm⟩

def trivial : Resolution 1 where
  effect _ := 1
  positive _ := PosSemidef.one
  total := by simp
  square _ := one_mul _
  orthogonal i j h := (h (Subsingleton.elim i j)).elim

def dichotomy (P : Effect) (hp : P.PosSemidef) (hi : P * P = P) : Resolution 2 where
  effect := ![P, 1 - P]
  positive := by
    intro i
    fin_cases i
    · exact hp
    · change (1 - P).PosSemidef
      exact posSemidef_of_isSelfAdjoint_of_idempotent
        ((IsSelfAdjoint.one _).sub hp.isHermitian)
        (by rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero])
  total := by simp [Fin.sum_univ_succ]
  square := by
    intro i
    fin_cases i
    · exact hi
    · change (1 - P) * (1 - P) = 1 - P
      rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]
  orthogonal := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [mul_sub, sub_mul]

end Resolution

end B0189.Incidence.MeasurementRow

end
