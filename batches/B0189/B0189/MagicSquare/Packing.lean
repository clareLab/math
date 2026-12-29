module

public import B0189.MagicSquare.CopySets
public import B0189.MagicSquare.ProjectionSums

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

variable {A : Type} [CStarAlgebra A] {τ : TracialState A} {e u : ℝ}

structure Packing (τ : TracialState A) (e u : ℝ) where
  P : SquareCopy → A
  projection : ∀ i, IsStarProjection (P i)
  trace : ∀ i, τ.toLinearMap (P i) = (u : ℂ)
  overlap : ∀ i j, ¬ compatible i j → ‖P i * P j‖ ≤ e
  nonnegative : 0 ≤ e

def deficit (e u : ℝ) := 1 - 240 * (factor e * u)

namespace Packing

variable (p : Packing τ e u) (i : Fin 6) (f g : Outcome → Bool)

def sum : A := ∑ x ∈ copies i f, p.P x

def effect : A := scaled e (p.sum i f)

theorem sum_positive : Positive (p.sum i f) :=
  Positive.sum _ _ (fun x _ => positive_projection (p.projection x))

theorem positive : Positive (p.effect i f) :=
  (p.sum_positive i f).scale (factor_pos p.nonnegative).le

theorem error : ‖p.sum i f * p.sum i g - p.sum i (fun x => f x && g x)‖ ≤ 57600 * e := by
  rw [sum, sum, sum, ← copies_inter]
  exact projection_sum_error p.P p.projection p.nonnegative (copies_le _ _) (copies_le _ _)
    (fun x hx y hy h => p.overlap x y (copies_conflict hx hy h))

theorem contraction : ‖p.effect i f‖ ≤ 1 :=
  scaled_contraction p.nonnegative (p.sum_positive _ _) (by simpa using p.error i f f)

theorem product_error :
    ‖p.effect i f * p.effect i g - p.effect i (fun x => f x && g x)‖ ≤ 2 * (57600 * e) :=
  scaled_error p.nonnegative (p.contraction _ _) (p.error i f g)

theorem incompatible {j : Fin 6}
    (h : ∀ x ∈ copies i f, ∀ y ∈ copies j g, ¬ compatible x y) :
    ‖p.effect i f * p.effect j g‖ ≤ 57600 * e := by
  have he : copies i f ∩ copies j g = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hx
    exact h x hl x hr (Or.inl rfl)
  have hz := projection_sum_error p.P p.projection p.nonnegative (copies_le i f)
    (copies_le j g) (fun x hx y hy _ => p.overlap x y (h x hx y hy))
  rw [he, Finset.sum_empty, sub_zero] at hz
  have hb (x : A) : ‖scaled e x‖ ≤ ‖x‖ := by
    rw [scaled_norm p.nonnegative]
    exact mul_le_of_le_one_left (norm_nonneg _) (factor_le p.nonnegative)
  rw [effect, effect, scaled, scaled, smul_mul_assoc, mul_smul_comm]
  exact (hb _).trans ((hb _).trans hz)

theorem trace_effect :
    (τ.toLinearMap (p.effect i f)).re = (copies i f).card * (factor e * u) := by
  rw [effect, scaled, sum, map_smul, map_sum]
  simp [p.trace, mul_left_comm]

def total := p.effect i (fun _ => true)

theorem defect : Close τ (1 - p.total i) 0 (deficit e u) := by
  have he := ((p.positive i (fun _ => true)).complement (p.contraction _ _)).close τ
  rw [map_sub, τ.map_one, Complex.sub_re, Complex.one_re, p.trace_effect, all_card] at he
  simpa [total, deficit] using he

theorem partition : p.effect i f + p.effect i (fun x => !(f x)) = p.total i := by
  unfold total effect scaled sum copies
  rw [← smul_add]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  cases f x.1.2 <;> simp

theorem xor : p.effect i (fun x => Bool.xor (f x) (g x)) =
    p.effect i f + p.effect i g - 2 * p.effect i (fun x => f x && g x) := by
  unfold effect scaled sum copies
  simp only [two_mul, ← smul_add, ← smul_sub, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  cases f x.1.2 <;> cases g x.1.2 <;> simp

end Packing

end B0189.MagicSquare

end
