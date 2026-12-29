module

public import B0177.Realization.Criterion
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Normed.Group.Uniform

@[expose] public noncomputable section

namespace B0177

open Matrix RelationHom Filter

universe u v

def IntegralMultiple (d x : ℝ) : Prop := ∃ z : ℤ, d * x = z

theorem isClosed_integralMultiple (d : ℝ) : IsClosed {x | IntegralMultiple d x} := by
  have he : {x | IntegralMultiple d x} =
      (fun x => d * x) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp [IntegralMultiple, eq_comm]
  rw [he]
  exact Real.isClosed_range_intCast.preimage (continuous_const.mul continuous_id)

variable {a b d : ℝ}

theorem IntegralMultiple.add (ha : IntegralMultiple d a) (hb : IntegralMultiple d b) :
    IntegralMultiple d (a + b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by rw [mul_add, hx, hy, Int.cast_add]⟩

theorem IntegralMultiple.sub (ha : IntegralMultiple d a) (hb : IntegralMultiple d b) :
    IntegralMultiple d (a - b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by rw [mul_sub, hx, hy, Int.cast_sub]⟩

theorem IntegralMultiple.natCast (ha : IntegralMultiple d 1) (n : ℕ) :
    IntegralMultiple d n := by
  obtain ⟨x, hx⟩ := ha
  rw [mul_one] at hx
  exact ⟨x * n, by rw [hx, Int.cast_mul, Int.cast_natCast]⟩

namespace SylvesterRank

variable {R : Type u} [Ring R] {r : SylvesterRank R}

def HasDenominator (r : SylvesterRank R) (d : ℝ) :=
  ∀ {m n} (A : RM R m n), IntegralMultiple d (r.rank A)

namespace HasDenominator

theorem one (h : r.HasDenominator d) : IntegralMultiple d 1 := by
  simpa only [r.rank_one] using h (1 : RM R 1 1)

theorem rankOn (h : r.HasDenominator d) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) : IntegralMultiple d (r.rankOn M) := h _

theorem dim (h : r.HasDenominator d) {ι : Type} [Fintype ι] (φ : PPFormula R ι) :
    IntegralMultiple d (φ.dim r) :=
  ((h.one.natCast _).sub (h.rankOn _)).add (h.rankOn _)

theorem comap (h : r.HasDenominator d) {S : Type v} [Ring S] (f : S →+* R) :
    (r.comap f).HasDenominator d := fun A => h (A.map f)

theorem nullRank (h : r.HasDenominator d) :
    (B0177.nullRank r).HasDenominator d := fun A => h (A.map (nullLift r))

theorem endRank (h : r.HasDenominator d) :
    (B0177.endRank r).HasDenominator d := by
  intro m n A
  rw [endRank_rank]
  obtain ⟨φ, hφ, he⟩ := exists_mk r (assemble r A)
  rw [← he, rank_mk]
  exact h.dim _

theorem ultra {I : Type v} (𝒰 : Ultrafilter I) {B : I → Type u} [∀ i, Ring (B i)]
    (s : ∀ i, SylvesterRank (B i)) (hs : ∀ i, (s i).HasDenominator d) :
    (ultraRank 𝒰 s).HasDenominator d := by
  intro m n A
  exact (isClosed_integralMultiple d).mem_of_tendsto (tendsto_piRankValue 𝒰 s A)
    (Eventually.of_forall fun i => hs i (A.map (Pi.evalRingHom B i)))

theorem convex {s : SylvesterRank R} (c : ℝ) (h₀ : 0 ≤ c) (h₁ : c ≤ 1)
    (hr : r.HasDenominator (d * c)) (hs : s.HasDenominator (d * (1 - c))) :
    (r.convexComb s c h₀ h₁).HasDenominator d := by
  intro m n A
  rw [convexComb_rank]
  apply IntegralMultiple.add
  · simpa only [IntegralMultiple, mul_assoc] using hr A
  · simpa only [IntegralMultiple, mul_assoc] using hs A

theorem matrixRing (h : r.HasDenominator d) :
    (r.matrixRing (Fin 2)).HasDenominator (2 * d) := by
  intro m n A
  rw [matrixRing_rank, Fintype.card_fin]
  obtain ⟨z, hz⟩ := h.rankOn (Matrix.comp _ _ _ _ R A)
  refine ⟨z, ?_⟩
  push_cast
  rw [← hz]
  ring

theorem pair (h : r.HasDenominator d) (K : Type u) [Field K] (x : R) :
    (pairRank K (r.rankOf x) (r.rankOf_nonneg x) (r.rankOf_le_one x)).HasDenominator (2 * d) := by
  have hf (a : ℝ) (ha : IntegralMultiple d a) : (fieldRank K).HasDenominator (d * a) := by
    intro m n A
    rw [fieldRank_rank]
    exact IntegralMultiple.natCast (by simpa [IntegralMultiple] using ha) _
  have hx : IntegralMultiple d (r.rankOf x) := h _
  apply convex
  · rw [mul_assoc]
    exact comap (matrixRing (hf _ hx)) _
  · rw [mul_assoc]
    exact comap (matrixRing (hf _ (h.one.sub hx))) _

end HasDenominator

end SylvesterRank

end B0177
