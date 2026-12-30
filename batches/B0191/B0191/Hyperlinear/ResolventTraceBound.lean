module

public import B0191.Hyperlinear.ResolventVariation
public import B0191.Hyperlinear.ResolventFamily

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A : ComplexMatrix d} {ι : Type*} [Fintype ι]

theorem sub_one_sub_resolvent (ha : A.PosSemidef) :
    (A - (1 - resolvent A)).PosSemidef := by
  have hh := (resolvent_posDef ha).posSemidef.mul_mul_conjTranspose_same A
  have he : star A = A := ha.isHermitian
  rwa [← Matrix.star_eq_conjTranspose, he, self_mul_resolvent ha, sub_mul, one_mul,
    resolvent_mul_self ha] at hh

theorem normalizedTrace_conjugate (X A : ComplexMatrix d) :
    normalizedTrace (X * A * star X) = normalizedTrace (star X * X * A) := by
  rw [normalizedTrace_mul_comm, ← mul_assoc]

theorem normalizedTrace_kraus (L : ι → ComplexMatrix d) (A : ComplexMatrix d) :
    normalizedTrace (∑ i, L i * A * star (L i)) =
      normalizedTrace ((∑ i, star (L i) * L i) * A) := by
  rw [Finset.sum_mul, normalizedTrace_finset_sum, normalizedTrace_finset_sum]
  exact Finset.sum_congr rfl fun i _ => normalizedTrace_conjugate (L i) A

theorem normalizedTrace_resolvent_intertwining (ha : A.PosSemidef)
    (L : ι → ComplexMatrix d) :
    let R := resolvent A
    let B := ∑ i, L i * A * star (L i)
    let C := resolventCommutator A
    (∑ i, normalizedTrace (C (L i) * (1 + A) * star (C (L i)))) =
      normalizedTrace (R * R * B) +
      normalizedTrace ((1 - R) * (1 - R) * (∑ i, L i * star (L i))) -
      normalizedTrace ((∑ i, star (L i) * L i) * (1 - R)) := by
  have hr : star (resolvent A) = resolvent A := (resolvent_posDef ha).isHermitian
  dsimp only
  rw [← normalizedTrace_finset_sum]
  simp only [resolvent_intertwining ha, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [normalizedTrace_sub, normalizedTrace_add, normalizedTrace_kraus,
    normalizedTrace_conjugate, normalizedTrace_conjugate (1 - resolvent A),
    star_sub, star_one, hr]

theorem resolvent_trace_bound (ha : A.PosSemidef) (L : ι → ComplexMatrix d)
    (hq : (1 - ∑ i, star (L i) * L i).PosSemidef)
    (hp : (1 - ∑ i, L i * star (L i)).PosSemidef) :
    let R := resolvent A
    let B := ∑ i, L i * A * star (L i)
    let C := resolventCommutator A
    (∑ i, normalizedTrace (C (L i) * (1 + A) * star (C (L i)))) ≤
      normalizedTrace ((1 - R * R) * (A - B)) := by
  let R := resolvent A
  have hr : star R = R := (resolvent_posDef ha).isHermitian
  have hx : ((1 - R) * (1 - R)).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1 - R)
    rwa [← Matrix.star_eq_conjTranspose, star_sub, star_one, hr] at hh
  have h₁ := normalizedTrace_mul_mono hp hx
  rw [mul_one] at h₁
  have h₂ := normalizedTrace_mul_nonneg hq (sub_one_sub_resolvent ha)
  rw [sub_mul, one_mul, normalizedTrace_sub, mul_sub, normalizedTrace_sub,
    normalizedTrace_sub (_ * A) _, ← normalizedTrace_kraus L A] at h₂
  have he : R * R * A + (1 - R) * (1 - R) = 1 - R := by
    rw [mul_assoc, resolvent_mul_self ha, ← add_mul, show R + (1 - R) = 1 by abel, one_mul]
  have h₃ := congrArg normalizedTrace he
  rw [normalizedTrace_add] at h₃
  dsimp only
  conv_rhs =>
    rw [sub_mul, one_mul, mul_sub, normalizedTrace_sub, normalizedTrace_sub,
      normalizedTrace_sub]
  rw [normalizedTrace_resolvent_intertwining ha]
  unfold R at *
  linarith only [h₁, h₂, h₃]

end

end B0191
