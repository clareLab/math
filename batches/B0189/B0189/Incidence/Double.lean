module

public import B0189.Incidence.AxisChange

@[expose] public section

namespace B0189.Incidence.Axes

open MulOpposite

variable {R : Type} [Ring R] [Algebra ℂ R] {K A B N O T : R}
  {d : IdempotentDimension R} {f : Axes R K}

theorem double_column (h : f.Collinear d f.z (f.affine (A + A) (B + B)) N)
    (ha : IsCoordinate K A) (hb : IsCoordinate K B) (hk : A + B = K)
    (hn : IsPoint d K N) (hc : f.c * N = 0) :
    N * (f.x * A + f.y * B) = f.x * A + f.y * B := by
  let L := (2 : ℂ)⁻¹ • (f.a + f.b)
  have he : L * f.affine (A + A) (B + B) = K := by
    unfold L
    rw [smul_mul_assoc, add_mul, f.first_affine (ha.add ha), f.second_affine (hb.add hb),
      add_add_add_comm, hk, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hl : L * f.z = 0 := by
    unfold L
    rw [smul_mul_assoc, add_mul, f.az, f.bz, add_zero, smul_zero]
  obtain ⟨u, v, huv⟩ := h.span f.zk (f.affine_mul (ha.add ha) (hb.add hb)) f.cz he hl
    f.total_z f.total_affine
  rw [← huv, mul_add, ← mul_assoc, ← mul_assoc, f.cz, f.third_affine] at hc
  have hz : f.z * u + f.z * v = 0 := by
    have hh := congrArg (fun t => f.z * t) hc
    rwa [mul_add, ← mul_assoc, ← mul_assoc, f.zk, mul_zero] at hh
  have hx : (f.a + f.b) * (f.x * A + f.y * B) = K := by
    rw [add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      f.ax, f.ay, f.bx, f.by', ha.left, hb.left, zero_mul, zero_mul, add_zero, zero_add, hk]
  apply hn.contains (by rw [add_mul, mul_assoc, mul_assoc, ha.right, hb.right]) hx
  refine ⟨v + v, ?_⟩
  rw [← huv, affine, add_mul _ f.z, add_left_comm, hz, add_zero,
    mul_add f.x, mul_add f.y, add_add_add_comm, mul_add _ v v]
  simp only [add_mul]

theorem Incident.double (h : f.Incident d O T N) (hf : f.Normalized)
    (ho : IsPair O f.z f.c)
    (ht : IsPair T (f.affine (A + A) (B + B)) (f.row (A + A) (B + B)))
    (ha : IsCoordinate K A) (hb : IsCoordinate K B) (hk : A + B = K)
    (hn : IsPoint d K N) (hc : f.c * N = 0) (hz : N * f.z = 0) :
    IsPair N (f.x * A + f.y * B) (A * f.a + B * f.b) := by
  refine ⟨double_column (h.columns.of_product ho.column ht.column) ha hb hk hn hc, ?_⟩
  apply op_injective
  exact double_column ((h.rows hf).of_product (congrArg op ho.row) (congrArg op ht.row))
    ha.opposite hb.opposite (congrArg op hk) hn.opposite (congrArg op hz)

end B0189.Incidence.Axes
