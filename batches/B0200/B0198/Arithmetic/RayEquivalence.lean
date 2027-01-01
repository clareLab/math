module

public import B0198.Arithmetic.RayCount

@[expose] public section

namespace B0198.Arithmetic

open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m I J L : IntegralIdeal K}

theorem rayEquivalent.refl (m I : IntegralIdeal K) : rayEquivalent m I I := by
  exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp, by simp, by simp, rfl⟩

theorem rayEquivalent.symm (h : rayEquivalent m I J) : rayEquivalent m J I := by
  obtain ⟨x, y, hx, hy, hx', hy', hs, he⟩ := h
  exact ⟨y, x, hy, hx, hy', hx', fun σ => (hs σ).symm, he.symm⟩

theorem rayEquivalent.trans (h : rayEquivalent m I J) (h' : rayEquivalent m J L) :
    rayEquivalent m I L := by
  obtain ⟨x, y, hx, hy, hx', hy', hs, he⟩ := h
  obtain ⟨z, t, hz, ht, hz', ht', hu, hf⟩ := h'
  have hm (a b : 𝓞 K) (ha : a - 1 ∈ m.val) (hb : b - 1 ∈ m.val) : a * b - 1 ∈ m.val := by
    rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
    exact m.val.add_mem (m.val.mul_mem_left _ hb) ha
  refine ⟨z * x, y * t, mul_ne_zero hz hx, mul_ne_zero hy ht, hm z x hz' hx',
    hm y t hy' ht', ?_, ?_⟩
  · intro σ
    change 0 < σ (z.val * x.val) ∧ 0 < σ (y.val * t.val)
    rw [map_mul, map_mul]
    exact ⟨mul_pos (hu σ).1 (hs σ).1, mul_pos (hs σ).2 (hu σ).2⟩
  · rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, he, mul_left_comm, hf, mul_assoc]

theorem rayEquivalent.coprime (h : rayEquivalent m I J) (hj : IsCoprime J.val m.val) :
    IsCoprime I.val m.val := by
  obtain ⟨x, y, _, _, _, hy, _, he⟩ := h
  have hc : IsCoprime (Ideal.span {y}) m.val := Ideal.isCoprime_iff_exists.mpr
    ⟨y, Ideal.subset_span (by simp), -(y - 1), m.val.neg_mem hy, by ring⟩
  exact IsCoprime.of_mul_left_right (he.symm ▸ hc.mul_left hj :
    IsCoprime (Ideal.span {x} * I.val) m.val)

theorem rayEquivalent.mul_cancel (L : IntegralIdeal K) :
    rayEquivalent m (I * L) (J * L) ↔ rayEquivalent m I J := by
  simp only [rayEquivalent, Submonoid.coe_mul, ← mul_assoc,
    mul_left_inj' (nonZeroDivisors.coe_ne_zero L)]

def raySetoid (m : IntegralIdeal K) :
    Setoid {I : IntegralIdeal K // IsCoprime I.val m.val} where
  r I J := rayEquivalent m I.val J.val
  iseqv := ⟨fun _ => rayEquivalent.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩

abbrev RayClass (m : IntegralIdeal K) := Quotient (raySetoid m)

def classOfIdeal (m I : IntegralIdeal K) (hi : IsCoprime I.val m.val) : RayClass m :=
  Quotient.mk (raySetoid m) ⟨I, hi⟩

noncomputable def representative (c : RayClass m) : IntegralIdeal K := c.out.val

theorem representative_coprime (c : RayClass m) : IsCoprime (representative c).val m.val :=
  c.out.property

theorem classOfIdeal_eq (hi : IsCoprime I.val m.val) (hj : IsCoprime J.val m.val) :
    classOfIdeal m I hi = classOfIdeal m J hj ↔ rayEquivalent m I J :=
  @Quotient.eq _ (raySetoid m) ⟨I, hi⟩ ⟨J, hj⟩

theorem classOfIdeal_rep (c : RayClass m) :
    classOfIdeal m (representative c) (representative_coprime c) = c := Quotient.out_eq c

theorem representative_eq (c d : RayClass m) :
    rayEquivalent m (representative c) (representative d) ↔ c = d := by
  rw [← classOfIdeal_eq (representative_coprime c) (representative_coprime d),
    classOfIdeal_rep, classOfIdeal_rep]

noncomputable def mulRayClass (hl : IsCoprime L.val m.val) (c : RayClass m) : RayClass m :=
  classOfIdeal m (representative c * L) ((representative_coprime c).mul_left hl)

theorem mulRayClass_injective (hl : IsCoprime L.val m.val) :
    Function.Injective (mulRayClass hl) := by
  intro c d h
  rwa [mulRayClass, mulRayClass, classOfIdeal_eq, rayEquivalent.mul_cancel, representative_eq] at h

end B0198.Arithmetic
