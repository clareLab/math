module

public import B0198.Arithmetic.RayCancellation

@[expose] public section

namespace B0198.Arithmetic

open NumberField
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m I J L : IntegralIdeal K}

theorem rayEquivalent_of_product_congruence {x y : 𝓞 K}
    (hi : (I * L).val = Ideal.span {x}) (hj : (J * L).val = Ideal.span {y})
    (hc : IsCoprime I.val m.val) (hd : y - x ∈ (m * L).val)
    (hs : ∀ σ : K →+* ℝ, 0 < σ x.val ↔ 0 < σ y.val) :
    rayEquivalent m I J := by
  have hn {w : 𝓞 K} {A : IntegralIdeal K} (h : A.val = Ideal.span {w}) : w ≠ 0 :=
    fun e => nonZeroDivisors.coe_ne_zero A (h.trans (Ideal.span_singleton_eq_bot.mpr e))
  have hx := hn hi
  have hy := hn hj
  have ha : ∃ a : 𝓞 K, a ∈ I.val ∧ a ≠ 0 ∧ a - 1 ∈ m.val := by
    obtain ⟨a, ha, b, hb, he⟩ := Ideal.isCoprime_iff_exists.mp hc
    by_cases hz : a = 0
    · have h : (1 : 𝓞 K) ∈ m.val := by simpa [hz, show b = 1 by simpa [hz] using he] using hb
      exact ⟨_, Ideal.absNorm_mem I.val,
        Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I).ne',
        by simpa using m.val.mul_mem_left ((Ideal.absNorm I.val : 𝓞 K) - 1) h⟩
    have e : a - 1 = -b := by
      calc
        _ = a - (a + b) := congrArg (a - ·) he.symm
        _ = _ := by ring
    exact ⟨a, ha, hz, e.symm ▸ m.val.neg_mem hb⟩
  obtain ⟨a, hai, ha, ham⟩ := ha
  have hm : a * (y - x) ∈ Ideal.span {x} * m.val := by
    rw [← hi, Submonoid.coe_mul, mul_right_comm, mul_assoc]
    exact Ideal.mul_mem_mul hai hd
  obtain ⟨t, ht, he⟩ := Ideal.mem_span_singleton_mul.mp hm
  have h : a * y = x * (a + t) := by
    rw [mul_add, he]; ring
  have hat : a + t ≠ 0 := by
    intro e
    exact mul_ne_zero ha hy (h.trans (by rw [e, mul_zero]))
  have hf : a + t - 1 ∈ m.val := by
    rw [add_sub_right_comm]
    exact m.val.add_mem ham ht
  have hp (u : 𝓞 K) (hu : u - 1 ∈ m.val) : a * u - 1 ∈ m.val := by
    rw [show a * u - 1 = a * (u - 1) + (a - 1) by ring]
    exact m.val.add_mem (m.val.mul_mem_left a hu) ham
  apply (rayEquivalent.mul_cancel L).mp
  refine ⟨a * (a + t), a * a, mul_ne_zero ha hat, mul_ne_zero ha ha, hp _ hf,
    hp _ ham, ?_, ?_⟩
  · intro σ
    let i := σ.comp (algebraMap (𝓞 K) K)
    have hne (w : 𝓞 K) (hw : w ≠ 0) : i w ≠ 0 :=
      (map_ne_zero σ).mpr (by simpa using hw)
    change 0 < i (a * (a + t)) ∧ 0 < i (a * a)
    have ha' : 0 < i (a * a) := by rw [map_mul]; exact mul_self_pos.mpr (hne a ha)
    have he' : i (a * (a + t)) * i x = i (a * a) * i y := by
      rw [← map_mul, ← map_mul, mul_assoc a a, h]
      ring_nf
    have hs' : 0 < i x ↔ 0 < i y := hs σ
    refine ⟨?_, ha'⟩
    rcases (hne x hx).lt_or_gt with hl | hl
    · have hn' := lt_of_le_of_ne (not_lt.mp (mt hs'.mpr hl.not_gt)) (hne y hy)
      exact pos_of_mul_neg_left (he'.trans_lt (mul_neg_of_pos_of_neg ha' hn')) hl.le
    exact pos_of_mul_pos_left ((mul_pos ha' (hs'.mp hl)).trans_eq he'.symm) hl.le
  · rw [hi, hj, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, mul_assoc a a, h]
    ring_nf

noncomputable def integerModulus (I : IntegralIdeal K) : IntegralIdeal K :=
  ⟨Ideal.span {(Ideal.absNorm I.val : 𝓞 K)}, mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.span_singleton_eq_bot.mp
      (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'))⟩

theorem integerModulus_le (I : IntegralIdeal K) : (integerModulus I).val ≤ I.val :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.absNorm_mem I.val))

end B0198.Arithmetic
