module

public import B0116.SpecialLinear.Height

@[expose] public section

namespace B0116

open Finset

noncomputable section

theorem ediv_add_le_ediv_add (x s m : ℤ) (hm : 0 < m) (_hs : 0 ≤ s) :
    (x + s) / m ≤ x / m + s / m + 1 := by
  have h1 := Int.mul_ediv_add_emod x m
  have h2 := Int.mul_ediv_add_emod s m
  have h3 := Int.mul_ediv_add_emod (x + s) m
  have r1 := Int.emod_nonneg x hm.ne'
  have r2 := Int.emod_nonneg s hm.ne'
  have r3 := Int.emod_nonneg (x + s) hm.ne'
  have l1 := Int.emod_lt_of_pos x hm
  have l2 := Int.emod_lt_of_pos s hm
  have l3 := Int.emod_lt_of_pos (x + s) hm
  by_contra hc
  push Not at hc
  have : m * ((x + s) / m - x / m - s / m - 2) ≥ 0 := mul_nonneg hm.le (by linarith)
  nlinarith

theorem card_image_emod_div_le (p m : ℕ) (hm : 0 < m) (hmp : m ≤ p) (z0 : ℤ) (s : ℕ)
    (W : Finset ℤ) (hW : ∀ Z ∈ W, z0 ≤ Z ∧ Z ≤ z0 + s) :
    #(W.image fun Z : ℤ => Z % (p : ℤ) / (m : ℤ)) ≤ 2 * (s / m) + 3 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hm.trans_le hmp
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have hsm : ((s / m : ℕ) : ℤ) = (s : ℤ) / m := Int.natCast_div s m
  rcases le_or_gt p s with hps | hps
  · calc #(W.image fun Z : ℤ => Z % (p : ℤ) / (m : ℤ)) ≤ #(Icc (0 : ℤ) ((p - 1) / m)) := by
          refine card_le_card fun y hy => ?_
          obtain ⟨Z, -, rfl⟩ := mem_image.1 hy
          rw [mem_Icc]
          have := Int.emod_nonneg Z hp0.ne'
          have := Int.emod_lt_of_pos Z hp0
          exact ⟨Int.ediv_nonneg (by omega) hm0.le, Int.ediv_le_ediv hm0 (by omega)⟩
      _ ≤ 2 * (s / m) + 3 := by
          rw [Int.card_Icc]
          have h1 : ((p : ℤ) - 1) / m ≤ (s : ℤ) / m := Int.ediv_le_ediv hm0 (by omega)
          have h2 : 0 ≤ ((p : ℤ) - 1) / m := Int.ediv_nonneg (by omega) hm0.le
          omega
  set q0 := z0 / p with hq0
  set r0 := z0 % p with hr0
  have hz0 := Int.mul_ediv_add_emod z0 p
  have hr0n := Int.emod_nonneg z0 hp0.ne'
  have hr0l := Int.emod_lt_of_pos z0 hp0
  have hsub : (W.image fun Z : ℤ => Z % (p : ℤ) / (m : ℤ)) ⊆
      Icc (r0 / m) ((r0 + s) / m) ∪ Icc 0 ((s : ℤ) / m) := by
    intro y hy
    obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hy
    obtain ⟨h1, h2⟩ := hW Z hZ
    have hZd := Int.mul_ediv_add_emod Z p
    have hZn := Int.emod_nonneg Z hp0.ne'
    have hZl := Int.emod_lt_of_pos Z hp0
    have hq : Z / p = q0 ∨ Z / p = q0 + 1 := by
      have a1 : q0 ≤ Z / p := Int.ediv_le_ediv hp0 h1
      have a2 : Z / p ≤ q0 + 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      omega
    rw [mem_union, mem_Icc, mem_Icc]
    rcases hq with hq | hq
    · left
      have e : Z % p = r0 + (Z - z0) := by
        rw [hq] at hZd
        linarith
      constructor
      · exact Int.ediv_le_ediv hm0 (by omega)
      · exact Int.ediv_le_ediv hm0 (by omega)
    · right
      have e : Z % p = Z - z0 + r0 - p := by
        rw [hq] at hZd
        linarith
      constructor
      · exact Int.ediv_nonneg hZn hm0.le
      · exact Int.ediv_le_ediv hm0 (by omega)
  calc #(W.image fun Z : ℤ => Z % (p : ℤ) / (m : ℤ))
      ≤ #(Icc (r0 / m) ((r0 + s) / m) ∪ Icc 0 ((s : ℤ) / m)) := card_le_card hsub
    _ ≤ #(Icc (r0 / m) ((r0 + s) / m)) + #(Icc 0 ((s : ℤ) / m)) := card_union_le _ _
    _ ≤ 2 * (s / m) + 3 := by
        rw [Int.card_Icc, Int.card_Icc]
        have h1 := ediv_add_le_ediv_add r0 s m hm0 (by positivity)
        have h2 : 0 ≤ (s : ℤ) / m := Int.ediv_nonneg (by positivity) hm0.le
        have h3 : r0 / m ≤ (r0 + s) / m := Int.ediv_le_ediv hm0 (by omega)
        omega

variable {p : ℕ} [hp : Fact p.Prime]

theorem val_sum_eq (d : ℕ) (w : Fin d → ZMod p) :
    ((∑ k, w k).val : ℤ) = (∑ k, ((w k).val : ℤ)) % p := by
  have e : (∑ k, w k) = (((∑ k, (w k).val : ℕ)) : ZMod p) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast]
  push_cast
  rfl

theorem exists_mul_val_eq {a : ZMod p} {u v : ℤ} (huv : (u : ZMod p) = a * v) (t : ZMod p) :
    ∃ j : ℤ, v * ((a * t).val : ℤ) = u * (t.val : ℤ) + p * j := by
  have hdvd : (p : ℤ) ∣ v * ((a * t).val : ℤ) - u * (t.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, huv]
    ring
  obtain ⟨j, hj⟩ := hdvd
  exact ⟨j, by linarith⟩

omit hp in
theorem val_in_box {m x : ℕ} {t t' : ZMod p} (hm : 0 < m) (ht : t.val / m = x)
    (ht' : t'.val / m = x) : |(t.val : ℤ) - t'.val| ≤ m - 1 := by
  have h1 := Nat.div_add_mod t.val m
  have h2 := Nat.div_add_mod t'.val m
  have h3 := Nat.mod_lt t.val hm
  have h4 := Nat.mod_lt t'.val hm
  rw [ht] at h1
  rw [ht'] at h2
  have e1 : (t.val : ℤ) = m * x + (t.val % m : ℕ) := by exact_mod_cast h1.symm
  have e2 : (t'.val : ℤ) = m * x + (t'.val % m : ℕ) := by exact_mod_cast h2.symm
  have h3' : ((t.val % m : ℕ) : ℤ) ≤ m - 1 := by omega
  have h4' : ((t'.val % m : ℕ) : ℤ) ≤ m - 1 := by omega
  have h5 : (0 : ℤ) ≤ (t.val % m : ℕ) := Nat.cast_nonneg _
  have h6 : (0 : ℤ) ≤ (t'.val % m : ℕ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem card_image_box_le {d : ℕ} (a : Fin d → ZMod p) (B : ℕ)
    (hB : ∀ k, rationalHeight p (a k) ≤ B) (x : Fin d → ℕ) :
    #((univ.filter fun U : Fin d → ZMod p => ∀ k, (U k).val / Nat.sqrt p = x k).image
        fun U => (∑ k, a k * U k).val / Nat.sqrt p) ≤ (4 * B + 1) ^ d * (4 * d * B + 3) := by
  set m := Nat.sqrt p with hmdef
  have hm : 0 < m := Nat.sqrt_pos.2 hp.out.pos
  have hmp : m ≤ p := Nat.sqrt_le_self p
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  choose u v hv huv hu hvL using fun k => exists_rationalHeight_rep (a k)
  have hub : ∀ k, |u k| ≤ B := fun k => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (hu k).trans (hB k)
  have hvb : ∀ k, |v k| ≤ B := fun k => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (hvL k).trans (hB k)
  have hv1 : ∀ k, 1 ≤ |v k| := fun k => by
    have : v k ≠ 0 := by
      rintro h
      exact hv k (by rw [h, Int.cast_zero])
    exact Int.one_le_abs this
  choose J hJ using fun (U : Fin d → ZMod p) (k : Fin d) => exists_mul_val_eq (huv k) (U k)
  set S := univ.filter fun U : Fin d → ZMod p => ∀ k, (U k).val / m = x k with hS
  let Z : (Fin d → ZMod p) → ℤ := fun U => ∑ k, ((a k * U k).val : ℤ)
  let G : (Fin d → ZMod p) → ℤ := fun U => (Z U % p) / m
  have hFG : (S.image fun U => (∑ k, a k * U k).val / m).image (Nat.cast : ℕ → ℤ) = S.image G := by
    rw [image_image]
    refine image_congr fun U _ => ?_
    simp only [Function.comp_apply, G, Z]
    rw [Int.natCast_div, val_sum_eq]
  have hcardFG : #(S.image fun U => (∑ k, a k * U k).val / m) = #(S.image G) := by
    rw [← hFG, card_image_of_injective _ Nat.cast_injective]
  have hJb : ∀ U, ∀ k, |J U k| ≤ 2 * B := by
    intro U k
    have e := hJ U k
    have h1 := ZMod.val_lt (a k * U k)
    have h2 := ZMod.val_lt (U k)
    have a1 := abs_le.1 (hub k)
    have a2 := abs_le.1 (hvb k)
    have b1 : (0 : ℤ) ≤ ((a k * U k).val : ℤ) := Nat.cast_nonneg _
    have b2 : (0 : ℤ) ≤ ((U k).val : ℤ) := Nat.cast_nonneg _
    have b3 : ((a k * U k).val : ℤ) ≤ p := by exact_mod_cast h1.le
    have b4 : ((U k).val : ℤ) ≤ p := by exact_mod_cast h2.le
    have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
    rw [abs_le]
    constructor
    · by_contra hc
      push Not at hc
      have : (p : ℤ) * J U k < p * (-(2 * B)) := mul_lt_mul_of_pos_left hc hp0
      nlinarith
    · by_contra hc
      push Not at hc
      have : (p : ℤ) * (2 * B) < p * J U k := mul_lt_mul_of_pos_left hc hp0
      nlinarith
  have hJcard : #(S.image J) ≤ (4 * B + 1) ^ d := by
    calc #(S.image J) ≤ #(Fintype.piFinset fun _ : Fin d => Icc (-(2 * B : ℤ)) (2 * B)) := by
          refine card_le_card fun j hj => ?_
          obtain ⟨U, -, rfl⟩ := mem_image.1 hj
          rw [Fintype.mem_piFinset]
          intro k
          rw [mem_Icc]
          exact abs_le.1 (hJb U k)
      _ = (4 * B + 1) ^ d := by
          rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
          congr 1
          omega
  have hfib : ∀ j ∈ S.image J, #((S.filter fun U => J U = j).image G) ≤ 4 * d * B + 3 := by
    intro j _
    set D : ℕ := d * B * (m - 1) with hD
    rcases (S.filter fun U => J U = j).eq_empty_or_nonempty with h | ⟨U0, hU0⟩
    · rw [h, image_empty, card_empty]
      exact Nat.zero_le _
    have hdiam : ∀ U ∈ S.filter (fun U => J U = j), |Z U - Z U0| ≤ D := by
      intro U hU
      rw [mem_filter] at hU hU0
      have hUb := (mem_filter.1 hU.1).2
      have hU0b := (mem_filter.1 hU0.1).2
      have hk : ∀ k, |((a k * U k).val : ℤ) - (a k * U0 k).val| ≤ B * (m - 1) := by
        intro k
        have e1 := hJ U k
        have e2 := hJ U0 k
        rw [hU.2, ← hU0.2] at e1
        have ht := val_in_box hm (hUb k) (hU0b k)
        have e3 : v k * (((a k * U k).val : ℤ) - (a k * U0 k).val) =
            u k * (((U k).val : ℤ) - (U0 k).val) := by linarith
        have e4 := congrArg abs e3
        rw [abs_mul, abs_mul] at e4
        have hm1 : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
        have h5 : |u k| * |((U k).val : ℤ) - (U0 k).val| ≤ B * (m - 1) :=
          mul_le_mul (hub k) ht (abs_nonneg _) (Nat.cast_nonneg B)
        have h6 : |((a k * U k).val : ℤ) - (a k * U0 k).val| ≤
            |v k| * |((a k * U k).val : ℤ) - (a k * U0 k).val| := by
          nlinarith [abs_nonneg (((a k * U k).val : ℤ) - (a k * U0 k).val), hv1 k]
        linarith
      have e : Z U - Z U0 = ∑ k, (((a k * U k).val : ℤ) - (a k * U0 k).val) := by
        simp only [Z]
        rw [sum_sub_distrib]
      rw [e]
      calc |∑ k, (((a k * U k).val : ℤ) - (a k * U0 k).val)|
          ≤ ∑ k, |((a k * U k).val : ℤ) - (a k * U0 k).val| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin d, (B : ℤ) * (m - 1) := sum_le_sum fun k _ => hk k
        _ = D := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
            push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm.ne')]
            ring
    have himg : (S.filter fun U => J U = j).image G =
        ((S.filter fun U => J U = j).image Z).image fun z : ℤ => z % (p : ℤ) / (m : ℤ) := by
      rw [image_image]
      rfl
    rw [himg]
    refine (card_image_emod_div_le p m hm hmp (Z U0 - D) (2 * D) _ fun z hz => ?_).trans ?_
    · obtain ⟨U, hU, rfl⟩ := mem_image.1 hz
      have h := abs_le.1 (hdiam U hU)
      push_cast
      constructor <;> linarith
    · have h1 : 2 * D / m ≤ 2 * d * B := by
        rw [Nat.div_le_iff_le_mul_add_pred hm]
        rw [hD]
        rcases Nat.eq_zero_or_pos (d * B) with h0 | h0
        · rw [h0]
          simp
        · have : m - 1 + 1 = m := Nat.sub_add_cancel hm
          nlinarith
      have : 2 * (2 * D / m) + 3 ≤ 4 * d * B + 3 := by
        have := Nat.mul_le_mul_left 2 h1
        nlinarith
      exact this
  have hsub : S.image G ⊆ (S.image J).biUnion fun j => (S.filter fun U => J U = j).image G := by
    intro y hy
    obtain ⟨U, hU, rfl⟩ := mem_image.1 hy
    rw [mem_biUnion]
    exact ⟨J U, mem_image_of_mem J hU, mem_image.2 ⟨U, mem_filter.2 ⟨hU, rfl⟩, rfl⟩⟩
  rw [hcardFG]
  calc #(S.image G) ≤ #((S.image J).biUnion fun j => (S.filter fun U => J U = j).image G) :=
        card_le_card hsub
    _ ≤ ∑ j ∈ S.image J, #((S.filter fun U => J U = j).image G) := card_biUnion_le
    _ ≤ ∑ _j ∈ S.image J, (4 * d * B + 3) := sum_le_sum hfib
    _ = #(S.image J) * (4 * d * B + 3) := by rw [sum_const, smul_eq_mul]
    _ ≤ (4 * B + 1) ^ d * (4 * d * B + 3) := Nat.mul_le_mul_right _ hJcard

end

end B0116
