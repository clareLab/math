module

public import B0180.Center.Dup
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

def kX (d Y : ℕ) : ℕ := alphaB d * (tau d + 2 ^ d * Y + 2 ^ d * tau d)

def ystep (d Y : ℕ) : ℕ := Y + (kX d Y + qB d) * 2 ^ (d + 1)

theorem kX_mono (d : ℕ) {Y Y' : ℕ} (h : Y ≤ Y') : kX d Y ≤ kX d Y' := by
  unfold kX
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ h) _) _)

theorem le_ystep (d Y : ℕ) : Y ≤ ystep d Y := Nat.le_add_right _ _

theorem ystep_mono (d : ℕ) {Y Y' : ℕ} (h : Y ≤ Y') : ystep d Y ≤ ystep d Y' := by
  unfold ystep
  exact Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.add_le_add_right (kX_mono d h) _))

theorem ystep_iter_mono (d : ℕ) : ∀ (t : ℕ) {Y Y' : ℕ}, Y ≤ Y' → (ystep d)^[t] Y ≤ (ystep d)^[t] Y'
  | 0, _, _, h => h
  | t + 1, _, _, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ystep_iter_mono d t (ystep_mono d h)

theorem le_ystep_iter (d : ℕ) : ∀ (t Y : ℕ), Y ≤ (ystep d)^[t] Y
  | 0, _ => le_rfl
  | t + 1, Y => by
    rw [Function.iterate_succ_apply]
    exact (le_ystep d Y).trans (le_ystep_iter d t _)

theorem ystep_iter_le (d : ℕ) {t t' : ℕ} (h : t ≤ t') (Y : ℕ) :
    (ystep d)^[t] Y ≤ (ystep d)^[t'] Y := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact ystep_iter_mono d t (le_ystep_iter d u Y)

theorem nrm_zsmul_le {d : ℕ} (k : ℤ) (v : Fin d → ℤ) : nrm (k • v) ≤ k.natAbs * nrm v := by
  rw [nrm_le_iff]
  intro t
  rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (natAbs_le_nrm v t)

variable {d : ℕ} [NeZero d]

noncomputable def xexp (Λ : AddSubgroup (Fin d → ℤ)) (b : ℕ) :
    ℕ → ℕ → Finset (Cut d) → Finset (Cut d)
  | 0, _, A => A
  | t + 1, Y, A => xexp Λ b t (ystep d Y) (A.biUnion (expand Λ (b + t) (kX d Y)))

noncomputable def boxA (Λ : AddSubgroup (Fin d → ℤ)) (b' R : ℕ) (β : Fin d → ℤ) :
    Finset (Cut d) :=
  (Piv Λ b')ᶜ.biUnion fun q => {(β, q, -(R : ℤ)), (β, q, (R : ℤ) + 1)}

variable {Λ : AddSubgroup (Fin d → ℤ)}

theorem card_xexp_le (b : ℕ) : ∀ (t Y : ℕ) (A : Finset (Cut d)),
    (xexp Λ b t Y A).card ≤ A.card * ((2 * kX d ((ystep d)^[t] Y) + 1) * (qB d + 3)) ^ t
  | 0, _, A => by simp [xexp]
  | t + 1, Y, A => by
    have ih := card_xexp_le b t (ystep d Y) (A.biUnion (expand Λ (b + t) (kX d Y)))
    have h1 : (A.biUnion (expand Λ (b + t) (kX d Y))).card ≤
        A.card * ((2 * kX d Y + 1) * (qB d + 3)) := by
      refine card_biUnion_le.trans ?_
      calc ∑ a ∈ A, (expand Λ (b + t) (kX d Y) a).card ≤ ∑ _a ∈ A, (2 * kX d Y + 1) * (qB d + 3) :=
            sum_le_sum fun a _ => card_expand_le Λ _ _ a
        _ = A.card * ((2 * kX d Y + 1) * (qB d + 3)) := by rw [sum_const, smul_eq_mul]
    have h2 : kX d Y ≤ kX d ((ystep d)^[t + 1] Y) := kX_mono d (le_ystep_iter d (t + 1) Y)
    have h3 : (2 * kX d Y + 1) * (qB d + 3) ≤ (2 * kX d ((ystep d)^[t + 1] Y) + 1) * (qB d + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Function.iterate_succ_apply] at h2 h3 ⊢
    calc (xexp Λ b (t + 1) Y A).card
        ≤ (A.biUnion (expand Λ (b + t) (kX d Y))).card *
            ((2 * kX d ((ystep d)^[t] (ystep d Y)) + 1) * (qB d + 3)) ^ t := ih
      _ ≤ A.card * ((2 * kX d ((ystep d)^[t] (ystep d Y)) + 1) * (qB d + 3)) *
            ((2 * kX d ((ystep d)^[t] (ystep d Y)) + 1) * (qB d + 3)) ^ t :=
          Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h3))
      _ = A.card * ((2 * kX d ((ystep d)^[t] (ystep d Y)) + 1) * (qB d + 3)) ^ (t + 1) := by
          ring

theorem nrm_expand_le {j r : ℕ} (ho : Out Λ (Wc Λ j)) (hl2 : cl Λ j ≤ 2 * r) {Y K : ℕ}
    {a b : Cut d} (ha : nrm a.1 ≤ Y * r) (hb : b ∈ expand Λ j K a) :
    nrm b.1 ≤ (Y + (K + qB d) * 2 ^ (d + 1)) * r := by
  have hid := lt_d_of_out Λ ho
  have hh : nrm (hv Λ j) ≤ 2 ^ (d + 1) * r := by
    refine (hv_spec ho).2.2.trans ?_
    calc 2 ^ (j + 1) * cl Λ j ≤ 2 ^ d * (2 * r) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hid) hl2
      _ = 2 ^ (d + 1) * r := by ring
  unfold expand at hb
  obtain ⟨k, hk, hb'⟩ := mem_biUnion.1 hb
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  have hkK : k.natAbs ≤ K := by omega
  have key : ∀ m : ℤ, m.natAbs ≤ K + qB d → nrm (a.1 + m • hv Λ j) ≤
      (Y + (K + qB d) * 2 ^ (d + 1)) * r := by
    intro m hm
    calc nrm (a.1 + m • hv Λ j) ≤ nrm a.1 + m.natAbs * nrm (hv Λ j) :=
          (nrm_add_le _ _).trans (Nat.add_le_add_left (nrm_zsmul_le m _) _)
      _ ≤ Y * r + (K + qB d) * (2 ^ (d + 1) * r) := Nat.add_le_add ha (Nat.mul_le_mul hm hh)
      _ = (Y + (K + qB d) * 2 ^ (d + 1)) * r := by ring
  rcases mem_union.1 hb' with h1 | h1
  · simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl <;> exact key k (by omega)
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 h1
    obtain ⟨hq1, hq2⟩ := mem_Icc.1 hq
    have e : a.1 + k • hv Λ j + (-(q : ℤ)) • hv Λ j = a.1 + (k - q) • hv Λ j := by
      rw [sub_smul, neg_smul]
      abel
    show nrm (a.1 + k • hv Λ j + (-(q : ℤ)) • hv Λ j) ≤ _
    rw [e]
    exact key _ (by omega)

theorem expand_free {j K : ℕ} (hg : HasPivots (cv Λ) (j + 1)) {a b : Cut d}
    (ha : a.2.1 ∉ Piv Λ (j + 1)) (hb : b ∈ expand Λ j K a) : b.2.1 ∉ Piv Λ j := by
  rcases mem_expand_snd Λ hb with h1 | h1
  · rw [h1]
    exact fun h2 => ha (Piv_mono Λ (Nat.le_succ j) h2)
  · rw [h1]
    exact pv_notMem_Piv Λ hg

theorem xexp_free {r : ℕ} (b : ℕ) : ∀ (t Y : ℕ) (A : Finset (Cut d)),
    b + t ≤ lev Λ r → (∀ a ∈ A, a.2.1 ∉ Piv Λ (b + t)) → ∀ a ∈ xexp Λ b t Y A, a.2.1 ∉ Piv Λ b
  | 0, _, A, _, hA => fun a ha => hA a ha
  | t + 1, Y, A, hle, hA => by
    refine xexp_free (r := r) b t (ystep d Y) _ (by omega) fun a ha => ?_
    obtain ⟨a', ha', hb⟩ := mem_biUnion.1 ha
    have hg : HasPivots (cv Λ) (b + t + 1) := (hasPivots_cv_lev Λ r).mono _ hle
    exact expand_free hg (hA a' ha') hb

theorem cross_step {r j : ℕ} (hj1 : lev Λ r ≤ j) (hj2 : j < lev Λ (2 * r)) {Y : ℕ}
    {a : Cut d} {z z' : Fin d → ℤ} (ha : nrm a.1 ≤ Y * r) (hz : nrm z ≤ Y * r)
    (hz' : nrm z' ≤ Y * r) (hzz : ∀ b ∈ expand Λ j (kX d Y) a, cutHolds Λ j b z ↔ cutHolds Λ j b
          z') :
    cutHolds Λ (j + 1) a z ↔ cutHolds Λ (j + 1) a z' := by
  have ho : Out Λ (Wc Λ j) := (out_of_lt_lev Λ hj2).1
  have h : IsSection Λ j := secOK_lev Λ (2 * r) hj2.le
  have hid := lt_d_of_out Λ ho
  have hlj : r < cl Λ j := by
    have ho' : Out Λ (Wc Λ (lev Λ r)) := out_of_le Λ hj1 ho
    rcases lev_spec Λ r with h1 | h1
    · exact absurd ho' h1
    · exact h1.trans_le (cl_mono Λ hj1 ho)
  have hK : ∀ w : Fin d → ℤ, nrm w ≤ Y * r → ∀ k : ℤ,
      redS Λ j (w + a.1 + k • hv Λ j) ∈ canS Λ (j + 1) → |k| ≤ kX d Y := by
    intro w hw k hk
    have hy : ∀ m ≤ j, |((w + a.1) (pv (cv Λ) m) : ℚ)| ≤ 2 * ((Y : ℚ) * r) := by
      intro m _
      have a1 := natAbs_le_nrm (w + a.1) (pv (cv Λ) m)
      have a2 := nrm_add_le w a.1
      have a3 : ((w + a.1) (pv (cv Λ) m)).natAbs ≤ 2 * (Y * r) := by omega
      have := abs_le_of_natAbs_le a3
      push_cast at this
      exact this
    have hkb := h.abs_k_le ho hy hk
    have hα := cl_le_alpha_ht ho
    have he := eps_le Λ ho
    have hl : (r : ℚ) < cl Λ j := by exact_mod_cast hlj
    have hr0 : (0 : ℚ) ≤ r := Nat.cast_nonneg _
    have hl0 : (0 : ℚ) < cl Λ j := by linarith
    have hti : (tau j : ℚ) * cl Λ j ≤ tau d * cl Λ j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast tau_mono hid.le) hl0.le
    have h2j : (2 : ℚ) ^ j * 2 ≤ 2 ^ d := by
      have : (2 : ℚ) ^ (j + 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid
      rwa [pow_succ] at this
    have hY : (0 : ℚ) ≤ Y := Nat.cast_nonneg _
    have a2 : (2 : ℚ) ^ j * (2 * ((Y : ℚ) * r)) ≤ 2 ^ d * Y * cl Λ j := by
      have b2 : (Y : ℚ) * r ≤ Y * cl Λ j := mul_le_mul_of_nonneg_left hl.le hY
      calc (2 : ℚ) ^ j * (2 * ((Y : ℚ) * r)) = 2 ^ j * 2 * (Y * r) := by ring
        _ ≤ 2 ^ d * (Y * r) := mul_le_mul_of_nonneg_right h2j (by positivity)
        _ ≤ 2 ^ d * (Y * cl Λ j) := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ = 2 ^ d * Y * cl Λ j := by ring
    have h1 : |(k : ℚ)| * ht Λ j ≤ (tau d + 2 ^ d * Y + 2 ^ d * tau d) * cl Λ j := by
      linarith
    have hαpos : (0 : ℚ) ≤ 2 ^ (d * d + 1) := by positivity
    have h2a := mul_le_mul_of_nonneg_left hα (abs_nonneg (k : ℚ))
    have h2b := mul_le_mul_of_nonneg_left h1 hαpos
    have h3 : |(k : ℚ)| * cl Λ j ≤ (2 ^ (d * d + 1) * (tau d + 2 ^ d * Y + 2 ^ d * tau d)) *
        cl Λ j := by linarith
    have h4 := le_of_mul_le_mul_right h3 hl0
    have h5 : ((|k| : ℤ) : ℚ) ≤ ((kX d Y : ℕ) : ℚ) := by
      rw [Int.cast_abs]
      unfold kX alphaB
      push_cast
      exact h4
    exact_mod_cast h5
  unfold cutHolds
  rw [h.red_succ_iff ho (hK z hz) _ _, h.red_succ_iff ho (hK z' hz') _ _]
  exact expand_iff Λ j (kX d Y) z z' a.1 a.2.1 a.2.2 hzz

theorem cross_level {r b : ℕ} (hb : lev Λ r ≤ b) : ∀ (t Y : ℕ) (A : Finset (Cut d)),
    b + t ≤ lev Λ (2 * r) → (∀ a ∈ A, nrm a.1 ≤ Y * r) →
    ∀ z z' : Fin d → ℤ, nrm z ≤ Y * r → nrm z' ≤ Y * r →
      (∀ a ∈ xexp Λ b t Y A, cutHolds Λ b a z ↔ cutHolds Λ b a z') →
      ∀ a ∈ A, cutHolds Λ (b + t) a z ↔ cutHolds Λ (b + t) a z'
  | 0, _, _, _, _, _, _, _, _, hzz => fun a ha => hzz a ha
  | t + 1, Y, A, hlev, hA, z, z', hz, hz', hzz => by
    have hA' : ∀ a ∈ A.biUnion (expand Λ (b + t) (kX d Y)), nrm a.1 ≤ ystep d Y * r := by
      intro a ha
      obtain ⟨a', ha', hb'⟩ := mem_biUnion.1 ha
      have hj : b + t < lev Λ (2 * r) := by omega
      exact nrm_expand_le (out_of_lt_lev Λ hj).1 (out_of_lt_lev Λ hj).2 (hA a' ha') hb'
    have hY : Y * r ≤ ystep d Y * r := Nat.mul_le_mul_right _ (le_ystep d Y)
    have ih := cross_level hb t (ystep d Y) _ (by omega) hA' z z' (hz.trans hY) (hz'.trans hY)
      hzz
    intro a ha
    exact cross_step (j := b + t) (by omega) (by omega) (hA a ha) hz hz' fun b' hb' =>
      ih b' (mem_biUnion.2 ⟨a, ha, hb'⟩)

theorem red_mem_prism_congr {b' R : ℕ} (h : IsSection Λ b') {β z z' : Fin d → ℤ}
    (hzz : ∀ a ∈ boxA Λ b' R β, cutHolds Λ b' a z ↔ cutHolds Λ b' a z') :
    redS Λ b' (z + β) ∈ prism Λ b' (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) ↔
      redS Λ b' (z' + β) ∈ prism Λ b' (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) := by
  rw [mem_prism Λ h, mem_prism Λ h]
  have key : ∀ q ∈ (Piv Λ b')ᶜ, ((-(R : ℤ) ≤ redS Λ b' (z + β) q ∧ redS Λ b' (z + β) q ≤ R) ↔
      (-(R : ℤ) ≤ redS Λ b' (z' + β) q ∧ redS Λ b' (z' + β) q ≤ R)) := by
    intro q hq
    have h1 := hzz (β, q, -(R : ℤ)) (mem_biUnion.2 ⟨q, hq, mem_insert_self _ _⟩)
    have h2 := hzz (β, q, (R : ℤ) + 1)
      (mem_biUnion.2 ⟨q, hq, mem_insert_of_mem (mem_singleton_self _)⟩)
    unfold cutHolds at h1 h2
    dsimp only at h1 h2
    constructor
    · rintro ⟨a1, a2⟩
      refine ⟨h1.1 a1, ?_⟩
      by_contra hc
      exact (show ¬ ((R : ℤ) + 1 ≤ redS Λ b' (z + β) q) by omega) (h2.2 (by omega))
    · rintro ⟨a1, a2⟩
      refine ⟨h1.2 a1, ?_⟩
      by_contra hc
      exact (show ¬ ((R : ℤ) + 1 ≤ redS Λ b' (z' + β) q) by omega) (h2.1 (by omega))
  constructor
  · rintro ⟨-, hb⟩
    exact ⟨h.red_mem _, fun q hq => (key q hq).1 (hb q hq)⟩
  · rintro ⟨-, hb⟩
    exact ⟨h.red_mem _, fun q hq => (key q hq).2 (hb q hq)⟩

end B0180
