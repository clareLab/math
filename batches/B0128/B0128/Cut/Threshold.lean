module

public import B0128.Statements.Main

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

theorem abs_sub_eq_abs_min_sub_add {a b m m' : ℝ} (ha : a ≤ m) (hb : b ≤ m)
    (ha' : a ≠ m → a ≤ m') (hb' : b ≠ m → b ≤ m') (hm : m' ≤ m) :
    |a - b| = |min a m' - min b m'| +
      (m - m') * (if (a = m ∧ b ≠ m) ∨ (a ≠ m ∧ b = m) then 1 else 0) := by
  by_cases hA : a = m <;> by_cases hB : b = m
  · subst hA
    rw [hB, ite_eq_right (by tauto)]
    simp
  · subst hA
    have h1 := hb' hB
    rw [ite_eq_left (Or.inl ⟨rfl, hB⟩), min_eq_right hm, min_eq_left h1,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - b), abs_of_nonneg (by linarith : (0 : ℝ) ≤ m' - b)]
    ring
  · subst hB
    have h1 := ha' hA
    rw [ite_eq_left (Or.inr ⟨hA, rfl⟩), min_eq_right hm, min_eq_left h1,
      abs_of_nonpos (by linarith : a - b ≤ 0), abs_of_nonpos (by linarith : a - m' ≤ 0)]
    ring
  · rw [ite_eq_right (by tauto), min_eq_left (ha' hA), min_eq_left (hb' hB)]
    ring

namespace Network

variable (N : Network)

theorem sum_le_of_forall_cut (κ : ℝ)
    (hcut : ∀ B : Finset N.V, κ * N.separatedSessions B ≤ N.cutCapacity B) :
    ∀ (n : ℕ) (ψ : N.V → ℝ), (Finset.univ.image ψ).card ≤ n →
      κ * ∑ i, |ψ (N.src i) - ψ (N.snk i)| ≤
        ∑ e, (N.cap e : ℝ) * |ψ (N.ends e).1 - ψ (N.ends e).2| := by
  classical
  intro n
  induction n with
  | zero =>
    intro ψ h
    have hall : ∀ u w, ψ u = ψ w := fun u w => by
      have := Finset.card_le_one.1 (h.trans (Nat.zero_le 1)) (ψ u)
        (Finset.mem_image_of_mem _ (Finset.mem_univ u)) (ψ w)
        (Finset.mem_image_of_mem _ (Finset.mem_univ w))
      exact this
    have hS : ∑ i, |ψ (N.src i) - ψ (N.snk i)| = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall (N.src i) (N.snk i), sub_self, abs_zero]
    have hE : ∑ e, (N.cap e : ℝ) * |ψ (N.ends e).1 - ψ (N.ends e).2| = 0 :=
      Finset.sum_eq_zero fun e _ => by
        rw [hall (N.ends e).1 (N.ends e).2, sub_self, abs_zero, mul_zero]
    rw [hS, hE, mul_zero]
  | succ n ih =>
    intro ψ h
    by_cases h1 : (Finset.univ.image ψ).card ≤ 1
    · have hall : ∀ u w, ψ u = ψ w := fun u w =>
        Finset.card_le_one.1 h1 (ψ u) (Finset.mem_image_of_mem _ (Finset.mem_univ u)) (ψ w)
          (Finset.mem_image_of_mem _ (Finset.mem_univ w))
      have hS : ∑ i, |ψ (N.src i) - ψ (N.snk i)| = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall (N.src i) (N.snk i), sub_self, abs_zero]
      have hE : ∑ e, (N.cap e : ℝ) * |ψ (N.ends e).1 - ψ (N.ends e).2| = 0 :=
        Finset.sum_eq_zero fun e _ => by
          rw [hall (N.ends e).1 (N.ends e).2, sub_self, abs_zero, mul_zero]
      rw [hS, hE, mul_zero]
    push Not at h1
    set I := Finset.univ.image ψ with hI
    have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
    set m := I.max' hIne with hm
    have hI'ne : (I.erase m).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.max'_mem _ _)]
      omega
    set m' := (I.erase m).max' hI'ne with hm'
    have hmem' : m' ∈ I.erase m := Finset.max'_mem _ _
    have hm'm : m' ≤ m := Finset.le_max' _ _ (Finset.mem_of_mem_erase hmem')
    have hle : ∀ v, ψ v ≤ m := fun v =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    have hle' : ∀ v, ψ v ≠ m → ψ v ≤ m' := fun v hv =>
      Finset.le_max' _ _ (Finset.mem_erase.2 ⟨hv, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
    set ψ' : N.V → ℝ := fun v => min (ψ v) m' with hψ'
    have hsub : Finset.univ.image ψ' ⊆ I.erase m := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hx
      by_cases hv : ψ v = m
      · rw [hψ']
        simp only
        rw [min_eq_right (hv ▸ hm'm)]
        exact hmem'
      · rw [hψ']
        simp only
        rw [min_eq_left (hle' v hv)]
        exact Finset.mem_erase.2 ⟨hv, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    have hcard : (Finset.univ.image ψ').card ≤ n := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.max'_mem _ _)] at this
      omega
    have hIH := ih ψ' hcard
    set B := Finset.univ.filter fun v => ψ v = m with hB
    have hmemB : ∀ v, v ∈ B ↔ ψ v = m := fun v => by simp [hB]
    have hpair : ∀ u w, |ψ u - ψ w| = |ψ' u - ψ' w| +
        (m - m') * (if (u ∈ B ∧ w ∉ B) ∨ (u ∉ B ∧ w ∈ B) then 1 else 0) := by
      intro u w
      rw [abs_sub_eq_abs_min_sub_add (hle u) (hle w) (hle' u) (hle' w) hm'm]
      by_cases hu : ψ u = m <;> by_cases hw : ψ w = m <;> simp [hu, hw, hmemB, hψ']
    have hX : ∑ e, (N.cap e : ℝ) * |ψ (N.ends e).1 - ψ (N.ends e).2| =
        ∑ e, (N.cap e : ℝ) * |ψ' (N.ends e).1 - ψ' (N.ends e).2| +
          (m - m') * N.cutCapacity B := by
      simp only [hpair, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [cutCapacity, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have hY : ∑ i, |ψ (N.src i) - ψ (N.snk i)| =
        ∑ i, |ψ' (N.src i) - ψ' (N.snk i)| + (m - m') * N.separatedSessions B := by
      simp only [hpair, Finset.sum_add_distrib]
      congr 1
      rw [separatedSessions, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hX, hY, mul_add]
    have hd : 0 ≤ m - m' := by linarith
    have := mul_le_mul_of_nonneg_left (hcut B) hd
    nlinarith

theorem exists_cut_of_lt (ψ : N.V → ℝ) (κ : ℝ)
    (h : ∑ e, (N.cap e : ℝ) * |ψ (N.ends e).1 - ψ (N.ends e).2| <
      κ * ∑ i, |ψ (N.src i) - ψ (N.snk i)|) :
    ∃ B : Finset N.V, (N.cutCapacity B : ℝ) < κ * N.separatedSessions B := by
  by_contra hne
  push Not at hne
  have := N.sum_le_of_forall_cut κ hne _ ψ le_rfl
  linarith

end Network

end B0128
