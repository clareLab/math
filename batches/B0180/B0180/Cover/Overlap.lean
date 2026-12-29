module

public import B0180.Cover.Select
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ} {X : Type*} {s : Fin d → Equiv.Perm X}

theorem exists_defect_of_not_defectFree {x : X} {l : ℕ} (h : ¬ DefectFree s x l) :
    ∃ β, IsDefect s β ∧ Reach s x β l := by
  unfold DefectFree at h
  push Not at h
  obtain ⟨ℓ, hl, hb⟩ := h
  exact ⟨_, hb, ℓ, hl, rfl⟩

theorem not_defect_of_reach {y β : X} {l : ℕ} (hy : DefectFree s y l) (h : Reach s
      y β l) : ¬ IsDefect s β := by
  obtain ⟨ℓ, hl, rfl⟩ := h
  exact hy ℓ hl

theorem c1B_le_aB (d : ℕ) : 10 * c1B d ≤ aB d := by
  unfold aB
  omega

theorem one_le_c1B (d : ℕ) [NeZero d] : 1 ≤ c1B d := by
  unfold c1B
  have := one_le_c0B d
  have := NeZero.pos d
  nlinarith

variable [NeZero d]

theorem reach_of_overlap [DecidableEq X] {x y : X} {r r' : ℕ}
    (hov : (EC s y r' ∩ EC s x r).Nonempty) : Reach s x y (c1B d * r + c1B d * r') := by
  obtain ⟨p, hp⟩ := hov
  obtain ⟨hpy, hpx⟩ := mem_inter.1 hp
  have h1 := (mem_ball s).1 (EC_subset_ball hpx)
  have h2 := (mem_ball s).1 (EC_subset_ball hpy)
  exact Reach.trans s h1 (Reach.symm s h2)

theorem exists_c_of_overlap [DecidableEq X] {x y : X} {r r' : ℕ} (hx : DefectFree s x (aB d * r))
    (hr : 1 ≤ r) (hrr : r' ≤ 2 * r) (hov : (EC s y r' ∩ EC s x r).Nonempty) :
    ∃ c, y = orbitMap s x c ∧ l1 c ≤ 3 * c1B d * r := by
  have hn := reach_of_overlap hov
  have h3 : c1B d * r + c1B d * r' ≤ 3 * c1B d * r := by nlinarith
  have hpos : 1 ≤ 3 * c1B d * r := by
    have := one_le_c1B d
    nlinarith
  have hcl : DefectFree s x (3 * c1B d * r - 1) := DefectFree.mono s hx (by
    have := c1B_le_aB d
    have : 3 * c1B d * r ≤ aB d * r := Nat.mul_le_mul_right _ (by omega)
    omega)
  obtain ⟨w, hw, he⟩ := exists_orbitMap_of_reach s hcl (by
    rw [Nat.sub_add_cancel hpos]
    exact hn.mono s h3)
  exact ⟨w, he, by omega⟩

theorem scale_of_overlap [DecidableEq X] [Fintype X] [LinearOrder X] {K j j' : ℕ} (hjK : j ≤ K)
    (hjj : j' ≤ j)
    {x y : X} (hx : x ∈ cent s K j) (hy : y ∈ cent s K j')
    (hov : (EC s y (scl K j') ∩ EC s x (scl K j)).Nonempty) : j' = j ∨ j' + 1 = j := by
  by_contra hne
  push Not at hne
  have hj2 : j' + 2 ≤ j := by omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set r := scl K (i + 1) with hr
  set r' := scl K j' with hr'
  have hr1 : 1 ≤ r := one_le_scl K _
  have h4 : 4 * r ≤ r' := by
    rw [hr, hr']
    unfold scl
    calc 4 * 2 ^ (K - (i + 1)) = 2 ^ (K - (i + 1) + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (K - j') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnc := cent_not_defectFree hjK hx
  obtain ⟨β, hβ, hxβ⟩ := exists_defect_of_not_defectFree hnc
  have hxy := reach_of_overlap hov
  have hyβ : Reach s y β (c1B d * r + c1B d * r' + aB d * (2 * r)) :=
    Reach.trans s (Reach.symm s hxy) hxβ
  have hyc := (cent_spec hy).1
  have hlt : aB d * r' < c1B d * r + c1B d * r' + aB d * (2 * r) := by
    by_contra hge
    push Not at hge
    exact not_defect_of_reach hyc (hyβ.mono s hge) hβ
  have hA := c1B_le_aB d
  have h5 : 4 * (aB d * r') < (5 * c1B d + 2 * aB d) * r' := by
    have a1 : 4 * (c1B d * r) ≤ c1B d * r' := by nlinarith
    have a2 : 4 * (aB d * (2 * r)) ≤ 2 * aB d * r' := by nlinarith
    nlinarith
  have h6 : 4 * aB d < 5 * c1B d + 2 * aB d := by
    have : 4 * aB d * r' < (5 * c1B d + 2 * aB d) * r' := by linarith
    exact Nat.lt_of_mul_lt_mul_right this
  omega

theorem card_cubes_le {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r) (Y : Finset X)
    (e : X → ℕ) (c : X → Fin d → ℤ) (he : ∀ y ∈ Y, e y < 2)
    (hc : ∀ y ∈ Y, y = orbitMap s x (c y) ∧ l1 (c y) ≤ 3 * c1B d * r)
    (hsep : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → e y = e y' → ¬ Reach s y y' r) :
    Y.card ≤ nNb d := by
  classical
  have hd := NeZero.pos d
  set w : ℕ := r / d + 1 with hw
  have hw1 : 0 < (w : ℤ) := by rw [hw]; positivity
  set M : ℕ := 3 * c1B d * r with hM
  set idx : (Fin d → ℤ) → Fin d → ℕ := fun v t => ((v t + M) / w).toNat with hidx
  have hrd : r < d * w := Nat.lt_mul_div_succ r hd
  have hmaps : ∀ y ∈ Y, (e y, idx (c y)) ∈
      range 2 ×ˢ Fintype.piFinset fun _ : Fin d => range (6 * d * c1B d + 1) := by
    intro y hy
    refine mem_product.2 ⟨mem_range.2 (he y hy), Fintype.mem_piFinset.2 fun t => ?_⟩
    rw [mem_range]
    have a1 := natAbs_le_l1 (c y) t
    have a2 := (hc y hy).2
    have a3 : 0 ≤ c y t + M := by omega
    have a4 : c y t + M ≤ 2 * M := by omega
    have a5 : (2 * M : ℤ) < (6 * d * c1B d + 1) * w := by
      have b1 : (r : ℤ) < d * w := by exact_mod_cast hrd
      have b2 : (0 : ℤ) ≤ c1B d := Nat.cast_nonneg _
      have b3 : (2 * M : ℤ) = 6 * c1B d * r := by rw [hM]; push_cast; ring
      rw [b3]
      nlinarith
    have a6 : (c y t + M) / w < ((6 * d * c1B d + 1 : ℕ) : ℤ) :=
      (Int.ediv_lt_iff_lt_mul hw1).2 (by
      push_cast
      linarith)
    have a7 : 0 ≤ (c y t + M) / w := Int.ediv_nonneg a3 hw1.le
    simp only [hidx]
    omega
  have hinj : Set.InjOn (fun y => (e y, idx (c y))) ↑Y := by
    intro y hy y' hy' heq
    by_contra hne
    simp only [Prod.mk.injEq] at heq
    obtain ⟨he1, he2⟩ := heq
    have hcl : ∀ t, ((c y' - c y) t).natAbs ≤ r / d := by
      intro t
      have e1 := congrFun he2 t
      simp only [hidx] at e1
      have a1 := natAbs_le_l1 (c y) t
      have a2 := (hc y (mem_coe.1 hy)).2
      have a1' := natAbs_le_l1 (c y') t
      have a2' := (hc y' (mem_coe.1 hy')).2
      have a3 : 0 ≤ c y t + M := by omega
      have a3' : 0 ≤ c y' t + M := by omega
      have a7 : 0 ≤ (c y t + M) / w := Int.ediv_nonneg a3 hw1.le
      have a7' : 0 ≤ (c y' t + M) / w := Int.ediv_nonneg a3' hw1.le
      have e2 : (c y t + M) / w = (c y' t + M) / w := by omega
      have q1 := Int.emod_def (c y t + M) w
      have q2 := Int.emod_def (c y' t + M) w
      have n1 := Int.emod_nonneg (c y t + M) hw1.ne'
      have n2 := Int.emod_nonneg (c y' t + M) hw1.ne'
      have u1 := Int.emod_lt_of_pos (c y t + M) hw1
      have u2 := Int.emod_lt_of_pos (c y' t + M) hw1
      rw [← e2] at q2
      rw [Pi.sub_apply]
      have : ((r / d : ℕ) : ℤ) + 1 = w := by rw [hw]; push_cast; ring
      omega
    have hl : l1 (c y' - c y) ≤ r := by
      calc l1 (c y' - c y) = ∑ t, ((c y' - c y) t).natAbs := rfl
        _ ≤ ∑ _t : Fin d, r / d := sum_le_sum fun t _ => hcl t
        _ = d * (r / d) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ r := Nat.mul_div_le r d
    have hnear : Reach s y y' r := by
      rw [(hc y (mem_coe.1 hy)).1, (hc y' (mem_coe.1 hy')).1]
      refine (reach_orbitMap_orbitMap s (DefectFree.mono s hx ?_)).mono s hl
      have a2 := (hc y (mem_coe.1 hy)).2
      have := c1B_le_aB d
      have : 3 * c1B d * r + r ≤ aB d * r := by
        have := one_le_c1B d
        nlinarith
      omega
    exact hsep y (mem_coe.1 hy) y' (mem_coe.1 hy') hne he1 hnear
  calc Y.card ≤ (range 2 ×ˢ Fintype.piFinset fun _ : Fin d => range (6 * d * c1B d + 1)).card :=
        card_le_card_of_injOn _ hmaps hinj
    _ = nNb d := by
        rw [card_product, Fintype.card_piFinset, card_range]
        simp [nNb]

end B0180
