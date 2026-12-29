module

public import B0180.Algorithm.SetupBounds
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n P Q K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}

theorem stage_tau (d r : ℕ) : tau d * (2 * r) + 1 ≤ stageBound d r := by
  unfold stageBound
  nlinarith

omit [NeZero d] in
theorem chain_le (sc : Scale d n (scl K j) P Q) :
    ∀ i < lev (latC s x (scl K j)) (2 * scl K j), ∀ t : Fin d,
      |cv (latC s x (scl K j)) i t| ≤ Q := by
  intro i hi t
  obtain ⟨-, hcl⟩ := out_of_lt_lev _ hi
  have h1 := (natAbs_le_nrm (cv (latC s x (scl K j)) i) t).trans hcl
  have h2 := sc.le_Q sc.twoR_le (by norm_num)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h2

theorem hv_le {i : ℕ} (hi : i < lev (latC s x (scl K j)) (2 * scl K j)) :
    nrm (hv (latC s x (scl K j)) i) ≤ 2 ^ d * (2 * scl K j) := by
  obtain ⟨ho, hcl⟩ := out_of_lt_lev _ hi
  exact (hv_spec ho).2.2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num)
    (lt_d_of_out _ ho)) hcl)

theorem level_products (sc : Scale d n (scl K j) P Q) {K' : ℕ} (hK : K' ≤ P ^ 1) {i : ℕ}
    (hi : i < lev (latC s x (scl K j)) (2 * scl K j)) :
    sgB d * cl (latC s x (scl K j)) i ≤ Q ∧ tau d * cl (latC s x (scl K j)) i + 1 ≤ Q ∧
      tau i * cl (latC s x (scl K j)) i ≤ Q ∧
      stageBound d (scl K j) + c0B d * (radiusMultiplier d * scl K j) +
        sgB d * cl (latC s x (scl K j)) i ≤ Q ∧
      nrm (hv (latC s x (scl K j)) i) ≤ 2 ^ d * (2 * scl K j) ∧
      ExpandBounds d i K' (c0B d * (radiusMultiplier d * scl K j)) (2 ^ d * (2 * scl K j)) Q := by
  obtain ⟨ho, hcl⟩ := out_of_lt_lev _ hi
  have hid := lt_d_of_out _ ho
  have hc : cl (latC s x (scl K j)) i ≤ P ^ 2 := hcl.trans sc.twoR_le
  have h2 := sc.two
  have h1 := sc.pos
  have hti : tau i ≤ P ^ 1 := (tau_mono hid.le).trans sc.tau_le
  refine ⟨sc.le_Q (pw_mul sc.sg_le hc) (by norm_num), sc.le_Q (pw_add h2 (pw_mul sc.tau_le hc)
      (one_le_pw h1 _)) (by norm_num), sc.le_Q (pw_mul hti hc) (by norm_num), ?_, hv_le hi,
    ⟨?_, hid, ?_, ?_⟩⟩
  · have a1 := pw_mono h1 sc.stage_le (show 5 ≤ 5 by norm_num)
    have a2 := pw_mono h1 sc.Y_le (show 2 ≤ 5 by norm_num)
    have a3 := pw_mono h1 (pw_mul sc.sg_le hc) (show 1 + 2 ≤ 5 by norm_num)
    exact sc.le_Q (pw_add h2 (pw_add h2 a1 a2) (pw_mono h1 a3 (by norm_num))) (by norm_num)
  · exact sc.lt_Q (pw_add h2 (pw_mul sc.d_le sc.d_le) (pw_mono h1 sc.d_le (by norm_num)))
      (by norm_num)
  · have a1 := pw_mono h1 sc.Y_le (show 2 ≤ 4 by norm_num)
    have a2 := pw_mul hK sc.H_le
    have a3 := pw_mul sc.qB_le' sc.H_le
    exact sc.le_Q (pw_add h2 (pw_add h2 a1 a2) (pw_mono h1 a3 (by norm_num))) (by norm_num)
  · have a1 : 2 * K' ≤ P ^ 2 := pw_mul (pw_one h2) hK
    have a2 : 2 * K' + qB d ≤ P ^ 3 := pw_add h2 a1 (pw_mono h1 sc.qB_le' (by norm_num))
    have a3 : 2 ≤ P ^ 3 := pw_mono h1 (pw_one h2) (by norm_num)
    exact sc.le_Q (pw_add h2 a2 a3) (by norm_num)

theorem bounded_rows {r i t : ℕ} (hd : 2 ≤ d) {Λ : AddSubgroup (Fin d → ℤ)}
    (hi : i ≤ lev Λ (2 * r)) (ht : t ≤ 2 * d + 1) {a : Cut d}
    (ha : CutBounded (cutRadius d r t) (stageBound d r) a) :
    nrm a.1 ≤ reductionRadius d (radiusMultiplier d * r) i ∧
      a.2.2.natAbs ≤ stageBound d r ∧
      nrm (redS Λ i a.1) ≤ c0B d * (radiusMultiplier d * r) := by
  have hR := cutRadius_le (r := r) hd ht
  refine ⟨ha.1.trans (hR.trans (reductionRadius_ge _ _ _)), ha.2, ?_⟩
  exact (redS_radius hi ha.1).trans (Nat.mul_le_mul_left _ hR)

theorem neighborSet_bounded (hj : j ≤ K) (hx : x ∈ cent s K j) {y : Fin n}
    (hy : y ∈ earlierCenters s K j x) :
    ∀ a ∈ neighborSet s x (scl K j) (scl K (jOf s K y)) (cfC s x (scl K j) y),
      CutBounded (cutRadius d (scl K j) 0) (stageBound d (scl K j)) a := by
  obtain ⟨hs1, hs2⟩ := earlier_scale hj hx hy
  have hcn : nrm (cfC s x (scl K j) y) ≤ 3 * c1B d * scl K j :=
    (nrm_le_l1 _).trans (earlier_info hj hx hy).2.2.2
  refine nbA_bounded ?_ ?_
  · have h1 := cutRadius_zero_ge d (scl K j)
    have h2 : 3 * c1B d * scl K j + (3 * c0B d + 3 * c1B d) * scl K j =
        (3 * c0B d + 6 * c1B d) * scl K j := by ring
    omega
  · unfold stageBound
    have : c0B d * scl K (jOf s K y) ≤ c0B d * (2 * scl K j) := Nat.mul_le_mul_left _ hs2
    nlinarith

end B0180.Ram
