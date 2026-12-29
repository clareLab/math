module

public import B0180.Algorithm.PositiveStage

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

theorem levelSets_bounded {r l T K θ t0 : ℕ} {S : Finset (Cut d)} (hT : l + T ≤ lev Λ (2 * r))
    (hK : K ≤ kNorm d + kD d) (hθ : tau d * (2 * r) + 1 ≤ θ)
    (hS : ∀ a ∈ S, CutBounded (cutRadius d r t0) θ a) :
    ∀ u ≤ T, ∀ a ∈ levelSets Λ l K T S u, CutBounded (cutRadius d r (t0 + u)) θ a
  | 0, _ => hS
  | u + 1, hu => by
    intro a ha
    exact stepSet_bounded (i := l + T - 1 - u) (by omega) hK hθ
      (levelSets_bounded hT hK hθ hS u (by omega)) ha

omit [NeZero d] in
theorem shift_nrm_le (c v : Fin d → ℤ) : nrm (-c - v) ≤ nrm c + nrm v := by
  rw [nrm_le_iff]
  intro t
  have h1 := natAbs_le_nrm c t
  have h2 := natAbs_le_nrm v t
  simp only [Pi.sub_apply, Pi.neg_apply]
  have h3 : (-c t - v t).natAbs ≤ (c t).natAbs + (v t).natAbs := by
    rw [show -c t - v t = -(c t + v t) by ring, Int.natAbs_neg]
    exact Int.natAbs_add_le _ _
  omega

theorem nbA_bounded {b ρ W ρ' θ : ℕ} {c : Fin d → ℤ} (hc : nrm c + W ≤ ρ')
    (hθ : c0B d * ρ + 1 ≤ θ) :
    ∀ e ∈ nbA Λ b (c0B d * ρ) c (latticePoints Λ W), CutBounded ρ' θ e := by
  intro e he
  obtain ⟨idx, -, -, hb⟩ := mem_nbA_iff.1 he
  refine boxA_bounded (le_trans (shift_nrm_le c _) ?_) hθ hb
  have := mem_box.1 (boxVec_mem (d := d) W idx)
  omega

theorem positiveBoxes_bounded {X : Type*} {s : Fin d → Equiv.Perm X} {x : X} {r ρ' θ : ℕ}
    (hρ : 2 * c0B d * r ≤ ρ') (hθ : c0B d * r + 1 ≤ θ) :
    ∀ e ∈ positiveBoxes s x r, CutBounded ρ' θ e := by
  intro e he
  obtain ⟨idx, -, -, -, hb⟩ := mem_positiveBoxes_iff.1 he
  exact boxA_bounded ((mem_box.1 (boxVec_mem _ idx)).trans hρ) hθ hb

def stageBound (d r : ℕ) := (c0B d + tau d) * (2 * r) + 1

theorem cutRadius_zero_ge (d r : ℕ) : (3 * c0B d + 6 * c1B d) * r ≤ cutRadius d r 0 := by
  unfold cutRadius cutFactor
  rw [zero_add, pow_one]
  exact Nat.mul_le_mul_right _ (by omega)

variable {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n} {K j : ℕ}

theorem neighborBoxes_bounded (hj : j ≤ K) (hx : x ∈ cent s K j) {y : Fin n}
    (hy : y ∈ earlierCenters s K j x) :
    ∀ e ∈ neighborBoxes s x (scl K j) (scl K (jOf s K y)) (cfC s x (scl K j) y),
      CutBounded (cutRadius d (scl K j) d) (stageBound d (scl K j)) e := by
  intro e he
  obtain ⟨hs1, hs2⟩ := earlier_scale hj hx hy
  have hcn : nrm (cfC s x (scl K j) y) ≤ 3 * c1B d * scl K j :=
    (nrm_le_l1 _).trans (earlier_info hj hx hy).2.2.2
  let Λ := latC s x (scl K j)
  let b := lev Λ (scl K (jOf s K y))
  let l := levC s x (scl K j)
  have hlb : l ≤ b := lev_mono Λ hs1
  have hbL : b ≤ lev Λ (2 * scl K j) := lev_mono Λ hs2
  have hbd : b - l ≤ d := by have := lev_le_d Λ (scl K (jOf s K y)); omega
  have hS : ∀ a ∈ neighborSet s x (scl K j) (scl K (jOf s K y)) (cfC s x (scl K j) y),
      CutBounded (cutRadius d (scl K j) 0) (stageBound d (scl K j)) a := by
    refine nbA_bounded ?_ ?_
    · have h1 := cutRadius_zero_ge d (scl K j)
      have h2 : 3 * c1B d * scl K j + (3 * c0B d + 3 * c1B d) * scl K j =
          (3 * c0B d + 6 * c1B d) * scl K j := by ring
      omega
    · unfold stageBound
      have : c0B d * scl K (jOf s K y) ≤ c0B d * (2 * scl K j) := Nat.mul_le_mul_left _ hs2
      nlinarith
  have hb := levelSets_bounded (Λ := Λ) (l := l) (T := b - l) (K := kNorm d) (t0 := 0)
    (by omega) (by omega) (by unfold stageBound; nlinarith) hS (b - l) le_rfl e (by
      rw [levelSets_last]
      exact he)
  exact hb.mono (cutRadius_mono d _ (by omega))

theorem blockCuts_bounded (hj : j ≤ K) (hx : x ∈ cent s K j) :
    ∀ e ∈ blockCuts s K j x,
      CutBounded (cutRadius d (scl K j) d) (stageBound d (scl K j)) e := by
  intro e he
  rcases (mem_latticeCuts_iff.1 he) with hp | ⟨y, hy, hn⟩
  · refine positiveBoxes_bounded ?_ ?_ e hp
    · have h1 := cutRadius_zero_ge d (scl K j)
      have h2 := cutRadius_mono d (scl K j) (Nat.zero_le d)
      have h3 : 2 * c0B d * scl K j ≤ (3 * c0B d + 6 * c1B d) * scl K j :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · unfold stageBound
      nlinarith
  · exact neighborBoxes_bounded hj hx hy e hn

end B0180.Ram
