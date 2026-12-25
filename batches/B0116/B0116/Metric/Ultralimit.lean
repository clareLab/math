module

public import B0039.Hadamard.Ultralimit

@[expose] public section

namespace B0116

open Topology Filter Set

noncomputable section

class MidpointCN (X : Type*) [PseudoMetricSpace X] where
  mid : X → X → X
  dist_left_mid : ∀ x y : X, dist x (mid x y) = dist x y / 2
  dist_mid_right : ∀ x y : X, dist (mid x y) y = dist x y / 2
  cn : ∀ x y z : X, dist z (mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4

variable {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]

@[ext]
structure BoundedSeq (p : ∀ n, X n) where
  seq : ∀ n, X n
  bdd : ∃ C, ∀ n, dist (seq n) (p n) ≤ C

namespace BoundedSeq

variable {p : ∀ n, X n}

theorem abs_dist_le (x y : BoundedSeq p) : ∃ C, ∀ n, |dist (x.seq n) (y.seq n)| ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine ⟨C + D, fun n => ?_⟩
  rw [abs_of_nonneg dist_nonneg]
  calc dist (x.seq n) (y.seq n) ≤ dist (x.seq n) (p n) + dist (p n) (y.seq n) :=
        dist_triangle _ _ _
    _ ≤ C + D := by rw [dist_comm (p n)]; exact add_le_add (hC n) (hD n)

def ultraDist (x y : BoundedSeq p) : ℝ := B0039.ulim fun n => dist (x.seq n) (y.seq n)

theorem tendsto_ultraDist (x y : BoundedSeq p) :
    Tendsto (fun n => dist (x.seq n) (y.seq n)) B0039.uf (𝓝 (ultraDist x y)) := by
  obtain ⟨C, hC⟩ := abs_dist_le x y
  exact B0039.tendsto_ulim C hC

theorem ultraDist_eq {x y : BoundedSeq p} {r : ℝ}
    (h : Tendsto (fun n => dist (x.seq n) (y.seq n)) B0039.uf (𝓝 r)) : ultraDist x y = r :=
  B0039.ulim_eq h

instance : PseudoMetricSpace (BoundedSeq p) where
  dist := ultraDist
  dist_self x := ultraDist_eq (by simp only [dist_self]; exact tendsto_const_nhds)
  dist_comm x y := by
    show ultraDist x y = ultraDist y x
    unfold ultraDist
    congr 1
    funext n
    exact dist_comm _ _
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_ultraDist x z)
    ((tendsto_ultraDist x y).add (tendsto_ultraDist y z))
    (Eventually.of_forall fun _ => dist_triangle _ _ _)

theorem tendsto_dist (x y : BoundedSeq p) :
    Tendsto (fun n => dist (x.seq n) (y.seq n)) B0039.uf (𝓝 (dist x y)) :=
  tendsto_ultraDist x y

theorem dist_eq_of_tendsto {x y : BoundedSeq p} {r : ℝ}
    (h : Tendsto (fun n => dist (x.seq n) (y.seq n)) B0039.uf (𝓝 r)) : dist x y = r :=
  ultraDist_eq h

theorem dist_le_of_eventually {x y : BoundedSeq p} {r : ℝ}
    (h : ∀ᶠ n in (B0039.uf : Filter ℕ), dist (x.seq n) (y.seq n) ≤ r) : dist x y ≤ r :=
  le_of_tendsto (tendsto_dist x y) h

end BoundedSeq

abbrev Ultralimit (p : ∀ n, X n) : Type _ := SeparationQuotient (BoundedSeq p)

namespace Ultralimit

variable {p : ∀ n, X n}

def mk (x : BoundedSeq p) : Ultralimit p := SeparationQuotient.mk x

theorem mk_surjective : Function.Surjective (mk : BoundedSeq p → Ultralimit p) :=
  SeparationQuotient.surjective_mk

theorem dist_mk (x y : BoundedSeq p) : dist (mk x) (mk y) = dist x y :=
  SeparationQuotient.dist_mk x y

theorem mk_eq_mk {x y : BoundedSeq p} (h : dist x y = 0) : mk x = mk y :=
  SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 h)

instance : CompleteSpace (Ultralimit p) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun k => (1 / 2 : ℝ) ^ k)
    (fun k => by positivity) fun u hu => ?_
  choose x hx using fun k => mk_surjective (u k)
  have hstep : ∀ j, dist (x j) (x (j + 1)) < (1 / 2) ^ j := fun j => by
    have h := hu j j (j + 1) le_rfl (Nat.le_succ j)
    rwa [← hx j, ← hx (j + 1), dist_mk] at h
  have hev : ∀ j, ∀ᶠ n in (B0039.uf : Filter ℕ),
      dist ((x j).seq n) ((x (j + 1)).seq n) < (1 / 2) ^ j := fun j =>
    (BoundedSeq.tendsto_dist (x j) (x (j + 1))).eventually_lt_const (hstep j)
  let A : ℕ → Set ℕ := fun k =>
    {n | k ≤ n ∧ ∀ j < k, dist ((x j).seq n) ((x (j + 1)).seq n) < (1 / 2) ^ j}
  have hall : ∀ k, ∀ᶠ n in (B0039.uf : Filter ℕ),
      ∀ j < k, dist ((x j).seq n) ((x (j + 1)).seq n) < (1 / 2) ^ j := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun n j hj => absurd hj (Nat.not_lt_zero j)
    | succ k ih =>
      filter_upwards [ih, hev k] with n h1 h2 j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj | rfl
      · exact h1 j hj
      · exact h2
  have hA : ∀ k, A k ∈ (B0039.uf : Filter ℕ) := fun k => by
    have hge : ∀ᶠ n in (B0039.uf : Filter ℕ), k ≤ n :=
      B0039.uf_le_atTop (eventually_ge_atTop k)
    filter_upwards [hge, hall k] with n h1 h2
    exact ⟨h1, h2⟩
  let κ : ℕ → ℕ := fun n => Nat.findGreatest (fun k => n ∈ A k) n
  have hA0 : ∀ n, n ∈ A 0 := fun n => ⟨Nat.zero_le n, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have key : ∀ k n, n ∈ A k → dist ((x k).seq n) ((x (κ n)).seq n) ≤ 2 * (1 / 2) ^ k := by
    intro k n hn
    have hkn : k ≤ κ n := Nat.le_findGreatest (P := fun k => n ∈ A k) hn.1 hn
    have hspec : n ∈ A (κ n) := Nat.findGreatest_spec (P := fun k => n ∈ A k) hn.1 hn
    calc dist ((x k).seq n) ((x (κ n)).seq n)
        ≤ ∑ i ∈ Finset.Ico k (κ n), dist ((x i).seq n) ((x (i + 1)).seq n) :=
          dist_le_Ico_sum_dist (fun i => (x i).seq n) hkn
      _ ≤ ∑ i ∈ Finset.Ico k (κ n), (1 / 2 : ℝ) ^ i :=
          Finset.sum_le_sum fun i hi => (hspec.2 i (Finset.mem_Ico.1 hi).2).le
      _ ≤ 2 * (1 / 2) ^ k := B0039.ULim.geom_sum_le k (κ n)
  have hz : ∃ C, ∀ n, dist ((x (κ n)).seq n) (p n) ≤ C := by
    obtain ⟨C, hC⟩ := (x 0).bdd
    refine ⟨2 + C, fun n => ?_⟩
    have h1 := key 0 n (hA0 n)
    rw [pow_zero, mul_one] at h1
    calc dist ((x (κ n)).seq n) (p n)
        ≤ dist ((x (κ n)).seq n) ((x 0).seq n) + dist ((x 0).seq n) (p n) := dist_triangle _ _ _
      _ ≤ 2 + C := by rw [dist_comm]; exact add_le_add h1 (hC n)
  let z : BoundedSeq p := ⟨fun n => (x (κ n)).seq n, hz⟩
  have hclose : ∀ k, dist (x k) z ≤ 2 * (1 / 2) ^ k := fun k =>
    BoundedSeq.dist_le_of_eventually (Filter.mem_of_superset (hA k) fun n hn => key k n hn)
  refine ⟨mk z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun k hk => ?_⟩
  rw [← hx k, dist_mk]
  calc dist (x k) z ≤ 2 * (1 / 2) ^ k := hclose k
    _ ≤ 2 * (1 / 2) ^ N := by
        have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk
        linarith
    _ < ε := by linarith

section Mid

variable [∀ n, MidpointCN (X n)]

def midSeq (x y : BoundedSeq p) : BoundedSeq p where
  seq n := MidpointCN.mid (x.seq n) (y.seq n)
  bdd := by
    obtain ⟨C, hC⟩ := x.bdd
    obtain ⟨D, hD⟩ := BoundedSeq.abs_dist_le x y
    refine ⟨D / 2 + C, fun n => ?_⟩
    have h1 := hD n
    rw [abs_of_nonneg dist_nonneg] at h1
    calc dist (MidpointCN.mid (x.seq n) (y.seq n)) (p n) ≤
          dist (MidpointCN.mid (x.seq n) (y.seq n)) (x.seq n) + dist (x.seq n) (p n) :=
          dist_triangle _ _ _
      _ ≤ D / 2 + C := by
          rw [dist_comm, MidpointCN.dist_left_mid]
          linarith [hC n]

theorem midSeq_seq (x y : BoundedSeq p) (n : ℕ) :
    (midSeq x y).seq n = MidpointCN.mid (x.seq n) (y.seq n) := rfl

theorem dist_left_midSeq (x y : BoundedSeq p) : dist x (midSeq x y) = dist x y / 2 :=
  BoundedSeq.dist_eq_of_tendsto (by
    simp only [midSeq_seq, MidpointCN.dist_left_mid]
    exact (BoundedSeq.tendsto_dist x y).div_const 2)

theorem dist_midSeq_right (x y : BoundedSeq p) : dist (midSeq x y) y = dist x y / 2 :=
  BoundedSeq.dist_eq_of_tendsto (by
    simp only [midSeq_seq, MidpointCN.dist_mid_right]
    exact (BoundedSeq.tendsto_dist x y).div_const 2)

theorem cn_midSeq (x y z : BoundedSeq p) :
    dist z (midSeq x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h1 := ((BoundedSeq.tendsto_dist z x).pow 2).div_const 2
  have h2 := ((BoundedSeq.tendsto_dist z y).pow 2).div_const 2
  have h3 := ((BoundedSeq.tendsto_dist x y).pow 2).div_const 4
  exact le_of_tendsto_of_tendsto ((BoundedSeq.tendsto_dist z (midSeq x y)).pow 2)
    ((h1.add h2).sub h3)
    (Eventually.of_forall fun n => MidpointCN.cn (x.seq n) (y.seq n) (z.seq n))

instance : B0039.IsHadamard (Ultralimit p) where
  midpoint_cn a b := by
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    refine ⟨mk (midSeq x y), ?_, ?_, fun c => ?_⟩
    · rw [dist_mk, dist_mk, dist_left_midSeq]
    · rw [dist_mk, dist_mk, dist_midSeq_right]
    · obtain ⟨z, rfl⟩ := mk_surjective c
      rw [dist_mk, dist_mk, dist_mk, dist_mk]
      exact cn_midSeq x y z

end Mid

section Action

variable {G : Type*} [Group G] (ρ : ∀ n, G →* (X n ≃ᵢ X n))

def actSeq (hρ : ∀ g, ∃ C, ∀ n, dist (ρ n g (p n)) (p n) ≤ C) (g : G) (x : BoundedSeq p) :
    BoundedSeq p where
  seq n := ρ n g (x.seq n)
  bdd := by
    obtain ⟨C, hC⟩ := x.bdd
    obtain ⟨D, hD⟩ := hρ g
    refine ⟨C + D, fun n => ?_⟩
    calc dist (ρ n g (x.seq n)) (p n) ≤ dist (ρ n g (x.seq n)) (ρ n g (p n)) +
          dist (ρ n g (p n)) (p n) := dist_triangle _ _ _
      _ ≤ C + D := by rw [(ρ n g).dist_eq]; exact add_le_add (hC n) (hD n)

variable (hρ : ∀ g, ∃ C, ∀ n, dist (ρ n g (p n)) (p n) ≤ C)

theorem actSeq_seq (g : G) (x : BoundedSeq p) (n : ℕ) :
    (actSeq ρ hρ g x).seq n = ρ n g (x.seq n) :=
  rfl

theorem dist_actSeq (g : G) (x y : BoundedSeq p) :
    dist (actSeq ρ hρ g x) (actSeq ρ hρ g y) = dist x y := by
  refine BoundedSeq.dist_eq_of_tendsto ?_
  simp only [actSeq_seq, IsometryEquiv.dist_eq]
  exact BoundedSeq.tendsto_dist x y

theorem actSeq_one (x : BoundedSeq p) : actSeq ρ hρ 1 x = x := by
  ext n
  rw [actSeq_seq, map_one]
  rfl

theorem actSeq_mul (g h : G) (x : BoundedSeq p) :
    actSeq ρ hρ (g * h) x = actSeq ρ hρ g (actSeq ρ hρ h x) := by
  ext n
  rw [actSeq_seq, actSeq_seq, actSeq_seq, map_mul, IsometryEquiv.mul_apply]

def actMap (g : G) : Ultralimit p → Ultralimit p :=
  SeparationQuotient.lift (fun x => mk (actSeq ρ hρ g x)) fun x y h => by
    refine mk_eq_mk ?_
    rw [dist_actSeq]
    exact Metric.inseparable_iff.1 h

theorem actMap_mk (g : G) (x : BoundedSeq p) : actMap ρ hρ g (mk x) = mk (actSeq ρ hρ g x) :=
  SeparationQuotient.lift_mk _ x

theorem actMap_one (a : Ultralimit p) : actMap ρ hρ 1 a = a := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  rw [actMap_mk, actSeq_one]

theorem actMap_mul (g h : G) (a : Ultralimit p) :
    actMap ρ hρ (g * h) a = actMap ρ hρ g (actMap ρ hρ h a) := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  rw [actMap_mk, actMap_mk, actMap_mk, actSeq_mul]

def actIso (g : G) : Ultralimit p ≃ᵢ Ultralimit p where
  toFun := actMap ρ hρ g
  invFun := actMap ρ hρ g⁻¹
  left_inv a := by rw [← actMap_mul, inv_mul_cancel, actMap_one]
  right_inv a := by rw [← actMap_mul, mul_inv_cancel, actMap_one]
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    rw [actMap_mk, actMap_mk, dist_mk, dist_mk, dist_actSeq]

def actHom : G →* (Ultralimit p ≃ᵢ Ultralimit p) where
  toFun := actIso ρ hρ
  map_one' := IsometryEquiv.ext fun a => actMap_one ρ hρ a
  map_mul' g h := IsometryEquiv.ext fun a => actMap_mul ρ hρ g h a

theorem actHom_mk (g : G) (x : BoundedSeq p) : actHom ρ hρ g (mk x) = mk (actSeq ρ hρ g x) :=
  actMap_mk ρ hρ g x

end Action

end Ultralimit

end

end B0116
