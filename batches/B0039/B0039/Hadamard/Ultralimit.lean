module

public import B0039.Hadamard.Basic

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

def uf : Ultrafilter ℕ := hyperfilter ℕ

instance : NeBot (uf : Filter ℕ) := Ultrafilter.neBot uf

theorem uf_le_atTop : (uf : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact hyperfilter_le_cofinite

theorem tendsto_uf_of_tendsto {a : ℕ → ℝ} {x : ℝ} (h : Tendsto a atTop (𝓝 x)) :
    Tendsto a uf (𝓝 x) :=
  h.mono_left uf_le_atTop

def ulim (a : ℕ → ℝ) : ℝ := limUnder (uf : Filter ℕ) a

theorem tendsto_ulim {a : ℕ → ℝ} (C : ℝ) (h : ∀ n, |a n| ≤ C) :
    Tendsto a uf (𝓝 (ulim a)) := by
  refine tendsto_nhds_limUnder ?_
  have hmem : (Ultrafilter.map a uf : Filter ℝ) ≤ 𝓟 (Icc (-C) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun n => abs_le.1 (h n)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map a uf) hmem
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

theorem ulim_eq {a : ℕ → ℝ} {x : ℝ} (h : Tendsto a uf (𝓝 x)) : ulim a = x :=
  h.limUnder_eq

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

@[ext]
structure BSeq (p : ∀ n, X n) where
  seq : ∀ n, X n
  bdd : ∃ C, ∀ n, dist (seq n) (p n) ≤ C

namespace BSeq

variable {p : ∀ n, X n}

theorem abs_dist_le (x y : BSeq p) : ∃ C, ∀ n, |dist (x.seq n) (y.seq n)| ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine ⟨C + D, fun n => ?_⟩
  rw [abs_of_nonneg dist_nonneg]
  calc dist (x.seq n) (y.seq n) ≤ dist (x.seq n) (p n) + dist (p n) (y.seq n) :=
        dist_triangle _ _ _
    _ ≤ C + D := by rw [dist_comm (p n)]; exact add_le_add (hC n) (hD n)

def ud (x y : BSeq p) : ℝ := ulim fun n => dist (x.seq n) (y.seq n)

theorem tendsto_ud (x y : BSeq p) :
    Tendsto (fun n => dist (x.seq n) (y.seq n)) uf (𝓝 (ud x y)) := by
  obtain ⟨C, hC⟩ := abs_dist_le x y
  exact tendsto_ulim C hC

theorem ud_eq {x y : BSeq p} {r : ℝ} (h : Tendsto (fun n => dist (x.seq n) (y.seq n)) uf (𝓝 r)) :
    ud x y = r :=
  ulim_eq h

instance : PseudoMetricSpace (BSeq p) where
  dist := ud
  dist_self x := ud_eq (by simp only [dist_self]; exact tendsto_const_nhds)
  dist_comm x y := by
    show ud x y = ud y x
    unfold ud
    congr 1
    funext n
    exact dist_comm _ _
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_ud x z)
    ((tendsto_ud x y).add (tendsto_ud y z)) (Eventually.of_forall fun _ => dist_triangle _ _ _)

theorem dist_eq_ud (x y : BSeq p) : dist x y = ud x y := rfl

theorem tendsto_dist (x y : BSeq p) :
    Tendsto (fun n => dist (x.seq n) (y.seq n)) uf (𝓝 (dist x y)) :=
  tendsto_ud x y

theorem dist_eq_of_tendsto {x y : BSeq p} {r : ℝ}
    (h : Tendsto (fun n => dist (x.seq n) (y.seq n)) uf (𝓝 r)) : dist x y = r :=
  ud_eq h

theorem dist_le_of_eventually {x y : BSeq p} {r : ℝ}
    (h : ∀ᶠ n in (uf : Filter ℕ), dist (x.seq n) (y.seq n) ≤ r) : dist x y ≤ r :=
  le_of_tendsto (tendsto_dist x y) h

end BSeq

abbrev ULim (p : ∀ n, X n) : Type _ := SeparationQuotient (BSeq p)

namespace ULim

variable {p : ∀ n, X n}

def mk (x : BSeq p) : ULim p := SeparationQuotient.mk x

theorem mk_surjective : Function.Surjective (mk : BSeq p → ULim p) :=
  SeparationQuotient.surjective_mk

theorem dist_mk (x y : BSeq p) : dist (mk x) (mk y) = dist x y :=
  SeparationQuotient.dist_mk x y

theorem mk_eq_mk {x y : BSeq p} (h : dist x y = 0) : mk x = mk y :=
  SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 h)

theorem geom_sum_le (k K : ℕ) : ∑ i ∈ Finset.Ico k K, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2) ^ k := by
  rcases le_or_gt k K with hk | hk
  · rw [Finset.sum_Ico_eq_sum_range]
    simp only [pow_add]
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
  · rw [Finset.Ico_eq_empty_of_le hk.le, Finset.sum_empty]
    positivity

instance : CompleteSpace (ULim p) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun k => (1 / 2 : ℝ) ^ k)
    (fun k => by positivity) fun u hu => ?_
  choose x hx using fun k => mk_surjective (u k)
  have hstep : ∀ j, dist (x j) (x (j + 1)) < (1 / 2) ^ j := fun j => by
    have h := hu j j (j + 1) le_rfl (Nat.le_succ j)
    rwa [← hx j, ← hx (j + 1), dist_mk] at h
  have hev : ∀ j, ∀ᶠ n in (uf : Filter ℕ),
      dist ((x j).seq n) ((x (j + 1)).seq n) < (1 / 2) ^ j := fun j =>
    (BSeq.tendsto_dist (x j) (x (j + 1))).eventually_lt_const (hstep j)
  let A : ℕ → Set ℕ := fun k =>
    {n | k ≤ n ∧ ∀ j < k, dist ((x j).seq n) ((x (j + 1)).seq n) < (1 / 2) ^ j}
  have hall : ∀ k, ∀ᶠ n in (uf : Filter ℕ),
      ∀ j < k, dist ((x j).seq n) ((x (j + 1)).seq n) < (1 / 2) ^ j := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun n j hj => absurd hj (Nat.not_lt_zero j)
    | succ k ih =>
      filter_upwards [ih, hev k] with n h1 h2 j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj | rfl
      · exact h1 j hj
      · exact h2
  have hA : ∀ k, A k ∈ (uf : Filter ℕ) := fun k => by
    have hge : ∀ᶠ n in (uf : Filter ℕ), k ≤ n := uf_le_atTop (eventually_ge_atTop k)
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
      _ ≤ 2 * (1 / 2) ^ k := geom_sum_le k (κ n)
  have hz : ∃ C, ∀ n, dist ((x (κ n)).seq n) (p n) ≤ C := by
    obtain ⟨C, hC⟩ := (x 0).bdd
    refine ⟨2 + C, fun n => ?_⟩
    have h1 := key 0 n (hA0 n)
    rw [pow_zero, mul_one] at h1
    calc dist ((x (κ n)).seq n) (p n)
        ≤ dist ((x (κ n)).seq n) ((x 0).seq n) + dist ((x 0).seq n) (p n) := dist_triangle _ _ _
      _ ≤ 2 + C := by rw [dist_comm]; exact add_le_add h1 (hC n)
  let z : BSeq p := ⟨fun n => (x (κ n)).seq n, hz⟩
  have hclose : ∀ k, dist (x k) z ≤ 2 * (1 / 2) ^ k := fun k =>
    BSeq.dist_le_of_eventually (Filter.mem_of_superset (hA k) fun n hn => key k n hn)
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

variable [∀ n, CompleteSpace (X n)] [∀ n, IsHadamard (X n)]

def midSeq (x y : BSeq p) : BSeq p where
  seq n := mid (x.seq n) (y.seq n)
  bdd := by
    obtain ⟨C, hC⟩ := x.bdd
    obtain ⟨D, hD⟩ := BSeq.abs_dist_le x y
    refine ⟨D / 2 + C, fun n => ?_⟩
    have h1 := hD n
    rw [abs_of_nonneg dist_nonneg] at h1
    calc dist (mid (x.seq n) (y.seq n)) (p n) ≤
          dist (mid (x.seq n) (y.seq n)) (x.seq n) + dist (x.seq n) (p n) := dist_triangle _ _ _
      _ ≤ D / 2 + C := by
          rw [dist_mid_left]
          linarith [hC n]

theorem midSeq_seq (x y : BSeq p) (n : ℕ) : (midSeq x y).seq n = mid (x.seq n) (y.seq n) := rfl

theorem dist_left_midSeq (x y : BSeq p) : dist x (midSeq x y) = dist x y / 2 :=
  BSeq.dist_eq_of_tendsto (by
    simp only [midSeq_seq, dist_left_mid]
    exact (BSeq.tendsto_dist x y).div_const 2)

theorem dist_midSeq_right (x y : BSeq p) : dist (midSeq x y) y = dist x y / 2 :=
  BSeq.dist_eq_of_tendsto (by
    simp only [midSeq_seq, dist_mid_right]
    exact (BSeq.tendsto_dist x y).div_const 2)

theorem cn_midSeq (x y z : BSeq p) :
    dist z (midSeq x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h1 := ((BSeq.tendsto_dist z x).pow 2).div_const 2
  have h2 := ((BSeq.tendsto_dist z y).pow 2).div_const 2
  have h3 := ((BSeq.tendsto_dist x y).pow 2).div_const 4
  exact le_of_tendsto_of_tendsto ((BSeq.tendsto_dist z (midSeq x y)).pow 2) ((h1.add h2).sub h3)
    (Eventually.of_forall fun n => cn (x.seq n) (y.seq n) (z.seq n))

instance : IsHadamard (ULim p) where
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

def point {V : Type*} (f : ∀ n, V → X n) (v : V) (h : ∃ C, ∀ n, dist (f n v) (p n) ≤ C) :
    ULim p :=
  mk ⟨fun n => f n v, h⟩

theorem tendsto_dist_point {V : Type*} (f : ∀ n, V → X n) (u v : V)
    (hu : ∃ C, ∀ n, dist (f n u) (p n) ≤ C) (hv : ∃ C, ∀ n, dist (f n v) (p n) ≤ C) :
    Tendsto (fun n => dist (f n u) (f n v)) uf (𝓝 (dist (point f u hu) (point f v hv))) := by
  rw [point, point, dist_mk]
  exact BSeq.tendsto_dist _ _

section Action

variable {G : Type*} [Group G] (ρ : ∀ n, G →* (X n ≃ᵢ X n))

def actSeq (hρ : ∀ g, ∃ C, ∀ n, dist (ρ n g (p n)) (p n) ≤ C) (g : G) (x : BSeq p) : BSeq p where
  seq n := ρ n g (x.seq n)
  bdd := by
    obtain ⟨C, hC⟩ := x.bdd
    obtain ⟨D, hD⟩ := hρ g
    refine ⟨C + D, fun n => ?_⟩
    calc dist (ρ n g (x.seq n)) (p n) ≤ dist (ρ n g (x.seq n)) (ρ n g (p n)) +
          dist (ρ n g (p n)) (p n) := dist_triangle _ _ _
      _ ≤ C + D := by rw [(ρ n g).dist_eq]; exact add_le_add (hC n) (hD n)

variable (hρ : ∀ g, ∃ C, ∀ n, dist (ρ n g (p n)) (p n) ≤ C)

theorem actSeq_seq (g : G) (x : BSeq p) (n : ℕ) : (actSeq ρ hρ g x).seq n = ρ n g (x.seq n) :=
  rfl

theorem dist_actSeq (g : G) (x y : BSeq p) :
    dist (actSeq ρ hρ g x) (actSeq ρ hρ g y) = dist x y := by
  rw [BSeq.dist_eq_ud, BSeq.dist_eq_ud, BSeq.ud, BSeq.ud]
  congr 1
  funext n
  rw [actSeq_seq, actSeq_seq, IsometryEquiv.dist_eq]

theorem actSeq_one (x : BSeq p) : actSeq ρ hρ 1 x = x := by
  ext n
  rw [actSeq_seq, map_one]
  rfl

theorem actSeq_mul (g h : G) (x : BSeq p) :
    actSeq ρ hρ (g * h) x = actSeq ρ hρ g (actSeq ρ hρ h x) := by
  ext n
  rw [actSeq_seq, actSeq_seq, actSeq_seq, map_mul, IsometryEquiv.mul_apply]

def actMap (g : G) : ULim p → ULim p :=
  SeparationQuotient.lift (fun x => mk (actSeq ρ hρ g x)) fun x y h => by
    refine mk_eq_mk ?_
    rw [dist_actSeq]
    exact Metric.inseparable_iff.1 h

theorem actMap_mk (g : G) (x : BSeq p) : actMap ρ hρ g (mk x) = mk (actSeq ρ hρ g x) :=
  SeparationQuotient.lift_mk _ x

theorem actMap_one (a : ULim p) : actMap ρ hρ 1 a = a := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  rw [actMap_mk, actSeq_one]

theorem actMap_mul (g h : G) (a : ULim p) :
    actMap ρ hρ (g * h) a = actMap ρ hρ g (actMap ρ hρ h a) := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  rw [actMap_mk, actMap_mk, actMap_mk, actSeq_mul]

def actIso (g : G) : ULim p ≃ᵢ ULim p where
  toFun := actMap ρ hρ g
  invFun := actMap ρ hρ g⁻¹
  left_inv a := by rw [← actMap_mul, inv_mul_cancel, actMap_one]
  right_inv a := by rw [← actMap_mul, mul_inv_cancel, actMap_one]
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    rw [actMap_mk, actMap_mk, dist_mk, dist_mk, dist_actSeq]

def actHom : G →* (ULim p ≃ᵢ ULim p) where
  toFun := actIso ρ hρ
  map_one' := IsometryEquiv.ext fun a => actMap_one ρ hρ a
  map_mul' g h := IsometryEquiv.ext fun a => actMap_mul ρ hρ g h a

theorem actHom_mk (g : G) (x : BSeq p) : actHom ρ hρ g (mk x) = mk (actSeq ρ hρ g x) :=
  actMap_mk ρ hρ g x

end Action

end ULim

end

end B0039
