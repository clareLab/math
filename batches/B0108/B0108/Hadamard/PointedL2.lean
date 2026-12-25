module

public import B0039.Hadamard.Product

@[expose] public section

namespace B0108

open B0039

open Topology Filter Set

noncomputable section

theorem sqrt_tsum_triangle {ι : Type*} (a b c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, c i ≤ a i + b i) (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2)
    (hcs : Summable fun i => c i ^ 2) :
    √(∑' i, c i ^ 2) ≤ √(∑' i, a i ^ 2) + √(∑' i, b i ^ 2) := by
  have key : ∑' i, c i ^ 2 ≤ (√(∑' i, a i ^ 2) + √(∑' i, b i ^ 2)) ^ 2 := by
    refine hcs.tsum_le_of_sum_le fun s => ?_
    have h1 := sqrt_sum_triangle s (w := fun _ => 1) (fun _ => zero_le_one) a b c hc h
    simp only [one_mul] at h1
    have h2 : √(∑ i ∈ s, a i ^ 2) ≤ √(∑' i, a i ^ 2) :=
      Real.sqrt_le_sqrt (ha.sum_le_tsum s fun i _ => sq_nonneg _)
    have h3 : √(∑ i ∈ s, b i ^ 2) ≤ √(∑' i, b i ^ 2) :=
      Real.sqrt_le_sqrt (hb.sum_le_tsum s fun i _ => sq_nonneg _)
    have h4 : 0 ≤ ∑ i ∈ s, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc ∑ i ∈ s, c i ^ 2 = √(∑ i ∈ s, c i ^ 2) ^ 2 := (Real.sq_sqrt h4).symm
      _ ≤ (√(∑' i, a i ^ 2) + √(∑' i, b i ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans (add_le_add h2 h3)) 2
  calc √(∑' i, c i ^ 2) ≤ √((√(∑' i, a i ^ 2) + √(∑' i, b i ^ 2)) ^ 2) := Real.sqrt_le_sqrt key
    _ = √(∑' i, a i ^ 2) + √(∑' i, b i ^ 2) := Real.sqrt_sq (by positivity)

theorem sq_dist_le {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    dist x z ^ 2 ≤ 2 * dist x y ^ 2 + 2 * dist y z ^ 2 := by
  have h := dist_triangle x y z
  have := dist_nonneg (x := x) (y := z)
  nlinarith [sq_nonneg (dist x y - dist y z)]

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

@[ext]
structure PL2 (o : ∀ i, X i) where
  val : ∀ i, X i
  summable : Summable fun i => dist (val i) (o i) ^ 2

namespace PL2

variable {o : ∀ i, X i}

theorem summable_dist (x y : PL2 o) : Summable fun i => dist (x.val i) (y.val i) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    ((x.summable.mul_left 2).add (y.summable.mul_left 2))
  have h := sq_dist_le (x.val i) (o i) (y.val i)
  rw [dist_comm (o i)] at h
  exact h

instance : MetricSpace (PL2 o) where
  dist x y := √(∑' i, dist (x.val i) (y.val i) ^ 2)
  dist_self x := by
    show √(∑' i, dist (x.val i) (x.val i) ^ 2) = 0
    simp
  dist_comm x y := by
    show √(∑' i, dist (x.val i) (y.val i) ^ 2) = √(∑' i, dist (y.val i) (x.val i) ^ 2)
    congr 1
    exact tsum_congr fun i => by rw [dist_comm]
  dist_triangle x y z := sqrt_tsum_triangle _ _ _ (fun _ => dist_nonneg)
    (fun i => dist_triangle (x.val i) (y.val i) (z.val i)) (summable_dist x y)
    (summable_dist y z) (summable_dist x z)
  eq_of_dist_eq_zero {x y} h := by
    have h0 : ∑' i, dist (x.val i) (y.val i) ^ 2 = 0 :=
      (Real.sqrt_eq_zero (tsum_nonneg fun i => sq_nonneg _)).1 h
    ext i
    have h1 := (summable_dist x y).le_tsum i (fun j _ => sq_nonneg _)
    rw [h0] at h1
    have h2 : dist (x.val i) (y.val i) ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem dist_def (x y : PL2 o) : dist x y = √(∑' i, dist (x.val i) (y.val i) ^ 2) := rfl

theorem dist_sq (x y : PL2 o) : dist x y ^ 2 = ∑' i, dist (x.val i) (y.val i) ^ 2 := by
  rw [dist_def, Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)]

theorem coord_le (x y : PL2 o) (i : ι) : dist (x.val i) (y.val i) ≤ dist x y := by
  have h1 := (summable_dist x y).le_tsum i (fun j _ => sq_nonneg _)
  rw [dist_def]
  calc dist (x.val i) (y.val i) = √(dist (x.val i) (y.val i) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(∑' j, dist (x.val j) (y.val j) ^ 2) := Real.sqrt_le_sqrt h1

instance [∀ i, CompleteSpace (X i)] : CompleteSpace (PL2 o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : ∀ i, CauchySeq fun n => (u n).val i := fun i => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => (coord_le (u m) (u n) i).trans_lt (hN m hm n hn)⟩
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hc i)
  have hbound : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ s : Finset ι,
      ∑ i ∈ s, dist ((u m).val i) (a i) ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm s => ?_⟩
    have hlim : Tendsto (fun n => ∑ i ∈ s, dist ((u m).val i) ((u n).val i) ^ 2) atTop
        (𝓝 (∑ i ∈ s, dist ((u m).val i) (a i) ^ 2)) :=
      tendsto_finsetSum s fun i _ => (tendsto_const_nhds.dist (ha i)).pow 2
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    calc ∑ i ∈ s, dist ((u m).val i) ((u n).val i) ^ 2
        ≤ ∑' i, dist ((u m).val i) ((u n).val i) ^ 2 :=
          (summable_dist (u m) (u n)).sum_le_tsum s (fun i _ => sq_nonneg _)
      _ = dist (u m) (u n) ^ 2 := (dist_sq _ _).symm
      _ ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg (hN m hm n hn).le 2
  obtain ⟨N₁, hN₁⟩ := hbound 1 one_pos
  have hsN : Summable fun i => dist ((u N₁).val i) (a i) ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) (hN₁ N₁ le_rfl)
  have hsa : Summable fun i => dist (a i) (o i) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      ((hsN.mul_left 2).add ((u N₁).summable.mul_left 2))
    have h := sq_dist_le (a i) ((u N₁).val i) (o i)
    rw [dist_comm (a i) ((u N₁).val i)] at h
    exact h
  refine ⟨⟨a, hsa⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  have hs : Summable fun i => dist ((u m).val i) (a i) ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) (hN m hm)
  have h1 : ∑' i, dist ((u m).val i) (a i) ^ 2 ≤ (ε / 2) ^ 2 := hs.tsum_le_of_sum_le (hN m hm)
  have h2 : dist (u m) ⟨a, hsa⟩ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [dist_sq]
    exact h1
  have h3 : dist (u m) ⟨a, hsa⟩ ≤ ε / 2 := (sq_le_sq₀ dist_nonneg (by positivity)).1 h2
  linarith

section Mid

variable [∀ i, CompleteSpace (X i)] [∀ i, IsHadamard (X i)]

def midP (x y : PL2 o) : PL2 o where
  val i := mid (x.val i) (y.val i)
  summable := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      ((x.summable.div_const 2).add (y.summable.div_const 2))
    have h := cn (x.val i) (y.val i) (o i)
    rw [dist_comm (o i), dist_comm (o i), dist_comm (o i)] at h
    nlinarith [sq_nonneg (dist (x.val i) (y.val i))]

theorem midP_val (x y : PL2 o) (i : ι) : (midP x y).val i = mid (x.val i) (y.val i) := rfl

instance : IsHadamard (PL2 o) where
  midpoint_cn x y := by
    refine ⟨midP x y, ?_, ?_, fun z => ?_⟩
    · refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
      rw [dist_sq, div_pow, dist_sq, ← tsum_div_const]
      exact tsum_congr fun i => by rw [midP_val, dist_left_mid]; ring
    · refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
      rw [dist_sq, div_pow, dist_sq, ← tsum_div_const]
      exact tsum_congr fun i => by rw [midP_val, dist_mid_right]; ring
    · have hs1 := (summable_dist z x).div_const 2
      have hs2 := (summable_dist z y).div_const 2
      have hs3 := (summable_dist x y).div_const 4
      have h : ∑' i, dist (z.val i) ((midP x y).val i) ^ 2 ≤
          ∑' i, (dist (z.val i) (x.val i) ^ 2 / 2 + dist (z.val i) (y.val i) ^ 2 / 2 -
            dist (x.val i) (y.val i) ^ 2 / 4) :=
        (summable_dist z (midP x y)).tsum_le_tsum (fun i => cn (x.val i) (y.val i) (z.val i))
          ((hs1.add hs2).sub hs3)
      rw [(hs1.add hs2).tsum_sub hs3, hs1.tsum_add hs2, tsum_div_const, tsum_div_const,
        tsum_div_const] at h
      rw [dist_sq, dist_sq, dist_sq, dist_sq]
      exact h

end Mid

section Embed

variable [DecidableEq ι]

def embed (o : ∀ i, X i) (j : ι) (x : X j) : PL2 o where
  val := Function.update o j x
  summable := by
    refine summable_of_ne_finset_zero (s := {j}) fun i hi => ?_
    rw [Finset.mem_singleton] at hi
    rw [Function.update_of_ne hi, dist_self]
    norm_num

theorem isometry_embed (j : ι) : Isometry (embed o j) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_def, tsum_eq_single j]
  · simp only [embed, Function.update_self]
    exact Real.sqrt_sq dist_nonneg
  · intro i hi
    simp only [embed, Function.update_of_ne hi, dist_self]
    norm_num

end Embed

end PL2

def pl2Space {ι : Type} {Z : ι → HadamardSpace} (o : ∀ i, Z i) : HadamardSpace := ⟨PL2 o⟩

end

end B0108
