module

public import B0194.Lattice.DimensionDistance

@[expose] public noncomputable section

namespace B0194

open Filter Topology

variable {L K : Type*} [CompleteLattice L] [CompleteLattice K]
  {μ : L → ℝ} {ν : K → ℝ} {a b : ℕ → L} {x y : L}

def DimLimit (μ : L → ℝ) (a : ℕ → L) (x : L) : Prop :=
  Tendsto (fun n => dimDist μ (a n) x) atTop (𝓝 0)

namespace DimLimit

theorem const (μ : L → ℝ) (x : L) : DimLimit μ (fun _ => x) x := by
  simp [DimLimit, dimDist_self]

theorem of_le (h : IsDimension μ) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (he : ∀ n, dimDist μ (a n) x ≤ r n) : DimLimit μ a x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun _ => h.dimDist_nonneg _ _) he

theorem map (h : IsDimension ν) (ha : DimLimit μ a x) (f : L → K)
    (hf : ∀ u v, dimDist ν (f u) (f v) ≤ dimDist μ u v) :
    DimLimit ν (fun n => f (a n)) (f x) := of_le h ha fun _ => hf _ _

theorem dim (h : IsDimension μ) (ha : DimLimit μ a x) :
    Tendsto (fun n => μ (a n)) atTop (𝓝 (μ x)) := by
  unfold DimLimit at ha
  have hl := ha.const_sub (μ x)
  have hu := ha.const_add (μ x)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · have he := h.sub_le_dimDist x (a n)
    rw [dimDist_comm] at he
    linarith
  linarith [h.sub_le_dimDist (a n) x]

theorem inf (h : IsDimension μ) (ha : DimLimit μ a x) (hb : DimLimit μ b y) :
    DimLimit μ (fun n => a n ⊓ b n) (x ⊓ y) := by
  unfold DimLimit at ha hb
  have ht := hb.add ha
  rw [add_zero] at ht
  refine of_le h ht fun n => (h.dimDist_triangle _ (a n ⊓ y) _).trans ?_
  refine add_le_add (h.dimDist_inf_le _ _ _) ?_
  rw [inf_comm (a n), inf_comm x]
  exact h.dimDist_inf_le _ _ _

theorem dist (h : IsDimension μ) (ha : DimLimit μ a x) (hb : DimLimit μ b y) :
    Tendsto (fun n => dimDist μ (a n) (b n)) atTop (𝓝 (dimDist μ x y)) :=
  ((ha.dim h).add (hb.dim h)).sub (((ha.inf h hb).dim h).const_mul 2)

theorem unique (h : IsDimension μ) (ha : DimLimit μ a x) (hb : DimLimit μ a y) : x = y := by
  apply h.eq_of_dimDist_nonpos
  exact le_of_tendsto' (ha.dist h hb) fun n => (dimDist_self μ (a n)).le

end DimLimit

theorem IsDimension.exists_dimLimit (h : IsDimension μ) (a : ℕ → L) (c : ℝ) (hc : 0 ≤ c)
    (he : ∀ n, dimDist μ (a n) (a (n + 1)) ≤ c * (1 / 2 : ℝ) ^ n) :
    ∃ x, DimLimit μ a x := by
  let b := fun k => ⨆ n, partialSups (fun j => a (k + j)) n
  have hanti : Antitone b := by
    refine antitone_nat_of_succ_le fun k => iSup_le fun n => ?_
    refine (partialSups_le _ _ _ fun i hi => ?_).trans (le_iSup _ (n + 1))
    rw [show k + 1 + i = k + (i + 1) by omega]
    exact le_partialSups_of_le (fun j => a (k + j)) (by omega)
  have hle (k) : a k ≤ b k :=
    (le_partialSups (fun j => a (k + j)) 0).trans (le_iSup _ 0)
  have hu (k) : μ (b k) ≤ μ (a k) + 2 * c * (1 / 2 : ℝ) ^ k := by
    let s := fun j => a (k + j)
    have hs (n : ℕ) : μ (partialSups s n) + 2 * c * (1 / 2 : ℝ) ^ (k + n) ≤
        μ (a k) + 2 * c * (1 / 2 : ℝ) ^ k := by
      induction n with
      | zero => rw [partialSups_zero]; exact le_rfl
      | succ n ih =>
        have ht := h.dimDist_sup_le (partialSups s n) (s n) (s (n + 1))
        rw [sup_eq_left.mpr (le_partialSups s n), dimDist_of_le μ le_sup_left] at ht
        have hr : dimDist μ (s n) (s (n + 1)) ≤ c * (1 / 2 : ℝ) ^ (k + n) := he (k + n)
        rw [partialSups_nat_succ, ← Nat.add_assoc, pow_succ]
        linarith
    refine le_of_tendsto' (h.tendsto_iSup _ (partialSups s).monotone) fun n => ?_
    exact (le_add_of_nonneg_right (by positivity)).trans (hs n)
  refine ⟨⨅ k, b k, ?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (2 * c)
  have hl := ht.add ((h.tendsto_iInf b hanti).sub_const (μ (⨅ k, b k)))
  rw [mul_zero, sub_self, add_zero] at hl
  refine DimLimit.of_le h hl fun n => (h.dimDist_triangle _ (b n) _).trans ?_
  rw [dimDist_of_le μ (hle n), dimDist_comm μ (b n), dimDist_of_le μ (iInf_le b n)]
  exact add_le_add (by linarith [hu n]) le_rfl

end B0194
