module

public import B0037.FiniteTest
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace B0037

open Module Statements Topology Filter

noncomputable section

universe u v w

section Box

variable {S : Type*} [Ring S]

def box (S : Type*) : Set (Mat S → ℝ) :=
  Set.pi Set.univ (fun A : Mat S => Set.Icc (0 : ℝ) (A.2.1 + 1))

omit [Ring S] in
theorem isCompact_box : IsCompact (box S) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem isClosed_sylSet : IsClosed {r : Mat S → ℝ | IsSylvester r} := by
  have hev : ∀ A : Mat S, Continuous fun r : Mat S → ℝ => r A := fun A => continuous_apply A
  have h : {r : Mat S → ℝ | IsSylvester r} =
      {r | r ⟨0, 0, 1⟩ = 1} ∩
      ((⋂ (k : ℕ) (l : ℕ) (k' : ℕ) (l' : ℕ) (A : Matrix (Fin (k + 1)) (Fin (l + 1)) S)
          (B : Matrix (Fin (k' + 1)) (Fin (l' + 1)) S),
          {r : Mat S → ℝ | r (blockMat A 0 B) = r ⟨k, l, A⟩ + r ⟨k', l', B⟩}) ∩
        ((⋂ (k : ℕ) (l : ℕ) (k' : ℕ) (l' : ℕ) (A : Matrix (Fin (k + 1)) (Fin (l + 1)) S)
            (C : Matrix (Fin (k' + 1)) (Fin (l + 1)) S)
            (B : Matrix (Fin (k' + 1)) (Fin (l' + 1)) S),
            {r : Mat S → ℝ | r ⟨k, l, A⟩ + r ⟨k', l', B⟩ ≤ r (blockMat A C B)}) ∩
          (⋂ (k : ℕ) (m : ℕ) (l : ℕ) (A : Matrix (Fin (k + 1)) (Fin (m + 1)) S)
            (B : Matrix (Fin (m + 1)) (Fin (l + 1)) S),
            {r : Mat S → ℝ | r ⟨k, l, A * B⟩ ≤ r ⟨k, m, A⟩ ∧ r ⟨k, l, A * B⟩ ≤ r ⟨m, l, B⟩}))) := by
    ext r
    simp only [IsSylvester, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h]
  refine (isClosed_eq (hev _) continuous_const).inter
    ((isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun k' =>
      isClosed_iInter fun l' => isClosed_iInter fun A => isClosed_iInter fun B =>
        isClosed_eq (hev _) ((hev _).add (hev _))).inter
    ((isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun k' =>
      isClosed_iInter fun l' => isClosed_iInter fun A => isClosed_iInter fun C =>
        isClosed_iInter fun B => isClosed_le ((hev _).add (hev _)) (hev _)).inter
    (isClosed_iInter fun k => isClosed_iInter fun m => isClosed_iInter fun l =>
      isClosed_iInter fun A => isClosed_iInter fun B =>
        (isClosed_le (hev _) (hev _)).inter (isClosed_le (hev _) (hev _)))))

def sylBox (S : Type*) [Ring S] : Set (Syl S) := {x | x.1 ∈ box S}

theorem isCompact_sylBox : IsCompact (sylBox S) :=
  (isClosed_sylSet (S := S)).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_box

end Box

section Uniform

variable {X : Type*} [t : TopologicalSpace X] (d : MetricSpace X)

theorem uniform_close_on_compact (hd : d.toUniformSpace.toTopologicalSpace = t) {C : Set X}
    (hC : IsCompact C) {ι : Type*} [Finite ι] (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ C, ∀ y ∈ C, @dist X d.toDist x y < δ → ∀ i, |f i x - f i y| < ε := by
  subst hd
  let _ := d
  have huc : ∀ i, ∃ δ > 0, ∀ x ∈ C, ∀ y ∈ C, dist x y < δ → dist (f i x) (f i y) < ε :=
    fun i => Metric.uniformContinuousOn_iff.mp
      (hC.uniformContinuousOn_of_continuous (hf i).continuousOn) ε hε
  choose δs hδs hδ using huc
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun _ _ _ _ _ i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min δs
    refine ⟨δs i₀, hδs i₀, fun x hx y hy hxy i => ?_⟩
    have := hδ i x hx y hy (lt_of_lt_of_le hxy (hi₀ i))
    rwa [Real.dist_eq] at this

theorem exists_close_pair (hd : d.toUniformSpace.toTopologicalSpace = t) {C : Set X}
    (hC : IsCompact C) {α : Type*} [Infinite α] (p : α → X) (hp : ∀ a, p a ∈ C) {δ : ℝ}
    (hδ : 0 < δ) : ∃ a b, a ≠ b ∧ @dist X d.toDist (p a) (p b) < δ := by
  subst hd
  let _ := d
  obtain ⟨T, -, hTfin, hcover⟩ := finite_cover_balls_of_compact hC (half_pos hδ)
  have hball : ∀ a, ∃ c : T, p a ∈ Metric.ball (c : X) (δ / 2) := by
    intro a
    have := hcover (hp a)
    simp only [Set.mem_iUnion] at this
    obtain ⟨c, hc, h⟩ := this
    exact ⟨⟨c, hc⟩, h⟩
  choose c hc using hball
  have : Finite T := hTfin.to_subtype
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite c
  refine ⟨a, b, hab, ?_⟩
  have h1 := hc a
  have h2 := hc b
  rw [heq] at h1
  rw [Metric.mem_ball] at h1 h2
  calc dist (p a) (p b) ≤ dist (p a) (c b) + dist (p b) (c b) := dist_triangle_right _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

end Uniform

section Compatible

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]

theorem normRank_mem_box (N : FinMod.{u, v, w} K R) : normRank N ∈ box R :=
  fun A _ => ⟨normRank_nonneg N A, normRank_le N A⟩

theorem epsClose_of_dist_lt [Fintype K] [FiniteDimensional K R] {H : Set (FinMod.{u, v, w} K R)}
    (hH : Hyperfinite H) (d : MetricSpace (Syl R))
    (hd : d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Syl R)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M ∈ H, ∀ N : FinMod.{u, v, w} K R, ∀ x y : Syl R,
      x.1 = normRank M → y.1 = normRank N → 0 < N.dim →
      1 - δ ≤ (M.dim : ℝ) / N.dim → (M.dim : ℝ) / N.dim ≤ 1 + δ →
      @dist (Syl R) d.toDist x y < δ → EpsClose ε M N := by
  obtain ⟨t, T, δt, hδt, hfin⟩ := epsClose_of_normRank_close hH ε hε
  obtain ⟨δ₂, hδ₂, hbr⟩ := uniform_close_on_compact d hd isCompact_sylBox
    (fun i (x : Syl R) => x.1 (T i))
    (fun i => (continuous_apply (T i)).comp continuous_subtype_val) hδt
  refine ⟨min δt δ₂, lt_min hδt hδ₂, fun M hM N x y hx hy hN hr1 hr2 hxy => ?_⟩
  have hxB : x ∈ sylBox R := by
    show x.1 ∈ box R
    rw [hx]
    exact normRank_mem_box M
  have hyB : y ∈ sylBox R := by
    show y.1 ∈ box R
    rw [hy]
    exact normRank_mem_box N
  refine hfin M hM N hN (le_trans (by linarith [min_le_left δt δ₂]) hr1)
    (hr2.trans (by linarith [min_le_left δt δ₂])) fun i => ?_
  have := hbr x hxB y hyB (lt_of_lt_of_le hxy (min_le_right _ _)) i
  rwa [hx, hy] at this

end Compatible

end

end B0037
