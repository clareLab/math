module

public import B0039.Hadamard.Basic

@[expose] public section

namespace B0039

open Topology Filter

noncomputable section

theorem sum_mul_le_sqrt {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (a b : ι → ℝ) :
    ∑ i ∈ s, w i * (a i * b i) ≤ √(∑ i ∈ s, w i * a i ^ 2) * √(∑ i ∈ s, w i * b i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(w i) * a i) (fun i => √(w i) * b i)
  have e1 : ∀ i, √(w i) * a i * (√(w i) * b i) = w i * (a i * b i) := fun i => by
    rw [show √(w i) * a i * (√(w i) * b i) = √(w i) ^ 2 * (a i * b i) by ring,
      Real.sq_sqrt (hw i)]
  have e2 : ∀ i, (√(w i) * a i) ^ 2 = w i * a i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have e3 : ∀ i, (√(w i) * b i) ^ 2 = w i * b i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simpa only [e1, e2, e3] using h

theorem sqrt_sum_triangle {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (a b c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (h : ∀ i, c i ≤ a i + b i) :
    √(∑ i ∈ s, w i * c i ^ 2) ≤ √(∑ i ∈ s, w i * a i ^ 2) + √(∑ i ∈ s, w i * b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, w i * a i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ s, w i * b i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have h1 : ∑ i ∈ s, w i * c i ^ 2 ≤
      ∑ i ∈ s, (w i * a i ^ 2 + 2 * (w i * (a i * b i)) + w i * b i ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have t : c i ^ 2 ≤ (a i + b i) ^ 2 := pow_le_pow_left₀ (hc i) (h i) 2
    nlinarith [mul_le_mul_of_nonneg_left t (hw i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 := sum_mul_le_sqrt s hw a b
  have h3 : ∑ i ∈ s, w i * c i ^ 2 ≤
      (√(∑ i ∈ s, w i * a i ^ 2) + √(∑ i ∈ s, w i * b i ^ 2)) ^ 2 := by
    have := Real.sq_sqrt hA
    have := Real.sq_sqrt hB
    nlinarith
  calc √(∑ i ∈ s, w i * c i ^ 2)
      ≤ √((√(∑ i ∈ s, w i * a i ^ 2) + √(∑ i ∈ s, w i * b i ^ 2)) ^ 2) := Real.sqrt_le_sqrt h3
    _ = √(∑ i ∈ s, w i * a i ^ 2) + √(∑ i ∈ s, w i * b i ^ 2) := Real.sqrt_sq (by positivity)

@[ext]
structure WProd {ι : Type*} (w : ι → ℝ) (X : ι → Type*) where
  val : ∀ i, X i

namespace WProd

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {X : ι → Type*}

instance [∀ i, MetricSpace (X i)] [hw : Fact (∀ i, 0 < w i)] :
    MetricSpace (WProd w X) where
  dist f g := √(∑ i, w i * dist (f.val i) (g.val i) ^ 2)
  dist_self f := by
    show √(∑ i, w i * dist (f.val i) (f.val i) ^ 2) = 0
    simp
  dist_comm f g := by
    show √(∑ i, w i * dist (f.val i) (g.val i) ^ 2) = √(∑ i, w i * dist (g.val i) (f.val i) ^ 2)
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [dist_comm]
  dist_triangle f g h := sqrt_sum_triangle Finset.univ (fun i => (hw.out i).le) _ _ _
    (fun _ => dist_nonneg) (fun i => dist_triangle (f.val i) (g.val i) (h.val i))
  eq_of_dist_eq_zero {f g} hfg := by
    have hs : 0 ≤ ∑ i, w i * dist (f.val i) (g.val i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw.out i).le (sq_nonneg _)
    have h0 : ∑ i, w i * dist (f.val i) (g.val i) ^ 2 = 0 := (Real.sqrt_eq_zero hs).1 hfg
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw.out i).le (sq_nonneg _)]
      at h0
    ext i
    have hi := h0 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 hi with h | h
    · exact absurd h (hw.out i).ne'
    · exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)

variable [∀ i, MetricSpace (X i)] [hw : Fact (∀ i, 0 < w i)]

theorem dist_def (f g : WProd w X) :
    dist f g = √(∑ i, w i * dist (f.val i) (g.val i) ^ 2) := rfl

theorem weighted_sum_nonneg (f g : WProd w X) : 0 ≤ ∑ i, w i * dist (f.val i) (g.val i) ^ 2 :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw.out i).le (sq_nonneg _)

theorem dist_sq (f g : WProd w X) :
    dist f g ^ 2 = ∑ i, w i * dist (f.val i) (g.val i) ^ 2 := by
  rw [dist_def, Real.sq_sqrt (weighted_sum_nonneg f g)]

theorem sqrt_weight_mul_le (f g : WProd w X) (i : ι) :
    √(w i) * dist (f.val i) (g.val i) ≤ dist f g := by
  have h1 : w i * dist (f.val i) (g.val i) ^ 2 ≤ ∑ j, w j * dist (f.val j) (g.val j) ^ 2 :=
    Finset.single_le_sum (f := fun j => w j * dist (f.val j) (g.val j) ^ 2)
      (fun j _ => mul_nonneg (hw.out j).le (sq_nonneg _)) (Finset.mem_univ i)
  have h2 : √(w i) * dist (f.val i) (g.val i) = √(w i * dist (f.val i) (g.val i) ^ 2) := by
    rw [Real.sqrt_mul (hw.out i).le, Real.sqrt_sq dist_nonneg]
  rw [h2, dist_def]
  exact Real.sqrt_le_sqrt h1

instance [∀ i, CompleteSpace (X i)] : CompleteSpace (WProd w X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : ∀ i, CauchySeq fun n => (u n).val i := fun i => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hwi : 0 < √(w i) := Real.sqrt_pos.2 (hw.out i)
    obtain ⟨N, hN⟩ := hu (√(w i) * ε) (mul_pos hwi hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hN m hm n hn
    have h2 := sqrt_weight_mul_le (u m) (u n) i
    by_contra h3
    rw [not_lt] at h3
    nlinarith [mul_le_mul_of_nonneg_left h3 hwi.le]
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨⟨a⟩, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h : Tendsto (fun n => √(∑ i, w i * dist ((u n).val i) (a i) ^ 2)) atTop
      (𝓝 √(∑ i, w i * (0 : ℝ) ^ 2)) := by
    refine (Real.continuous_sqrt.tendsto _).comp (tendsto_finsetSum _ fun i _ => ?_)
    exact ((tendsto_iff_dist_tendsto_zero.1 (ha i)).pow 2).const_mul (w i)
  have e : √(∑ i, w i * (0 : ℝ) ^ 2) = 0 := by simp
  rw [e] at h
  exact h.congr fun n => (WProd.dist_def (u n) ⟨a⟩).symm

def midW [∀ i, CompleteSpace (X i)] [∀ i, IsHadamard (X i)] (f g : WProd w X) : WProd w X :=
  ⟨fun i => mid (f.val i) (g.val i)⟩

omit [Fintype ι] hw in
theorem midW_val [∀ i, CompleteSpace (X i)] [∀ i, IsHadamard (X i)] (f g : WProd w X) (i : ι) :
    (midW f g).val i = mid (f.val i) (g.val i) := rfl

instance [∀ i, CompleteSpace (X i)] [∀ i, IsHadamard (X i)] :
    IsHadamard (WProd w X) where
  midpoint_cn f g := by
    have hq : (dist f g / 2) ^ 2 = (∑ i, w i * dist (f.val i) (g.val i) ^ 2) / 4 := by
      rw [div_pow, dist_sq]
      norm_num
    refine ⟨midW f g, ?_, ?_, fun z => ?_⟩
    · refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
      rw [hq, dist_sq, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [midW_val, dist_left_mid]; ring
    · refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
      rw [hq, dist_sq, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [midW_val, dist_mid_right]; ring
    · have h : ∑ i, w i * dist (z.val i) (mid (f.val i) (g.val i)) ^ 2 ≤
          ∑ i, (w i * dist (z.val i) (f.val i) ^ 2 / 2 + w i * dist (z.val i) (g.val i) ^ 2 / 2 -
            w i * dist (f.val i) (g.val i) ^ 2 / 4) :=
        Finset.sum_le_sum fun i _ => by
          nlinarith [mul_le_mul_of_nonneg_left (cn (f.val i) (g.val i) (z.val i)) (hw.out i).le]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.sum_div] at h
      rw [dist_sq, dist_sq, dist_sq, dist_sq]
      simpa only [midW_val] using h

end WProd

abbrev L2Fin (V : Type*) [Fintype V] (X : Type*) : Type _ :=
  WProd (fun _ : V => (1 : ℝ) / Fintype.card V) (fun _ => X)

instance fact_weight_pos (V : Type*) [Fintype V] [Nonempty V] :
    Fact (∀ _ : V, (0 : ℝ) < 1 / Fintype.card V) :=
  ⟨fun _ => one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)⟩

namespace L2Fin

variable {V : Type*} [Fintype V] [Nonempty V] {X : Type*} [MetricSpace X]

def of (f : V → X) : L2Fin V X := ⟨f⟩

omit [Nonempty V] [MetricSpace X] in
theorem of_val (f : V → X) (v : V) : (of f).val v = f v := rfl

theorem dist_sq (φ ψ : L2Fin V X) :
    dist φ ψ ^ 2 = (∑ v, dist (φ.val v) (ψ.val v) ^ 2) / Fintype.card V := by
  rw [WProd.dist_sq, Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => by ring

def permIso (τ : Equiv.Perm V) : L2Fin V X ≃ᵢ L2Fin V X where
  toFun φ := ⟨fun v => φ.val (τ.symm v)⟩
  invFun φ := ⟨fun v => φ.val (τ v)⟩
  left_inv φ := WProd.ext (funext fun v => by simp)
  right_inv φ := WProd.ext (funext fun v => by simp)
  isometry_toFun := Isometry.of_dist_eq fun φ ψ => by
    rw [WProd.dist_def, WProd.dist_def]
    congr 1
    exact Equiv.sum_comp τ.symm
      (fun v => (1 : ℝ) / Fintype.card V * dist (φ.val v) (ψ.val v) ^ 2)

def permHom : Equiv.Perm V →* (L2Fin V X ≃ᵢ L2Fin V X) where
  toFun := permIso
  map_one' := by
    ext φ
    rfl
  map_mul' σ τ := by
    ext φ
    rfl

theorem permHom_val (τ : Equiv.Perm V) (φ : L2Fin V X) (v : V) :
    (permHom τ φ).val v = φ.val (τ.symm v) := rfl

end L2Fin

end

end B0039
