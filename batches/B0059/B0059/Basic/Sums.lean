module

public import B0059.Basic.Matrix
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

structure IsSumLinear {ι : Type} (Φ : Op ι → ℂ) : Prop where
  map_add : ∀ F G : Op ι, Φ (F + G) = Φ F + Φ G
  map_smul : ∀ (z : ℂ) (F : Op ι), Φ (fun X => z • F X) = z * Φ F
  map_hasSum : ∀ {Q : Type} {F : Q → Op ι} {G : Op ι}, (∀ X, HasSum (fun t => F t X) (G X)) →
    HasSum (fun t => Φ (F t)) (Φ G)

theorem isSumLinear_entry {ι : Type} (Y : Matrix ι ι ℂ) (p q : ι) :
    IsSumLinear (fun N : Op ι => N Y p q) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun h => hasSum_apply (h Y) p q⟩

theorem IsSumLinear.const_mul {ι : Type} {Φ : Op ι → ℂ} (hΦ : IsSumLinear Φ) (z : ℂ) :
    IsSumLinear (fun N => z * Φ N) := by
  refine ⟨fun F G => ?_, fun w F => ?_, fun h => (hΦ.map_hasSum h).mul_left z⟩
  · show z * Φ (F + G) = z * Φ F + z * Φ G
    rw [hΦ.map_add]
    ring
  · show z * Φ (fun X => w • F X) = w * (z * Φ F)
    rw [hΦ.map_smul]
    ring

theorem IsSumLinear.add {ι : Type} {Φ Ψ : Op ι → ℂ} (hΦ : IsSumLinear Φ) (hΨ : IsSumLinear Ψ) :
    IsSumLinear (fun N => Φ N + Ψ N) := by
  refine ⟨fun F G => ?_, fun z F => ?_, fun h => (hΦ.map_hasSum h).add (hΨ.map_hasSum h)⟩
  · show Φ (F + G) + Ψ (F + G) = Φ F + Ψ F + (Φ G + Ψ G)
    rw [hΦ.map_add, hΨ.map_add]
    ring
  · show Φ (fun X => z • F X) + Ψ (fun X => z • F X) = z * (Φ F + Ψ F)
    rw [hΦ.map_smul, hΨ.map_smul]
    ring

theorem IsSumLinear.sum {ι Q : Type} (s : Finset Q) {Φ : Q → Op ι → ℂ}
    (hΦ : ∀ q, IsSumLinear (Φ q)) : IsSumLinear (fun N => ∑ q ∈ s, Φ q N) := by
  refine ⟨fun F G => ?_, fun z F => ?_, fun h => hasSum_sum fun q _ => (hΦ q).map_hasSum h⟩
  · show ∑ q ∈ s, Φ q (F + G) = ∑ q ∈ s, Φ q F + ∑ q ∈ s, Φ q G
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => (hΦ q).map_add F G
  · show ∑ q ∈ s, Φ q (fun X => z • F X) = z * ∑ q ∈ s, Φ q F
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (hΦ q).map_smul z F

theorem IsSumLinear.map_zero {ι : Type} {Φ : Op ι → ℂ} (hΦ : IsSumLinear Φ) : Φ 0 = 0 := by
  have e : (fun X => (0 : ℂ) • (0 : Op ι) X) = 0 := by
    funext X
    simp
  have h := hΦ.map_smul 0 0
  rwa [e, zero_mul] at h

theorem IsSumLinear.map_sum {ι Q : Type} {Φ : Op ι → ℂ} (hΦ : IsSumLinear Φ) (s : Finset Q)
    (F : Q → Op ι) : Φ (fun X => ∑ q ∈ s, F q X) = ∑ q ∈ s, Φ (F q) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact hΦ.map_zero
  · intro a s ha ih
    rw [Finset.sum_insert ha, ← ih, ← hΦ.map_add]
    congr 1
    funext X
    rw [Finset.sum_insert ha]
    rfl

theorem IsSumLinear.map_ad_sum {ι Q R : Type} {Φ : Op ι → ℂ} (hΦ : IsSumLinear Φ) [Fintype ι]
    [Fintype Q] [Fintype R] (z : ℂ) (M : Q → R → Matrix ι ι ℂ) :
    Φ (fun X => z • ∑ l, ∑ m, M l m * X * (M l m)ᴴ) = z * ∑ l, ∑ m, Φ (fun X => Ad (M l m) X) := by
  rw [hΦ.map_smul z (fun X => ∑ l, ∑ m, M l m * X * (M l m)ᴴ)]
  congr 1
  rw [hΦ.map_sum Finset.univ fun l X => ∑ m, M l m * X * (M l m)ᴴ]
  exact Finset.sum_congr rfl fun l _ => hΦ.map_sum Finset.univ fun m X => M l m * X * (M l m)ᴴ

theorem cost_ge {ι : Type} {Φ : Op ι → ℂ} (hΦ : IsSumLinear Φ) (S : Op ι → Prop)
    (hS : ∀ G, S G → ‖Φ G‖ ≤ 1) {N : Op ι} {v : ℝ} (hN : Φ N = v) {m : ℕ} (c : Fin m → ℝ)
    (G : Fin m → Op ι) (hG : ∀ t, S (G t)) (hdec : ∀ X, N X = ∑ t, (c t : ℂ) • G t X) :
    v ≤ ∑ t, |c t| := by
  have hN' : N = fun X => ∑ t, (c t : ℂ) • G t X := funext hdec
  have hsum : Φ N = ∑ t, (c t : ℂ) * Φ (G t) := by
    rw [hN']
    exact (hΦ.map_sum Finset.univ fun t X => (c t : ℂ) • G t X).trans
      (Finset.sum_congr rfl fun t _ => hΦ.map_smul (c t : ℂ) (G t))
  have h1 : ‖(v : ℂ)‖ ≤ ∑ t, |c t| := by
    rw [← hN, hsum]
    calc ‖∑ t, (c t : ℂ) * Φ (G t)‖ ≤ ∑ t, ‖(c t : ℂ) * Φ (G t)‖ := norm_sum_le _ _
      _ ≤ ∑ t, |c t| := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hS _ (hG t))
  calc v ≤ |v| := le_abs_self v
    _ = ‖(v : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ t, |c t| := h1

theorem instr_hasSum_sqn {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] {r : ℕ}
    {K : ℕ → Fin r → Matrix W V ℂ} (hK : HasSum (fun i => ∑ l, (K i l)ᴴ * K i l) 1)
    (v : V → ℂ) : HasSum (fun i => ∑ l, sqNorm (K i l *ᵥ v)) (sqNorm v) := by
  have e : ∀ M : Matrix V V ℂ, star v ⬝ᵥ (M *ᵥ v) = ∑ x, ∑ y, star (v x) * (M x y * v y) := by
    intro M
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
  have hmap : HasSum (fun i => star v ⬝ᵥ ((∑ l, (K i l)ᴴ * K i l) *ᵥ v))
      (star v ⬝ᵥ ((1 : Matrix V V ℂ) *ᵥ v)) := by
    simp only [e]
    exact hasSum_sum fun x _ => hasSum_sum fun y _ =>
      ((hasSum_apply hK x y).mul_right (v y)).mul_left (star (v x))
  have e2 : ∀ i, star v ⬝ᵥ ((∑ l, (K i l)ᴴ * K i l) *ᵥ v) =
      ((∑ l, sqNorm (K i l *ᵥ v) : ℝ) : ℂ) := by
    intro i
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun l _ => dotProduct_gram (K i l) v
  rw [Matrix.one_mulVec, star_dotProduct_self] at hmap
  simp only [e2] at hmap
  exact Complex.hasSum_ofReal.mp hmap

theorem instr_finset_le {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] {r : ℕ}
    {K : ℕ → Fin r → Matrix W V ℂ} (hK : HasSum (fun i => ∑ l, (K i l)ᴴ * K i l) 1)
    (v : V → ℂ) (F : Finset ℕ) : ∑ i ∈ F, ∑ l, sqNorm (K i l *ᵥ v) ≤ sqNorm v :=
  sum_le_hasSum F (fun _ _ => Finset.sum_nonneg fun _ _ => sqNorm_nonneg _)
    (instr_hasSum_sqn hK v)

theorem instr_diag_le {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] {r : ℕ}
    {K : ℕ → Fin r → Matrix W V ℂ} (hK : HasSum (fun i => ∑ l, (K i l)ᴴ * K i l) 1)
    (F : Finset ℕ) (x : V) : ∑ i ∈ F, ∑ l, (((K i l)ᴴ * K i l) x x).re ≤ 1 := by
  have h := instr_finset_le hK (Pi.single x 1) F
  rw [sqNorm_single] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_) h
  rw [gram_diag_re, Matrix.mulVec_single_one]
  rfl

theorem norm_le_one_of_majorant {κ : Type} {g : κ → ℝ} (hg : ∀ t, 0 ≤ g t)
    (hF : ∀ F : Finset κ, ∑ t ∈ F, g t ≤ 1) {y : κ → ℂ} (hy : ∀ t, ‖y t‖ ≤ g t) {Y : ℂ}
    (hY : HasSum y Y) : ‖Y‖ ≤ 1 :=
  have hs : Summable g := summable_of_sum_le hg hF
  (hY.norm_le_of_bounded hs.hasSum hy).trans (Real.tsum_le_of_sum_le hg hF)

end B0059
