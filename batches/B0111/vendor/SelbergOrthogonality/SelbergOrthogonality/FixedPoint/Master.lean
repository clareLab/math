module

public import SelbergOrthogonality.FixedPoint.Contraction

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.FixedPoint

theorem hasSum_conv {A B : ArithmeticFunction ℂ} {f : ℕ → ℂ}
    (h : Summable fun q : ℕ × ℕ => ‖A q.1 * B q.2 * f (q.1 * q.2)‖) :
    HasSum (fun k => (A * B) k * f k) (∑' q : ℕ × ℕ, A q.1 * B q.2 * f (q.1 * q.2)) := by
  set g : ℕ × ℕ → ℂ := fun q => A q.1 * B q.2 * f (q.1 * q.2) with hg
  have hs : Summable g := h.of_norm
  let φ : (Σ k : ℕ, ((k.divisorsAntidiagonal : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) → ℕ × ℕ :=
    fun x => x.2.1
  have hinj : Function.Injective φ := by
    rintro ⟨k, q, hq⟩ ⟨k', q', hq'⟩ h
    simp only [φ] at h
    subst h
    have h1 := (Nat.mem_divisorsAntidiagonal.mp hq).1
    have h2 := (Nat.mem_divisorsAntidiagonal.mp hq').1
    have : k = k' := h1.symm.trans h2
    subst this
    rfl
  have hzero : ∀ q, q ∉ Set.range φ → g q = 0 := by
    intro q hq
    by_cases h1 : q.1 = 0
    · simp [g, h1]
    by_cases h2 : q.2 = 0
    · simp [g, h2]
    exact absurd ⟨⟨q.1 * q.2, q, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero h1 h2⟩⟩,
      rfl⟩ hq
  have h1 : HasSum (g ∘ φ) (∑' q, g q) := (hinj.hasSum_iff hzero).mpr hs.hasSum
  refine h1.sigma (fun k => ?_)
  have he : (A * B) k * f k = ∑ q ∈ k.divisorsAntidiagonal, g q := by
    rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp [g, (Nat.mem_divisorsAntidiagonal.mp hq).1]
  rw [he]
  exact Finset.hasSum _ g

theorem tsum_conv {A B : ArithmeticFunction ℂ} {f : ℕ → ℂ}
    (h : Summable fun q : ℕ × ℕ => ‖A q.1 * B q.2 * f (q.1 * q.2)‖) :
    ∑' k, (A * B) k * f k = ∑' n, B n * ∑' m, A m * f (m * n) := by
  rw [(hasSum_conv h).tsum_eq]
  have hs : Summable fun q : ℕ × ℕ => A q.1 * B q.2 * f (q.1 * q.2) := h.of_norm
  have hsw : Summable fun q : ℕ × ℕ => A q.2 * B q.1 * f (q.2 * q.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  have e1 : ∑' q : ℕ × ℕ, A q.1 * B q.2 * f (q.1 * q.2) =
      ∑' q : ℕ × ℕ, A q.2 * B q.1 * f (q.2 * q.1) :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq (fun q : ℕ × ℕ => A q.1 * B q.2 * f (q.1 * q.2))).symm
  rw [e1, hsw.tsum_prod]
  refine tsum_congr fun n => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  ring_nf

def rpart (B : ℕ → ℂ) (n : ℕ) : ℂ := if n.Prime then 0 else B n

def ppart (B : ℕ → ℂ) (n : ℕ) : ℂ := if n.Prime then B n else 0

theorem tsum_split {B G : ℕ → ℂ} (h : Summable fun n => ‖B n * G n‖) :
    ∑' n, B n * G n = ∑' n, ppart B n * G n + ∑' n, rpart B n * G n := by
  have hp : Summable fun n => ppart B n * G n := by
    refine Summable.of_norm_bounded h fun n => ?_
    unfold ppart
    split_ifs <;> simp [mul_nonneg]
  have hr : Summable fun n => rpart B n * G n := by
    refine Summable.of_norm_bounded h fun n => ?_
    unfold rpart
    split_ifs <;> simp [mul_nonneg]
  rw [← hp.tsum_add hr]
  refine tsum_congr fun n => ?_
  unfold ppart rpart
  split_ifs <;> ring

end Selberg.FixedPoint
