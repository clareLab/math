module

public import SelbergOrthogonality.ZeroCount.RvMCount

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped ComplexConjugate
open Selberg.Explicit

namespace Selberg

open ZeroCount

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}

theorem Continuation.conjugate (h : Continuation a A m g) :
    Continuation (coeffConj a) (conjA A) m (fun s => conj (g (conj s))) where
  entire := fun s => differentiableAt_conj_conj_iff.mpr (h.entire _)
  order := by
    obtain ⟨K, hK, d, hb⟩ := h.order
    exact ⟨K, hK, d, fun s => by simpa using hb (conj s)⟩
  series := fun s hs => by
    have h1 := h.series (conj s) (by simpa using hs)
    unfold LSeriesHasSum at h1 ⊢
    rw [← Complex.hasSum_conj'] at h1
    convert h1 using 1
    · funext n
      exact term_conj a s n
    · simp
  equation := fun s h0 h1 => by
    have e := congrArg conj (h.equation (conj s) (by simpa using h0) (by simpa using h1))
    simp only [conjA_factor, show (conjA A).root = conj A.root from rfl]
    simp only [map_mul, map_div₀, map_pow, map_sub, map_one, conj_conj] at e ⊢
    exact e

theorem xi_conjugate (A : Archimedean) (m : ℕ) (g : ℂ → ℂ) (s : ℂ) :
    xi (conjA A) m (fun z => conj (g (conj z))) s = conj (xi A m g (conj s)) := by
  have hR : ∀ z, xiR (conjA A) m (fun z => conj (g (conj z))) z = conj (xiR A m g (conj z)) := by
    intro z
    unfold xiR
    rw [conjA_factor]
    simp only [map_mul, map_pow, conj_conj]
  unfold xi
  rw [conj_re]
  split_ifs with h0
  · exact hR s
  · rw [hR, map_mul]
    simp only [conj_conj, map_sub, map_one]
    rfl

theorem Continuation.xi_upper (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ K T : ℝ, ∀ t : ℝ, T ≤ t → zerosIn (xi A m g) t 1 ≤ K * Real.log t := by
  obtain ⟨K, T₀, hK⟩ := h.zerosIn_le_log ha he
  refine ⟨K, max T₀ (htop A + 1), fun t ht => ?_⟩
  have h1 : htop A + 1 ≤ t := le_trans (le_max_right _ _) ht
  rw [zerosIn_congr (g := g) fun ρ hρ =>
    ⟨xi_zero_iff_im h (by linarith), orderNat_xi_im h (by linarith)⟩]
  exact hK t (le_trans (le_max_left _ _) ht)

theorem Continuation.xi_lower (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ K T : ℝ, ∀ t : ℝ, T ≤ t → zerosIn (xi A m g) (-(t + 1)) 1 ≤ K * Real.log t := by
  obtain ⟨K, T, hK⟩ := h.conjugate.xi_upper (coeffConj_one ha) (globalEuler_conj he)
  refine ⟨K, T, fun t ht => ?_⟩
  rw [← zerosIn_conj (xi_differentiable h),
    show (fun s => conj (xi A m g (conj s))) = xi (conjA A) m (fun z => conj (g (conj z))) from
      funext fun s => (xi_conjugate A m g s).symm]
  exact hK t ht

theorem Continuation.xi_window (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, zerosIn (xi A m g) c 1 ≤ K * Real.log (2 + |c|) :=
  window_of (xi_differentiable h) (xi_ne_zero_of_one_lt h he (s := 2) (by norm_num))
    (fun _ hs => xi_zero_re h he hs) (h.xi_upper ha he) (h.xi_lower ha he)

theorem Continuation.xi_summ (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    Summable fun ρ : {ρ : ℂ // Explicit.xi A m g ρ = 0} =>
      (analyticOrderNatAt (Explicit.xi A m g) ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2 :=
  summ_of (xi_differentiable h) (xi_ne_zero_of_one_lt h he (s := 2) (by norm_num))
    (fun _ hs => xi_zero_re h he hs) (h.xi_window ha he)

end Selberg
