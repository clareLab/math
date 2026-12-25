module

public import SelbergOrthogonality.Interpolation.Dinfty

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

theorem moment_sub (J : ℕ) (X H : ℝ) (g h : ℕ → ℂ) :
    moment J X H (fun p => g p - h p) = moment J X H g - moment J X H h := by
  ext r
  simp only [moment, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem recover_add (J : ℕ) (X H : ℝ) (z w : Fin J → ℂ) (x : ℝ) :
    recover J X H (z + w) x = recover J X H z x + recover J X H w x := by
  simp only [recover, Matrix.mulVec_add, Pi.add_apply, mul_add, sum_add_distrib]

def secant (g : ℝ → ℂ) (X H y : ℝ) : ℂ := g X + ((y - X) / H : ℝ) • (g (X + H) - g X)

theorem secant_poly (g : ℝ → ℂ) (X H y : ℝ) :
    secant g X H y = ∑ r : Fin 2, ![g X, g (X + H) - g X] r * (coord X H y : ℂ) ^ r.val := by
  simp [secant, Fin.sum_univ_two, coord, Complex.real_smul]
  ring

theorem recover_secant {X H : ℝ} (hX : 1 < X) (hH : 0 < H) (hdet : IsUnit (gram 2 X H).det)
    (g : ℝ → ℂ) (x : ℝ) :
    recover 2 X H (moment 2 X H (fun p => secant g X H p)) x = secant g X H x := by
  simp_rw [secant_poly]
  exact recover_poly 2 hX hH hdet _ x

theorem local_err_bound {X H G x : ℝ} (hX : 1 < X) (hH : 0 < H) (hG : 0 ≤ G)
    (hdet : IsUnit (gram 2 X H).det) (hinv : ∀ r r', |(gram 2 X H)⁻¹ r r'| ≤ gramK)
    (hcard : ((primesIn X H).card : ℝ) ≤ 17 * H / Real.log X) (g : ℝ → ℂ)
    (hg : ∀ y, X ≤ y → y < X + H → ‖g y - secant g X H y‖ ≤ G) (h₀ : X ≤ x) (h₁ : x < X + H) :
    ‖g x - recover 2 X H (moment 2 X H (fun p => g p)) x‖ ≤ (1 + 68 * gramK) * G := by
  have hsplit : moment 2 X H (fun p => g p) =
      moment 2 X H (fun p => g p - secant g X H p) + moment 2 X H (fun p => secant g X H p) := by
    rw [moment_sub]; abel
  rw [hsplit, recover_add, recover_secant hX hH hdet]
  have hX0 : 0 ≤ X := by linarith
  have hd := dinfty hX hH hG hinv hcard (fun p => g p - secant g X H p)
    (fun p hp => by
      obtain ⟨-, h1, h2⟩ := (mem_primesIn hX0).mp hp
      exact hg p h1 h2) h₀ h₁
  calc ‖g x - (recover 2 X H (moment 2 X H fun p => g ↑p - secant g X H ↑p) x + secant g X H x)‖
      = ‖(g x - secant g X H x) - recover 2 X H (moment 2 X H fun p => g ↑p - secant g X H ↑p) x‖ := by
        congr 1; ring
    _ ≤ ‖g x - secant g X H x‖ + ‖recover 2 X H (moment 2 X H fun p => g ↑p - secant g X H ↑p) x‖ :=
        norm_sub_le _ _
    _ ≤ G + 68 * gramK * G := add_le_add (hg x h₀ h₁) hd
    _ = (1 + 68 * gramK) * G := by ring

theorem local_err_bound' {X H G x : ℝ} (hX : 1 < X) (hH : 0 < H) (hG : 0 ≤ G)
    (hinv : ∀ r r', |(gram 2 X H)⁻¹ r r'| ≤ gramK)
    (hcard : ((primesIn X H).card : ℝ) ≤ 17 * H / Real.log X) (g : ℝ → ℂ)
    (hg : ∀ y, X ≤ y → y < X + H → ‖g y‖ ≤ G) (h₀ : X ≤ x) (h₁ : x < X + H) :
    ‖g x - recover 2 X H (moment 2 X H (fun p => g p)) x‖ ≤ (1 + 68 * gramK) * G := by
  have hX0 : 0 ≤ X := by linarith
  have hd := dinfty hX hH hG hinv hcard (fun p => g p)
    (fun p hp => by
      obtain ⟨-, h1, h2⟩ := (mem_primesIn hX0).mp hp
      exact hg p h1 h2) h₀ h₁
  calc _ ≤ ‖g x‖ + ‖recover 2 X H (moment 2 X H (fun p => g p)) x‖ := norm_sub_le _ _
    _ ≤ G + 68 * gramK * G := add_le_add (hg x h₀ h₁) hd
    _ = (1 + 68 * gramK) * G := by ring

end Selberg.Interpolation
