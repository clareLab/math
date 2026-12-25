module

public import SelbergOrthogonality.FixedPoint.MasterConcrete
public import SelbergOrthogonality.FixedPoint.RealOps
public import SelbergOrthogonality.FixedPoint.Interp

@[expose] public section

noncomputable section

open Finset Real
open scoped ComplexConjugate
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem tau_pos' {d : ℕ} (hd : 2 ≤ d) : 0 < tau d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold tau
  exact div_pos one_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))

theorem thetaMain_eq (d : ℕ) : thetaMain d = tau d / 8 := by
  unfold thetaMain tau
  rw [div_div, show 100 * (d : ℝ) * ((d : ℝ) - 1) * 8 = 800 * (d : ℝ) * ((d : ℝ) - 1) by ring]

theorem thetaMain_small {d : ℕ} (hd : 5 ≤ d) : thetaMain d < 1 / 2000 := by
  have h : (5 : ℝ) ≤ d := by exact_mod_cast hd
  unfold thetaMain
  rw [div_lt_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

theorem gramK_nonneg : 0 ≤ gramK := by
  unfold gramK
  norm_num

theorem apply_twfixed {d : ℕ} (hd : 5 ≤ d) {S : LocalData} {C₀ : ℝ} {L₀ : ℕ}
    (hS : IsLocalData d S C₀ L₀) {CK CE : ℝ} (hCK : 0 < CK) (hCE : 0 ≤ CE) :
    ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L → ∀ (ε : ℕ → ℤˣ) (D : Data)
      (k : Idx → (Fin 2 → ℂ) →ₗ[ℝ] (ℝ → ℂ)), D.d = d → D.L = L → KHyp D k CK → ELin D →
      EBound D CE →
      (RealData S L₀ →
        (∀ I z, k I (star z) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
          fun x => conj (k I z x)) ∧
        ∀ g, FinNorm constructionVarpi g → ∀ n : ℕ,
          D.E (fun x => conj (g x)) n = conj (D.E g n)) →
      ∃ u : Idx → Fin 2 → ℂ,
        (∀ p : ℕ, p.Prime → L ≤ p →
          ‖cOf (pieceOf L) (vOf L) u p‖ ≤ (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) ∧
        (∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf (pieceOf L) (vOf L) u p)) ∧
        (RealData S L₀ → ∀ p : ℕ, p.Prime → L ≤ p → (cOf (pieceOf L) (vOf L) u p).im = 0) ∧
        ∀ (f : ℕ → ℂ) (CA Cf : ℝ), (∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m) →
          (∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) →
          MasterEq S L ε u (Kc D CK) (Vc D k CK (rootSign d L)) (Evc D k CK) (dop L) f := by
  obtain ⟨Cul, hCul, L₃, hL₃, hul⟩ := ul_bound
  obtain ⟨L₂, hL₂, hgram⟩ := gram_eventually
  have hτ := tau_pos' (by omega : 2 ≤ d)
  have hθ : 0 < thetaMain d := by rw [thetaMain_eq]; positivity
  have hθs := thetaMain_small hd
  have hθ1 : thetaMain d ≤ 1 := by linarith
  have hθσ : thetaMain d < 3 * tau d / 16 := by rw [thetaMain_eq]; linarith
  obtain ⟨L₁, hL₀₁, htw⟩ := twfixed (F := Ell1 Idx (Fin 2 → ℂ)) hS hθ hθ1 hθσ hθs
    (by norm_num : (1 / 2000 : ℝ) < 1 / 1500) lam hCK.le hCE
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) gramK_nonneg) hCul
  refine ⟨max L₁ (max L₂ L₃), le_trans hL₀₁ (le_max_left _ _),
    fun L hL ε D k hDd hDL hk hE hEB hreal => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL3 : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL3' : 3 ≤ L := le_trans hL₂ hL2
  have hd3 : 3 ≤ D.d := by omega
  have hd4 : 4 ≤ D.d := by omega
  have hDL1 : 1 ≤ D.L := by omega
  have hς := rootSign_cases d L
  have hςD : rootSign d L = 1 ∨ rootSign d L = -1 := hς
  have hKset : IsClosed {z : Fin 2 → ℂ | RealData S L₀ → z ∈ RealVec} := by
    by_cases h : RealData S L₀
    · convert realVec_closed using 1
      ext z
      simp [h]
    · convert isClosed_univ using 1
      ext z
      simp [h]
  obtain ⟨u, -, -, -, huK, hb, hadm, hM, -⟩ := htw L hL1 ε (Kc D CK)
    (Vc D k CK (rootSign d L)) (Evc D k CK) (dop L)
    (mc_V hd3 hDL1 hCK.le hςD hk) (mc_K_ret hDL (by omega))
    (fun I hI z => by
      have h := mc_K (D := D) hDL (by omega) hCK.le I hI z
      rw [hDd] at h
      exact h)
    (mc_Ev_one hd4 hDL1 hCK.le hE hk hCE hEB) (mc_Ev_piece hDL hd4 hDL1 hCK.le hE hk hCE hEB)
    (hul L hL3) (dop_bound hL3' (fun I hI r r' => by convert hgram L hL2 I hI r r'))
    (fun _ => {z : Fin 2 → ℂ | RealData S L₀ → z ∈ RealVec}) (fun _ => hKset)
    (fun _ _ => zero_mem_realVec)
    (fun u _ hadm huK I hR => by
      obtain ⟨hks, hEs⟩ := hreal hR
      exact real_inv hS hR (le_trans hL₀₁ hL1) ε _ _ _ _ star (Kc_star D CK)
        (Vc_star hd3 hDL1 hCK.le hςD hk hks)
        (fun n g => Evc_star hd4 hDL1 hCK.le hCE hEB hE hk hks hEs n g) (dop_star L) u hadm
        (fun I => huK I hR) I)
  exact ⟨u, hb, hadm, fun hR p _ _ => cOf_real (fun I => huK I hR) p, hM⟩

end Selberg.FixedPoint
