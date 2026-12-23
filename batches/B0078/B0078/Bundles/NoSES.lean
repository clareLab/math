module

public import B0078.Bundles.Obstruction
public import B0078.Curve.Torsion

@[expose] public section

namespace B0078

noncomputable section

namespace Curve

open KMod WeierstrassCurve.Affine

theorem W_eq_baseChange : Torsion.WQ₀⁄ℂ = W.toAffine := by
  apply WeierstrassCurve.ext <;> simp [Torsion.WQ₀, W]

theorem pt_nsmul_ne_zero {k : ℕ} (hk : 1 ≤ k) : k • pt ≠ 0 :=
  Torsion.nsmul_ne_zero_of_baseChange W.toAffine W_eq_baseChange p_nonsingular hk

theorem no_ses (n : ℕ) (Z W' : KMod) :
    IsEmpty (SES (sum (copies (n + 1) Nk) Z) (sum (sum (copies (n + 1) Mk) Z) W') W') :=
  ⟨fun s => pt_nsmul_ne_zero (by omega) (obstruction n Z W' s)⟩

end Curve

end

end B0078
