module

public import B0078.Kronecker.NoStableDegeneration
public import B0078.Pairs.NoStableDegeneration
public import B0078.Catalyst.Main
public import B0078.Statements.Main

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

variable {d₀ d₁ e₀ e₁ : ℕ}

lemma act_mul_val (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) (a : Rep ℂ d₀ d₁) (j : Fin 3) :
    Rep.act g a j * (g.1 : Matrix (Fin d₀) (Fin d₀) ℂ) =
      (g.2 : Matrix (Fin d₁) (Fin d₁) ℂ) * a j := by
  have key : ∀ (G : Matrix (Fin d₁) (Fin d₁) ℂ) (A : Matrix (Fin d₁) (Fin d₀) ℂ)
      (H H' : Matrix (Fin d₀) (Fin d₀) ℂ), H' * H = 1 → G * A * H' * H = G * A := by
    intro G A H H' h
    rw [Matrix.mul_assoc, h, Matrix.mul_one]
  exact key _ _ _ _ g.1.inv_mul

def isoAct (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) (a : Rep ℂ d₀ d₁) :
    KMod.Iso (Rep.toKMod a) (Rep.toKMod (Rep.act g a)) where
  e₀ := Matrix.toLinearEquiv' _ (Units.invertible g.1)
  e₁ := Matrix.toLinearEquiv' _ (Units.invertible g.2)
  comm j := LinearMap.ext fun v => by
    show (g.2 : Matrix (Fin d₁) (Fin d₁) ℂ) *ᵥ (a j *ᵥ v) =
      Rep.act g a j *ᵥ ((g.1 : Matrix (Fin d₀) (Fin d₀) ℂ) *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact (congrArg (· *ᵥ v) (act_mul_val g a j)).symm

theorem homOrderWithoutStableDegeneration : Statements.HomOrderWithoutStableDegeneration :=
  ⟨fun X => hom_order_in X, fun X => hom_order_out X, fun _ hk _ _ Z => no_stable_degeneration hk Z⟩

theorem pairsHomOrderWithoutStableDegeneration :
    Statements.PairsHomOrderWithoutStableDegeneration := by
  rw [Statements.PairsHomOrderWithoutStableDegeneration, show A = Apair from Apair_eq.symm,
    show B = Bpair from Bpair_eq.symm]
  exact ⟨fun X => pair_hom_in X, fun X => pair_hom_out X, fun S => pencil_rank S,
    fun _ hk _ Z => pair_no_stable_degeneration hk Z⟩

theorem catalyticDegenerations : Statements.CatalyticDegenerations :=
  ⟨⟨chainRep, fun k => catalyst_degenerates k, fun i k hk g h => (chainRep_not_iso i hk).false
      (((isoChainRep i).symm.trans (isoAct g (chainRep i))).trans
        (Rep.isoOfEq h |>.trans (isoChainRep (i + k))))⟩,
    fun v hv0 hsum hdeg => catalyst_additive (fun x => v x) (fun x => hv0 x) (fun x y => hsum x y)
      (fun x y h => hdeg x y h)⟩

end

end B0078
