module

public import B0078.Catalyst.Chain

@[expose] public section

open Module

namespace B0078

noncomputable section

open KMod Curve

def chainRep (i : ℕ) : Rep ℂ 7 10 :=
  realize (F (divChain vp i)) (Module.finBasisOfFinrankEq ℂ _ (finrank_chain₀ vp i))
    (Module.finBasisOfFinrankEq ℂ _ (finrank_chain₁ vp i))

def isoChainRep (i : ℕ) : Iso (Rep.toKMod (chainRep i)) (F (divChain vp i)) := isoRealize _ _ _

theorem catalyst_degenerates (k : ℕ) :
    Rep.Degenerates ((M.copies k).sum (chainRep 0)) ((N.copies k).sum (chainRep k)) := by
  have h := DegK.chain 0 k
  rw [Nat.zero_add] at h
  exact h.toRep _ _
    ((Rep.isoSum _ _).trans (((Rep.isoCopies M k).trans (isoM.copiesCongr k)).sumCongr
      (isoChainRep 0)))
    ((Rep.isoSum _ _).trans (((Rep.isoCopies N k).trans (isoN.copiesCongr k)).sumCongr
      (isoChainRep k)))

theorem catalyst_additive (v : ∀ {d₀ d₁ : ℕ}, Rep ℂ d₀ d₁ → ℝ)
    (hv0 : ∀ {d₀ d₁ : ℕ} (x : Rep ℂ d₀ d₁), 0 ≤ v x)
    (hsum : ∀ {d₀ d₁ e₀ e₁ : ℕ} (x : Rep ℂ d₀ d₁) (y : Rep ℂ e₀ e₁), v (x.sum y) = v x + v y)
    (hdeg : ∀ {d₀ d₁ : ℕ} (x y : Rep ℂ d₀ d₁), Rep.Degenerates x y → v y ≤ v x) : v N ≤ v M := by
  have hcop : ∀ {d₀ d₁ : ℕ} (a : Rep ℂ d₀ d₁) (k : ℕ),
      v (a.copies k) = k * v a + v (a.copies 0) := by
    intro d₀ d₁ a k
    induction k with
    | zero => simp
    | succ k ih =>
      show v ((a.copies k).sum a) = _
      rw [hsum, ih]; push_cast; ring
  by_contra hlt'
  have hlt : v M < v N := not_le.mp hlt'
  have hk : ∀ k : ℕ, (k : ℝ) * v N ≤ k * v M + v (M.copies 0) + v (chainRep 0) := by
    intro k
    have h := hdeg _ _ (catalyst_degenerates k)
    rw [hsum, hsum, hcop N k, hcop M k] at h
    have := hv0 (chainRep k)
    have := hv0 (N.copies 0)
    linarith
  obtain ⟨k, hk'⟩ := exists_nat_gt ((v (M.copies 0) + v (chainRep 0)) / (v N - v M))
  have hpos : 0 < v N - v M := sub_pos.mpr hlt
  have h1 := hk k
  rw [div_lt_iff₀ hpos] at hk'
  have h2 : (k : ℝ) * (v N - v M) = k * v N - k * v M := by ring
  linarith

theorem chainRep_not_iso (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsEmpty (Iso (F (divChain vp i)) (F (divChain vp (i + k)))) := by
  refine ⟨fun e => ?_⟩
  have h := (DegK.chain i k).toRep ((M.copies k).sum (chainRep i)) ((N.copies k).sum (chainRep i))
    ((Rep.isoSum _ _).trans (((Rep.isoCopies M k).trans (isoM.copiesCongr k)).sumCongr
      (isoChainRep i)))
    ((Rep.isoSum _ _).trans (((Rep.isoCopies N k).trans (isoN.copiesCongr k)).sumCongr
      ((isoChainRep i).trans e)))
  exact no_stable_degeneration hk (chainRep i) h

end

end B0078
