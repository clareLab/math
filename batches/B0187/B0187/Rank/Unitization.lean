module

public import B0187.Algebra.Unitization
public import B0187.Rank.DirectSum

@[expose] public section

namespace B0187

noncomputable section

open Statements

variable {k A : Type*} [Field k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A]
  {n : ℕ → ℕ} {ω : Ultrafilter ℕ}
  {θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k}

omit [IsScalarTower k A A] [SMulCommClass k A A] in
def unitizationModel (θ : A → (i : ℕ) → Matrix (Fin (n i)) (Fin (n i)) k)
    (x : Unitization k A) (i : ℕ) :=
  directSum (θ x.snd i + x.fst • 1) (x.fst • (1 : Matrix (Fin (n i)) (Fin (n i)) k))

omit [IsScalarTower k A A] [SMulCommClass k A A] in
theorem isNegligible_unitizationModel_mul
    (hadd : ∀ a b, IsNegligible ω fun i => θ (a + b) i - θ a i - θ b i)
    (hmul : ∀ a b, IsNegligible ω fun i => θ (a * b) i - θ a i * θ b i)
    (hsmul : ∀ (c : k) a, IsNegligible ω fun i => θ (c • a) i - c • θ a i)
    (x y : Unitization k A) :
    IsNegligible ω (n := fun i => n i + n i) fun i =>
      unitizationModel θ (x * y) i - unitizationModel θ x i * unitizationModel θ y i := by
  let a := x.fst • y.snd
  let b := y.fst • x.snd
  have h := ((((hadd (a + b) (x.snd * y.snd)).add (hadd a b)).add
    (hsmul x.fst y.snd)).add (hsmul y.fst x.snd)).add (hmul x.snd y.snd)
  refine (isNegligible_directSum_iff.mpr ⟨h, isNegligible_zero⟩).congr fun i => ?_
  simp only [unitizationModel, directSum_mul, directSum_sub, Unitization.snd_mul,
    Unitization.fst_mul, a, b, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_add, smul_smul, mul_comm y.fst x.fst, sub_self]
  congr 1
  abel

theorem isLinearSoficAlgebra_unitization (h : IsLinearSoficNonUnital k A) :
    IsLinearSoficAlgebra k (Unitization k A) := by
  obtain ⟨ω, n, θ, hn, hadd, hmul, hsmul, hsep⟩ := h
  have ha : ∀ a b, IsNegligible ω fun i => θ (a + b) i - θ a i - θ b i := hadd
  have hs : ∀ (c : k) a, IsNegligible ω fun i => θ (c • a) i - c • θ a i := hsmul
  refine ⟨ω, fun i => n i + n i, unitizationModel θ, fun i => Nat.add_pos_left (hn i) _,
    fun x y => ?_, isNegligible_unitizationModel_mul ha hmul hs, fun c x => ?_, ?_, ?_⟩
  · refine (isNegligible_directSum_iff.mpr ⟨ha x.snd y.snd, isNegligible_zero⟩).congr fun i => ?_
    simp only [unitizationModel, directSum_sub, Unitization.snd_add, Unitization.fst_add, add_smul]
    congr 1 <;> abel
  · refine (isNegligible_directSum_iff.mpr ⟨hs c x.snd, isNegligible_zero⟩).congr fun i => ?_
    simp only [unitizationModel, directSum_smul, directSum_sub, Unitization.snd_smul,
      Unitization.fst_smul, smul_eq_mul, smul_add, smul_smul, sub_self]
    congr 1
    abel
  · have hz : IsNegligible ω (θ 0) := (ha 0 0).neg.congr fun i => by simp
    refine (isNegligible_directSum_iff.mpr ⟨hz, isNegligible_zero⟩).congr fun i => ?_
    rw [unitizationModel, ← directSum_one (n i) (n i), directSum_sub]
    simp
  · intro x hx h'
    have hh := isNegligible_directSum_iff.mp
      (show IsNegligible ω (n := fun i => n i + n i) (unitizationModel θ x) from h')
    have he := (scalar_negligible_iff hn x.fst).mp hh.2
    have hz : x.snd = 0 := by
      by_contra hnz
      exact hsep _ hnz (hh.1.congr fun i => by simp [he])
    exact hx (Unitization.ext he hz)

end

end B0187
