module

public import B0199.Moment.Means.BadMultiplicity
public import B0199.Moment.Means.GoodBound

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube NumberField

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem support_finite (hCF : Arith.CharacterFibres) (hES : Arith.EnlargedSetSpec)
    (χ : PChar D.p D.F D.L) : (supportSet D.p D.L (enlargedSet D) χ).Finite := by
  obtain ⟨_, _, _, _, hsf, _⟩ := hCF D.p D.F D.L (enlargedSet D) (hES D).2.1
  exact (hsf χ).1

open scoped Classical in
theorem bad_count_le (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hinj : StrictLabelInjective) (hCF : Arith.CharacterFibres) (H : ℝ) (R : ℕ)
    (J : Finset (Triple D d m)) (hJ : ∀ j ∈ J, j.1.H = H ∧ j.1.R = R)
    (hb : 0 ≤ Real.log (Real.log H)) :
    ((J.sigma fun j => (candTuples j.1).filter fun t =>
        BaseFixed j.1 j.2.1 j.2.2 t ∧ j.1.twistAt t ∉ Good D m H).card : ℝ) ≤
      (|(regConst D).1| * Real.log (Real.log H)) ^ Fintype.card (Position m) *
        Fintype.card (Position m → ZMod D.p) * R *
          ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) := by
  set S := J.sigma fun j => (candTuples j.1).filter fun t =>
    BaseFixed j.1 j.2.1 j.2.2 t ∧ j.1.twistAt t ∉ Good D m H
  set tw : ((_ : Triple D d m) × ActiveTuple m D.F) → PChar D.p D.F D.L :=
    fun x => x.1.1.twistAt x.2
  set K : ℝ := (|(regConst D).1| * Real.log (Real.log H)) ^ Fintype.card (Position m) *
    Fintype.card (Position m → ZMod D.p) * R
  have hmem : ∀ x ∈ S, x.1.1.H = H ∧ x.1.1.R = R ∧ BaseFixed x.1.1 x.1.2.1 x.1.2.2 x.2 ∧
      x.1.1.twistAt x.2 ∉ Good D m H := by
    intro x hx
    rw [Finset.mem_sigma, Finset.mem_filter] at hx
    exact ⟨(hJ _ hx.1).1, (hJ _ hx.1).2, hx.2.2.1, hx.2.2.2⟩
  have hfib : ∀ χ ∈ S.image tw, ((S.filter fun x => tw x = χ).card : ℝ) ≤ K := by
    intro χ hχ
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hχ
    obtain ⟨hH₀, hR₀, hB₀, -⟩ := hmem x₀ hx₀
    obtain ⟨-, -, -, -, hreg, -, -, -, hfR, -⟩ := hB₀
    have hc := fibre_card_le htame hES hsec hinj H R (tw x₀) (support_finite hCF hES _)
      (S.filter fun x => tw x = tw x₀) (fun x hx => by
        rw [Finset.mem_filter] at hx
        exact ⟨(hmem x hx.1).1, (hmem x hx.1).2.1, (hmem x hx.1).2.2.1, hx.2⟩)
    have hs : ((supportSet D.p D.L (enlargedSet D) (tw x₀)).ncard : ℝ) ≤
        |(regConst D).1| * Real.log (Real.log H) := by
      rw [hH₀] at hreg
      exact hreg.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hb)
    have hf : (fullCount d H (tw x₀) : ℝ) ≤ R := by
      rw [hH₀, hR₀] at hfR
      exact_mod_cast hfR
    calc ((S.filter fun x => tw x = tw x₀).card : ℝ)
        ≤ ((supportSet D.p D.L (enlargedSet D) (tw x₀)).ncard : ℝ) ^ Fintype.card (Position m) *
          Fintype.card (Position m → ZMod D.p) * (fullCount d H (tw x₀) : ℝ) := by
          exact_mod_cast hc
      _ ≤ K := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hs _) (Nat.cast_nonneg _)) hf
            (Nat.cast_nonneg _) ?_
          exact mul_nonneg (pow_nonneg ((Nat.cast_nonneg _).trans hs) _) (Nat.cast_nonneg _)
  have himg : (↑(S.image tw) : Set (PChar D.p D.F D.L)) ⊆
      {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H} := by
    intro χ hχ
    rw [Finset.coe_image] at hχ
    obtain ⟨x, hx, rfl⟩ := hχ
    obtain ⟨hH, -, hB, hng⟩ := hmem x hx
    refine ⟨?_, hng⟩
    have := hB.2.2.2.1
    rw [hH] at this
    exact this
  have hbadfin : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.Finite :=
    (charSample_finite hCF hES D H).subset fun χ hχ => hχ.1
  have h1 := Set.ncard_le_ncard himg hbadfin
  rw [Set.ncard_coe_finset] at h1
  have hK : 0 ≤ K := by positivity
  rw [Finset.card_eq_sum_card_image tw S]
  push_cast
  calc ∑ χ ∈ S.image tw, ((S.filter fun x => tw x = χ).card : ℝ)
      ≤ ∑ _χ ∈ S.image tw, K := Finset.sum_le_sum hfib
    _ = K * (S.image tw).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ K * ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hK

end B0199.Moment.Means
