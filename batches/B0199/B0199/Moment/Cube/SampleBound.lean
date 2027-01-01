module

public import B0199.Moment.Cube.SupportTransport

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

variable {D : Datum}

theorem primeNorm_lt_cell_bound {H : ℝ} {q : PrimeIdeal D.F}
    (hq : Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q) :
    primeNorm q < Real.exp (Real.log (Real.log H) ^ 8) *
      (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (cellOf H q + 1) := by
  set Z := Real.exp (Real.log (Real.log H) ^ 8)
  set θ := 1 + Real.exp (-Real.log (Real.log H) ^ 2)
  have hZ : 0 < Z := Real.exp_pos _
  have hθ : 1 < θ := by
    have := Real.exp_pos (-Real.log (Real.log H) ^ 2)
    linarith
  have hlogθ : 0 < Real.log θ := Real.log_pos hθ
  have hN : 0 < primeNorm q / Z := div_pos (hZ.trans hq) hZ
  have hfl : Real.log (primeNorm q / Z) / Real.log θ < (cellOf H q : ℝ) + 1 := by
    have := Int.lt_floor_add_one (Real.log (primeNorm q / Z) / Real.log θ)
    exact_mod_cast this
  have h1 : Real.log (primeNorm q / Z) < ((cellOf H q : ℝ) + 1) * Real.log θ :=
    (div_lt_iff₀ hlogθ).mp hfl
  have h2 : primeNorm q / Z < θ ^ (cellOf H q + 1) := by
    have e : θ ^ (cellOf H q + 1) = Real.exp (((cellOf H q : ℝ) + 1) * Real.log θ) := by
      rw [show ((cellOf H q : ℝ) + 1) = ((cellOf H q + 1 : ℤ) : ℝ) by push_cast; ring,
        ← Real.log_zpow, Real.exp_log (zpow_pos (by linarith) _)]
    rw [e, ← Real.exp_log hN]
    exact Real.exp_lt_exp.mpr h1
  rw [div_lt_iff₀ hZ] at h2
  linarith

theorem supportNorm_le_of_regularP {Ks : List (IntermediateField D.F D.L)}
    {Is : List (ℝ → ℝ × ℝ)} {C₀ w H : ℝ}
    {χ : PChar D.p D.F D.L} (hfin : (supportSet D.p D.L (enlargedSet D) χ).Finite)
    (hreg : Arith.RegularP D.p (enlargedSet D) Ks Is C₀ w H χ) :
    supportNorm D.p D.L (enlargedSet D) χ ≤ H := by
  set s := supportSet D.p D.L (enlargedSet D) χ
  set Z := Real.exp (Real.log (Real.log H) ^ 8)
  set θ := 1 + Real.exp (-Real.log (Real.log H) ^ 2)
  obtain ⟨-, -, -, -, r5, -⟩ := hreg
  have r5' : (∏ᶠ q ∈ {q ∈ s | Z < primeNorm q}, Z * θ ^ (cellOf H q + 1)) *
      (∏ᶠ q ∈ {q ∈ s | primeNorm q ≤ Z}, primeNorm q) ≤ H := r5
  have hL : {q ∈ s | Z < primeNorm q}.Finite := hfin.subset fun q hq => hq.1
  have hS : {q ∈ s | primeNorm q ≤ Z}.Finite := hfin.subset fun q hq => hq.1
  have hsplit : s = {q ∈ s | Z < primeNorm q} ∪ {q ∈ s | primeNorm q ≤ Z} := by
    ext q
    constructor
    · intro hq
      by_cases h : Z < primeNorm q
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, not_lt.mp h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdisj : Disjoint {q ∈ s | Z < primeNorm q} {q ∈ s | primeNorm q ≤ Z} :=
    Set.disjoint_left.mpr fun q h1 h2 => not_lt.mpr h2.2 h1.2
  have hnn : ∀ q : PrimeIdeal D.F, 0 ≤ primeNorm q := fun q => Nat.cast_nonneg _
  have hle : (∏ᶠ q ∈ {q ∈ s | Z < primeNorm q}, primeNorm q) ≤
      ∏ᶠ q ∈ {q ∈ s | Z < primeNorm q}, Z * θ ^ (cellOf H q + 1) := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hL, finprod_mem_eq_finite_toFinset_prod _ hL]
    exact Finset.prod_le_prod₀ (fun q _ => hnn q) fun q hq =>
      (primeNorm_lt_cell_bound ((Set.Finite.mem_toFinset hL).mp hq).2).le
  have hS0 : 0 ≤ ∏ᶠ q ∈ {q ∈ s | primeNorm q ≤ Z}, primeNorm q := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hS]
    exact Finset.prod_nonneg fun q _ => hnn q
  unfold supportNorm
  change ∏ᶠ q ∈ s, primeNorm q ≤ H
  rw [hsplit, finprod_mem_union hdisj hL hS]
  calc (∏ᶠ q ∈ {q ∈ s | Z < primeNorm q}, primeNorm q) *
        (∏ᶠ q ∈ {q ∈ s | primeNorm q ≤ Z}, primeNorm q)
      ≤ (∏ᶠ q ∈ {q ∈ s | Z < primeNorm q}, Z * θ ^ (cellOf H q + 1)) *
        (∏ᶠ q ∈ {q ∈ s | primeNorm q ≤ Z}, primeNorm q) :=
        mul_le_mul_of_nonneg_right hle hS0
    _ ≤ H := r5'

end B0199.Moment.Cube
