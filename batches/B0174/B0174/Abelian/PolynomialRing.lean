module

public import B0174.Abelian.AnyPresentation
public import B0174.Abelian.CommutatorIdeal

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

universe u

theorem polynomialRingNotRankStable :
    ∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 3 ≤ k →
      AlgebraRankObstruction F (MvPolynomial (Fin k) F) := by
  intro F _ _ k hk g r P φ hφ hker
  classical
  choose q hq using fun i : Fin k => hφ (MvPolynomial.X i)
  set c : Fin k → F := fun i => constantTerm F g (q i) with hc
  set q' : Fin k → FreeAlgebra F (Fin g) := fun i => q i - algebraMap F _ (c i) with hq'
  have hq'0 : ∀ i, constantTerm F g (q' i) = 0 := by
    intro i
    simp [hq', hc]
  have hq'φ : ∀ i, φ (q' i) = MvPolynomial.X i - MvPolynomial.C (c i) := by
    intro i
    simp [hq', hq, MvPolynomial.algebraMap_eq]
  set ψ := FreeAlgebra.lift F (fun i => (MvPolynomial.X i - MvPolynomial.C (c i) :
    MvPolynomial (Fin k) F)) with hψ
  have hψsurj : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeAlgebra.ι F i + algebraMap F _ (c i), by simp [hψ, MvPolynomial.algebraMap_eq]⟩
  choose p hp using fun l : Fin g => hψsurj (φ (FreeAlgebra.ι F l))
  set Θ : FreeAlgebra F (Fin g) →ₐ[F] FreeAlgebra F (Fin k) := FreeAlgebra.lift F p with hΘ
  have hψΘ : ψ.comp Θ = φ := FreeAlgebra.hom_ext (funext fun l => by simp [hΘ, hp])
  have hPker : ∀ j, φ (P j) = 0 := by
    intro j
    have h : P j ∈ relIdeal P := TwoSidedIdeal.subset_span ⟨j, rfl⟩
    rw [← hker] at h
    exact (TwoSidedIdeal.mem_ker _).mp h
  have hPI : ∀ j, Θ (P j) ∈ commutatorIdeal F k := fun j =>
    mem_commutatorIdeal_of_eq_zero c _ (by rw [← AlgHom.comp_apply, hψΘ, hPker])
  have hqI : ∀ i, Θ (q' i) - FreeAlgebra.ι F i ∈ commutatorIdeal F k := fun i =>
    mem_commutatorIdeal_of_eq_zero c _ (by
      rw [map_sub, ← AlgHom.comp_apply, hψΘ, hq'φ, FreeAlgebra.lift_ι_apply, sub_self])
  choose CP hCP using fun j => rank_lift_le_of_mem (hPI j)
  choose Cq hCq using fun i => rank_lift_le_of_mem (hqI i)
  choose Lq hLq using fun i => rank_lift_sub_lift_le (q' i)
  set Kc := Finset.univ.sup CP ⊔ Finset.univ.sup Cq with hKc
  set L := Finset.univ.sup Lq with hL
  refine ⟨1 / (2 * 10 ^ 16 * (L + 1)), by positivity, fun δ hδ => ?_⟩
  obtain ⟨n, c₀, a, hn, hPc, hc₀, hfar⟩ :=
    exists_far_units F k hk (⌈(Kc : ℝ) / δ⌉₊ + 4 * 10 ^ 16 * Kc + 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hceil := Nat.le_ceil ((Kc : ℝ) / δ)
  have hc0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _
  push_cast at hPc
  have hKc2 : (Kc : ℝ) * c₀ ≤ n / (4 * 10 ^ 16) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hKc1 : (Kc : ℝ) * c₀ < δ * n := by
    rcases eq_or_lt_of_le hc0 with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    · have hKd : (Kc : ℝ) ≤ δ * ⌈(Kc : ℝ) / δ⌉₊ := by
        rw [div_le_iff₀ hδ] at hceil
        linarith
      have hP1 : ((⌈(Kc : ℝ) / δ⌉₊ : ℝ) + 1) * c₀ ≤ n := by
        refine le_trans ?_ hPc
        refine mul_le_mul_of_nonneg_right ?_ hc0
        have : (0 : ℝ) ≤ 4 * 10 ^ 16 * Kc := by positivity
        linarith
      have h1 : δ * (((⌈(Kc : ℝ) / δ⌉₊ : ℝ) + 1) * c₀) ≤ δ * n :=
        mul_le_mul_of_nonneg_left hP1 hδ.le
      have h2 : (Kc : ℝ) * c₀ ≤ δ * ⌈(Kc : ℝ) / δ⌉₊ * c₀ := mul_le_mul_of_nonneg_right hKd hc0
      have h3 : 0 < δ * c₀ := mul_pos hδ h0
      nlinarith
  set τ : Fin k → Matrix (Fin n) (Fin n) F := fun i => (a i : Matrix (Fin n) (Fin n) F) with hτdef
  have hτ : ∀ a' b', (τ a' * τ b' - τ b' * τ a').rank ≤ c₀ := fun a' b' => by
    have := hc₀ a' b'
    simpa [glDist, hτdef] using this
  set A : Fin g → Matrix (Fin n) (Fin n) F := fun l => FreeAlgebra.lift F τ (p l) with hA
  have hlift : ∀ x, FreeAlgebra.lift F A x = FreeAlgebra.lift F τ (Θ x) := by
    intro x
    have h : FreeAlgebra.lift F A = (FreeAlgebra.lift F τ).comp Θ :=
      FreeAlgebra.hom_ext (funext fun l => by simp [hA, hΘ])
    rw [h, AlgHom.comp_apply]
  have hCPK : ∀ j, CP j ≤ Kc := fun j =>
    le_sup_left.trans' (Finset.le_sup (f := CP) (Finset.mem_univ j))
  have hCqK : ∀ i, Cq i ≤ Kc := fun i =>
    le_sup_right.trans' (Finset.le_sup (f := Cq) (Finset.mem_univ i))
  refine ⟨n, A, hn, fun j => ?_, fun n' B hB => ?_⟩
  · rw [hlift]
    have h1 := hCP j n τ c₀ hτ
    have h2 : ((FreeAlgebra.lift F τ (Θ (P j))).rank : ℝ) ≤ Kc * c₀ := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_right _ (hCPK j))
    linarith
  · by_contra hall
    push Not at hall
    have hnM : n ≤ max n n' := le_max_left _ _
    have hn'M : n' ≤ max n n' := le_max_right _ _
    set M := max n n' with hM
    set ρ := Finset.univ.sup fun l => padDist (A l) (B l) with hρdef
    have hρs : ∀ l, padDist (A l) (B l) ≤ ρ := fun l =>
      Finset.le_sup (f := fun l => padDist (A l) (B l)) (Finset.mem_univ l)
    have hρ : (ρ : ℝ) < 1 / (2 * 10 ^ 16 * (L + 1)) * n := by
      rcases (Finset.univ : Finset (Fin g)).eq_empty_or_nonempty with he | hne
      · rw [hρdef, he, Finset.sup_empty]
        simp only [bot_eq_zero', Nat.cast_zero]
        positivity
      · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ hne fun l => padDist (A l) (B l)
        rw [hρdef, hl]
        exact hall l
    have hBker : ∀ x ∈ relIdeal P, FreeAlgebra.lift F B x = 0 := by
      intro x hx
      have hle : relIdeal P ≤ TwoSidedIdeal.ker (FreeAlgebra.lift F B) := by
        rw [TwoSidedIdeal.span_le]
        rintro _ ⟨j, rfl⟩
        exact (TwoSidedIdeal.mem_ker _).mpr (hB j)
      exact (TwoSidedIdeal.mem_ker _).mp (hle hx)
    set C : Fin k → Matrix (Fin n') (Fin n') F := fun i => FreeAlgebra.lift F B (q' i) with hC
    have hCcomm : ∀ i j, C i * C j = C j * C i := by
      intro i j
      have hmem : q' i * q' j - q' j * q' i ∈ relIdeal P := by
        rw [← hker, TwoSidedIdeal.mem_ker, map_sub, map_mul, map_mul, mul_comm, sub_self]
      have h0 := hBker _ hmem
      rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
      exact h0
    set B'' : Fin k → Matrix (Fin M) (Fin M) F := fun i => pad M (C i) with hB''
    have hB''comm : ∀ i j, B'' i * B'' j = B'' j * B'' i := by
      intro i j
      simp only [hB'', ← pad_mul hn'M, hCcomm]
    obtain ⟨i, hi⟩ := hfar M B'' hB''comm
    rw [padDist_eq_of_le hnM] at hi
    have hsplit : pad M (a i : Matrix (Fin n) (Fin n) F) - B'' i =
        -pad M (FreeAlgebra.lift F τ (Θ (q' i) - FreeAlgebra.ι F i)) +
          (FreeAlgebra.lift F (fun l => pad M (A l)) (q' i) -
            FreeAlgebra.lift F (fun l => pad M (B l)) (q' i)) := by
      rw [lift_pad hnM, lift_pad hn'M, hq'0, zero_smul, zero_smul, add_zero, add_zero, map_sub,
        FreeAlgebra.lift_ι_apply, ← hlift, pad_sub]
      simp only [hB'', hC, hτdef]
      abel
    have r1 : (-pad M (FreeAlgebra.lift F τ (Θ (q' i) - FreeAlgebra.ι F i))).rank ≤ Kc * c₀ := by
      rw [show -pad M (FreeAlgebra.lift F τ (Θ (q' i) - FreeAlgebra.ι F i)) =
        0 - pad M (FreeAlgebra.lift F τ (Θ (q' i) - FreeAlgebra.ι F i)) by rw [zero_sub],
        rank_sub_comm, sub_zero, rank_pad hnM]
      exact (hCq i n τ c₀ hτ).trans (Nat.mul_le_mul_right _ (hCqK i))
    have r2 : (FreeAlgebra.lift F (fun l => pad M (A l)) (q' i) -
        FreeAlgebra.lift F (fun l => pad M (B l)) (q' i)).rank ≤ L * ρ := by
      refine (hLq i M _ _ ρ fun l => hρs l).trans ?_
      exact Nat.mul_le_mul_right _ (Finset.le_sup (f := Lq) (Finset.mem_univ i))
    have htot : (pad M (a i : Matrix (Fin n) (Fin n) F) - B'' i).rank ≤ Kc * c₀ + L * ρ := by
      rw [hsplit]
      exact (rank_add_le_add _ _).trans (Nat.add_le_add r1 r2)
    have htotR : (n : ℝ) / 10 ^ 16 ≤ Kc * c₀ + L * ρ := by
      refine hi.trans ?_
      exact_mod_cast htot
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hLρ : (L : ℝ) * ρ ≤ n / (2 * 10 ^ 16) := by
      have h1 : (L : ℝ) * ρ ≤ (L + 1) * ρ := by nlinarith [Nat.cast_nonneg (α := ℝ) ρ]
      have h2 : ((L : ℝ) + 1) * ρ < (L + 1) * (1 / (2 * 10 ^ 16 * (L + 1)) * n) :=
        mul_lt_mul_of_pos_left hρ (by positivity)
      have h3 : ((L : ℝ) + 1) * (1 / (2 * 10 ^ 16 * (L + 1)) * n) = n / (2 * 10 ^ 16) := by
        field_simp
      linarith
    nlinarith

end

end B0174
