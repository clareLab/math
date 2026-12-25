module

public import B0120.Heisenberg.Eigenvalues
public import B0120.Heisenberg.GraphSubspaces
public import B0120.GaussCirculant.TwistIntersection
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

namespace B0120

open Module Matrix

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}

omit [Field F] [DecidableEq F] in
theorem matrixAction_prod {W : Type*} [AddCommGroup W] [Module K W] (P : Matrix F F K)
    (x : F → W × W) (σ : F) :
    matrixAction P x σ =
      (matrixAction P (fun u => (x u).1) σ, matrixAction P (fun u => (x u).2) σ) := by
  simp only [matrixAction_apply]
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

def graphFamily (ψ : AddChar F K) (A : F → Matrix (Fin b) (Fin b) K) (u : F) :
    Submodule K ((Fin b → K) × (Fin b → K)) :=
  LinearMap.range (LinearMap.id.prod (characterSum ψ A u).mulVecLin)

def shiftedGraph (ψ : AddChar F K) (c : Fin b → F) (B : F → Matrix (Fin b) (Fin b) K)
    (l σ : F) : Submodule K ((Fin b → K) × (Fin b → K)) :=
  LinearMap.range (LinearMap.id.prod (-(centralCharacter ψ c l + characterSum ψ B σ).mulVecLin))

theorem finrank_ker_fiberOperator_le (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    {P : ℕ → Submodule K ((Fin b → K) × (Fin b → K))} {s : ℕ → ℝ}
    (hP : IsHarderNarasimhanFiltration (familyDegree (graphFamily ψ A)) P s) (l : F)
    (hl : l ≠ 0) :
    (finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l)) : ℝ) ≤
      ∑ σ, chainPairing P s (shiftedGraph ψ c B l σ) := by
  classical
  set e := matrixActionEquiv (W := (Fin b → K) × (Fin b → K)) (fourierMatrix ψ)
    (inverseFourierMatrix ψ) (fourierMatrix_mul_inverse ψ hψ hq) (inverseFourierMatrix_mul ψ hψ hq)
  have he : ∀ x : F → (Fin b → K) × (Fin b → K), e x = matrixAction (fourierMatrix ψ) x :=
    fun x => rfl
  set Y₀ : Submodule K (F → (Fin b → K) × (Fin b → K)) :=
    Submodule.pi Set.univ (graphFamily ψ A)
  set T := translationOperator (centralCharacter ψ c l).mulVecLin (fun y => (B y).mulVecLin) l
  have hT : ∀ η u, T η u = centralCharacter ψ c l *ᵥ η u + ∑ y, B y *ᵥ η (u + l * y) :=
    fun η u => translationOperator_apply _ _ _ _ _
  set Φ : (F → Fin b → K) →ₗ[K] F → (Fin b → K) × (Fin b → K) :=
    LinearMap.pi fun u => (LinearMap.proj u).prod (-(LinearMap.proj u ∘ₗ T))
  set Ψ : (F → Fin b → K) →ₗ[K] F → (Fin b → K) × (Fin b → K) :=
    LinearMap.pi fun u => (LinearMap.proj u).prod ((characterSum ψ A u).mulVecLin ∘ₗ
      LinearMap.proj u)
  set H : Submodule K (F → (Fin b → K) × (Fin b → K)) :=
    Submodule.pi Set.univ (fun σ => shiftedGraph ψ c B l (σ * l))
  set Y := Y₀.map e.toLinearMap
  have hΨ : Function.Injective Ψ := fun η η' h => funext fun u =>
    congrArg (fun z => (z u).1) h
  have step1 : (LinearMap.ker (fiberOperator ψ c A B l)).map Ψ ≤ Y₀ ⊓ LinearMap.range Φ := by
    rintro _ ⟨η, hη, rfl⟩
    refine Submodule.mem_inf.2 ⟨Submodule.mem_pi.2 fun u _ => ⟨η u, rfl⟩, η,
      funext fun u => Prod.ext rfl ?_⟩
    have h := congrFun (LinearMap.mem_ker.1 hη) u
    rw [fiberOperator_apply, Matrix.add_mulVec, Pi.zero_apply] at h
    show -(T η u) = characterSum ψ A u *ᵥ η u
    rw [hT, ← sub_eq_zero]
    rw [show -(centralCharacter ψ c l *ᵥ η u + ∑ y, B y *ᵥ η (u + l * y)) -
        characterSum ψ A u *ᵥ η u = -(centralCharacter ψ c l *ᵥ η u +
          characterSum ψ A u *ᵥ η u + ∑ y, B y *ᵥ η (u + l * y)) by abel, h, neg_zero]
  have hD : ∀ σ, (centralCharacter ψ c l).mulVecLin + ∑ y, ψ (σ * (l * y)) • (B y).mulVecLin =
      (centralCharacter ψ c l + characterSum ψ B (σ * l)).mulVecLin := fun σ => by
    refine LinearMap.ext fun w => ?_
    simp [characterSum, mul_assoc]
  have step2 : (LinearMap.range Φ).map e.toLinearMap ≤ H := by
    rintro _ ⟨_, ⟨η, rfl⟩, rfl⟩
    refine Submodule.mem_pi.2 fun σ _ => ⟨matrixAction (fourierMatrix ψ) η σ, ?_⟩
    rw [LinearEquiv.coe_coe, he, matrixAction_prod]
    refine Prod.ext rfl ?_
    have h3 : (fun u => (Φ η u).2) = -(T η) := rfl
    have h4 : matrixAction (fourierMatrix ψ) (T η) = LinearMap.piMap
        (fun σ => (centralCharacter ψ c l).mulVecLin + ∑ y, ψ (σ * (l * y)) • (B y).mulVecLin)
        (matrixAction (fourierMatrix ψ) η) :=
      LinearMap.congr_fun (fourier_translationOperator ψ (centralCharacter ψ c l).mulVecLin
        (fun y => (B y).mulVecLin) l) η
    rw [h3, map_neg, Pi.neg_apply, h4]
    show -((centralCharacter ψ c l + characterSum ψ B (σ * l)).mulVecLin
        (matrixAction (fourierMatrix ψ) η σ)) = -(((centralCharacter ψ c l).mulVecLin +
          ∑ y, ψ (σ * (l * y)) • (B y).mulVecLin) (matrixAction (fourierMatrix ψ) η σ))
    rw [hD]
  have step3 : finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l)) ≤ finrank K ↥(Y ⊓ H) := by
    rw [← finrank_map_of_injective Ψ hΨ]
    refine (Submodule.finrank_mono step1).trans ?_
    rw [← LinearEquiv.finrank_map_eq e]
    refine Submodule.finrank_mono ((Submodule.map_inf_le _).trans (inf_le_inf_left _ step2))
  have hYS : ∀ e' ∈ Set.range (fun t : F => Equiv.addRight t),
      Y.map (LinearEquiv.funCongrLeft K ((Fin b → K) × (Fin b → K)) e').toLinearMap ≤ Y := by
    rintro _ ⟨t, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨fun u => ψ (-(t * u)) • y u, Submodule.mem_pi.2 fun u _ =>
      Submodule.smul_mem _ _ ((Submodule.mem_pi.1 hy) u (Set.mem_univ u)), funext fun σ => ?_⟩
    simp only [LinearEquiv.coe_coe, he, matrixAction_apply,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.coe_addRight]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_smul]
    congr 1
    simp only [fourierMatrix]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hY : ∀ U : Submodule K ((Fin b → K) × (Fin b → K)),
      finrank K ↥(Y ⊓ Submodule.pi Set.univ (fun _ => U)) =
        ∑ u, finrank K ↥(graphFamily ψ A u ⊓ U) := by
    intro U
    have hU : (Submodule.pi Set.univ (fun _ : F => U)).map e.toLinearMap =
        Submodule.pi Set.univ (fun _ : F => U) := by
      refine map_equiv_eq_of_le e ?_
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.mem_pi.2 fun σ _ => ?_
      rw [LinearEquiv.coe_coe, he, matrixAction_apply]
      exact Submodule.sum_mem _ fun u _ =>
        Submodule.smul_mem _ _ ((Submodule.mem_pi.1 hx) u (Set.mem_univ u))
    rw [← hU, ← Submodule.map_inf _ e.injective, LinearEquiv.finrank_map_eq, pi_inf_pi,
      finrank_pi_univ]
  have key := sum_finrank_orbit_le_pairing (G := Multiplicative F) (mulShiftChar ψ)
    (mulShiftChar_injective hψ) (Set.range fun t : F => Equiv.addRight t)
    (fun x y => ⟨Equiv.addRight (y - x), ⟨_, rfl⟩, by simp⟩) rfl (graphFamily ψ A) Y H hYS hY hP
  have hH : ∀ g, H.map (characterRepresentation (V := (Fin b → K) × (Fin b → K))
      (mulShiftChar ψ) g) ≤ H :=
    fun g => pi_invariant _ _ g
  have hlhs := sum_finrank_map_inf_invariant (characterRepresentation
    (V := (Fin b → K) × (Fin b → K)) (mulShiftChar ψ)) Y H hH
  have hpi : ∀ X Z : F → Submodule K ((Fin b → K) × (Fin b → K)),
      finrank K ↥(Submodule.pi Set.univ X ⊓ Submodule.pi Set.univ Z) =
        ∑ σ, finrank K ↥(X σ ⊓ Z σ) := fun X Z => by
    rw [pi_inf_pi, finrank_pi_univ]
  have hrhs : ∑ j ∈ Finset.range (finrank K ((Fin b → K) × (Fin b → K))), s (j + 1) *
      ((finrank K ↥(H ⊓ Submodule.pi Set.univ (fun _ => P (j + 1))) : ℝ) -
        finrank K ↥(H ⊓ Submodule.pi Set.univ (fun _ => P j))) =
      ∑ σ, chainPairing P s (shiftedGraph ψ c B l (σ * l)) := by
    simp only [H, hpi, chainPairing]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hlhs' : (∑ g, (finrank K ↥(Y.map (characterRepresentation (mulShiftChar ψ) g) ⊓ H) :
      ℝ)) = Fintype.card F * finrank K ↥(Y ⊓ H) := by
    rw [← Fintype.card_multiplicative F]
    exact_mod_cast hlhs
  rw [hlhs', hrhs, Fintype.card_multiplicative] at key
  have hpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hYH : (finrank K ↥(Y ⊓ H) : ℝ) ≤ ∑ σ, chainPairing P s (shiftedGraph ψ c B l (σ * l)) :=
    le_of_mul_le_mul_left key hpos
  have hre : ∑ σ, chainPairing P s (shiftedGraph ψ c B l (σ * l)) =
      ∑ σ, chainPairing P s (shiftedGraph ψ c B l σ) :=
    Equiv.sum_comp (Equiv.mulRight₀ l hl) (fun σ => chainPairing P s (shiftedGraph ψ c B l σ))
  have h3 : (finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l)) : ℝ) ≤ finrank K ↥(Y ⊓ H) := by
    exact_mod_cast step3
  linarith

theorem sum_chainPairing_le {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {τ : Type*} [Fintype τ] {P : ℕ → Submodule K V} {s : ℕ → ℝ} (hP : IsFiltration P s)
    (X : τ → Submodule K V) (θ : ℝ)
    (h : ∀ W : Submodule K V, ∑ t, (finrank K ↥(X t ⊓ W) : ℝ) ≤ θ * finrank K W) :
    ∑ t, chainPairing P s (X t) ≤ θ * chainPairing P s ⊤ := by
  have e : ∀ Q : Submodule K V, finrank K ↥((⊤ : Submodule K V) ⊓ Q) = finrank K Q :=
    fun Q => by rw [top_inf_eq]
  simp only [hP.pairing_eq, e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hw : 0 ≤ s (j + 1) - s (j + 2) := sub_nonneg.2 (hP.anti j)
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (h (P (j + 1))) hw
  linarith

omit [DecidableEq F] in
theorem finrank_graphFamily (ψ : AddChar F K) (A : F → Matrix (Fin b) (Fin b) K) (u : F) :
    finrank K ↥(graphFamily ψ A u) = b := by
  rw [graphFamily, finrank_range_prod, Module.finrank_fin_fun]

omit [DecidableEq F] in
theorem finrank_ker_zero (ψ : AddChar F K) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (ρ σ : F) :
    finrank K ↥(LinearMap.ker (1 + characterSum ψ A ρ + characterSum ψ B σ).mulVecLin) =
      finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ) := by
  have e : (characterSum ψ A ρ).mulVecLin -
      -(centralCharacter ψ c 0 + characterSum ψ B σ).mulVecLin =
      (1 + characterSum ψ A ρ + characterSum ψ B σ).mulVecLin := by
    rw [centralCharacter_zero, sub_neg_eq_add]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.add_apply, Matrix.mulVecLin_apply, Matrix.add_mulVec]
    abel
  rw [graphFamily, shiftedGraph, finrank_range_prod_inf, e]

theorem diagonalShift_rank (ψ : AddChar F K) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0)
    (c : Fin b → F) (hc : ∀ i, c i ≠ 0) (A B : F → Matrix (Fin b) (Fin b) K) :
    Fintype.card F ^ 3 * b ≤ 2 * (convolutionMatrix (heisenbergSum c A B)).rank := by
  classical
  obtain ⟨P, s, hP⟩ := exists_harderNarasimhanFiltration (familyDegree (graphFamily ψ A))
    (familyDegree_range_finite _) (fun X Y h => familyDegree_mono _ h)
  have hrank := rank_convolutionMatrix_eq ψ hψ hq c A B
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq0' : (Fintype.card F : ℝ) ≠ 0 := hq0.ne'
  have hk : ∀ ρ σ, ((1 + characterSum ψ A ρ + characterSum ψ B σ).rank : ℝ) =
      b - finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ) := fun ρ σ => by
    have := rank_add_finrank_ker (1 + characterSum ψ A ρ + characterSum ψ B σ)
    rw [finrank_ker_zero ψ c A B ρ σ] at this
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  have hz : ∀ l, (finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) : ℝ) =
      Fintype.card F * b - finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l)) := fun l => by
    have := LinearMap.finrank_range_add_finrank_ker (fiberOperator ψ c A B l)
    rw [Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  have hzero : ∀ σ, (∑ ρ, (finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ) : ℝ)) ≤
      Fintype.card F * chainPairing P s (shiftedGraph ψ c B 0 σ) := fun σ => by
    have h := hP.familyDegree_le (shiftedGraph ψ c B 0 σ)
    simp only [familyDegree] at h
    rw [div_le_iff₀ hq0] at h
    linarith
  have hfib : ∀ l ∈ Finset.univ.erase (0 : F),
      (finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l)) : ℝ) ≤
        ∑ σ, chainPairing P s (shiftedGraph ψ c B l σ) := fun l hl =>
    finrank_ker_fiberOperator_le ψ hψ hq c A B hP l (Finset.ne_of_mem_erase hl)
  have htop : chainPairing P s ⊤ = b := by
    have e : ∀ u, finrank K ↥(graphFamily ψ A u ⊓ ⊤) = b := fun u => by
      rw [inf_top_eq, finrank_graphFamily]
    rw [hP.pairing_top, familyDegree]
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hq0']
  have htot : ∑ l, ∑ σ, chainPairing P s (shiftedGraph ψ c B l σ) ≤
      Fintype.card F * Fintype.card F * b / 2 := by
    rw [Finset.sum_comm]
    have h2 : ∀ σ, ∑ l, chainPairing P s (shiftedGraph ψ c B l σ) ≤
        Fintype.card F / 2 * chainPairing P s ⊤ := fun σ =>
      sum_chainPairing_le hP.toIsFiltration (fun l => shiftedGraph ψ c B l σ)
        ((Fintype.card F : ℝ) / 2) fun W => by
          rw [div_mul_eq_mul_div, le_div_iff₀ two_pos]
          exact (mul_comm _ _).trans_le
            (two_mul_sum_finrank_inf_le ψ hψ hq hc (characterSum ψ B σ) W)
    calc ∑ σ, ∑ l, chainPairing P s (shiftedGraph ψ c B l σ) ≤
          ∑ _σ : F, (Fintype.card F : ℝ) / 2 * b :=
          Finset.sum_le_sum fun σ _ => by rw [← htop]; exact h2 σ
      _ = Fintype.card F * Fintype.card F * b / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsplit : ∑ l, ∑ σ, chainPairing P s (shiftedGraph ψ c B l σ) =
      ∑ σ, chainPairing P s (shiftedGraph ψ c B 0 σ) +
        ∑ l ∈ Finset.univ.erase 0, ∑ σ, chainPairing P s (shiftedGraph ψ c B l σ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  have hR : ((convolutionMatrix (heisenbergSum c A B)).rank : ℝ) =
      ∑ ρ, ∑ σ, ((b : ℝ) - finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ)) +
        Fintype.card F * ∑ l ∈ Finset.univ.erase 0, ((Fintype.card F : ℝ) * b -
          finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l))) := by
    rw [hrank]
    push_cast
    simp only [hk, hz]
  have hA : ∑ ρ, ∑ σ, ((b : ℝ) - finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ)) =
      Fintype.card F * Fintype.card F * b -
        ∑ σ, ∑ ρ, (finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ) : ℝ) := by
    have hc' : ∑ σ, ∑ ρ, (finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ) : ℝ) =
        ∑ ρ, ∑ σ, (finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ) : ℝ) :=
      Finset.sum_comm
    rw [hc']
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hB : ∑ l ∈ Finset.univ.erase (0 : F), ((Fintype.card F : ℝ) * b -
      finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l))) =
      (Fintype.card F - 1) * (Fintype.card F * b) -
        ∑ l ∈ Finset.univ.erase 0, (finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l)) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hK0 : ∑ σ, ∑ ρ, (finrank K ↥(graphFamily ψ A ρ ⊓ shiftedGraph ψ c B 0 σ) : ℝ) ≤
      Fintype.card F * ∑ σ, chainPairing P s (shiftedGraph ψ c B 0 σ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ => hzero σ
  have hZ : (Fintype.card F : ℝ) * ∑ l ∈ Finset.univ.erase (0 : F),
      (finrank K ↥(LinearMap.ker (fiberOperator ψ c A B l)) : ℝ) ≤
      Fintype.card F * ∑ l ∈ Finset.univ.erase 0, ∑ σ, chainPairing P s (shiftedGraph ψ c B l σ) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfib) hq0.le
  have hT := mul_le_mul_of_nonneg_left htot hq0.le
  rw [hsplit] at hT
  have hfinal : ((Fintype.card F ^ 3 * b : ℕ) : ℝ) ≤
      ((2 * (convolutionMatrix (heisenbergSum c A B)).rank : ℕ) : ℝ) := by
    push_cast
    rw [hR, hA, hB]
    nlinarith
  exact_mod_cast hfinal

theorem heisenbergDiagonalShift : Statements.HeisenbergDiagonalShift := by
  intro F _ _ _ b c A B hc
  obtain ⟨ψ, hψ1⟩ := (AddChar.exists_apply_ne_zero (a := (1 : F))).2 one_ne_zero
  have hψ : ψ ≠ 1 := fun h => hψ1 (by rw [h, one_apply])
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact diagonalShift_rank ψ hψ hq c hc A B

end B0120
