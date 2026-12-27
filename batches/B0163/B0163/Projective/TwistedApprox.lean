module

public import B0163.Projective.Clifford
public import B0163.Projective.TwistedConjugation
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace B0163

open Matrix Statements

theorem isAdmissible_of_fintype_eq {H : Type*} [Group H] (i₁ i₂ : Fintype H)
    (β : NormalisedCocycle H) (C : ℝ) (h : @IsAdmissible H _ i₁ β C) :
    @IsAdmissible H _ i₂ β C := by
  cases Subsingleton.elim i₁ i₂
  exact h

variable {G : Type*} [Group G]

def IsIsotropic (N : Subgroup G) (α : NormalisedCocycle G) : Prop :=
  ∀ n ∈ N, ∀ m ∈ N, n * m = m * n ∧ α.α n m = α.α m n

def FixesProjectiveCharacter (N S : Subgroup G) (α : NormalisedCocycle G) : Prop :=
  ∃ χ : G → ℂˣ, (∀ n ∈ N, ∀ m ∈ N, χ n * χ m = α.α n m * χ (n * m)) ∧
    ∀ g ∈ S, ∀ n ∈ N, conjugateScalar α g n * χ (g * n * g⁻¹) = χ n

theorem rank_conj_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : Matrix ι κ ℂ) (P' : Matrix κ ι ℂ) (h₁ : P * P' = 1) (_h₂ : P' * P = 1)
    (Y : Matrix ι ι ℂ) : (P' * Y * P).rank = Y.rank := by
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) ?_
  have e : Y = P * (P' * Y * P) * P' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul, Matrix.mul_assoc, h₁,
      Matrix.mul_one]
  conv_lhs => rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_mul_right_eq {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq κ]
    (P : Matrix ι κ ℂ) (P' : Matrix κ ι ℂ) (h₂ : P' * P = 1) (Y : Matrix ρ κ ℂ) :
    (Y * P').rank = Y.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
  have e : Y = Y * P' * P := by rw [Matrix.mul_assoc, h₂, Matrix.mul_one]
  conv_lhs => rw [e]
  exact Matrix.rank_mul_le_left _ _

theorem card_eq_of_mul_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : Matrix ι κ ℂ) (P' : Matrix κ ι ℂ) (h₁ : P * P' = 1) (h₂ : P' * P = 1) :
    Fintype.card ι = Fintype.card κ := by
  have a1 : Fintype.card ι ≤ Fintype.card κ := by
    have := Matrix.rank_one (n := ι) (R := ℂ)
    rw [← h₁] at this
    rw [← this]
    exact (Matrix.rank_mul_le_left _ _).trans P.rank_le_card_width
  have a2 : Fintype.card κ ≤ Fintype.card ι := by
    have := Matrix.rank_one (n := κ) (R := ℂ)
    rw [← h₂] at this
    rw [← this]
    exact (Matrix.rank_mul_le_left _ _).trans P'.rank_le_card_width
  omega

theorem le_one_of_commute {k : ℕ} {d : Fin k → ℕ}
    (h : ∀ a b : BlockAlgebra d, a * b = b * a) (i : Fin k) : d i ≤ 1 := by
  by_contra hi
  push Not at hi
  let p : Fin (d i) := ⟨0, by omega⟩
  let q : Fin (d i) := ⟨1, hi⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have e := h (matrixUnit i p q) (matrixUnit i q p)
  rw [matrixUnit_mul_self, matrixUnit_mul_self, ite_eq_left rfl, ite_eq_left rfl] at e
  have e2 := congrFun (congrFun (congrFun e i) p) p
  simp only [matrixUnit, Pi.single_eq_same, Matrix.single_apply, and_self, ite_true] at e2
  rw [ite_eq_right (fun h' => hpq h'.symm)] at e2
  exact one_ne_zero e2

theorem algHom_eq_self_of_subsingleton {D : ℕ} (hD : Subsingleton (Fin D)) (i₀ : Fin D)
    (f : Matrix (Fin D) (Fin D) ℂ →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ) (M : Matrix (Fin D) (Fin D) ℂ) :
    f M = M := by
  have e : M = M i₀ i₀ • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    ext a b
    rw [Subsingleton.elim a i₀, Subsingleton.elim b i₀]
    simp
  rw [e, map_smul, map_one]

theorem mul_apply_of_subsingleton {D : ℕ} (hD : Subsingleton (Fin D)) (i₀ : Fin D)
    (X Y : Matrix (Fin D) (Fin D) ℂ) : (X * Y) i₀ i₀ = X i₀ i₀ * Y i₀ i₀ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
  · intro b _ hb
    exact absurd (Subsingleton.elim b i₀) hb
  · simp

variable {N : Subgroup G} {α : NormalisedCocycle G} {k : ℕ} {d : Fin k → ℕ}

theorem BlockAction.fixesProjectiveCharacter (A : BlockAction N α d)
    (h : ∀ a b : BlockAlgebra d, a * b = b * a) (B : Fin k) :
    FixesProjectiveCharacter N (A.stabiliser B) α := by
  classical
  have hd : d B = 1 := le_antisymm (le_one_of_commute h B) (A.pos B)
  have hs : Subsingleton (Fin (d B)) := by
    rw [hd]
    infer_instance
  let i₀ : Fin (d B) := ⟨0, A.pos B⟩
  have hR : ∀ g : G, ((A.R g : BlockAlgebra d) B) i₀ i₀ ≠ 0 := by
    intro g h0
    have e := congrFun (A.R g).mul_inv B
    rw [Pi.mul_apply] at e
    have e2 := congrArg (fun M => M i₀ i₀) e
    simp only [mul_apply_of_subsingleton hs i₀, h0, zero_mul, Pi.one_apply,
      Matrix.one_apply_eq] at e2
    exact zero_ne_one e2
  let χ : G → ℂˣ := fun g => Units.mk0 _ (hR g)
  have hχ : ∀ g, ((χ g : ℂˣ) : ℂ) = ((A.R g : BlockAlgebra d) B) i₀ i₀ := fun g => rfl
  refine ⟨χ, fun n hn m hm => ?_, fun g hg n hn => ?_⟩
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, hχ, hχ, hχ, ← mul_apply_of_subsingleton hs i₀,
      ← Pi.mul_apply, A.R_mul n hn m hm, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  · apply Units.ext
    have e1 := A.ψ_R g n hn
    have e2 := A.ψ_apply_eq hg (A.R n : BlockAlgebra d)
    rw [← A.blockHom_apply hg, algHom_eq_self_of_subsingleton hs i₀, e1] at e2
    have e3 := congrArg (fun M => M i₀ i₀) e2
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] at e3
    rw [Units.val_mul, hχ, hχ, e3]

variable [Fintype G] [DecidableEq G] [N.Normal] [Fintype N] [DecidableEq N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (v : G → GL ι ℂ)
  (hv : ∀ n ∈ N, ∀ m ∈ N, (v n : Matrix ι ι ℂ) * v m =
    ((α.α n m : ℂˣ) : ℂ) • (v (n * m) : Matrix ι ι ℂ))
  (u : G → Matrix ι ι ℂ)
  (hua : ∀ g, ∀ n ∈ N, u g * v n = ((α.α g n : ℂˣ) : ℂ) • u (g * n))
  (hub : ∀ g, ∀ n ∈ N, u g * v n =
    ((conjugateScalar α g n : ℂˣ) : ℂ) • ((v (g * n * g⁻¹) : Matrix ι ι ℂ) * u g))

include hv hua hub in
omit [DecidableEq G] in
theorem exists_twisted_approx (C : ℝ) (hC : 1 ≤ C)
    (hH : ∀ S : Subgroup G, N ≤ S → (IsIsotropic N α → FixesProjectiveCharacter N S α) →
      ∀ (_ : Fintype (imageSubgroup N S)) (β : NormalisedCocycle (imageSubgroup N S)),
        IsAdmissible (imageSubgroup N S) β C) :
    ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (U : G → Matrix Z Z ℂ)
      (J : Matrix Z ι ℂ),
      U 1 = 1 ∧ (∀ g l, U g * U l = ((α.α g l : ℂˣ) : ℂ) • U (g * l)) ∧
      (Fintype.card G : ℝ) * nullityAddCorank' J + ∑ g, ((U g * J - J * u g).rank : ℝ) ≤
        7 * C * (∑ g, (nullityAddCorank' (u g) : ℝ) +
          (∑ g, ∑ l, ((u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)).rank : ℝ)) /
            Fintype.card G) := by
  classical
  have hv1 : (v 1 : Matrix ι ι ℂ) = 1 := by
    have h := hv 1 N.one_mem 1 N.one_mem
    rw [α.one_left, Units.val_one, one_smul, mul_one] at h
    calc (v 1 : Matrix ι ι ℂ) = (((v 1)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) *
          ((v 1 : Matrix ι ι ℂ) * v 1) := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = 1 := by rw [h, Units.inv_mul]
  let σ : N → Matrix ι ι ℂ := fun n => v n
  have hσ : ∀ n m : N, σ n * σ m = (((α.restrict N).α n m : ℂˣ) : ℂ) • σ (n * m) :=
    fun n m => hv n n.2 m m.2
  have hσ1 : σ 1 = 1 := hv1
  obtain ⟨k, d, hd, ⟨W⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed
    (F := ℂ) (R := twistedAlgebra (α.restrict N))
  let T := twistedHom (α.restrict N) σ hσ hσ1
  let φ : BlockAlgebra d →ₐ[ℂ] Matrix ι ι ℂ := T.comp W.symm.toAlgHom
  have hφ : ∀ a, φ (W a) = T a := fun a => by
    change T (W.symm (W a)) = T a
    rw [AlgEquiv.symm_apply_apply]
  obtain ⟨m, P, P', hPP', hP'P, hφP⟩ := exists_standardForm φ
  have hstd : ∀ b, standardAction m b = P' * φ b * P := fun b => by
    rw [Matrix.mul_assoc, hφP, ← Matrix.mul_assoc, hP'P, Matrix.one_mul]
  let unitOf : N → (BlockAlgebra d)ˣ := fun n =>
    ⟨W (regularElement _ n), W (regularInverse _ n),
      by rw [← map_mul, mul_regularInverse, map_one],
      by rw [← map_mul, regularInverse_mul, map_one]⟩
  let R : G → (BlockAlgebra d)ˣ := fun g => if h : g ∈ N then unitOf ⟨g, h⟩ else 1
  have hRN : ∀ n (hn : n ∈ N), (R n : BlockAlgebra d) = W (regularElement _ ⟨n, hn⟩) :=
    fun n hn => by simp only [R, dite_eq_left hn]; rfl
  have hRinv : ∀ n (hn : n ∈ N),
      (((R n)⁻¹ : (BlockAlgebra d)ˣ) : BlockAlgebra d) = W (regularInverse _ ⟨n, hn⟩) :=
    fun n hn => by simp only [R, dite_eq_left hn]; rfl
  let A : BlockAction N α d :=
    { pos := fun i => Nat.pos_of_ne_zero (hd i).out
      ψ := fun g => W.symm.trans ((twistedConjugationEquiv α g).trans W)
      ψ_mul := fun g l b => by
        simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
          twistedConjugationEquiv_apply, twistedConjugation_mul, AlgHom.comp_apply]
      R := R
      R_mul := fun n hn n' hn' => by
        rw [hRN n hn, hRN n' hn', hRN _ (N.mul_mem hn hn'), ← map_mul, regularElement_mul,
          map_smul]
        rfl
      ψ_inner := fun n hn b => by
        simp only [AlgEquiv.trans_apply, twistedConjugationEquiv_apply]
        rw [show (n : G) = ((⟨n, hn⟩ : N) : G) from rfl, twistedConjugation_of_mem, map_mul,
          map_mul, AlgEquiv.apply_symm_apply, hRN n hn, hRinv n hn]
      ψ_R := fun g n hn => by
        simp only [AlgEquiv.trans_apply, twistedConjugationEquiv_apply]
        rw [hRN n hn, AlgEquiv.symm_apply_apply, twistedConjugation_regularElement, map_smul,
          hRN _ (‹N.Normal›.conj_mem n hn g)]
        rfl }
  have hψ : ∀ g a, A.ψ g (W a) = W (twistedConjugation α g a) := fun g a => by
    change W (twistedConjugation α g (W.symm (W a))) = _
    rw [AlgEquiv.symm_apply_apply]
  have key : ∀ g (a : twistedAlgebra (α.restrict N)),
      u g * T a = T (twistedConjugation α g a) * u g := by
    intro g
    have h := twistedAlgebra_linearMap_ext α ((LinearMap.mulLeft ℂ (u g)).comp T.toLinearMap)
      ((LinearMap.mulRight ℂ (u g)).comp (T.toLinearMap.comp
        (twistedConjugation α g).toLinearMap)) (fun n => by
          change u g * T (regularElement _ n) =
            T (twistedConjugation α g (regularElement _ n)) * u g
          rw [twistedConjugation_regularElement, map_smul, twistedHom_regularElement,
            twistedHom_regularElement, Matrix.smul_mul]
          exact hub g n n.2)
    intro a
    exact LinearMap.congr_fun h a
  let u' : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ := fun g => P' * u g * P
  have hu1 : ∀ g b, u' g * standardAction m b = standardAction m (A.ψ g b) * u' g := by
    intro g b
    obtain ⟨a, rfl⟩ : ∃ a, W a = b := ⟨W.symm b, W.apply_symm_apply b⟩
    rw [hstd, hstd, hψ, hφ, hφ]
    calc u' g * (P' * T a * P) = P' * (u g * T a) * P := by
          simp only [u', Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P, hPP', Matrix.one_mul]
      _ = P' * (T (twistedConjugation α g a) * u g) * P := by rw [key]
      _ = P' * T (twistedConjugation α g a) * P * u' g := by
          simp only [u', Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P, hPP', Matrix.one_mul]
  have hu2 : ∀ g, ∀ n ∈ N, u' g * standardAction m (A.R n) =
      ((α.α g n : ℂˣ) : ℂ) • u' (g * n) := by
    intro g n hn
    have e : φ (A.R n : BlockAlgebra d) = v n := by
      change φ (R n : BlockAlgebra d) = v n
      rw [hRN n hn, hφ]
      exact twistedHom_regularElement _ _ _ _ _
    rw [hstd, e]
    calc u' g * (P' * (v n : Matrix ι ι ℂ) * P) = P' * (u g * (v n : Matrix ι ι ℂ)) * P := by
          simp only [u', Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P, hPP', Matrix.one_mul]
      _ = _ := by rw [hua g n hn, Matrix.mul_smul, Matrix.smul_mul]
  have hfix : ∀ B, IsIsotropic N α → FixesProjectiveCharacter N (A.stabiliser B) α :=
    fun B hiso => A.fixesProjectiveCharacter (fun a b => by
      have h := twistedAlgebra_mul_comm α (fun n m : N =>
        ⟨Subtype.ext (hiso n n.2 m m.2).1, (hiso n n.2 m m.2).2⟩) (W.symm a) (W.symm b)
      have h2 := congrArg W h
      rwa [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at h2) B
  obtain ⟨Z, iZ, dZ, U, J, hU1, hUm, hcost⟩ := exists_block_approx A u' hu1 hu2 C hC
    (fun B β => hH _ (A.le_stabiliser B) (hfix B) _ β)
  refine ⟨Z, iZ, dZ, U, J * P', hU1, hUm, ?_⟩
  have hcard := card_eq_of_mul_eq_one P P' hPP' hP'P
  have hu : ∀ g, u g = P * u' g * P' := fun g => by
    simp only [u', ← Matrix.mul_assoc, hPP', Matrix.one_mul]
    rw [Matrix.mul_assoc, hPP', Matrix.mul_one]
  have h1 : nullityAddCorank' (J * P') = nullityAddCorank' J := by
    unfold nullityAddCorank'
    rw [rank_mul_right_eq P P' hP'P J, hcard]
  have h2 : ∀ g, (U g * (J * P') - J * P' * u g).rank = (U g * J - J * u' g).rank := by
    intro g
    have e : U g * (J * P') - J * P' * u g = (U g * J - J * u' g) * P' := by
      rw [hu g, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P' P, hP'P, Matrix.one_mul]
    rw [e, rank_mul_right_eq P P' hP'P]
  have h3 : ∀ g, nullityAddCorank' (u g) = nullityAddCorank' (u' g) := by
    intro g
    unfold nullityAddCorank'
    rw [show (u' g).rank = (u g).rank from rank_conj_eq P P' hPP' hP'P (u g), hcard]
  have h4 : ∀ g l, (u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)).rank =
      (u' g * u' l - ((α.α g l : ℂˣ) : ℂ) • u' (g * l)).rank := by
    intro g l
    have e : u' g * u' l - ((α.α g l : ℂˣ) : ℂ) • u' (g * l) =
        P' * (u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)) * P := by
      simp only [u', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P', hPP', Matrix.one_mul]
    rw [e, rank_conj_eq P P' hPP' hP'P]
  simp only [h1, h2, h3, h4]
  exact hcost

end B0163
