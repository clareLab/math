module

public import Mathlib.FieldTheory.Finite.Basic
public import B0169.GenericPoint
public import B0169.RankAddition

@[expose] public section

namespace B0169

open MvPolynomial Finset Matrix Module

variable {E : Type*} [Field E] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n] {k : ℕ}

omit [DecidableEq m] [DecidableEq n] in
theorem card_le_finrank_iInf_ker_add {c : ℕ} (L : Fin c → Matrix m n E) (v : ℕ)
    (hL : ∀ i, (L i).rank ≤ v) (s : Finset (Fin c)) :
    Fintype.card m ≤ finrank E ↥(⨅ i ∈ s, LinearMap.ker (L i)ᵀ.mulVecLin) + s.card * v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (⨅ i ∈ (∅ : Finset (Fin c)), LinearMap.ker (L i)ᵀ.mulVecLin) = ⊤ := by
      ext x
      simp
    rw [e, finrank_top, Module.finrank_fintype_fun_eq_card]
    simp
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem ha]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (L a)ᵀ.mulVecLin)
      (⨅ i ∈ s, LinearMap.ker (L i)ᵀ.mulVecLin)
    have h2 := Submodule.finrank_le (LinearMap.ker (L a)ᵀ.mulVecLin ⊔
      ⨅ i ∈ s, LinearMap.ker (L i)ᵀ.mulVecLin)
    have h3 := LinearMap.finrank_range_add_finrank_ker (L a)ᵀ.mulVecLin
    have h4 : finrank E (LinearMap.range (L a)ᵀ.mulVecLin) ≤ v := by
      have := hL a
      rw [← Matrix.rank_transpose] at this
      exact this
    rw [Module.finrank_fintype_fun_eq_card] at h2 h3
    nlinarith

omit [DecidableEq m] [DecidableEq n] in
theorem exists_left_kernel {c : ℕ} (L : Fin c → Matrix m n E) (v : ℕ)
    (hL : ∀ i, (L i).rank ≤ v) :
    ∃ (d : ℕ) (P : Matrix m (Fin d) E), LinearIndependent E P.col ∧
      Fintype.card m ≤ d + c * v ∧ ∀ i, Pᵀ * L i = 0 := by
  classical
  set K := ⨅ i ∈ (univ : Finset (Fin c)), LinearMap.ker (L i)ᵀ.mulVecLin
  have hK := card_le_finrank_iInf_ker_add L v hL univ
  rw [Finset.card_univ, Fintype.card_fin] at hK
  set b := Module.finBasis E K
  refine ⟨finrank E K, Matrix.of fun a j => (b j : m → E) a, ?_, hK, fun i => ?_⟩
  · have h := b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
    have e : (Matrix.of fun a j => (b j : m → E) a).col = K.subtype ∘ b := by
      funext j a
      rfl
    rw [e]
    exact h
  · ext j a
    have hmem : (b j : m → E) ∈ LinearMap.ker (L i)ᵀ.mulVecLin := by
      have := (b j).2
      simp only [K, Submodule.mem_iInf] at this
      exact this i (mem_univ i)
    have h := congrFun (LinearMap.mem_ker.1 hmem) a
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _

omit [DecidableEq m] [DecidableEq n] in
theorem exists_right_kernel {c : ℕ} (L : Fin c → Matrix m n E) (v : ℕ)
    (hL : ∀ i, (L i).rank ≤ v) :
    ∃ (d : ℕ) (P : Matrix n (Fin d) E), LinearIndependent E P.col ∧
      Fintype.card n ≤ d + c * v ∧ ∀ i, L i * P = 0 := by
  obtain ⟨d, P, hP, hc, h⟩ := exists_left_kernel (fun i => (L i)ᵀ) v
    (fun i => by rw [Matrix.rank_transpose]; exact hL i)
  refine ⟨d, P, hP, hc, fun i => ?_⟩
  have := h i
  rw [← Matrix.transpose_mul, Matrix.transpose_eq_zero] at this
  exact this

local notation "u" F => (RatFunc.X : RatFunc F)

theorem add_genericRank_le {E₃ : Type*} [Field E₃] [Algebra E E₃] (D : Fin k → Matrix m n E)
    (a : Fin k → E₃) {d₁ d₂ : ℕ} (P₁ : Matrix m (Fin d₁) E) (P₂ : Matrix n (Fin d₂) E)
    (h₁ : (P₁.map (algebraMap E E₃))ᵀ * specialise D a = 0)
    (h₂ : specialise D a * P₂.map (algebraMap E E₃) = 0) :
    (specialise D a).rank + genericRank (fun l => P₁ᵀ * D l * P₂) ≤ genericRank D := by
  classical
  let F := FractionRing (MvPolynomial (Fin k) E₃)
  let ι : E₃ →+* F := (algebraMap (MvPolynomial (Fin k) E₃) F).comp MvPolynomial.C
  let : Algebra E F := (ι.comp (algebraMap E E₃)).toAlgebra
  let x : Fin k → F := fun l => algebraMap (MvPolynomial (Fin k) E₃) F (X l)
  have hx : Function.Injective (aeval x : MvPolynomial (Fin k) E →ₐ[E] F) := by
    have e : (aeval x : MvPolynomial (Fin k) E →ₐ[E] F).toRingHom =
        (algebraMap (MvPolynomial (Fin k) E₃) F).comp (MvPolynomial.map (algebraMap E E₃)) := by
      apply MvPolynomial.ringHom_ext
      · intro e
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        simp [x]
    have hinj : Function.Injective ((algebraMap (MvPolynomial (Fin k) E₃) F).comp
        (MvPolynomial.map (algebraMap E E₃))) :=
      (IsFractionRing.injective _ F).comp (MvPolynomial.map_injective _ (algebraMap E E₃).injective)
    rw [← e] at hinj
    exact hinj
  have hg'' := genericRank_le_rank_specialise (fun l => P₁ᵀ * D l * P₂) x hx
  rw [specialise_mul_mul] at hg''
  have hι : ∀ e, ι (algebraMap E E₃ e) = algebraMap E F e := fun e => rfl
  have hP₁ : P₁.map (algebraMap E F) = (P₁.map (algebraMap E E₃)).map ι := by
    ext
    rfl
  have hP₂ : P₂.map (algebraMap E F) = (P₂.map (algebraMap E E₃)).map ι := by
    ext
    rfl
  have h₁' : (P₁.map (algebraMap E F))ᵀ * (specialise D a).map ι = 0 := by
    rw [hP₁, ← Matrix.transpose_map, ← Matrix.map_mul, h₁, Matrix.map_zero _ (map_zero ι)]
  have h₂' : (specialise D a).map ι * P₂.map (algebraMap E F) = 0 := by
    rw [hP₂, ← Matrix.map_mul, h₂, Matrix.map_zero _ (map_zero ι)]
  have hadd := add_rank_le_rank_smul_add ((specialise D a).map ι) (specialise D x)
    (P₁.map (algebraMap E F)) (P₂.map (algebraMap E F)) h₁' h₂'
  rw [rank_map_ringHom] at hadd
  let : Algebra E (RatFunc F) := ((algebraMap F (RatFunc F)).comp (algebraMap E F)).toAlgebra
  have hΩ : ∀ e, algebraMap F (RatFunc F) (algebraMap E F e) = algebraMap E (RatFunc F) e :=
    fun e => rfl
  have hΩι : ∀ e, ((algebraMap F (RatFunc F)).comp ι) (algebraMap E E₃ e) =
      algebraMap E (RatFunc F) e := fun e => rfl
  have e3 : (u F) • ((specialise D a).map ι).map (algebraMap F (RatFunc F)) +
      (specialise D x).map (algebraMap F (RatFunc F)) =
      specialise D (fun l => algebraMap F (RatFunc F) (x l) +
        (u F) * ((algebraMap F (RatFunc F)).comp ι) (a l)) := by
    rw [show (fun l => algebraMap F (RatFunc F) (x l) +
        (u F) * ((algebraMap F (RatFunc F)).comp ι) (a l)) =
        (fun l => algebraMap F (RatFunc F) (x l)) +
          (fun l => (u F) * ((algebraMap F (RatFunc F)).comp ι) (a l)) from rfl,
      specialise_add, specialise_mul_left, specialise_map _ hΩ D x, specialise_map _ hΩι D a,
      Matrix.map_map, add_comm]
    rfl
  rw [e3] at hadd
  have hle := rank_specialise_le D (fun l => algebraMap F (RatFunc F) (x l) +
    (u F) * ((algebraMap F (RatFunc F)).comp ι) (a l))
  omega

theorem exists_pencil_reduction [Fintype E] {E₃ : Type*} [Field E₃] [Fintype E₃] [Algebra E E₃]
    (hE₃ : finrank E E₃ = 3) (D : Fin k → Matrix m n E) (v : ℕ)
    (hv : ∀ b : Fin k → E, (specialise D b).rank ≤ v) :
    ∃ (d₁ d₂ : ℕ) (P₁ : Matrix m (Fin d₁) E) (P₂ : Matrix n (Fin d₂) E),
      LinearIndependent E P₁.col ∧ LinearIndependent E P₂.col ∧
      Fintype.card m ≤ d₁ + 3 * v ∧ Fintype.card n ≤ d₂ + 3 * v ∧
      ∀ b : Fin k → E, 4 * (P₁ᵀ * specialise D b * P₂).rank ≤ v := by
  classical
  set q := Fintype.card E
  have hq : 2 ≤ q := Fintype.one_lt_card
  set g := genericRank D
  obtain ⟨b₀, hb₀⟩ := exists_card_mul_sub_rank_specialise_le (E' := E) D
  have hg : g ≤ 2 * v := by
    have h0 := hv b₀
    have h1 : q * (g - v) ≤ g := le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h0 g)) hb₀
    have h2 : 2 * (g - v) ≤ q * (g - v) := Nat.mul_le_mul_right _ hq
    omega
  obtain ⟨a, ha⟩ := exists_card_mul_sub_rank_specialise_le (E' := E₃) D
  have hq3 : Fintype.card E₃ = q ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := E) (V := E₃), hE₃]
  let ω := Module.finBasisOfFinrankEq E E₃ hE₃
  set L : Fin 3 → Matrix m n E := fun c => specialise D (fun l => ω.repr (a l) c) with hL
  have hLsum : specialise D a = ∑ c, ω c • (L c).map (algebraMap E E₃) := by
    ext i j
    simp only [hL, specialise, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sum, map_mul, Finset.mul_sum, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [← ω.sum_repr (a l)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Algebra.smul_def]
    ring
  have hLv : ∀ c, (L c).rank ≤ v := fun c => hv _
  obtain ⟨d₁, P₁, hP₁i, hP₁c, hP₁⟩ := exists_left_kernel L v hLv
  obtain ⟨d₂, P₂, hP₂i, hP₂c, hP₂⟩ := exists_right_kernel L v hLv
  refine ⟨d₁, d₂, P₁, P₂, hP₁i, hP₂i, by simpa using hP₁c, by simpa using hP₂c, fun b => ?_⟩
  have h₁ : (P₁.map (algebraMap E E₃))ᵀ * specialise D a = 0 := by
    rw [hLsum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Matrix.mul_smul, ← Matrix.transpose_map, ← Matrix.map_mul, hP₁ c,
      Matrix.map_zero _ (map_zero _), smul_zero]
  have h₂ : specialise D a * P₂.map (algebraMap E E₃) = 0 := by
    rw [hLsum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Matrix.smul_mul, ← Matrix.map_mul, hP₂ c, Matrix.map_zero _ (map_zero _), smul_zero]
  have hkey := add_genericRank_le D a P₁ P₂ h₁ h₂
  have hb : P₁ᵀ * specialise D b * P₂ = specialise (fun l => P₁ᵀ * D l * P₂) b := by
    rw [specialise_mul_mul]
    congr 2
  rw [hb]
  have h3 := rank_specialise_le (fun l => P₁ᵀ * D l * P₂) b
  have ha' : q ^ 3 * (g - (specialise D a).rank) ≤ g := by
    rw [← hq3]
    exact ha
  have h4 : 8 * (g - (specialise D a).rank) ≤ q ^ 3 * (g - (specialise D a).rank) :=
    Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left hq 3)
  have h5 := h4.trans ha'
  omega

end B0169
