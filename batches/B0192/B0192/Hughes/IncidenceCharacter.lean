module

public import B0192.Hughes.IncidenceComparison

@[expose] public section

namespace B0192

open SkewLaurentSeries MulAction Matrix
open LinearMap (range ker)

variable {G U D V : Type*} [Group G] [Group U] [DivisionRing D] [MulAction G V]
  {deg : U →* G} {φ : U →* Dˣ} {H J : Subgroup G} {ψ : J →* Multiplicative ℤ}
  {x v : V} {s : U} {a : D} {b : CentralLaurentSeries D}

theorem IncidenceTwist.of_restriction (hj : H ≤ J)
    (ht : IncidenceTwist deg φ (ψ.comp (Subgroup.inclusion hj)) x v s a b) :
    IncidenceTwist deg φ ψ x v s a b := by
  induction ht with
  | zero => exact .zero
  | add _ _ h h' => exact .add h h'
  | unit h hh hx =>
    have he : twistedUnit deg φ (ψ.comp (Subgroup.inclusion hj)) h = twistedUnit deg φ ψ h := by
      rw [twistedUnit, twistedUnit, characterExponent_eq _ hh, characterExponent_eq _ (hj hh)]
      rfl
    rw [he]
    exact .unit h (hj hh) hx

theorem IncidenceTwist.constant (ht : IncidenceTwist deg φ ψ x v s a b)
    (hj : ∀ y ∈ J, characterExponent ψ y = 0) : b = C 1 a := by
  induction ht with
  | zero => exact (map_zero _).symm
  | add _ _ h h' => rw [map_add, h, h']
  | unit h hh _ =>
    rw [twistedUnit, hj _ hh, map_mul, C_apply, C_apply]

variable {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ i, Fintype (ι i)] {μ : Type*} [Fintype μ]

def HasIncidenceRankFormula (deg : U →* G) (φ : U →* Dˣ) (E : I → Subgroup G)
    (A Q : Matrix μ (Σ i, ι i) D) : Prop :=
  ∀ (X : Matrix (Σ i, ι i) (Σ i, ι i) D) (n : I → ℕ)
    (W : ∀ i, Matrix (ι i) (Fin (n i)) (unitClosure deg φ (E i)))
    (Z : ∀ i, Matrix (Fin (n i)) (Σ i, ι i) D),
    A * X = 0 → range (mulVecRight X) = ker (mulVecRight A) →
    (∀ i, X.submatrix (Sigma.mk i) id = (W i).map (unitClosure deg φ (E i)).subtype * Z i) →
    (∀ i, IndependentRowsOver (unitClosure deg φ (E i)).subtype (Z i)) →
    let Y := blockDiagonal' (fun j => (W j).map (unitClosure deg φ (E j)).subtype)
    ∀ L : Matrix μ μ D, L * (A * Y) = 0 → L * (Q * Y) = 0

theorem exists_incidence_character {ε : U} (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hd : Function.Surjective deg) (hi : IsLocallyIndicable G) (hn : H ≠ ⊥) (hf : H.FG)
    (hc : ∀ (v : V) (P : Subgroup G), P ≤ stabilizer G v →
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    {E : I → Subgroup G} {v w : I → V} (hv : ∀ i, E i ≤ stabilizer G (v i))
    (hw : ∀ i, E i ≤ stabilizer G (w i)) (s : ∀ i, ι i → U) (x : μ → V)
    (P Q : Matrix μ (Σ i, ι i) D)
    (P' Q' : (H →* Multiplicative ℤ) → Matrix μ (Σ i, ι i) (CentralLaurentSeries D))
    (hp : ∀ χ a i j, IncidenceTwist deg φ χ (x a) (v i) (s i j)
      (P a ⟨i, j⟩) (P' χ a ⟨i, j⟩))
    (hq : ∀ χ a i j, IncidenceTwist deg φ χ (x a) (w i) (s i j)
      (Q a ⟨i, j⟩) (Q' χ a ⟨i, j⟩))
    (hsep : HasIncidenceRankFormula deg φ E (P + Q) Q) :
    ∃ χ : H →* Multiplicative ℤ, (∃ y, χ y ≠ 1) ∧
      columnRank (P' χ + Q' χ) ≤ columnRank (P + Q) := by
  obtain ⟨X, n, W, Z, r, J, ψ, B, _, hj, _, hx, hk, hW, hz, _, _, ht, hr⟩ :=
    exists_kernel_twist hε hφε hd hi hn hf hc E (fun i => ⟨v i, hv i⟩) s (P + Q)
  let χ := ψ.comp (Subgroup.inclusion hj)
  have h₀ (h : ∀ y ∈ H, characterExponent ψ y = 0) :
      P' χ + Q' χ = (P + Q).map (C 1) := by
    have hh (y : G) (hy : y ∈ H) : characterExponent χ y = 0 := by
      rw [← h y hy, characterExponent_eq _ hy, characterExponent_eq _ (hj hy)]
      rfl
    ext a ⟨i, j⟩ : 1
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.add_apply, map_add,
      (hp χ a i j).constant hh, (hq χ a i j).constant hh]
  let Y := blockDiagonal' (fun i => (W i).map (unitClosure deg φ (E i)).subtype)
  have he := columnRank_eq_of_incidence_twists hd hc
    (fun a i j => (hp χ a i j).of_restriction hj)
    (fun a i j => (hq χ a i j).of_restriction hj) ht hv hw
  have hl : columnRank ((P' χ + Q' χ) * blockDiagonal' B) ≤ columnRank ((P + Q) * Y) := by
    rw [Matrix.add_mul, Matrix.add_mul]
    refine (columnRank_add_le_fromCols _ _).trans (he.ge.trans ?_)
    apply columnRank_fromCols_le_of_annihilator
    intro L h
    apply hsep X n W Z hx hk hW hz L
    rw [Matrix.add_mul]
    exact h
  obtain ⟨⟨y, hy, hne⟩, hle⟩ := hr _ h₀ hl
  refine ⟨χ, ⟨⟨y, hy⟩, fun h => hne ?_⟩, hle⟩
  rw [characterExponent_eq _ (hj hy)]
  exact congrArg Multiplicative.toAdd h

end B0192
