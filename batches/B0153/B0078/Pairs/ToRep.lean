module

public import B0078.Pairs.Basic
public import B0078.OrbitClosure.Family

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

namespace LagrangeIdem

variable {𝒜 ℬ : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [Algebra ℂ ℬ]

def E (x : 𝒜) : Fin 4 → 𝒜 :=
  ![(-(1 / 6) : ℂ) • ((x - 1) * (x - 2) * (x - 3)), ((1 / 2) : ℂ) • (x * (x - 2) * (x - 3)),
    (-(1 / 2) : ℂ) • (x * (x - 1) * (x - 3)), ((1 / 6) : ℂ) • (x * (x - 1) * (x - 2))]

def P (x₁ x₂ : 𝒜) : Fin 3 → 𝒜 :=
  ![E x₁ 3 * x₂ * E x₁ 0, E x₁ 3 * x₂ * E x₁ 1 * x₂ * E x₁ 0,
    E x₁ 3 * x₂ * E x₁ 2 * x₂ * E x₁ 1 * x₂ * E x₁ 0]

lemma E_map (φ : 𝒜 →ₐ[ℂ] ℬ) (x : 𝒜) (j : Fin 4) : φ (E x j) = E (φ x) j := by
  fin_cases j <;> simp [E, map_mul, map_sub, map_smul, map_one, map_ofNat]

lemma P_map (φ : 𝒜 →ₐ[ℂ] ℬ) (x₁ x₂ : 𝒜) (j : Fin 3) : φ (P x₁ x₂ j) = P (φ x₁) (φ x₂) j := by
  fin_cases j <;> simp [P, map_mul, E_map]

end LagrangeIdem

namespace Pair

variable {n m : ℕ}

def toRep {S : Type*} [CommRing S] [Algebra ℂ S] (X : Pair S n) : Rep S n n :=
  LagrangeIdem.P (X 0) (X 1)

lemma toRep_map {S T : Type*} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (X : Pair S n) : (toRep X).map f.toRingHom = toRep (X.map f.toRingHom) := by
  funext j
  exact LagrangeIdem.P_map (𝒜 := Matrix (Fin n) (Fin n) S) (ℬ := Matrix (Fin n) (Fin n) T)
    f.mapMatrix (X 0) (X 1) j

def conjAlg (g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := (g : Matrix (Fin n) (Fin n) ℂ) * x * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  map_one' := by simp
  map_mul' x y := by
    have h1 : ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ) = 1
        := by
      simp
    simp only [mul_assoc]
    rw [← mul_assoc ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) (g : Matrix (Fin n) (Fin n)
        ℂ),
      h1, one_mul]
  map_zero' := by simp
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    simp

lemma toRep_conj (g : GL (Fin n) ℂ) (X : Pair ℂ n) :
    toRep (conj g X) = Rep.act (g, g) (toRep X) := by
  funext j
  exact (LagrangeIdem.P_map (conjAlg g) (X 0) (X 1) j).symm

def bdAlg {S : Type*} [CommRing S] [Algebra ℂ S] (n m : ℕ) :
    Matrix (Fin n) (Fin n) S × Matrix (Fin m) (Fin m) S →ₐ[ℂ] Matrix (Fin (n + m)) (Fin (n + m)) S
        where
  toFun x := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.1 0 0 x.2)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.reindex_apply]
    rw [show Matrix.fromBlocks (x.1 + y.1) 0 0 (x.2 + y.2) =
      Matrix.fromBlocks x.1 0 0 x.2 + Matrix.fromBlocks y.1 0 0 y.2 by
        simp only [Matrix.fromBlocks_add, add_zero]]
    rfl
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
      Prod.snd_one]
    rw [show Matrix.fromBlocks (c • (1 : Matrix (Fin n) (Fin n) S)) 0 0 (c • (1 : Matrix (Fin m)
        (Fin m) S)) =
      c • Matrix.fromBlocks 1 0 0 1 by simp only [Matrix.fromBlocks_smul, smul_zero],
      Matrix.fromBlocks_one]
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]

lemma toRep_sum {S : Type*} [CommRing S] [Algebra ℂ S] (X : Pair S n) (Y : Pair S m) :
    toRep (sum X Y) = Rep.sum (toRep X) (toRep Y) := by
  funext j
  have h := LagrangeIdem.P_map (bdAlg (S := S) n m) (X 0, Y 0) (X 1, Y 1) j
  have hprod : LagrangeIdem.P (X 0, Y 0) (X 1, Y 1) j = (LagrangeIdem.P (X 0) (X 1) j,
      LagrangeIdem.P (Y 0) (Y 1) j) := by
    have h1 := LagrangeIdem.P_map
      (AlgHom.fst ℂ (Matrix (Fin n) (Fin n) S) (Matrix (Fin m) (Fin m) S)) (X 0, Y 0) (X 1, Y 1) j
    have h2 := LagrangeIdem.P_map
      (AlgHom.snd ℂ (Matrix (Fin n) (Fin n) S) (Matrix (Fin m) (Fin m) S)) (X 0, Y 0) (X 1, Y 1) j
    exact Prod.ext h1 h2
  rw [hprod] at h
  exact h.symm

lemma toRep_copies {S : Type*} [CommRing S] [Algebra ℂ S] (X : Pair S n) :
    (k : ℕ) → toRep (copies k X) = Rep.copies k (toRep X)
  | 0 => by
    funext j
    exact Matrix.ext fun a => a.elim0
  | k + 1 => by
    show toRep (sum (copies k X) X) = Rep.sum (Rep.copies k (toRep X)) (toRep X)
    rw [toRep_sum, toRep_copies X k]

end Pair

end

end B0078
