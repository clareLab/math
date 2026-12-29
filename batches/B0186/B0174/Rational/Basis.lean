module

public import B0174.Rational.Hypothesis

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem card_ne_basePoint :
    Fintype.card {x : ProjPlane p // x ≠ basePoint p} = planeDim p := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

def planeIndex (p : ℕ) [Fact p.Prime] :
    Fin (planeDim p) ≃ {x : ProjPlane p // x ≠ basePoint p} :=
  (Fintype.equivFinOfCardEq card_ne_basePoint).symm

theorem sum_planeIndex {M : Type*} [AddCommGroup M] (f : ProjPlane p → M) :
    ∑ k, f (planeIndex p k) = ∑ z, f z - f (basePoint p) := by
  rw [Equiv.sum_comp (planeIndex p) (fun x => f x),
    ← Finset.sum_subtype (Finset.univ.erase (basePoint p)) (by simp) f,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (basePoint p))]
  abel

def ratRep (K : Type*) [Field K] (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    Matrix (Fin (planeDim p)) (Fin (planeDim p)) K :=
  Matrix.of fun k l =>
    (if (planeIndex p k : ProjPlane p) = g • (planeIndex p l : ProjPlane p) then 1 else 0) -
      (if (planeIndex p k : ProjPlane p) = g • basePoint p then 1 else 0)

def ratEmb (p : ℕ) [Fact p.Prime] : Matrix (ProjPlane p) (Fin (planeDim p)) ℂ :=
  Matrix.of fun z l =>
    (if z = (planeIndex p l : ProjPlane p) then 1 else 0) - (if z = basePoint p then 1 else 0)

theorem permMat_mul_ratEmb (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    permMat (Ω := ProjPlane p) g * ratEmb p = ratEmb p * ratRep ℂ g := by
  ext z l
  have hL : (permMat (Ω := ProjPlane p) g * ratEmb p) z l =
      (if z = g • (planeIndex p l : ProjPlane p) then 1 else 0) -
        (if z = g • basePoint p then 1 else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (g⁻¹ • z)]
    · simp only [permMat, ratEmb, Matrix.of_apply, smul_inv_smul, ↓reduceIte, one_mul]
      congr 1
      · exact if_congr ⟨fun h => by rw [← h, smul_inv_smul], fun h => by rw [h, inv_smul_smul]⟩
          rfl rfl
      · exact if_congr ⟨fun h => by rw [← h, smul_inv_smul], fun h => by rw [h, inv_smul_smul]⟩
          rfl rfl
    · intro w _ hw
      have : z ≠ g • w := fun h => hw (by rw [h, inv_smul_smul])
      simp [permMat, this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : (ratEmb p * ratRep ℂ g) z l =
      (if z = g • (planeIndex p l : ProjPlane p) then 1 else 0) -
        (if z = g • basePoint p then 1 else 0) := by
    have e := sum_planeIndex (p := p) fun w : ProjPlane p =>
      ((if z = w then (1 : ℂ) else 0) - if z = basePoint p then 1 else 0) *
        ((if w = g • (planeIndex p l : ProjPlane p) then 1 else 0) -
          if w = g • basePoint p then 1 else 0)
    rw [Matrix.mul_apply]
    simp only [ratEmb, ratRep, Matrix.of_apply]
    rw [e]
    by_cases hz : z = basePoint p
    · subst hz
      simp only [sub_self, zero_mul, sub_zero, sub_mul, one_mul, ite_mul, zero_mul,
        Finset.sum_sub_distrib]
      simp
    · simp [hz, ite_mul]
  rw [hL, hR]

def planeChange (p : ℕ) [Fact p.Prime] : Matrix (Fin (planeDim p)) (Fin (planeDim p)) ℂ :=
  (planeBasis p)ᴴ * ratEmb p

theorem allOnes_mul_ratEmb : allOnes (ProjPlane p) * ratEmb p = 0 := by
  ext x l
  simp [allOnes, ratEmb, Matrix.mul_apply, Finset.sum_sub_distrib]

theorem planeBasis_mul_planeChange : planeBasis p * planeChange p = ratEmb p := by
  rw [planeChange, ← Matrix.mul_assoc, planeBasis_mul_conjTranspose, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, allOnes_mul_ratEmb, smul_zero, sub_zero]

theorem planeRep_mul_planeChange (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    planeRep g * planeChange p = planeChange p * ratRep ℂ g := by
  rw [planeRep, Matrix.mul_assoc _ (planeBasis p), planeBasis_mul_planeChange, Matrix.mul_assoc,
    permMat_mul_ratEmb, ← Matrix.mul_assoc, planeChange]

theorem ratEmb_mulVec_apply (v : Fin (planeDim p) → ℂ) (l : Fin (planeDim p)) :
    (ratEmb p *ᵥ v) (planeIndex p l) = v l := by
  have hl := (planeIndex p l).2
  simp only [Matrix.mulVec, dotProduct, ratEmb, Matrix.of_apply, hl, ↓reduceIte, sub_zero,
    Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq, ite_mul, one_mul, zero_mul]
  simp

theorem planeChange_mulVec_injective : Function.Injective (planeChange p).mulVec := by
  intro v w h
  have h' : ratEmb p *ᵥ v = ratEmb p *ᵥ w := by
    rw [← planeBasis_mul_planeChange, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec]
  funext l
  rw [← ratEmb_mulVec_apply v l, ← ratEmb_mulVec_apply w l, h']

theorem blockDiag_mulVec {s n : ℕ} (M : Fin s → Matrix (Fin n) (Fin n) ℂ)
    (v : Fin s × Fin n → ℂ) (i : Fin s) (k : Fin n) :
    (blockDiag M *ᵥ v) (i, k) = (M i *ᵥ fun l => v (i, l)) k := by
  simp only [Matrix.mulVec, dotProduct, blockDiag, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

def blockChange (p : ℕ) [Fact p.Prime] (s : ℕ) :
    Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ :=
  blockDiag fun _ => planeChange p

theorem blockChange_injective (s : ℕ) : Function.Injective (toLin' (blockChange p s)) := by
  intro v w h
  funext x
  have hi : planeChange p *ᵥ (fun l => v (x.1, l)) = planeChange p *ᵥ (fun l => w (x.1, l)) := by
    funext k
    have := congrFun h (x.1, k)
    simp only [Matrix.toLin'_apply, blockChange, blockDiag_mulVec] at this
    exact this
  exact congrFun (planeChange_mulVec_injective hi) x.2

def ratBlocks (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (s h : ℕ) :
    Fin 5 → Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) K :=
  ![1, Matrix.of fun a b => if a.1 = b.1 then ratRep K (elemA p) a.2 b.2 else 0,
    Matrix.of fun a b => if a.1 = b.1 then ratRep K (cycB p) a.2 b.2 else 0,
    Matrix.of fun a b => if a.1 = b.1 then
      ratRep K (elementarySL 0 1 ((((a.1 : ℕ) + 1 : ℕ) : ZMod p))) a.2 b.2 else 0,
    Matrix.of fun a b => if a.2 = b.2 then cauchyMat K h s a.1 b.1 else 0]

theorem ratBlocks_complex (s h : ℕ) :
    ratBlocks ℂ p s h 1 = blockDiag (fun _ => ratRep ℂ (elemA p)) ∧
    ratBlocks ℂ p s h 2 = blockDiag (fun _ => ratRep ℂ (cycB p)) ∧
    ratBlocks ℂ p s h 3 = blockDiag (fun i : Fin s =>
      ratRep ℂ (elementarySL 0 1 ((((i : ℕ) + 1 : ℕ) : ZMod p)))) ∧
    ratBlocks ℂ p s h 4 = scalarTensor (cauchyMat ℂ h s) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b <;> simp [ratBlocks, blockDiag, scalarTensor]

theorem blockChange_intertwine (s h : ℕ) (i : Fin 5) :
    toLin' (blockChange p s) ∘ₗ toLin' (ratBlocks ℂ p s h i) =
      orthoBlocks p s h i ∘ₗ toLin' (blockChange p s) := by
  obtain ⟨h1, h2, h3, h4⟩ := ratBlocks_complex (p := p) s h
  have e0 : toLin' (blockChange p s) ∘ₗ toLin' (ratBlocks ℂ p s h 0) =
      orthoBlocks p s h 0 ∘ₗ toLin' (blockChange p s) := by
    change toLin' _ ∘ₗ toLin' 1 = 1 ∘ₗ _
    rw [Matrix.toLin'_one]
    rfl
  have e1 : toLin' (blockChange p s) ∘ₗ toLin' (ratBlocks ℂ p s h 1) =
      orthoBlocks p s h 1 ∘ₗ toLin' (blockChange p s) := by
    change _ = toLin' (planeBlockRep s (elemA p)) ∘ₗ _
    rw [h1, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, blockChange, planeBlockRep,
      blockDiag_mul, blockDiag_mul]
    simp only [planeRep_mul_planeChange]
  have e2 : toLin' (blockChange p s) ∘ₗ toLin' (ratBlocks ℂ p s h 2) =
      orthoBlocks p s h 2 ∘ₗ toLin' (blockChange p s) := by
    change _ = toLin' (planeBlockRep s (cycB p)) ∘ₗ _
    rw [h2, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, blockChange, planeBlockRep,
      blockDiag_mul, blockDiag_mul]
    simp only [planeRep_mul_planeChange]
  have e3 : toLin' (blockChange p s) ∘ₗ toLin' (ratBlocks ℂ p s h 3) =
      orthoBlocks p s h 3 ∘ₗ toLin' (blockChange p s) := by
    change _ = toLin' (powerBlockRep s) ∘ₗ _
    rw [h3, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, blockChange, powerBlockRep,
      blockDiag_mul, blockDiag_mul]
    simp only [planeRep_mul_planeChange]
  have e4 : toLin' (blockChange p s) ∘ₗ toLin' (ratBlocks ℂ p s h 4) =
      orthoBlocks p s h 4 ∘ₗ toLin' (blockChange p s) := by
    change _ = toLin' (scalarTensor (n := planeDim p) (cauchyMat ℂ h s)) ∘ₗ _
    rw [h4, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, blockChange,
      blockDiag_const_comm_scalarTensor]
  fin_cases i
  exacts [e0, e1, e2, e3, e4]

theorem ratBlocks_hypothesis {s h : ℕ} (hs : s = 2 * h) (h1 : 1 ≤ h) (hsp : s < p)
    (W : Submodule ℂ (Fin s × Fin (planeDim p) → ℂ)) :
    ((min (finrank ℂ W) (finrank ℂ (Fin s × Fin (planeDim p) → ℂ) - finrank ℂ W) : ℕ) : ℝ) /
        2 ≤
      (defect (toLin' (ratBlocks ℂ p s h 4)) W : ℝ) + 6 * (9 * 39600 ^ 2) *
        (defect (toLin' (ratBlocks ℂ p s h 1)) W + defect (toLin' (ratBlocks ℂ p s h 2)) W +
          defect (toLin' (ratBlocks ℂ p s h 3)) W) + 3 * 0 :=
  gradedHypothesis_of_injective (toLin' (blockChange p s)) (blockChange_injective s) rfl
    (orthoBlocks p s h) (fun i => toLin' (ratBlocks ℂ p s h i))
    (blockChange_intertwine s h) _ _ (orthoBlocks_hypothesis hs h1 hsp) W

end

end B0174
