module

public import B0160.Image.Kronecker
public import B0160.Spectral.PairSum
public import B0160.Prism.Solution
public import Mathlib.RingTheory.LocalRing.Defs

@[expose] public section

namespace B0160

open Matrix Statements
open scoped Kronecker

def defect {A M : Type*} [Add A] [Sub M] (F : A → M) (x y : A) : M := F (x + y) - F x - F y

section Identity

variable {K : Type*} [CommRing K] {N : ℕ} [NeZero N] {w ζ : K} {D : Type*} [Fintype D]
  [DecidableEq D] {A : Type*} [AddCommGroup A] {α β : Type*}

theorem vertex_identity (hζ : IsPrincipalRootOfUnity ζ N) (hw : w * N = 1)
    {X₁ X₂ X₃ X₄ : Matrix D D K} (h₁ : X₁ ^ N = 1) (h₂ : X₂ ^ N = 1) (h₃ : X₃ ^ N = 1)
    (h₄ : X₄ ^ N = 1) (h₁₂ : Commute X₁ X₂) (h₃₄ : Commute X₃ X₄) (b : ZMod N)
    (hX : X₁ * X₂ = (ζ ^ b.val • 1) * (X₃ * X₄)) (F : A → Matrix α β K) (ψ : ZMod N →+ A)
    (c₁ c₂ c₃ c₄ : A) (hc : c₁ + c₂ = c₃ + c₄) :
    eigenKroneckerSum w ζ (fun j => F (ψ j + c₁)) X₁ +
          eigenKroneckerSum w ζ (fun j => F (ψ j + c₂)) X₂ -
        eigenKroneckerSum w ζ (fun j => F (ψ j + c₃)) X₃ -
          eigenKroneckerSum w ζ (fun j => F (ψ j + c₄)) X₄ =
      pairSum w ζ X₃ X₄
          (fun i j => F (ψ i + c₃ + (ψ j + c₄) + ψ b) - F (ψ i + c₃) - F (ψ j + c₄)) -
        pairSum w ζ X₁ X₂ (fun i j => defect F (ψ i + c₁) (ψ j + c₂)) := by
  have hY : (X₃ * X₄) ^ N = 1 := by rw [h₃₄.mul_pow, h₃, h₄, one_mul]
  have hL : pairSum w ζ X₁ X₂ (fun i j => F (ψ i + c₁ + (ψ j + c₂))) =
      pairSum w ζ X₁ X₂ (fun i j => F (ψ (i + j) + (c₁ + c₂))) :=
    pairSum_congr X₁ X₂ fun i j => by
      rw [map_add]
      congr 1
      abel
  have hR : pairSum w ζ X₃ X₄ (fun i j => F (ψ (i + j + b) + (c₁ + c₂))) =
      pairSum w ζ X₃ X₄ (fun i j => F (ψ i + c₃ + (ψ j + c₄) + ψ b)) :=
    pairSum_congr X₃ X₄ fun i j => by
      rw [hc, map_add, map_add]
      congr 1
      abel
  have key : pairSum w ζ X₁ X₂ (fun i j => F (ψ i + c₁ + (ψ j + c₂))) =
      pairSum w ζ X₃ X₄ (fun i j => F (ψ i + c₃ + (ψ j + c₄) + ψ b)) := by
    rw [hL, pairSum_add_eq hζ hw h₁₂ h₁ h₂ (fun s => F (ψ s + (c₁ + c₂))), hX,
      eigenKroneckerSum_smul_one_mul hζ hw hY b, ← hR,
      ← pairSum_add_eq hζ hw h₃₄ h₃ h₄ (fun s => F (ψ (s + b) + (c₁ + c₂)))]
  rw [eigenKroneckerSum_eq_pairSum_left hζ hw X₁ X₂, eigenKroneckerSum_eq_pairSum_right hζ hw X₁ X₂,
    eigenKroneckerSum_eq_pairSum_left hζ hw X₃ X₄, eigenKroneckerSum_eq_pairSum_right hζ hw X₃ X₄]
  unfold defect
  rw [pairSum_sub, pairSum_sub, pairSum_sub, pairSum_sub, key]
  abel

theorem pairSum_shift_eq (hζ : IsPrincipalRootOfUnity ζ N) (hw : w * N = 1)
    (X₃ X₄ : Matrix D D K) (F : A → Matrix α β K) (ψ : ZMod N →+ A) (c₃ c₄ a : A) :
    pairSum w ζ X₃ X₄ (fun i j => F (ψ i + c₃ + (ψ j + c₄) + a) - F (ψ i + c₃) - F (ψ j + c₄)) =
      pairSum w ζ X₃ X₄ (fun i j => defect F (ψ i + c₃) (ψ j + c₄)) +
        (pairSum w ζ X₃ X₄ (fun i j => defect F (ψ i + c₃ + (ψ j + c₄)) a) + 1 ⊗ₖ F a) := by
  rw [← pairSum_const hζ hw X₃ X₄ (F a), ← pairSum_add, ← pairSum_add]
  refine pairSum_congr X₃ X₄ fun i j => ?_
  unfold defect
  abel

end Identity

section Estimate

theorem defect_map {S S' : Type*} [CommRing S] [CommRing S'] [Algebra S S'] {A : Type*}
    [AddCommGroup A] {s t : Type*} (F : A → Matrix s t S) (x y : A) :
    defect (fun z => (F z).map (algebraMap S S')) x y = (defect F x y).map (algebraMap S S') := by
  ext i j
  simp [defect]

variable {S : Type*} [CommRing S] [IsLocalRing S] {S' : Type*} [CommRing S']
  [Algebra S S'] [Module.Free S S'] [Module.Finite S S'] [Finite S'] {N : ℕ} [NeZero N]
  {w ζ : S'} {D : Type*} [Fintype D] [DecidableEq D] {A : Type*} [AddCommGroup A]
  {α β : Type*} [Fintype α] [Fintype β]

variable (S N) in
noncomputable def pairWeight (w ζ : S') (X Y : Matrix D D S') (p : ZMod N × ZMod N) : ℕ :=
  imageFinrank S (eigenprojection w ζ X p.1 * eigenprojection w ζ Y p.2)

omit [Fintype α] [Fintype β] in
theorem sum_pairWeight_le [Finite S] (hζ : IsPrincipalRootOfUnity ζ N) (hw : w * N = 1)
    {X Y : Matrix D D S'} (hXY : Commute X Y) (hX : X ^ N = 1) (hY : Y ^ N = 1) :
    ∑ p, pairWeight S N w ζ X Y p ≤ imageFinrank S (1 : Matrix D D S') :=
  sum_imageFinrank_le _ (eigenprojection_pair_mul hζ hw hXY hX hY)

theorem logImage_pairSum_le (hζ : IsPrincipalRootOfUnity ζ N) (hw : w * N = 1)
    {X Y : Matrix D D S'} (hXY : Commute X Y) (hX : X ^ N = 1) (hY : Y ^ N = 1)
    (H : ZMod N → ZMod N → Matrix α β S) :
    logImage (pairSum w ζ X Y fun i j => (H i j).map (algebraMap S S')) ≤
      ∑ p, (pairWeight S N w ζ X Y p : ℝ) * logImage (H p.1 p.2) := by
  unfold pairSum
  refine (logImage_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
  unfold pairWeight
  refine logImage_kronecker ?_ _
  rw [eigenprojection_pair_mul hζ hw hXY hX hY, ite_eq_left rfl]

theorem logImage_le_of_vertex_sums (Φ : Fin (9 + 9 + 6) → Matrix (D × α) (D × β) S')
    (R T : Fin (6 + 6) → Matrix (D × α) (D × β) S') (Y : Matrix (D × α) (D × β) S')
    (M : Matrix α β S)
    (h : ∀ v, Φ (inEdge 0 v) + Φ (inEdge 1 v) - Φ (outEdge 0 v) - Φ (outEdge 1 v) =
      T v + (if v = 0 then Y + 1 ⊗ₖ M.map (algebraMap S S') else 0) - R v) :
    (imageFinrank S (1 : Matrix D D S') : ℝ) * logImage M ≤
      ∑ v, (logImage (R v) + logImage (T v)) + logImage Y := by
  have hs : ∑ v, (Φ (inEdge 0 v) + Φ (inEdge 1 v) - Φ (outEdge 0 v) - Φ (outEdge 1 v)) = 0 := by
    simp only [sub_sub, Finset.sum_sub_distrib]
    rw [sum_inEdge Φ, sum_outEdge Φ, sub_self]
  rw [Finset.sum_congr rfl fun v _ => h v] at hs
  have h0 : ∑ v, (T v - R v) + (Y + 1 ⊗ₖ M.map (algebraMap S S')) = 0 := by
    rw [← hs, Finset.sum_congr rfl fun v _ =>
      (show T v + (if v = 0 then Y + 1 ⊗ₖ M.map (algebraMap S S') else 0) - R v =
        (T v - R v) + if v = 0 then Y + 1 ⊗ₖ M.map (algebraMap S S') else 0 by abel),
      Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hM : (1 : Matrix D D S') ⊗ₖ M.map (algebraMap S S') = ∑ v, (R v - T v) - Y := by
    rw [← sub_eq_zero, ← h0, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    abel
  calc (imageFinrank S (1 : Matrix D D S') : ℝ) * logImage M =
        logImage ((1 : Matrix D D S') ⊗ₖ M.map (algebraMap S S')) :=
        (logImage_kronecker (mul_one 1) M).symm
    _ = logImage (∑ v, (R v - T v) - Y) := by rw [hM]
    _ ≤ logImage (∑ v, (R v - T v)) + logImage Y := logImage_sub_le _ _
    _ ≤ ∑ v, (logImage (R v) + logImage (T v)) + logImage Y :=
        add_le_add ((logImage_sum_le _ _).trans (Finset.sum_le_sum fun v _ => logImage_sub_le _ _))
          le_rfl

theorem logImage_le_of_circulation (hζ : IsPrincipalRootOfUnity ζ N) (hw : w * N = 1)
    (U : Fin (9 + 9 + 6) → Matrix D D S') (hU : ∀ g, U g ^ N = 1)
    (hin : ∀ v, Commute (U (inEdge 0 v)) (U (inEdge 1 v)))
    (hout : ∀ v, Commute (U (outEdge 0 v)) (U (outEdge 1 v)))
    (hrel : ∀ v, U (inEdge 0 v) * U (inEdge 1 v) =
      (ζ ^ ((indicatorZero v : ℤ) : ZMod N).val • 1) * (U (outEdge 0 v) * U (outEdge 1 v)))
    (F : A → Matrix α β S) (ψ : ZMod N →+ A) (c : Fin (9 + 9 + 6) → A)
    (hc : ∀ v, c (inEdge 0 v) + c (inEdge 1 v) = c (outEdge 0 v) + c (outEdge 1 v)) :
    (imageFinrank S (1 : Matrix D D S') : ℝ) * logImage (F (ψ 1)) ≤
      ∑ v, (∑ p, (pairWeight S N w ζ (U (inEdge 0 v)) (U (inEdge 1 v)) p : ℝ) *
          logImage (defect F (ψ p.1 + c (inEdge 0 v)) (ψ p.2 + c (inEdge 1 v))) +
        ∑ p, (pairWeight S N w ζ (U (outEdge 0 v)) (U (outEdge 1 v)) p : ℝ) *
          logImage (defect F (ψ p.1 + c (outEdge 0 v)) (ψ p.2 + c (outEdge 1 v)))) +
      ∑ p, (pairWeight S N w ζ (U (outEdge 0 0)) (U (outEdge 1 0)) p : ℝ) *
        logImage (defect F (ψ p.1 + c (outEdge 0 0) + (ψ p.2 + c (outEdge 1 0))) (ψ 1)) := by
  have key := logImage_le_of_vertex_sums
    (fun g => eigenKroneckerSum w ζ (fun j => (F (ψ j + c g)).map (algebraMap S S')) (U g))
    (fun v => pairSum w ζ (U (inEdge 0 v)) (U (inEdge 1 v))
      fun i j => (defect F (ψ i + c (inEdge 0 v)) (ψ j + c (inEdge 1 v))).map (algebraMap S S'))
    (fun v => pairSum w ζ (U (outEdge 0 v)) (U (outEdge 1 v))
      fun i j => (defect F (ψ i + c (outEdge 0 v)) (ψ j + c (outEdge 1 v))).map (algebraMap S S'))
    (pairSum w ζ (U (outEdge 0 0)) (U (outEdge 1 0))
      fun i j => (defect F (ψ i + c (outEdge 0 0) + (ψ j + c (outEdge 1 0))) (ψ 1)).map
        (algebraMap S S'))
    (F (ψ 1)) fun v => by
      rw [vertex_identity hζ hw (hU _) (hU _) (hU _) (hU _) (hin v) (hout v) _ (hrel v)
        (fun z => (F z).map (algebraMap S S')) ψ _ _ _ _ (hc v)]
      congr 1
      · by_cases hv : v = 0
        · subst hv
          rw [show ((indicatorZero 0 : ℤ) : ZMod N) = 1 by simp [indicatorZero], ite_eq_left rfl,
            pairSum_shift_eq hζ hw _ _ (fun z => (F z).map (algebraMap S S')) ψ _ _ _]
          simp only [defect_map]
        · rw [show ((indicatorZero v : ℤ) : ZMod N) = 0 by simp [indicatorZero, hv], map_zero,
            ite_eq_right hv, add_zero]
          exact pairSum_congr _ _ fun i j => by ext; simp [defect]
      · simp only [defect_map]
  refine key.trans (add_le_add (Finset.sum_le_sum fun v _ => add_le_add ?_ ?_) ?_)
  · exact logImage_pairSum_le hζ hw (hin _) (hU _) (hU _) _
  · exact logImage_pairSum_le hζ hw (hout _) (hU _) (hU _) _
  · exact logImage_pairSum_le hζ hw (hout 0) (hU _) (hU _) _

end Estimate

end B0160
