module

public import B0174.Graded.Hypothesis
public import B0174.Rational.HilbertSchmidt
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace B0174

open Module B0038 Statements Polynomial

noncomputable section

theorem eq_zero_of_sum_div_sub_eq_zero {K ι κ : Type*} [Field K] [DecidableEq κ]
    (R : Finset ι) (Q : Finset κ) (x : ι → K) (y : κ → K) (hx : Set.InjOn x R)
    (hy : Set.InjOn y Q) (hxy : ∀ r ∈ R, ∀ q ∈ Q, x r ≠ y q) (hcard : Q.card ≤ R.card)
    (c : κ → K) (h : ∀ r ∈ R, ∑ q ∈ Q, c q / (x r - y q) = 0) : ∀ q ∈ Q, c q = 0 := by
  classical
  set P : K[X] := ∑ q ∈ Q, C (c q) * ∏ l ∈ Q.erase q, (X - C (y l)) with hP
  have heval : ∀ z : K, P.eval z = ∑ q ∈ Q, c q * ∏ l ∈ Q.erase q, (z - y l) := by
    intro z
    simp [hP, eval_finsetSum, eval_prod]
  have hroot : ∀ r ∈ R, P.eval (x r) = 0 := by
    intro r hr
    rw [heval]
    have hprod : ∀ q ∈ Q, c q * ∏ l ∈ Q.erase q, (x r - y l) =
        (∏ l ∈ Q, (x r - y l)) * (c q / (x r - y q)) := by
      intro q hq
      rw [← Finset.mul_prod_erase Q (fun l => x r - y l) hq]
      have hne : x r - y q ≠ 0 := sub_ne_zero.mpr (hxy r hr q hq)
      field_simp
    rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, h r hr, mul_zero]
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · intro q hq
    rw [hQ] at hq
    exact absurd hq (Finset.notMem_empty q)
  have hdeg : P.natDegree < (R.image x).card := by
    rw [Finset.card_image_of_injOn hx]
    have hle : P.natDegree ≤ Q.card - 1 := by
      rw [hP]
      refine natDegree_sum_le_of_forall_le (s := Q) _ fun q hq => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_prod_le _ _).trans ?_
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.card_erase_of_mem hq]
    have := hQ.card_pos
    omega
  have hzero : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (R.image x) ?_ hdeg
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    exact hroot r hr
  intro q hq
  have h0 := congrArg (eval (y q)) hzero
  rw [heval, eval_zero, Finset.sum_eq_single q] at h0
  · have hne : ∏ l ∈ Q.erase q, (y q - y l) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      refine sub_ne_zero.mpr fun e => ?_
      exact (Finset.ne_of_mem_erase hl) (hy (Finset.mem_of_mem_erase hl) hq e.symm)
    exact (mul_eq_zero.mp h0).resolve_right hne
  · intro q' hq' hne
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩)
      (sub_self _))
  · intro hq'
    exact absurd hq hq'

theorem finrank_le_defect {k V Y : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (F : Module.End k V) {Z S : Submodule k V} (hSZ : S ≤ Z) (g : V →ₗ[k] Y)
    (hg : Z ≤ LinearMap.ker g) (hinj : ∀ v ∈ S, g (F v) = 0 → v = 0) :
    finrank k S ≤ defect F Z := by
  have h1 : rk (g ∘ₗ F ∘ₗ Z.subtype) ≤ defect F Z := by
    have e : g ∘ₗ F ∘ₗ Z.subtype = Z.liftQ g hg ∘ₗ (Z.mkQ ∘ₗ F ∘ₗ Z.subtype) := by
      ext v
      rfl
    rw [e]
    exact rk_comp_le_right _ _
  have h2 := finrank_map_add_finrank_inf_ker (g ∘ₗ F) S
  have hbot : LinearMap.ker (g ∘ₗ F) ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot k).mpr (hinj v hv.2 hv.1)
  rw [hbot, finrank_bot, add_zero] at h2
  have h3 : S.map (g ∘ₗ F) ≤ LinearMap.range (g ∘ₗ F ∘ₗ Z.subtype) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, hSZ hv⟩, rfl⟩
  have h4 := Submodule.finrank_mono h3
  unfold rk at h1
  omega

def cauchyMat (K : Type*) [Field K] (h s : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun i j => if ((i : ℕ) < h ↔ (j : ℕ) < h) then 0 else ((i : K) - (j : K))⁻¹

theorem finrank_le_defect_cauchy {s m h : ℕ} (I R Q : Finset (Fin s)) (hRI : ∀ r ∈ R, r ∉ I)
    (hQI : Q ⊆ I) (hcross : ∀ r ∈ R, ∀ q ∈ Q, ¬ ((r : ℕ) < h ↔ (q : ℕ) < h)) :
    m * min Q.card R.card ≤
      defect (Matrix.toLin' (scalarTensor (n := m) (cauchyMat ℂ h s))) (blockSpan I) := by
  obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq (min_le_left Q.card R.card)
  rw [← hQ'card, ← finrank_blockSpan (m := m) Q']
  refine finrank_le_defect _ ?_
    (LinearMap.funLeft ℂ ℂ (Subtype.val : {x : Fin s × Fin m // x.1 ∈ R} → Fin s × Fin m))
    ?_ ?_
  · intro v hv k hk
    exact hv k fun hk' => hk (hQI (hQ'Q hk'))
  · intro v hv
    rw [LinearMap.mem_ker]
    funext x
    exact hv x.1 (hRI x.1.1 x.2)
  · intro v hv hzero
    have hsum : ∀ r ∈ R, ∀ a : Fin m, ∑ q ∈ Q', v (q, a) / ((r : ℂ) - (q : ℂ)) = 0 := by
      intro r hr a
      have e := congrFun hzero ⟨(r, a), hr⟩
      simp only [LinearMap.funLeft_apply, Matrix.toLin'_apply,
        Pi.zero_apply] at e
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at e
      rw [← e]
      have hrow : ∀ j : Fin s, ∑ b : Fin m,
          scalarTensor (n := m) (cauchyMat ℂ h s) (r, a) (j, b) * v (j, b) =
            cauchyMat ℂ h s r j * v (j, a) := by
        intro j
        rw [Finset.sum_eq_single a]
        · simp [scalarTensor]
        · intro b _ hb
          simp [scalarTensor, Ne.symm hb]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      simp only [hrow]
      rw [← Finset.sum_subset (Finset.subset_univ Q')]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [cauchyMat, Matrix.of_apply, hcross r hr q (hQ'Q hq), ↓reduceIte]
        rw [div_eq_mul_inv, mul_comm]
      · intro j _ hj
        rw [hv (j, a) hj, mul_zero]
    have hR' : ∀ r ∈ R, ∀ q ∈ Q', (r : ℂ) ≠ (q : ℂ) := by
      intro r hr q hq e
      have : (r : ℕ) = q := by exact_mod_cast e
      exact hcross r hr q (hQ'Q hq) (by rw [this])
    have hinjc : Set.InjOn (fun i : Fin s => (i : ℂ)) (R : Set (Fin s)) := by
      intro i _ j _ e
      simp only at e
      exact Fin.ext (by exact_mod_cast e)
    have hinjc' : Set.InjOn (fun i : Fin s => (i : ℂ)) (Q' : Set (Fin s)) := by
      intro i _ j _ e
      simp only at e
      exact Fin.ext (by exact_mod_cast e)
    have hcardQ : Q'.card ≤ R.card := by rw [hQ'card]; exact min_le_right _ _
    funext x
    by_cases hx : x.1 ∈ Q'
    · exact eq_zero_of_sum_div_sub_eq_zero R Q' (fun i : Fin s => (i : ℂ))
        (fun i : Fin s => (i : ℂ)) hinjc hinjc' hR' hcardQ (fun q => v (q, x.2))
        (fun r hr => hsum r hr x.2) x.1 hx
    · exact hv x hx

end

end B0174
