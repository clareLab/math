module

public import B0176.Series.FieldKernel
public import B0176.Series.FiniteCoefficients
public import B0176.Series.Map
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section

noncomputable section

namespace B0176

open Matrix

namespace Series

universe u v w

variable {B : Type u} [CommRing B] {K : Type v} [Field K] [Algebra B K] {X : Type w}

def scaledConstants {m r : ℕ} (U : Mat (Series K X) m r) (d : B) : Submodule B (Fin r → B) where
  carrier := {β | ∃ (y : Fin m → Series B X) (u : Fin r → Series K X),
    (fun i => map (algebraMap B K) (y i)) = U *ᵥ u ∧
      ∀ j, algebraMap B K (β j) = algebraMap B K d * (u j).coeff []}
  zero_mem' := ⟨0, 0, by funext i; ext w; simp [coeff_map], fun j => by simp⟩
  add_mem' := by
    rintro _ _ ⟨y, u, hyu, hβ⟩ ⟨y', u', hyu', hβ'⟩
    refine ⟨y + y', u + u', ?_, fun j => ?_⟩
    · rw [Matrix.mulVec_add, ← hyu, ← hyu']
      funext i
      ext w
      simp [coeff_map]
    · simp only [Pi.add_apply, map_add, hβ, hβ', coeff_add]
      ring
  smul_mem' := by
    rintro β₀ _ ⟨y, u, hyu, hβ⟩
    refine ⟨fun i => y i * C β₀, fun j => u j * C (algebraMap B K β₀), ?_, fun j => ?_⟩
    · funext i
      have h1 := congrFun hyu i
      have h2 : map (algebraMap B K) (y i * C β₀) =
          map (algebraMap B K) (y i) * C (algebraMap B K β₀) := by
        rw [← map_C]
        exact (mapRingHom (algebraMap B K)).map_mul _ _
      rw [h2, h1]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    · simp only [Pi.smul_apply, smul_eq_mul, map_mul, hβ, coeff_mul_C]
      ring

theorem mem_scaledConstants {m r : ℕ} (U : Mat (Series K X) m r) (d : B) (β : Fin r → B) :
    β ∈ scaledConstants U d ↔ ∃ (y : Fin m → Series B X) (u : Fin r → Series K X),
      (fun i => map (algebraMap B K) (y i)) = U *ᵥ u ∧
        ∀ j, algebraMap B K (β j) = algebraMap B K d * (u j).coeff [] :=
  Iff.rfl

variable [IsDomain B] [IsPrincipalIdealRing B] [IsFractionRing B K]

omit [IsPrincipalIdealRing B] in
theorem exists_const_denom {m r : ℕ} (U : Mat (Series K X) m r)
    (hU : ∀ u, U *ᵥ u = 0 → u = 0) :
    ∃ d : B, d ≠ 0 ∧ ∀ (y : Fin m → Series B X) (u : Fin r → Series K X),
      (fun i => map (algebraMap B K) (y i)) = U *ᵥ u →
      ∃ β : Fin r → B, ∀ j, algebraMap B K (β j) = algebraMap B K d * (u j).coeff [] := by
  classical
  obtain ⟨F, g, hg⟩ := exists_constant_formula U hU
  obtain ⟨⟨d, hd⟩, hdint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B)
    (Finset.univ : Finset ((F × Fin m) × Fin r))
    (fun q => g (fun p => if q.1 = p then 1 else 0) q.2)
  have hc : ∀ q : (F × Fin m) × Fin r, ∃ c : B,
      algebraMap B K c = algebraMap B K d * g (fun p => if q.1 = p then 1 else 0) q.2 := by
    intro q
    obtain ⟨c, hc⟩ := RingHom.mem_rangeS.mp (hdint q (Finset.mem_univ q))
    exact ⟨c, by rw [hc, Algebra.smul_def]⟩
  choose c hc using hc
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun y u hyu =>
    ⟨fun j => ∑ p : F × Fin m, (y p.2).coeff p.1.1 * c (p, j), fun j => ?_⟩⟩
  have h1 : (u j).coeff [] = g (fun p => coeffVec (U *ᵥ u) p.1.1 p.2) j := congrFun (hg u) j
  rw [h1, LinearMap.pi_apply_eq_sum_univ g, Finset.sum_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h3 := hc (p, j)
  simp only at h3
  have h2 : coeffVec (U *ᵥ u) p.1.1 p.2 = algebraMap B K ((y p.2).coeff p.1.1) := by
    rw [← hyu]
    rfl
  rw [map_mul, h3, Pi.smul_apply, smul_eq_mul, h2]
  ring

theorem innerRank_le_innerRank_map {m n : ℕ} (A : Mat (Series B X) m n) :
    innerRank A ≤ innerRank (A.map (map (algebraMap B K))) := by
  classical
  obtain ⟨U, V, hUV, hinj⟩ := exists_eq_mul_injective (A.map (map (algebraMap B K)))
  obtain ⟨d, hd0, hct⟩ := exists_const_denom (B := B) U hinj
  have hdK : algebraMap B K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hd0
  obtain ⟨l, e⟩ := Submodule.basisOfPid (Pi.basisFun B _) (scaledConstants U d)
  have hl : l ≤ innerRank (A.map (map (algebraMap B K))) := by
    have h :=
      (e.linearIndependent.map' _ (scaledConstants U d).ker_subtype).fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fin_fun] at h
  have hlift := fun j => (mem_scaledConstants U d _).mp (e j).2
  choose yj uj hyuj hβj using hlift
  let U' : Mat (Series B X) m l := Matrix.of fun i j => yj j i
  let Uj : Mat (Series K X) _ l := Matrix.of fun j' j => uj j j'
  have hUU : ∀ c : Fin l → B, (fun i => map (algebraMap B K) ((U' *ᵥ fun j => C (c j)) i)) =
      U *ᵥ (Uj *ᵥ fun j => C (algebraMap B K (c j))) := by
    intro c
    rw [Matrix.mulVec_mulVec]
    funext i
    have hcol : ∀ j, (U * Uj) i j = map (algebraMap B K) (yj j i) := fun j => by
      rw [congrFun (hyuj j) i]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Uj]
    simp only [Matrix.mulVec, dotProduct, hcol, U', Matrix.of_apply]
    rw [← mapRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mapRingHom_apply, mapRingHom_apply, map_C]
  have hgen : ∀ y ∈ {y : Fin m → Series B X | ∃ u, (fun i => map (algebraMap B K) (y i)) = U *ᵥ u},
      ∃ f, y = U' *ᵥ f := by
    intro y hy
    refine exists_eq_mulVec _ U' (fun z hz => ?_) hy
    obtain ⟨u, hzu⟩ := hz
    obtain ⟨β, hβ⟩ := hct z u hzu
    have hβN : β ∈ scaledConstants U d := (mem_scaledConstants U d β).mpr ⟨z, u, hzu, hβ⟩
    let c : Fin l → B := fun j => e.repr ⟨β, hβN⟩ j
    have hsum : ∀ j', β j' = ∑ j, c j * (e j : Fin _ → B) j' := by
      intro j'
      have h := congrArg Subtype.val (e.sum_repr ⟨β, hβN⟩)
      rw [Submodule.coe_sum] at h
      have h' := congrFun h j'
      simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h'
      exact h'.symm
    let u' := u - Uj *ᵥ fun j => C (algebraMap B K (c j))
    have hzu' : (fun i => map (algebraMap B K) ((z - U' *ᵥ fun j => C (c j)) i)) = U *ᵥ u' := by
      rw [Matrix.mulVec_sub, ← hzu, ← hUU c]
      funext i
      ext w
      simp [coeff_map]
    have hu'0 : ∀ j', (u' j').coeff [] = 0 := by
      intro j'
      have h2 : (u' j').coeff [] =
          (u j').coeff [] - ∑ j, (uj j j').coeff [] * algebraMap B K (c j) := by
        show (u j' - (Uj *ᵥ fun j => C (algebraMap B K (c j))) j').coeff [] = _
        rw [coeff_sub]
        congr 1
        have := congrFun (coeffVec_mulVec_C Uj (fun j => algebraMap B K (c j)) []) j'
        simpa [coeffVec, coeffMatrix, Matrix.mulVec, dotProduct, Uj] using this
      have h1 : algebraMap B K d * (u' j').coeff [] = 0 := by
        rw [h2, mul_sub, ← hβ j', Finset.mul_sum]
        have h3 : ∀ j, algebraMap B K d * ((uj j j').coeff [] * algebraMap B K (c j)) =
            algebraMap B K (c j * (e j : Fin _ → B) j') := fun j => by
          rw [map_mul, hβj j j']
          ring
        simp only [h3, ← map_sum, ← map_sub]
        rw [hsum j', sub_self, map_zero]
      exact (mul_eq_zero.mp h1).resolve_left hdK
    have hz0 : coeffVec (z - U' *ᵥ fun j => C (c j)) [] = 0 := by
      funext i
      apply IsFractionRing.injective B K
      have h1 := congrFun hzu' i
      have h2 := congrArg (fun f : Series K X => f.coeff []) h1
      have h3 := congrFun (coeffVec_mulVec U u' []) i
      have h4 : coeffVec u' [] = 0 := funext hu'0
      simp only [List.length_nil, zero_add, Finset.sum_range_one, List.take_zero,
        List.drop_zero, h4, Matrix.mulVec_zero] at h3
      exact h2.trans (h3.trans (map_zero (algebraMap B K)).symm)
    refine ⟨c, ?_, fun x => ⟨fun j => rightQuotient x (u' j), ?_⟩⟩
    · rw [coeffVec_sub, coeffVec_mulVec_C, sub_eq_zero] at hz0
      exact hz0
    · have h4 := rightQuotient_mulVec x U u'
      have hC : (fun j => C ((u' j).coeff [] : K)) = (0 : Fin _ → Series K X) := by
        funext j
        rw [hu'0 j]
        ext w
        simp [coeff_C]
      rw [hC, Matrix.mulVec_zero, add_zero] at h4
      rw [← h4]
      funext i
      show map (algebraMap B K) (rightQuotient x ((z - U' *ᵥ fun j => C (c j)) i)) =
        rightQuotient x ((U *ᵥ u') i)
      rw [← congrFun hzu' i]
      rfl
  have hcol : ∀ t : Fin n, ∃ f, (fun i => A i t) = U' *ᵥ f := fun t =>
    hgen _ ⟨fun j => V j t, by
      funext i
      have := congrFun (congrFun hUV i) t
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
  choose f hf using hcol
  have hA : A = U' * Matrix.of fun j t => f t j := Matrix.ext fun i t => by
    have := congrFun (hf t) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact (innerRank_le_of_eq_mul _ _ hA).trans hl

theorem innerRank_map_eq {m n : ℕ} (A : Mat (Series B X) m n) :
    innerRank (A.map (map (algebraMap B K))) = innerRank A :=
  le_antisymm (innerRank_map_le (mapRingHom (algebraMap B K)) A) (innerRank_le_innerRank_map A)

theorem isSylvesterDomain_principal : IsSylvesterDomain (Series B X) := by
  refine ⟨⟨0, 1, fun h => ?_⟩, fun {a b c} P Q hPQ => ?_⟩
  · have h1 := congrArg (fun f : Series B X => f.coeff []) h
    simp [coeff_one] at h1
  · have h := (isSylvesterDomain (K := FractionRing B) (X := X)).2
      (P.map (map (algebraMap B (FractionRing B)))) (Q.map (map (algebraMap B (FractionRing B))))
      (by
        show P.map (mapRingHom (algebraMap B (FractionRing B))) *
          Q.map (mapRingHom (algebraMap B (FractionRing B))) = 0
        rw [← Matrix.map_mul, hPQ, Matrix.map_zero _ (map_zero _)])
    rwa [innerRank_map_eq, innerRank_map_eq] at h

end Series

end B0176
