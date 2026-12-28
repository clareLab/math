module

public import B0176.Series.DegreewiseFinite

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {B : Type u} [CommRing B] {K : Type v} [Field K] {X : Type w}

theorem injective_of_minimal {m r n : ℕ} (U : Mat (Series K X) m r)
    (V : Mat (Series K X) r n) (hr : r ≤ innerRank (U * V))
    (u : Fin r → Series K X) (hu : U *ᵥ u = 0) : u = 0 := by
  obtain ⟨l, k, Z, W, Y, hlk, _, hgen, _, hU⟩ := exists_kernel_complement U
  have h1 : U * V = U * W * (Y * V) := by
    conv_lhs => rw [hU]
    simp only [Matrix.mul_assoc]
  have hle : innerRank (U * V) ≤ k := innerRank_le_of_eq_mul (U * W) (Y * V) h1
  have hl : l = 0 := by omega
  subst hl
  obtain ⟨g, hg⟩ := hgen u hu
  rw [hg]
  funext i
  simp [Matrix.mulVec, dotProduct]

theorem DetectsConstants.of_map {m r : ℕ} {U : Mat (Series B X) m r}
    {F : Finset (List X)} (φ : B →+* K) (hφ : Function.Injective φ)
    (hF : DetectsConstants (U.map (map φ)) F) : DetectsConstants U F := by
  intro f hf
  have he : U.map (map φ) *ᵥ (fun j => map φ (f j)) = fun i => map φ ((U *ᵥ f) i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← mapRingHom_apply, map_sum, map_mul]
  have h0 := hF (fun j => map φ (f j)) (fun w hw => by
    rw [he]
    funext i
    change φ (coeffVec (U *ᵥ f) w i) = 0
    rw [hf w hw, Pi.zero_apply, map_zero])
  funext j
  apply hφ
  rw [Pi.zero_apply, map_zero]
  exact congrFun h0 j

variable [Algebra B K]

def scaledConstantsFin {m r : ℕ} (U : Mat (Series K X) m r) (d : B) : Submodule B (Fin r → B) where
  carrier := {β | ∃ (y : Fin m → Series B X) (u : Fin r → Series K X),
    (∀ i, y i ∈ degreewiseFinite B X) ∧
    (fun i => map (algebraMap B K) (y i)) = U *ᵥ u ∧
      ∀ j, algebraMap B K (β j) = algebraMap B K d * (u j).coeff []}
  zero_mem' := ⟨0, 0, fun _ => (degreewiseFinite B X).zero_mem,
    by funext i; ext w; simp [coeff_map], fun j => by simp⟩
  add_mem' := by
    rintro _ _ ⟨y, u, hy, hyu, hβ⟩ ⟨y', u', hy', hyu', hβ'⟩
    refine ⟨y + y', u + u', fun i => (degreewiseFinite B X).add_mem (hy i) (hy' i),
      ?_, fun j => ?_⟩
    · rw [Matrix.mulVec_add, ← hyu, ← hyu']
      funext i
      ext w
      simp [coeff_map]
    · simp only [Pi.add_apply, map_add, hβ, hβ', coeff_add]
      ring
  smul_mem' := by
    rintro β₀ _ ⟨y, u, hy, hyu, hβ⟩
    refine ⟨fun i => y i * C β₀, fun j => u j * C (algebraMap B K β₀),
      fun i => (degreewiseFinite B X).mul_mem (hy i) (C_mem_degreewiseFinite _), ?_, fun j => ?_⟩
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

theorem mem_scaledConstantsFin {m r : ℕ} (U : Mat (Series K X) m r) (d : B) (β : Fin r → B) :
    β ∈ scaledConstantsFin U d ↔ ∃ (y : Fin m → Series B X) (u : Fin r → Series K X),
      (∀ i, y i ∈ degreewiseFinite B X) ∧
    (fun i => map (algebraMap B K) (y i)) = U *ᵥ u ∧
        ∀ j, algebraMap B K (β j) = algebraMap B K d * (u j).coeff [] :=
  Iff.rfl

variable [IsDomain B] [IsPrincipalIdealRing B] [IsFractionRing B K]

theorem exists_degreewise_factorization {m n : ℕ} (A : Mat (Series B X) m n)
    (hA : ∀ i j, A i j ∈ degreewiseFinite B X) :
    ∃ (l : ℕ) (U : Mat (Series B X) m l) (V : Mat (Series B X) l n),
      l ≤ innerRank (A.map (map (algebraMap B K))) ∧ A = U * V ∧
        ∀ i j, U i j ∈ degreewiseFinite B X := by
  classical
  obtain ⟨U, V, hUV, hinj⟩ := exists_eq_mul_injective (A.map (map (algebraMap B K)))
  obtain ⟨d, hd0, hct⟩ := exists_const_denom (B := B) U hinj
  have hdK : algebraMap B K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hd0
  obtain ⟨l, e⟩ := Submodule.basisOfPid (Pi.basisFun B _) (scaledConstantsFin U d)
  have hl : l ≤ innerRank (A.map (map (algebraMap B K))) := by
    have h :=
      (e.linearIndependent.map' _ (scaledConstantsFin U d).ker_subtype).fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fin_fun] at h
  have hlift := fun j => (mem_scaledConstantsFin U d _).mp (e j).2
  choose yj uj hyj hyuj hβj using hlift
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
  have hgen : ∀ y ∈ {y : Fin m → Series B X | (∀ i, y i ∈ degreewiseFinite B X) ∧
      ∃ u, (fun i => map (algebraMap B K) (y i)) = U *ᵥ u},
      ∃ f, y = U' *ᵥ f := by
    intro y hy
    refine exists_eq_mulVec _ U' (fun z hz => ?_) hy
    obtain ⟨hz', u, hzu⟩ := hz
    obtain ⟨β, hβ⟩ := hct z u hzu
    have hβN : β ∈ scaledConstantsFin U d := (mem_scaledConstantsFin U d β).mpr ⟨z, u, hz', hzu, hβ⟩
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
    refine ⟨c, ?_, fun x => ⟨?_, fun j => rightQuotient x (u' j), ?_⟩⟩
    · rw [coeffVec_sub, coeffVec_mulVec_C, sub_eq_zero] at hz0
      exact hz0
    · intro i
      apply rightQuotient_mem_degreewiseFinite
      apply (degreewiseFinite B X).sub_mem (hz' i)
      exact mulVec_mem_degreewiseFinite (fun i j => hyj j i)
        (fun j => C_mem_degreewiseFinite (c j)) i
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
    hgen _ ⟨fun i => hA i t, fun j => V j t, by
      funext i
      have := congrFun (congrFun hUV i) t
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
  choose f hf using hcol
  have hA : A = U' * Matrix.of fun j t => f t j := Matrix.ext fun i t => by
    have := congrFun (hf t) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact ⟨l, U', _, hl, hA, fun i j => hyj j i⟩

end B0176.Series
