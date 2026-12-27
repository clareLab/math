module

public import B0162.FaceDensity
public import B0162.FaceRankLower
public import B0162.FaceColouring

@[expose] public section

namespace B0162

open Finset

variable {N : ℕ}

def fullExtension (x : Fin N → SignType) : Fin N → SignType := fun k => if x k = 0 then 1 else x k

theorem fullExtension_ne_zero (x : Fin N → SignType) (k : Fin N) : fullExtension x k ≠ 0 := by
  unfold fullExtension
  split_ifs with h
  · decide
  · exact h

theorem isOnFace_fullExtension (x : Fin N → SignType) : IsOnFace x (fullExtension x) := by
  intro k hk
  unfold fullExtension
  rw [ite_eq_right hk]

theorem hammingNorm_signVector_neg (x : Fin N → SignType) : hammingNorm (-x) = hammingNorm x := by
  unfold hammingNorm
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
  exact not_congr signType_neg_eq_zero

theorem alternation_le_hammingNorm (x : Fin N → SignType) : alternation x ≤ hammingNorm x :=
  alternation_le x

theorem ne_zero_of_le_alternation {t : ℕ} (htN : t + 1 ≤ N) {x : Fin N → SignType}
    (h : N - t ≤ alternation x) : x ≠ 0 := by
  rintro rfl
  have := alternation_le_hammingNorm (0 : Fin N → SignType)
  rw [hammingNorm_zero] at this
  omega

theorem ne_zero_of_le_hammingNorm {t : ℕ} (htN : t + 1 ≤ N) {x : Fin N → SignType}
    (h : N - t ≤ hammingNorm x) : x ≠ 0 := by
  rintro rfl
  rw [hammingNorm_zero] at h
  omega

def constantVector (N : ℕ) (s : SignType) : Fin N → SignType := fun _ => s

theorem changeSet_constantVector {M : ℕ} (s : SignType) :
    changeSet (constantVector (M + 1) s) = ∅ := by
  ext j
  simp [changeSet, constantVector]

theorem changeSet_update_card_le {M : ℕ} (k : Fin (M + 1)) :
    (changeSet (Function.update (constantVector (M + 1) (-1)) k 1)).card ≤ 2 := by
  have hsub : changeSet (Function.update (constantVector (M + 1) (-1)) k 1) ⊆
      (univ.filter fun j : Fin M => (j : ℕ) = k) ∪
        univ.filter fun j : Fin M => (j : ℕ) + 1 = k := by
    intro j hj
    simp only [changeSet, mem_filter, mem_univ, true_and, Function.update_apply,
      constantVector] at hj
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_contra h
    push Not at h
    apply hj
    have h1 : j.castSucc ≠ k := fun e => h.1 (by rw [← e]; rfl)
    have h2 : j.succ ≠ k := fun e => h.2 (by rw [← e]; simp)
    rw [ite_eq_right h1, ite_eq_right h2]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hc : ∀ p : Fin M → Prop, [DecidablePred p] → (∀ a b, p a → p b → a = b) →
      (univ.filter p).card ≤ 1 := fun p _ hp =>
    card_le_one.2 fun a ha b hb => hp a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
  have e1 := hc (fun j : Fin M => (j : ℕ) = k) fun a b ha hb => Fin.ext (ha.trans hb.symm)
  have e2 := hc (fun j : Fin M => (j : ℕ) + 1 = k) fun a b ha hb => Fin.ext (by omega)
  omega

theorem alternation_constantVector {M : ℕ} {s : SignType} (hs : s ≠ 0) :
    alternation (constantVector (M + 1) s) = M + 1 := by
  have := alternation_eq_of_full (v := constantVector (M + 1) s) fun _ => hs
  rw [changeSet_constantVector, card_empty] at this
  omega

theorem update_constantVector_ne_zero (k j : Fin N) :
    Function.update (constantVector N (-1)) k 1 j ≠ 0 := by
  rw [Function.update_apply]
  split_ifs
  · decide
  · show (-1 : SignType) ≠ 0
    decide

theorem hammingNorm_constantVector {s : SignType} (hs : s ≠ 0) :
    hammingNorm (constantVector N s) = N := by
  simp [hammingNorm, constantVector, hs]

theorem le_alternation_update {M t : ℕ} (ht : 2 ≤ t) (k : Fin (M + 1)) :
    M + 1 - t ≤ alternation (Function.update (constantVector (M + 1) (-1)) k 1) := by
  have hfull := update_constantVector_ne_zero k
  have := alternation_eq_of_full hfull
  have := changeSet_update_card_le k
  omega

def alternationLabel (x : Fin N → SignType) : ℤ :=
  (firstSign (alternatingTwist x) : ℤ) * (alternation x : ℤ)

def supportLabel (x : Fin N → SignType) : ℤ := (firstSign x : ℤ) * (hammingNorm x : ℤ)

theorem natAbs_alternationLabel {x : Fin N → SignType} (hx : x ≠ 0) :
    (alternationLabel x).natAbs = alternation x :=
  natAbs_signType_mul (firstSign_ne_zero (alternatingTwist_ne_zero hx)) _

theorem natAbs_supportLabel {x : Fin N → SignType} (hx : x ≠ 0) :
    (supportLabel x).natAbs = hammingNorm x :=
  natAbs_signType_mul (firstSign_ne_zero hx) _

theorem alternationLabel_neg (x : Fin N → SignType) :
    alternationLabel (-x) = -alternationLabel x := by
  unfold alternationLabel
  rw [alternatingTwist_neg, firstSign_neg, alternation_neg, SignType.coe_neg, neg_mul]

theorem supportLabel_neg (x : Fin N → SignType) : supportLabel (-x) = -supportLabel x := by
  unfold supportLabel
  rw [firstSign_neg, hammingNorm_signVector_neg, SignType.coe_neg, neg_mul]

variable {I J : Type*} [Fintype I] [Fintype J] {ι : I → Fin N → SignType}
  {κ : J → Fin N → SignType}

theorem two_mul_minRank_ge_alternation {t : ℕ} (htN : t + 1 ≤ N)
    (hrow : ∀ i, N - t ≤ alternation (ι i))
    (hcov : ∀ x, N - t ≤ alternation x → ∃ i, ι i = x)
    (hcol : ∀ v, (∀ k, v k ≠ 0) → N - t ≤ alternation v → ∃ j, κ j = v) (i₀ : I) :
    t + 4 ≤ 2 * minRank (facePattern ι κ) := by
  have hι : ∀ i, ι i ≠ 0 := fun i => ne_zero_of_le_alternation htN (hrow i)
  have hnot : ∀ x, (∀ i, ι i ≠ x) → alternation x < N - t := by
    intro x hx
    by_contra h
    obtain ⟨i, hi⟩ := hcov x (by omega)
    exact hx i hi
  refine two_mul_minRank_ge_of_labelling hι (fun i => ?_) (fun i => ?_) i₀ htN alternationLabel
    (fun x hx hnr => ?_) (fun x y hx hxy hxy' hnx hny => ?_)
  · refine hcov _ ?_
    rw [alternation_neg]
    exact hrow i
  · obtain ⟨j, hj⟩ := hcol (fullExtension (ι i)) (fullExtension_ne_zero _)
      ((hrow i).trans (alternation_mono (isOnFace_fullExtension _)))
    exact ⟨j, hj ▸ isOnFace_fullExtension _⟩
  · have h1 := hnot x hnr
    refine ⟨fun h0 => ?_, ?_, alternationLabel_neg x⟩
    · have := congrArg Int.natAbs h0
      rw [natAbs_alternationLabel hx] at this
      have := alternation_pos hx
      simp_all
    · rw [natAbs_alternationLabel hx]
      omega
  · intro heq
    have hy := ne_zero_of_isOnFace hxy' hx
    have habs := congrArg Int.natAbs heq
    rw [Int.natAbs_neg, natAbs_alternationLabel hx, natAbs_alternationLabel hy] at habs
    have hs := firstSign_eq_of_alternation_eq hxy' hx habs
    have e : alternationLabel x = alternationLabel y := by
      unfold alternationLabel
      rw [hs, habs]
    rw [e] at heq
    have h0 : alternationLabel y = 0 := by linarith
    have := congrArg Int.natAbs h0
    rw [natAbs_alternationLabel hy] at this
    have := alternation_pos hy
    simp_all

theorem two_mul_minRank_ge_support {t : ℕ} (htN : t + 1 ≤ N)
    (hrow : ∀ i, N - t ≤ hammingNorm (ι i))
    (hcov : ∀ x, N - t ≤ hammingNorm x → ∃ i, ι i = x)
    (hcol : ∀ v, (∀ k, v k ≠ 0) → ∃ j, κ j = v) (i₀ : I) :
    t + 4 ≤ 2 * minRank (facePattern ι κ) := by
  have hι : ∀ i, ι i ≠ 0 := fun i => ne_zero_of_le_hammingNorm htN (hrow i)
  have hnot : ∀ x, (∀ i, ι i ≠ x) → hammingNorm x < N - t := by
    intro x hx
    by_contra h
    obtain ⟨i, hi⟩ := hcov x (by omega)
    exact hx i hi
  refine two_mul_minRank_ge_of_labelling hι (fun i => ?_) (fun i => ?_) i₀ htN supportLabel
    (fun x hx hnr => ?_) (fun x y hx hxy hxy' hnx hny => ?_)
  · refine hcov _ ?_
    rw [hammingNorm_signVector_neg]
    exact hrow i
  · obtain ⟨j, hj⟩ := hcol (fullExtension (ι i)) (fullExtension_ne_zero _)
    exact ⟨j, hj ▸ isOnFace_fullExtension _⟩
  · have h1 := hnot x hnr
    refine ⟨fun h0 => ?_, ?_, supportLabel_neg x⟩
    · have := congrArg Int.natAbs h0
      rw [natAbs_supportLabel hx] at this
      have := hammingNorm_pos_iff.2 hx
      simp_all
    · rw [natAbs_supportLabel hx]
      omega
  · intro heq
    have hy := ne_zero_of_isOnFace hxy' hx
    have habs := congrArg Int.natAbs heq
    rw [Int.natAbs_neg, natAbs_supportLabel hx, natAbs_supportLabel hy] at habs
    have := hammingNorm_signVector_lt hxy' hxy
    omega

theorem exists_succ_eq (N : ℕ) (h : 1 ≤ N) : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩

theorem faceRow_alternation {N t : ℕ} (x : FaceRow N t) : N - t ≤ alternation x.1 := x.2

theorem faceCol_alternation {N t : ℕ} (v : FaceCol N t) : N - t ≤ alternation v.1 := v.2.2

theorem two_mul_minRank_faceMatrix_ge {N t : ℕ} (htN : t + 1 ≤ N) :
    t + 4 ≤ 2 * minRank (faceMatrix N t) := by
  obtain ⟨M, rfl⟩ := exists_succ_eq N (by omega)
  rw [faceMatrix_eq]
  have h1 : M + 1 - t ≤ alternation (constantVector (M + 1) 1) := by
    rw [alternation_constantVector (by decide)]
    omega
  exact two_mul_minRank_ge_alternation htN faceRow_alternation
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun v hv hv' => ⟨⟨v, hv, hv'⟩, rfl⟩)
    ⟨constantVector (M + 1) 1, h1⟩

theorem minRank_faceMatrix_le {N t : ℕ} (htN : t + 1 ≤ N) : minRank (faceMatrix N t) ≤ t + 2 := by
  rw [faceMatrix_eq]
  exact minRank_facePattern_le htN (fun v => v.2.1) fun x =>
    exists_castLE_ne_zero htN ((faceRow_alternation x).trans (alternation_le_hammingNorm _))

end B0162
