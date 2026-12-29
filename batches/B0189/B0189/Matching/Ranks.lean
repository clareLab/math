module

public import B0189.Matching.TriangleFree
public import B0189.ProjectiveRank.Spectrum

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix
open scoped ComplexOrder

attribute [local instance] matrixAlgebra

def scalarState : TracialState ℂ where
  toLinearMap := LinearMap.id
  map_one := rfl
  nonneg a := star_mul_self_nonneg a
  map_mul_comm a b := mul_comm a b

theorem projectiveValues_subset_tracialValues {G : Graph} [Nonempty (Fin G.n)] :
    projectiveValues G.rel ⊆ tracialValues G := by
  intro c hc
  have hc1 := one_le_of_mem_projectiveValues hc
  obtain ⟨d, r, P, hr, hP, hG, rfl⟩ := exists_matrix_of_mem_projectiveValues hc
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp at hc1
      linarith
    · exact h
  let φ := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin d) (A := ℂ)
  refine ⟨by linarith, CStarMatrix (Fin d) (Fin d) ℂ, inferInstance,
    matrixTracialState scalarState d hd, fun v => φ (P v), fun v => ⟨(hP v).1.map φ, ?_⟩,
    fun v w h => by rw [← map_mul, hG v w h, map_zero]⟩
  rw [matrixTracialState_apply]
  have htr := (hP v).2
  rw [Matrix.trace] at htr
  change (((d : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, (P v) i i = _
  rw [show ∑ i, (P v) i i = ∑ i, Matrix.diag (P v) i from rfl, htr]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp

theorem complementTracialRank_le_complementProjectiveRank (G : Graph) [Nonempty (Fin G.n)] :
    complementTracialRank G ≤ complementProjectiveRank G := by
  rw [complementTracialRank_eq, complementProjectiveRank_eq]
  exact csInf_le_csInf (tracialValues_bddBelow G) (projectiveValues_nonempty G.refl)
    projectiveValues_subset_tracialValues

theorem complementTracialRank_of_isEmpty (G : Graph) (hG : G.n = 0) :
    complementTracialRank G = 0 := by
  rw [complementTracialRank_eq]
  have hmem : ∀ ε : ℝ, 0 < ε → ε ∈ tracialValues G := fun ε hε =>
    ⟨hε, ℂ, inferInstance, scalarState, fun _ => 0, fun v => (Fin.cast hG v).elim0,
      fun v => (Fin.cast hG v).elim0⟩
  refine le_antisymm ?_ (le_csInf (tracialValues_nonempty G) fun c hc => hc.1.le)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  exact csInf_le (tracialValues_bddBelow G) (hmem ε hε)

theorem mem_projectiveValues_of_map {G : Graph} {N : ℕ} (f : Fin G.n → Fin N)
    (hf : ∀ v w, ¬ G.rel v w → f v ≠ f w) : (N : ℝ) ∈ projectiveValues G.rel := by
  have h := div_mem_projectiveValues (R := G.rel) (E := EuclideanSpace ℂ (Fin N)) one_pos
    (fun v => ℂ ∙ EuclideanSpace.single (f v) (1 : ℂ)) (fun v => finrank_span_singleton (by simp))
    (fun v w h => by
      rw [Submodule.isOrtho_span]
      rintro _ rfl _ rfl
      simp [EuclideanSpace.inner_single_left, hf v w h])
  simpa using h

theorem complementProjectiveRank_edgeless_le (j : ℕ) :
    complementProjectiveRank (edgeless j) ≤ j := by
  rw [complementProjectiveRank_eq]
  exact csInf_le (projectiveValues_bddBelow _)
    (mem_projectiveValues_of_map (G := edgeless j) id fun v w h => h)

theorem complementProjectiveRank_strongPower (G : Graph) (l : ℕ) :
    complementProjectiveRank (strongPower G l) = complementProjectiveRank G ^ l := by
  induction l with
  | zero => exact complementProjectiveRank_edgeless_one
  | succ l ih =>
    rw [strongPower, complementProjectiveRank_strongProduct, ih, pow_succ]

theorem entanglementAssisted_of_map {G : Graph} {j : ℕ} (F : Fin G.n → Fin (edgeless j).n)
    (hF : ∀ v w, ¬ G.rel v w → F v ≠ F w) : EntanglementAssisted G (edgeless j) := by
  classical
  refine ⟨1, one_pos, 1, PosDef.one, fun v y => if F v = y then 1 else 0, fun v y => ?_,
    fun v => ?_, fun v w y z hvw hyz => ?_⟩
  · change (if F v = y then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0).PosSemidef
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  · rw [Finset.sum_eq_single_of_mem (F v) (Finset.mem_univ _) fun b _ hb => ?_]
    · simp
    · simp [Ne.symm hb]
  · change y = z at hyz
    subst hyz
    by_cases h1 : F v = y
    · have h2 : F w ≠ y := fun h2 => hF v w hvw (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]

theorem exists_map_strongPower {G : Graph} {N : ℕ} (f : Fin G.n → Fin N)
    (hf : ∀ v w, ¬ G.rel v w → f v ≠ f w) (l : ℕ) :
    ∃ F : Fin (strongPower G l).n → Fin (N ^ l),
      ∀ v w, ¬ (strongPower G l).rel v w → F v ≠ F w := by
  induction l with
  | zero =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun v w h => (h ?_).elim⟩
    change v = w
    exact Fin.ext (by
      have hv := v.isLt
      have hw := w.isLt
      change v.val < 1 at hv
      change w.val < 1 at hw
      omega)
  | succ l ih =>
    obtain ⟨F, hF⟩ := ih
    let e := (Fintype.equivFin (Fin (strongPower G l).n × Fin G.n)).symm
    refine ⟨fun x => Fin.cast (pow_succ N l).symm (finProdFinEquiv (F (e x).1, f (e x).2)),
      fun x y hxy hF' => ?_⟩
    have h := finProdFinEquiv.injective (Fin.cast_injective _ hF')
    simp only [Prod.mk.injEq] at h
    apply hxy
    change (strongPower G l).rel (e x).1 (e y).1 ∧ G.rel (e x).2 (e y).2
    by_contra hn
    rcases not_and_or.1 hn with h1 | h1
    · exact hF _ _ h1 h.1
    · exact hf _ _ h1 h.2

theorem exists_map_of_hasPerfectMatching {G : Graph} (hG : HasPerfectMatching G) :
    2 * (G.n / 2) = G.n ∧ ∃ f : Fin G.n → Fin (G.n / 2), ∀ v w, ¬ G.rel v w → f v ≠ f w := by
  classical
  obtain ⟨u, hu, hu'⟩ := hG
  let M : Finset (Fin G.n) := Finset.univ.filter fun i => i < u i
  let M' : Finset (Fin G.n) := Finset.univ.filter fun i => u i < i
  have himage : M.image u = M' := by
    ext x
    simp only [M, M', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hu y]
      exact hy
    · intro hx
      exact ⟨u x, by rw [hu x]; exact hx, hu x⟩
  have hcard' : M'.card = M.card := by
    rw [← himage, Finset.card_image_of_injective _ hu.injective]
  have hunion : M.card + M'.card = G.n := by
    rw [← Finset.card_union_of_disjoint]
    · have : M ∪ M' = Finset.univ := by
        ext x
        simp only [M, M', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact lt_or_gt_of_ne (hu' x).1.symm
      rw [this, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact lt_asymm h1 h2
  have hM : M.card = G.n / 2 := by omega
  refine ⟨by omega, ?_⟩
  have hmin : ∀ x, min x (u x) ∈ M := fun x => by
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases le_or_gt x (u x) with h | h
    · rw [min_eq_left h]
      exact lt_of_le_of_ne h (hu' x).1.symm
    · rw [min_eq_right h.le, hu x]
      exact h
  have hpair : ∀ x, x = min x (u x) ∨ x = u (min x (u x)) := fun x => by
    rcases le_or_gt x (u x) with h | h
    · left
      rw [min_eq_left h]
    · right
      rw [min_eq_right h.le, hu x]
  refine ⟨fun x => Fin.cast hM (M.equivFin ⟨min x (u x), hmin x⟩), fun v w hvw hfw => hvw ?_⟩
  have h := congrArg Subtype.val (M.equivFin.injective (Fin.cast_injective _ hfw))
  simp only at h
  rcases hpair v with h1 | h1 <;> rcases hpair w with h2 | h2
  · rw [h1, h2, h]
    exact G.refl _
  · rw [h1, h2, ← h]
    exact (hu' _).2
  · rw [h1, h2, ← h]
    exact G.symm _ _ (hu' _).2
  · rw [h1, h2, h]
    exact G.refl _

theorem triangleFreeMatchingRanks : TriangleFreeMatchingRanks := by
  intro G hT hM
  obtain ⟨heven, f, hf⟩ := exists_map_of_hasPerfectMatching hM
  have hhalf : (G.n : ℝ) / 2 = ((G.n / 2 : ℕ) : ℝ) := by
    have : (G.n : ℝ) = 2 * ((G.n / 2 : ℕ) : ℝ) := by exact_mod_cast heven.symm
    rw [this]
    ring
  have hp : complementProjectiveRank G = (G.n : ℝ) / 2 ∧
      complementTracialRank G = (G.n : ℝ) / 2 := by
    rcases Nat.eq_zero_or_pos G.n with h0 | hpos
    · have : IsEmpty (Fin G.n) := by rw [h0]; exact Fin.isEmpty'
      rw [complementProjectiveRank_eq, sInf_projectiveValues_of_isEmpty,
        complementTracialRank_of_isEmpty G h0, h0]
      simp
    · have : Nonempty (Fin G.n) := ⟨⟨0, hpos⟩⟩
      have hpos' : 0 < G.n / 2 := by omega
      have hup : complementProjectiveRank G ≤ (G.n : ℝ) / 2 := by
        rw [hhalf, complementProjectiveRank_eq]
        exact csInf_le (projectiveValues_bddBelow _) (mem_projectiveValues_of_map f hf)
      have htup : complementTracialRank G ≤ (G.n : ℝ) / 2 := by
        rw [hhalf, complementTracialRank_eq]
        exact csInf_le (tracialValues_bddBelow _) (mem_tracialValues_of_map hpos' f hf)
      have hlow : (G.n : ℝ) / 2 ≤ complementTracialRank G := by
        rw [complementTracialRank_eq]
        exact le_csInf (tracialValues_nonempty G) fun c hc =>
          half_card_le_of_mem_tracialValues hT hc
      have hle := complementTracialRank_le_complementProjectiveRank G
      exact ⟨le_antisymm hup (hlow.trans hle), le_antisymm htup hlow⟩
  refine ⟨hp.1, hp.2, fun l => ⟨?_, fun j hj => ?_⟩⟩
  · obtain ⟨F, hF⟩ := exists_map_strongPower f hf l
    exact entanglementAssisted_of_map F hF
  · have h1 := complementProjectiveRank_le_of_subspaceCohomomorphism
      (subspaceCohomomorphism_of_entanglementAssisted hj)
    rw [complementProjectiveRank_strongPower, hp.1, hhalf] at h1
    have h2 := h1.trans (complementProjectiveRank_edgeless_le j)
    exact_mod_cast h2

end B0189

end
