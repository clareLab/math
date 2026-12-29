module

public import B0188.ProP.ColumnSpace
public import B0188.ProP.CosetSpan

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Matrix

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a b c : ℕ} (H : Subgroup G) (ho : IsOpen (H : Set G))
  [CompactSpace H] (e : Fin H.index ≃ G ⧸ H) (ch : SeparatingChain G)
  (A : Mat (completedGroupAlgebra G k) a c)
  (B : Mat (completedGroupAlgebra H k) (a * H.index) (c * H.index))
  (T : Mat (completedGroupAlgebra G k) a b)
  (E : Mat (completedGroupAlgebra H k) (a * H.index) (b * H.index))
  (j : Fin H.index) (P : Mat (completedGroupAlgebra H k) (a * H.index) b)
  (Q : Mat (completedGroupAlgebra H k) b (c * H.index))

omit [CompactSpace G] in
theorem integralRank_cosetColumn (hA : IsCosetRestriction H e A B)
    (hT : IsCosetRestriction H e T E)
    (hp : P = E.submatrix id (fun l => finProdFinEquiv (l, j))) (hb : B = P * Q)
    (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H) :
    let V := subgroupIntersection H U
    integralRank E V + H.index * integralRank B V ≤
      integralRank B V + H.index * (b : ℝ) := by
  let V := subgroupIntersection H U
  let _ := Fintype.ofFinite (GroupQuotient V)
  let φ := quotientEvaluation k V
  have he : P.map φ =
      (E.map φ).submatrix id (fun l => finProdFinEquiv (l, j)) := by rw [hp]; rfl
  have he' : B.map φ = P.map φ * Q.map φ := by rw [hb, Matrix.map_mul]
  have h₁ := hA U hu
  have h₂ := hT U hu
  rw [h₂] at he
  rw [h₁] at he'
  have hr := rank_cosetMatrix_of_column _ _ (cosetMap_bijective H U e hu)
    _ _ j _ _ he he'
  dsimp only at hr
  rw [← h₁, ← h₂] at hr
  have hv : V.toSubgroup.index = Fintype.card (GroupQuotient V) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hd : (0 : ℝ) < V.toSubgroup.index := by rw [hv]; exact_mod_cast Fintype.card_pos
  dsimp only
  unfold integralRank normalizedRank
  rw [quotientRank_of_field, quotientRank_of_field, ← mul_div_assoc, ← add_div,
    div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc (H.index : ℝ) (b : ℝ), hv]
  exact_mod_cast hr

include ho ch in
theorem innerRank_cosetColumn_le (hr : HasIntegralApproximation H k)
    (hA : IsCosetRestriction H e A B) (hT : IsCosetRestriction H e T E)
    (hp : P = E.submatrix id (fun l => finProdFinEquiv (l, j))) (hb : B = P * Q)
    (he : innerRank B = b) : innerRank E ≤ b := by
  have ht := hr E (ch.subgroupChain H)
  have hl := hr B (ch.subgroupChain H)
  rw [he] at hl
  obtain ⟨i, hi⟩ := ch.exists_subset _ (ho.mem_nhds (one_mem H))
  have hle : (innerRank E : ℝ) + H.index * (b : ℝ) ≤ b + H.index * (b : ℝ) := by
    refine le_of_tendsto_of_tendsto (ht.add (hl.const_mul _)) (hl.add_const _) ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    exact integralRank_cosetColumn H e A B T E j P Q hA hT hp hb _
      (fun _ hx => hi (ch.decreasing hn hx))
  exact_mod_cast le_of_add_le_add_right hle

include ho ch in
theorem exists_cosetMatrix_of_column :
    ∃ (D : Mat (completedGroupAlgebra G k) a b)
      (M : Mat (completedGroupAlgebra H k) (a * H.index) (b * H.index)),
      IsCosetRestriction H e D M ∧ P = M.submatrix id (fun l => finProdFinEquiv (l, j)) := by
  choose x hx using fun (l : Fin a) (m : Fin b) => exists_completed_cosetColumn H ho e ch j
    (fun i => P (finProdFinEquiv (l, i)) m)
  let D := Matrix.of x
  obtain ⟨M, hm⟩ := exists_cosetRestriction H ho e D ch
  refine ⟨D, M, hm, Matrix.ext fun t m => ?_⟩
  obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective t
  refine Subtype.ext (funext fun V => ?_)
  have : T2Space G := hausdorff_of_chain ch
  obtain ⟨U, hu, hv⟩ := exists_subgroupIntersection_le H ho V
  have hh := congrFun (congrFun (hm U hu) (finProdFinEquiv (l, i))) (finProdFinEquiv (m, j))
  rw [cosetMatrix_apply] at hh
  have hh' : (M (finProdFinEquiv (l, i)) (finProdFinEquiv (m, j))).val
      (subgroupIntersection H U) = (P (finProdFinEquiv (l, i)) m).val
        (subgroupIntersection H U) := hh.trans (hx l m U hu i)
  simp only [Matrix.submatrix_apply, id_eq]
  rw [← (P _ _).property _ V hv, ← hh', (M _ _).property]

include ho ch in
theorem exists_mul_of_greatest_cosetColumn (hr : HasIntegralApproximation H k)
    (hA : IsCosetRestriction H e A B) (hT : IsCosetRestriction H e T E)
    (hp : P = E.submatrix id (fun l => finProdFinEquiv (l, j))) (hb : B = P * Q)
    (he : innerRank B = b)
    (hm : ∀ (L : Mat (completedGroupAlgebra H k) (a * H.index) b)
      (V : Mat (completedGroupAlgebra H k) b (c * H.index)), B = L * V →
      ∃ F : Mat (completedGroupAlgebra H k) b b, L = P * F) :
    ∃ M : Mat (completedGroupAlgebra H k) b (b * H.index), E = P * M := by
  have hle := innerRank_cosetColumn_le H ho e ch A B T E j P Q hr hA hT hp hb he
  have hge : b ≤ innerRank E := by
    obtain ⟨L, R, h⟩ := exists_innerRank_factorization E
    have hp' : P = L * R.submatrix id (fun l => finProdFinEquiv (l, j)) :=
      hp.trans (congrArg (fun Z => Z.submatrix id (fun l => finProdFinEquiv (l, j))) h)
    exact he.ge.trans (innerRank_le_of_eq_mul L
      (R.submatrix id (fun l => finProdFinEquiv (l, j)) * Q)
      (hb.trans (by rw [hp', Matrix.mul_assoc])))
  have hex : ∃ (L : Mat (completedGroupAlgebra H k) (a * H.index) b)
      (R : Mat (completedGroupAlgebra H k) b (b * H.index)), E = L * R := by
    let F := fun d => ∃ (L : Mat (completedGroupAlgebra H k) (a * H.index) d)
      (R : Mat (completedGroupAlgebra H k) d (b * H.index)), E = L * R
    exact Eq.mp (congrArg F (le_antisymm hle hge)) (exists_innerRank_factorization E)
  obtain ⟨L, R, h⟩ := hex
  have hp' : P = L * R.submatrix id (fun l => finProdFinEquiv (l, j)) :=
    hp.trans (congrArg (fun Z => Z.submatrix id (fun l => finProdFinEquiv (l, j))) h)
  obtain ⟨F, hf⟩ := hm L (R.submatrix id (fun l => finProdFinEquiv (l, j)) * Q)
    (hb.trans (by rw [hp', Matrix.mul_assoc]))
  exact ⟨F * R, by rw [h, hf, Matrix.mul_assoc]⟩

end B0188
