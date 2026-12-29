module

public import B0177.Amalgamation.Rank
public import B0177.Amalgamation.Corner
public import B0177.Relation.Inverse

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula TriRing RelationHom

universe u

theorem SylvesterRank.rankOf_one {R : Type u} [Ring R] (r : SylvesterRank R) : r.rankOf 1 = 1 := by
  have h : (Matrix.of fun _ _ => (1 : R) : RM R 1 1) = 1 := by
    ext i j
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    rfl
  rw [SylvesterRank.rankOf, h, r.rank_one]

theorem endRank_rankOf_scalar {R : Type u} [Ring R] (r : SylvesterRank R) (y : R) :
    (endRank r).rankOf (scalar r y) = r.rankOf y :=
  endRank_inducedBy r (Matrix.of fun _ _ => y : RM R 1 1)

variable {A₁ A₂ S : Type u} [Ring A₁] [Ring A₂] [Ring S] {ι₁ : S →+* A₁} {ι₂ : S →+* A₂}
variable (r₁ : SylvesterRank A₁) (r₂ : SylvesterRank A₂)

section Values

theorem dim_imageSum_right_zero {T : Type u} [Ring T] (f : S →+* T) (r : SylvesterRank T)
    {m n : ℕ} (a : RM T m n) (W : PPFormula S (Fin n)) :
    (imageSum f a 0 W).dim r = r.rank a := by
  rw [← r.rankOn_fin, ← dim_map_top]
  refine dim_eq_of_sol_eq r fun X _ _ => ?_
  ext z
  rw [mem_imageSum_sol, mem_map_sol]
  constructor
  · rintro ⟨y, w, -, rfl⟩
    exact ⟨y, mem_top_sol y, by rw [zero_smulVec, add_zero]⟩
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, 0, zero_mem_sol _, by rw [zero_smulVec, add_zero]⟩

theorem dim_imageSum_zero_one {T : Type u} [Ring T] (f : S →+* T) (r : SylvesterRank T)
    (W : PPFormula S (Fin 1)) : (imageSum f (0 : RM T 1 1) 1 W).dim r = W.dim (r.comap f) := by
  rw [← dim_baseChange]
  refine dim_eq_of_sol_eq r fun X _ _ => ?_
  ext z
  rw [mem_imageSum_sol]
  constructor
  · rintro ⟨y, w, hw, rfl⟩
    rwa [zero_smulVec, zero_add, one_smulVec]
  · intro hz
    exact ⟨0, z, hz, by rw [zero_smulVec, zero_add, one_smulVec]⟩

theorem rankInf_emb₁ {m n : ℕ} (X : RM A₁ m n) :
    rankInf r₁ r₂ (X.map (emb₁ ι₁ ι₂)) = r₁.rank X := by
  have ha₁ : (X.map (emb₁ ι₁ ι₂)).map (a₁Hom ι₁ ι₂) = X := by ext; rfl
  have hb₁ : (X.map (emb₁ ι₁ ι₂)).map b₁ = 0 := by ext; rfl
  have ha₂ : (X.map (emb₁ ι₁ ι₂)).map (a₂Hom ι₁ ι₂) = 0 := by ext; rfl
  have hb₂ : (X.map (emb₁ ι₁ ι₂)).map b₂ = 0 := by ext; rfl
  have hc : (X.map (emb₁ ι₁ ι₂)).map (cHom ι₁ ι₂) = 0 := by ext; rfl
  have hcost : ∀ W, dimBound r₁ r₂ (X.map (emb₁ ι₁ ι₂)) W =
      n - W.dim (r₁.comap ι₁) + r₁.rank X := by
    intro W
    unfold dimBound
    rw [ha₁, hb₁, ha₂, hb₂, dim_imageSum_right_zero, dim_imageSum_zero, add_zero]
  have hall : ∀ W : PPFormula S (Fin n), W ∈ subspaces (X.map (emb₁ ι₁ ι₂)) := by
    intro W Y _ _ x _
    rw [mem_ker_sol, hc, zero_smulVec]
  refine le_antisymm ((rankInf_le r₁ r₂ _ (hall (top (Fin n)))).trans_eq ?_)
    (le_rankInf r₁ r₂ _ fun W _ => ?_)
  · rw [hcost, dim_top, Fintype.card_fin, sub_self, zero_add]
  · rw [hcost]
    have h := dim_le_card (r₁.comap ι₁) W
    rw [Fintype.card_fin] at h
    linarith

theorem rankInf_emb₂ {m n : ℕ} (X : RM A₂ m n) :
    rankInf r₁ r₂ (X.map (emb₂ ι₁ ι₂)) = r₂.rank X := by
  have ha₁ : (X.map (emb₂ ι₁ ι₂)).map (a₁Hom ι₁ ι₂) = 0 := by ext; rfl
  have hb₁ : (X.map (emb₂ ι₁ ι₂)).map b₁ = 0 := by ext; rfl
  have ha₂ : (X.map (emb₂ ι₁ ι₂)).map (a₂Hom ι₁ ι₂) = X := by ext; rfl
  have hb₂ : (X.map (emb₂ ι₁ ι₂)).map b₂ = 0 := by ext; rfl
  have hc : (X.map (emb₂ ι₁ ι₂)).map (cHom ι₁ ι₂) = 0 := by ext; rfl
  have hcost : ∀ W, dimBound r₁ r₂ (X.map (emb₂ ι₁ ι₂)) W =
      n - W.dim (r₁.comap ι₁) + r₂.rank X := by
    intro W
    unfold dimBound
    rw [ha₁, hb₁, ha₂, hb₂, dim_imageSum_zero, dim_imageSum_right_zero, add_zero]
  have hall : ∀ W : PPFormula S (Fin n), W ∈ subspaces (X.map (emb₂ ι₁ ι₂)) := by
    intro W Y _ _ x _
    rw [mem_ker_sol, hc, zero_smulVec]
  refine le_antisymm ((rankInf_le r₁ r₂ _ (hall (top (Fin n)))).trans_eq ?_)
    (le_rankInf r₁ r₂ _ fun W _ => ?_)
  · rw [hcost, dim_top, Fintype.card_fin, sub_self, zero_add]
  · rw [hcost]
    have h := dim_le_card (r₁.comap ι₁) W
    rw [Fintype.card_fin] at h
    linarith

theorem rankInf_embS {m n : ℕ} (X : RM S m n) :
    rankInf r₁ r₂ (X.map (embS ι₁ ι₂)) = r₁.rank (X.map ι₁) := by
  have ha₁ : (X.map (embS ι₁ ι₂)).map (a₁Hom ι₁ ι₂) = 0 := by ext; rfl
  have hb₁ : (X.map (embS ι₁ ι₂)).map b₁ = 0 := by ext; rfl
  have ha₂ : (X.map (embS ι₁ ι₂)).map (a₂Hom ι₁ ι₂) = 0 := by ext; rfl
  have hb₂ : (X.map (embS ι₁ ι₂)).map b₂ = 0 := by ext; rfl
  have hc : (X.map (embS ι₁ ι₂)).map (cHom ι₁ ι₂) = X := by ext; rfl
  have hcost : ∀ W, dimBound r₁ r₂ (X.map (embS ι₁ ι₂)) W = n - W.dim (r₁.comap ι₁) := by
    intro W
    unfold dimBound
    rw [ha₁, hb₁, ha₂, hb₂, dim_imageSum_zero, dim_imageSum_zero, add_zero, add_zero]
  have hker : (ker X).dim (r₁.comap ι₁) = n - r₁.rank (X.map ι₁) := by
    rw [dim_ker, Fintype.card_fin, SylvesterRank.rankOn_fin]
    rfl
  refine le_antisymm ((rankInf_le r₁ r₂ _ (W := ker X) ?_).trans_eq ?_)
    (le_rankInf r₁ r₂ _ fun W hW => ?_)
  · show (ker X).Implies (ker ((X.map (embS ι₁ ι₂)).map (cHom ι₁ ι₂)))
    rw [hc]
    exact implies_refl _
  · rw [hcost, hker]
    ring
  · rw [hcost]
    have h : W.Implies (ker X) := by
      have h' : W.Implies (ker ((X.map (embS ι₁ ι₂)).map (cHom ι₁ ι₂))) := hW
      rwa [hc] at h'
    have h₁ := dim_le_of_implies (r₁.comap ι₁) h
    linarith

theorem rankInf_arrow₁ :
    rankInf r₁ r₂ (Matrix.of fun _ _ => arrow₁ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1) = 1 := by
  have ha₁ : (Matrix.of fun _ _ => arrow₁ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map
      (a₁Hom ι₁ ι₂) = 0 := by ext; rfl
  have hb₁ : (Matrix.of fun _ _ => arrow₁ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map b₁ = 1 := by
    ext i j
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    rfl
  have ha₂ : (Matrix.of fun _ _ => arrow₁ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map
      (a₂Hom ι₁ ι₂) = 0 := by ext; rfl
  have hb₂ : (Matrix.of fun _ _ => arrow₁ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map b₂ = 0 := by
    ext; rfl
  have hc : (Matrix.of fun _ _ => arrow₁ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map
      (cHom ι₁ ι₂) = 0 := by ext; rfl
  have hcost : ∀ W, dimBound r₁ r₂
      (Matrix.of fun _ _ => arrow₁ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1) W = 1 := by
    intro W
    unfold dimBound
    rw [ha₁, hb₁, ha₂, hb₂, dim_imageSum_zero_one, dim_imageSum_zero]
    push_cast
    ring
  refine le_antisymm ((rankInf_le r₁ r₂ _ (W := top (Fin 1)) ?_).trans_eq (hcost _))
    (le_rankInf r₁ r₂ _ fun W _ => (hcost W).symm.le)
  intro Y _ _ x _
  rw [mem_ker_sol, hc, zero_smulVec]

theorem rankInf_arrow₂
    (hcompat : ∀ (m n : ℕ) (X : RM S m n), r₁.rank (X.map ι₁) = r₂.rank (X.map ι₂)) :
    rankInf r₁ r₂ (Matrix.of fun _ _ => arrow₂ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1) = 1 := by
  have ha₁ : (Matrix.of fun _ _ => arrow₂ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map
      (a₁Hom ι₁ ι₂) = 0 := by ext; rfl
  have hb₁ : (Matrix.of fun _ _ => arrow₂ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map b₁ = 0 := by
    ext; rfl
  have ha₂ : (Matrix.of fun _ _ => arrow₂ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map
      (a₂Hom ι₁ ι₂) = 0 := by ext; rfl
  have hb₂ : (Matrix.of fun _ _ => arrow₂ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map b₂ = 1 := by
    ext i j
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    rfl
  have hc : (Matrix.of fun _ _ => arrow₂ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1).map
      (cHom ι₁ ι₂) = 0 := by ext; rfl
  have hcost : ∀ W, dimBound r₁ r₂
      (Matrix.of fun _ _ => arrow₂ ι₁ ι₂ : RM (TriRing ι₁ ι₂) 1 1) W = 1 := by
    intro W
    unfold dimBound
    rw [ha₁, hb₁, ha₂, hb₂, dim_imageSum_zero_one, dim_imageSum_zero,
      dim_congr (r := r₂.comap ι₂) (s := r₁.comap ι₁) (fun m n P => (hcompat m n P).symm)]
    push_cast
    ring
  refine le_antisymm ((rankInf_le r₁ r₂ _ (W := top (Fin 1)) ?_).trans_eq (hcost _))
    (le_rankInf r₁ r₂ _ fun W _ => (hcost W).symm.le)
  intro Y _ _ x _
  rw [mem_ker_sol, hc, zero_smulVec]

end Values

section Amalgam

variable (ι₁ ι₂)

theorem triRank_rankOf_arrow₁ :
    (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)).rankOf (arrow₁ ι₁ ι₂) = 1 / 3 := by
  rw [SylvesterRank.rankOf, triRank_rank, rankInf_arrow₁]

theorem triRank_rankOf_emb₁_one :
    (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)).rankOf (emb₁ ι₁ ι₂ 1) = 1 / 3 := by
  rw [SylvesterRank.rankOf, triRank_rank,
    show (Matrix.of fun _ _ => emb₁ ι₁ ι₂ 1 : RM (TriRing ι₁ ι₂) 1 1) =
      (Matrix.of fun _ _ => (1 : A₁) : RM A₁ 1 1).map (emb₁ ι₁ ι₂) from rfl, rankInf_emb₁,
    ← SylvesterRank.rankOf, r₁.rankOf_one]

theorem triRank_rankOf_emb₂_one :
    (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)).rankOf (emb₂ ι₁ ι₂ 1) = 1 / 3 := by
  rw [SylvesterRank.rankOf, triRank_rank,
    show (Matrix.of fun _ _ => emb₂ ι₁ ι₂ 1 : RM (TriRing ι₁ ι₂) 1 1) =
      (Matrix.of fun _ _ => (1 : A₂) : RM A₂ 1 1).map (emb₂ ι₁ ι₂) from rfl, rankInf_emb₂,
    ← SylvesterRank.rankOf, r₂.rankOf_one]

theorem triRank_rankOf_embS_one :
    (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)).rankOf (embS ι₁ ι₂ 1) = 1 / 3 := by
  rw [SylvesterRank.rankOf, triRank_rank,
    show (Matrix.of fun _ _ => embS ι₁ ι₂ 1 : RM (TriRing ι₁ ι₂) 1 1) =
      (Matrix.of fun _ _ => (1 : S) : RM S 1 1).map (embS ι₁ ι₂) from rfl, rankInf_embS,
    show (Matrix.of fun _ _ => (1 : S) : RM S 1 1).map ι₁ = Matrix.of fun _ _ => (1 : A₁) by
      ext; simp, ← SylvesterRank.rankOf, r₁.rankOf_one]

theorem exists_inverse_arrow₁ :
    ∃ w : EndRing (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)),
      w * scalar _ (arrow₁ ι₁ ι₂) = scalar _ (embS ι₁ ι₂ 1) ∧
        scalar _ (arrow₁ ι₁ ι₂) * w = scalar _ (emb₁ ι₁ ι₂ 1) :=
  exists_inverse _ (embS_one_idem ι₁ ι₂) (arrow₁_mul_embS_one ι₁ ι₂) (emb₁_one_mul_arrow₁ ι₁ ι₂)
    (by rw [triRank_rankOf_arrow₁, triRank_rankOf_embS_one])
    (by rw [triRank_rankOf_arrow₁, triRank_rankOf_emb₁_one])

def amalgamInverse₁ : EndRing (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)) :=
  Classical.choose (exists_inverse_arrow₁ ι₁ ι₂ r₁ r₂)

theorem amalgamInverse₁_spec :
    amalgamInverse₁ ι₁ ι₂ r₁ r₂ * scalar _ (arrow₁ ι₁ ι₂) = scalar _ (embS ι₁ ι₂ 1) ∧
      scalar _ (arrow₁ ι₁ ι₂) * amalgamInverse₁ ι₁ ι₂ r₁ r₂ = scalar _ (emb₁ ι₁ ι₂ 1) :=
  Classical.choose_spec (exists_inverse_arrow₁ ι₁ ι₂ r₁ r₂)

abbrev Amalgam : Type u :=
  (isIdempotentElem_map (scalar (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)))
    (embS_one_idem ι₁ ι₂)).Corner

def amalgamHom₁ : A₁ →+* Amalgam ι₁ ι₂ r₁ r₂ :=
  cornerHom (scalar _) (emb₁ ι₁ ι₂) (embS_one_idem ι₁ ι₂) (emb₁_one_mul_arrow₁ ι₁ ι₂)
    (arrow₁_mul_embS_one ι₁ ι₂) (amalgamInverse₁_spec ι₁ ι₂ r₁ r₂).1
    (amalgamInverse₁_spec ι₁ ι₂ r₁ r₂).2

theorem amalgamRank_pos :
    0 < (endRank (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂))).rankOf
      (cornerVal (isIdempotentElem_map (scalar _) (embS_one_idem ι₁ ι₂)) 1) := by
  rw [cornerVal_one, endRank_rankOf_scalar, triRank_rankOf_embS_one]
  norm_num

def amalgamRank : SylvesterRank (Amalgam ι₁ ι₂ r₁ r₂) :=
  (endRank _).comapScaled _ (amalgamRank_pos ι₁ ι₂ r₁ r₂)

theorem amalgamRank_isFaithful : (amalgamRank ι₁ ι₂ r₁ r₂).IsFaithful :=
  SylvesterRank.comapScaled_isFaithful _ _ _ (endRank_isFaithful _) (cornerVal_injective _)

theorem amalgamHom₁_inducedBy :
    r₁.InducedBy (amalgamHom₁ ι₁ ι₂ r₁ r₂) (amalgamRank ι₁ ι₂ r₁ r₂) := by
  intro m n X
  rw [amalgamRank, SylvesterRank.comapScaled_rank, amalgamHom₁, rank_map_cornerHom,
    endRank_inducedBy, cornerVal_one, endRank_rankOf_scalar, triRank_rankOf_embS_one,
    triRank_rank, rankInf_emb₁]
  ring

theorem amalgamHom₁_ι₁ (s : S) :
    (amalgamHom₁ ι₁ ι₂ r₁ r₂ (ι₁ s)).val = scalar _ (embS ι₁ ι₂ s) :=
  cornerHom_val_of_mul _ _ _ _ _ _ _ (emb₁_mul_arrow₁ ι₁ ι₂ s) (embS_one_mul_embS ι₁ ι₂ s)

section Compatible

variable (hcompat : ∀ (m n : ℕ) (X : RM S m n), r₁.rank (X.map ι₁) = r₂.rank (X.map ι₂))
include hcompat

theorem exists_inverse_arrow₂ :
    ∃ w : EndRing (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)),
      w * scalar _ (arrow₂ ι₁ ι₂) = scalar _ (embS ι₁ ι₂ 1) ∧
        scalar _ (arrow₂ ι₁ ι₂) * w = scalar _ (emb₂ ι₁ ι₂ 1) :=
  exists_inverse _ (embS_one_idem ι₁ ι₂) (arrow₂_mul_embS_one ι₁ ι₂) (emb₂_one_mul_arrow₂ ι₁ ι₂)
    (by rw [SylvesterRank.rankOf, triRank_rank, rankInf_arrow₂ r₁ r₂ hcompat,
      triRank_rankOf_embS_one])
    (by rw [SylvesterRank.rankOf, triRank_rank, rankInf_arrow₂ r₁ r₂ hcompat,
      triRank_rankOf_emb₂_one])

def amalgamInverse₂ : EndRing (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂)) :=
  Classical.choose (exists_inverse_arrow₂ ι₁ ι₂ r₁ r₂ hcompat)

theorem amalgamInverse₂_spec :
    amalgamInverse₂ ι₁ ι₂ r₁ r₂ hcompat * scalar _ (arrow₂ ι₁ ι₂) = scalar _ (embS ι₁ ι₂ 1) ∧
      scalar _ (arrow₂ ι₁ ι₂) * amalgamInverse₂ ι₁ ι₂ r₁ r₂ hcompat = scalar _ (emb₂ ι₁ ι₂ 1) :=
  Classical.choose_spec (exists_inverse_arrow₂ ι₁ ι₂ r₁ r₂ hcompat)

def amalgamHom₂ : A₂ →+* Amalgam ι₁ ι₂ r₁ r₂ :=
  cornerHom (scalar _) (emb₂ ι₁ ι₂) (embS_one_idem ι₁ ι₂) (emb₂_one_mul_arrow₂ ι₁ ι₂)
    (arrow₂_mul_embS_one ι₁ ι₂) (amalgamInverse₂_spec ι₁ ι₂ r₁ r₂ hcompat).1
    (amalgamInverse₂_spec ι₁ ι₂ r₁ r₂ hcompat).2

theorem amalgamHom₂_inducedBy :
    r₂.InducedBy (amalgamHom₂ ι₁ ι₂ r₁ r₂ hcompat) (amalgamRank ι₁ ι₂ r₁ r₂) := by
  intro m n X
  rw [amalgamRank, SylvesterRank.comapScaled_rank, amalgamHom₂, rank_map_cornerHom,
    endRank_inducedBy, cornerVal_one, endRank_rankOf_scalar, triRank_rankOf_embS_one,
    triRank_rank, rankInf_emb₂]
  ring

theorem amalgamHom₂_ι₂ (s : S) :
    (amalgamHom₂ ι₁ ι₂ r₁ r₂ hcompat (ι₂ s)).val = scalar _ (embS ι₁ ι₂ s) :=
  cornerHom_val_of_mul _ _ _ _ _ _ _ (emb₂_mul_arrow₂ ι₁ ι₂ s) (embS_one_mul_embS ι₁ ι₂ s)

theorem amalgamHom_comp :
    (amalgamHom₁ ι₁ ι₂ r₁ r₂).comp ι₁ = (amalgamHom₂ ι₁ ι₂ r₁ r₂ hcompat).comp ι₂ :=
  RingHom.ext fun s => Subtype.ext ((amalgamHom₁_ι₁ ι₁ ι₂ r₁ r₂ s).trans
    (amalgamHom₂_ι₂ ι₁ ι₂ r₁ r₂ hcompat s).symm)

theorem exists_amalgam :
    ∃ (W : Type u) (_ : Ring W) (w : SylvesterRank W) (j₁ : A₁ →+* W) (j₂ : A₂ →+* W),
      j₁.comp ι₁ = j₂.comp ι₂ ∧ w.IsFaithful ∧ r₁.InducedBy j₁ w ∧ r₂.InducedBy j₂ w :=
  ⟨_, inferInstance, amalgamRank ι₁ ι₂ r₁ r₂, amalgamHom₁ ι₁ ι₂ r₁ r₂,
    amalgamHom₂ ι₁ ι₂ r₁ r₂ hcompat, amalgamHom_comp ι₁ ι₂ r₁ r₂ hcompat,
    amalgamRank_isFaithful ι₁ ι₂ r₁ r₂, amalgamHom₁_inducedBy ι₁ ι₂ r₁ r₂,
    amalgamHom₂_inducedBy ι₁ ι₂ r₁ r₂ hcompat⟩

end Compatible

section Algebra

variable (k : Type*) [CommSemiring k] [Algebra k A₁] [Algebra k A₂] [Algebra k S]

def amalgamS : S →+* Amalgam ι₁ ι₂ r₁ r₂ where
  toFun s := ⟨scalar _ (embS ι₁ ι₂ s), mem_corner (isIdempotentElem_map _ (embS_one_idem ι₁ ι₂))
    (by rw [← map_mul, embS_one_mul_embS]) (by rw [← map_mul, ← map_mul, mul_one])⟩
  map_one' := rfl
  map_mul' s t := by
    apply Subtype.ext
    show scalar _ (embS ι₁ ι₂ (s * t)) = scalar _ (embS ι₁ ι₂ s) * scalar _ (embS ι₁ ι₂ t)
    rw [map_mul, map_mul]
  map_zero' := by
    apply Subtype.ext
    show scalar _ (embS ι₁ ι₂ 0) = 0
    rw [map_zero, map_zero]
  map_add' s t := by
    apply Subtype.ext
    show scalar _ (embS ι₁ ι₂ (s + t)) = scalar _ (embS ι₁ ι₂ s) + scalar _ (embS ι₁ ι₂ t)
    rw [map_add, map_add]

variable (h₁ : ∀ c : k, ι₁ (algebraMap k S c) = algebraMap k A₁ c)
  (h₂ : ∀ c : k, ι₂ (algebraMap k S c) = algebraMap k A₂ c)

include h₁ h₂ in
theorem amalgamS_algebraMap_commute (c : k) (x : Amalgam ι₁ ι₂ r₁ r₂) :
    amalgamS ι₁ ι₂ r₁ r₂ (algebraMap k S c) * x = x * amalgamS ι₁ ι₂ r₁ r₂ (algebraMap k S c) := by
  have hc := scalar_commute (triRank r₁ r₂ : SylvesterRank (TriRing ι₁ ι₂))
    (algebraMapHom_commute ι₁ ι₂ k h₁ h₂ c)
  have hx := (Subsemigroup.mem_corner_iff (isIdempotentElem_map _ (embS_one_idem ι₁ ι₂))).1 x.2
  apply Subtype.ext
  show scalar _ (embS ι₁ ι₂ (algebraMap k S c)) * x.val =
    x.val * scalar _ (embS ι₁ ι₂ (algebraMap k S c))
  rw [embS_algebraMap, map_mul, mul_assoc, hx.1, hc, ← mul_assoc, ← hc, mul_assoc, hx.2]

abbrev amalgamAlgebra : Algebra k (Amalgam ι₁ ι₂ r₁ r₂) :=
  RingHom.toAlgebra' ((amalgamS ι₁ ι₂ r₁ r₂).comp (algebraMap k S))
    (fun c x => amalgamS_algebraMap_commute ι₁ ι₂ r₁ r₂ k h₁ h₂ c x)

omit [Algebra k A₂] in
include h₁ in
theorem amalgamHom₁_algebraMap (c : k) :
    amalgamHom₁ ι₁ ι₂ r₁ r₂ (algebraMap k A₁ c) = amalgamS ι₁ ι₂ r₁ r₂ (algebraMap k S c) := by
  apply Subtype.ext
  rw [← h₁]
  exact amalgamHom₁_ι₁ ι₁ ι₂ r₁ r₂ _

omit [Algebra k A₁] in
include h₂ in
theorem amalgamHom₂_algebraMap
    (hcompat : ∀ (m n : ℕ) (X : RM S m n), r₁.rank (X.map ι₁) = r₂.rank (X.map ι₂)) (c : k) :
    amalgamHom₂ ι₁ ι₂ r₁ r₂ hcompat (algebraMap k A₂ c) =
      amalgamS ι₁ ι₂ r₁ r₂ (algebraMap k S c) := by
  apply Subtype.ext
  rw [← h₂]
  exact amalgamHom₂_ι₂ ι₁ ι₂ r₁ r₂ hcompat _

include h₁ h₂ in
theorem exists_amalgam_algebra
    (hcompat : ∀ (m n : ℕ) (X : RM S m n), r₁.rank (X.map ι₁) = r₂.rank (X.map ι₂)) :
    ∃ (W : Type u) (_ : Ring W) (_ : Algebra k W) (w : SylvesterRank W) (j₁ : A₁ →ₐ[k] W)
      (j₂ : A₂ →ₐ[k] W), j₁.toRingHom.comp ι₁ = j₂.toRingHom.comp ι₂ ∧ w.IsFaithful ∧
        r₁.InducedBy j₁.toRingHom w ∧ r₂.InducedBy j₂.toRingHom w := by
  let _inst : Algebra k (Amalgam ι₁ ι₂ r₁ r₂) := amalgamAlgebra ι₁ ι₂ r₁ r₂ k h₁ h₂
  exact ⟨_, inferInstance, _inst, amalgamRank ι₁ ι₂ r₁ r₂,
    { amalgamHom₁ ι₁ ι₂ r₁ r₂ with commutes' := amalgamHom₁_algebraMap ι₁ ι₂ r₁ r₂ k h₁ },
    { amalgamHom₂ ι₁ ι₂ r₁ r₂ hcompat with
      commutes' := amalgamHom₂_algebraMap ι₁ ι₂ r₁ r₂ k h₂ hcompat },
    amalgamHom_comp ι₁ ι₂ r₁ r₂ hcompat, amalgamRank_isFaithful ι₁ ι₂ r₁ r₂,
    amalgamHom₁_inducedBy ι₁ ι₂ r₁ r₂, amalgamHom₂_inducedBy ι₁ ι₂ r₁ r₂ hcompat⟩

end Algebra

end Amalgam

end B0177
