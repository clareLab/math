module

public import B0127.Groups.Representation

@[expose] public section

namespace B0127.Groups

open B0060.Statements B0127.Statements Filter Topology
open scoped Classical ComplexOrder

universe u

section Double

variable {X : Type*} [Fintype X]

omit [Fintype X] in
def doubleHom : Equiv.Perm X →* Equiv.Perm (X × Bool) where
  toFun σ := Equiv.prodCongr σ (Equiv.refl Bool)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

omit [Fintype X] in
theorem doubleHom_apply (σ : Equiv.Perm X) (x : X × Bool) : doubleHom σ x = (σ x.1, x.2) := rfl

theorem card_filter_fst (P : X → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (X × Bool)).filter fun x => P x.1).card =
      2 * ((Finset.univ : Finset X).filter P).card := by
  have h : ((Finset.univ : Finset (X × Bool)).filter fun x => P x.1) =
      ((Finset.univ : Finset X).filter P) ×ˢ (Finset.univ : Finset Bool) := by
    ext x
    simp
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

theorem card_moved_doubleHom [DecidableEq X] (σ : Equiv.Perm X) :
    ((Finset.univ : Finset (X × Bool)).filter fun x => ¬ doubleHom σ x = x).card =
      2 * ((Finset.univ : Finset X).filter fun a => ¬ σ a = a).card := by
  rw [← card_filter_fst]
  refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
  rw [doubleHom_apply, Prod.ext_iff]
  simp

theorem card_prod_bool : Fintype.card (X × Bool) = 2 * Fintype.card X := by
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

theorem hsNormSq_permMat_sub_le [DecidableEq X] (σ τ : Equiv.Perm X) :
    hsNormSq (permMat σ - permMat τ) ≤
      2 * ((Finset.univ.filter fun x => ¬ σ x = τ x).card : ℝ) / Fintype.card X := by
  rw [permMat, permMat, ← map_sub, hsNormSq_reindexStarAlgHom]
  exact div_le_div_of_nonneg_right (sum_norm_sub_permMatrixHom_le σ τ) (Nat.cast_nonneg _)

end Double

section Flip

variable {G : Type*} [Group G] (A : Finset G) {g : G}

noncomputable def flipMap (g : G) (x : A × Bool) : A × Bool :=
  if h : g * (x.1 : G) ∈ A then (⟨g * x.1, h⟩, x.2) else (x.1, !x.2)

theorem flipMap_of_mem (x : A × Bool) (h : g * (x.1 : G) ∈ A) :
    flipMap A g x = (⟨g * x.1, h⟩, x.2) := by
  simp [flipMap, h]

theorem flipMap_of_not_mem (x : A × Bool) (h : g * (x.1 : G) ∉ A) :
    flipMap A g x = (x.1, !x.2) := by
  simp [flipMap, h]

theorem flipMap_involutive (hg : g * g = 1) : Function.Involutive (flipMap A g) := by
  rintro ⟨a, b⟩
  by_cases h : g * (a : G) ∈ A
  · have h2 : g * (g * (a : G)) ∈ A := by rw [← mul_assoc, hg, one_mul]; exact a.2
    rw [flipMap_of_mem A (a, b) h, flipMap_of_mem A (⟨g * a, h⟩, b) h2]
    refine Prod.ext (Subtype.ext ?_) rfl
    show g * (g * (a : G)) = a
    rw [← mul_assoc, hg, one_mul]
  · rw [flipMap_of_not_mem A (a, b) h, flipMap_of_not_mem A (a, !b) h, Bool.not_not]

theorem flipMap_ne (hg1 : g ≠ 1) (x : A × Bool) : flipMap A g x ≠ x := by
  obtain ⟨a, b⟩ := x
  by_cases h : g * (a : G) ∈ A
  · rw [flipMap_of_mem A (a, b) h]
    intro he
    apply hg1
    have e := congrArg (fun y : A × Bool => (y.1 : G)) he
    exact mul_eq_right.mp e
  · rw [flipMap_of_not_mem A (a, b) h]
    intro he
    cases b <;> simp at he

noncomputable def flipPerm (hg : g * g = 1) : Equiv.Perm (A × Bool) :=
  (flipMap_involutive A hg).toPerm _

theorem flipPerm_apply (hg : g * g = 1) (x : A × Bool) : flipPerm A hg x = flipMap A g x := rfl

noncomputable def flipSign (hg : g * g = 1) (x : A × Bool) : ℂ :=
  if Fintype.equivFin (A × Bool) x < Fintype.equivFin (A × Bool) (flipPerm A hg x) then 1 else -1

theorem flipSign_flip (hg : g * g = 1) (hg1 : g ≠ 1) (x : A × Bool) :
    flipSign A hg (flipPerm A hg x) = -flipSign A hg x := by
  have h1 : flipPerm A hg (flipPerm A hg x) = x := flipMap_involutive A hg x
  have h2 : Fintype.equivFin (A × Bool) x ≠ Fintype.equivFin (A × Bool) (flipPerm A hg x) :=
    fun h => flipMap_ne A hg1 x ((Fintype.equivFin _).injective h).symm
  unfold flipSign
  rw [h1]
  split_ifs with h4 h5 h5
  · exact absurd h5 (lt_asymm h4)
  · norm_num
  · norm_num
  · exact ((lt_or_gt_of_ne h2).elim h5 h4).elim

theorem flipSign_sq (hg : g * g = 1) (x : A × Bool) : flipSign A hg x * flipSign A hg x = 1 := by
  unfold flipSign
  split_ifs <;> norm_num

theorem star_flipSign (hg : g * g = 1) (x : A × Bool) :
    star (flipSign A hg x) = flipSign A hg x := by
  unfold flipSign
  split_ifs <;> simp

noncomputable def signMat (hg : g * g = 1) : Mat (Fintype.card (A × Bool)) :=
  reindexStarAlgHom (A × Bool) (Matrix.diagonal (flipSign A hg))

theorem signMat_sq (hg : g * g = 1) : signMat A hg * signMat A hg = 1 := by
  rw [signMat, ← map_mul, Matrix.diagonal_mul_diagonal]
  have h : (fun x => flipSign A hg x * flipSign A hg x) = fun _ => 1 := funext (flipSign_sq A hg)
  rw [h, Matrix.diagonal_one, map_one]

theorem signMat_sa (hg : g * g = 1) : IsSelfAdjoint (signMat A hg) := by
  rw [IsSelfAdjoint, signMat, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext x
  exact star_flipSign A hg x

theorem norm_signMat_le (hg : g * g = 1) : ‖signMat A hg‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (by rw [(signMat_sa A hg).star_eq, signMat_sq])

theorem signMat_conj (hg : g * g = 1) (hg1 : g ≠ 1) :
    signMat A hg * permMat (flipPerm A hg) * signMat A hg = -permMat (flipPerm A hg) := by
  rw [signMat, permMat, ← map_mul, ← map_mul, ← map_neg]
  congr 1
  ext y x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, permMatrixHom_apply_apply]
  by_cases h : y = flipPerm A hg x
  · subst h
    simp [flipSign_flip A hg hg1, flipSign_sq]
  · simp [h]

theorem card_flipPerm_ne_le (hg : g * g = 1) (σ : Equiv.Perm A) :
    ((Finset.univ : Finset (A × Bool)).filter fun x => ¬ doubleHom σ x = flipPerm A hg x).card ≤
      2 * ((Finset.univ : Finset A).filter fun a => (σ a : G) ≠ g * a).card := by
  rw [← card_filter_fst]
  refine Finset.card_le_card fun x hx => ?_
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _, fun he => hx.2 ?_⟩
  have h : g * (x.1 : G) ∈ A := by rw [← he]; exact (σ x.1).2
  rw [flipPerm_apply, doubleHom_apply, flipMap_of_mem A x h]
  exact Prod.ext (Subtype.ext he) rfl

end Flip

section Ultra

variable {G : Type*} [Group G] {α : Type*} (hG : FolnerCondition G) (φ : α → G)
  (W : List (List (α × Bool)))

abbrev doubleSet (i : ULift.{u} ℕ) : Type _ := levelSet hG φ W i × Bool

instance doubleSet.neZero (i : ULift.{u} ℕ) : NeZero (cardFam (doubleSet hG φ W) i) :=
  ⟨Fintype.card_ne_zero⟩

noncomputable def doubleFamily :
    ((i : ULift.{u} ℕ) → Equiv.Perm (levelSet hG φ W i)) →*
      ((i : ULift.{u} ℕ) → Equiv.Perm (doubleSet hG φ W i)) where
  toFun σ i := doubleHom (σ i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (κ : CoordinateMap (cardFam (doubleSet hG φ W)) A)

noncomputable def doubleLevelHom :
    ((i : ULift.{u} ℕ) → Equiv.Perm (levelSet hG φ W i)) →*
      ↥(unitary (κ.Ultraproduct levelUltrafilter)) :=
  (classHom κ levelUltrafilter (permFamilyHom (doubleSet hG φ W))
    (permFamilyHom_bdd (doubleSet hG φ W)) (star_permFamilyHom (doubleSet hG φ W))).comp
    (doubleFamily hG φ W)

theorem wordVal_doubleLevelHom (L : List (α × Bool)) :
    wordVal (fun x => doubleLevelHom hG φ W κ (levelGenerator hG φ W x)) L =
      doubleLevelHom hG φ W κ (fun i => wordPerm (folnerSet hG φ W i.down) φ L) := by
  rw [← map_wordVal]
  congr 1
  funext i
  exact map_wordVal (Pi.evalMonoidHom (fun i => Equiv.Perm (levelSet hG φ W i)) i)
    (levelGenerator hG φ W) L

theorem doubleLevelHom_eq_one_iff (σ : (i : ULift.{u} ℕ) → Equiv.Perm (levelSet hG φ W i)) :
    doubleLevelHom hG φ W κ σ = 1 ↔ Tendsto (fun i => hsNormSq (permMat (doubleHom (σ i)) - 1))
      (levelUltrafilter : Filter (ULift.{u} ℕ)) (𝓝 0) :=
  classHom_eq_one_iff κ levelUltrafilter (permFamilyHom (doubleSet hG φ W))
    (permFamilyHom_bdd (doubleSet hG φ W)) (star_permFamilyHom (doubleSet hG φ W))
    (doubleFamily hG φ W σ)

theorem doubleLevelHom_eq_proj (σ : (i : ULift.{u} ℕ) → Equiv.Perm (levelSet hG φ W i)) :
    (doubleLevelHom hG φ W κ σ : κ.Ultraproduct levelUltrafilter) =
      κ.proj levelUltrafilter (classPre κ (permFamilyHom (doubleSet hG φ W))
        (permFamilyHom_bdd (doubleSet hG φ W)) (doubleFamily hG φ W σ)) := rfl

theorem exists_sign (c : List (α × Bool)) (hc2 : wordVal φ c * wordVal φ c = 1)
    (hc1 : wordVal φ c ≠ 1) (hcW : c ∈ W) : ∃ T : κ.Ultraproduct levelUltrafilter,
      IsSelfAdjoint T ∧ T * T = 1 ∧
        T * (doubleLevelHom hG φ W κ (fun i => wordPerm (folnerSet hG φ W i.down) φ c) :
          κ.Ultraproduct levelUltrafilter) * T =
        -(doubleLevelHom hG φ W κ (fun i => wordPerm (folnerSet hG φ W i.down) φ c) :
          κ.Ultraproduct levelUltrafilter) := by
  have hT : IsBoundedFamily (d := cardFam (doubleSet hG φ W))
      (fun i => signMat (folnerSet hG φ W i.down) hc2) :=
    ⟨1, fun i => norm_signMat_le _ hc2⟩
  obtain ⟨Tpre, hTpre⟩ := κ.surjective _ hT
  refine ⟨κ.proj levelUltrafilter Tpre, ?_, ?_, ?_⟩
  · show star _ = _
    rw [← map_star]
    refine proj_eq_of_hom_eq_hom κ _ ?_
    rw [map_star, hTpre]
    funext i
    exact signMat_sa _ hc2
  · rw [← map_mul, ← map_one (κ.proj levelUltrafilter)]
    refine proj_eq_of_hom_eq_hom κ _ ?_
    rw [map_mul, hTpre, map_one]
    funext i
    exact signMat_sq _ hc2
  · rw [doubleLevelHom_eq_proj, ← map_mul, ← map_mul, ← map_neg, CoordinateMap.proj_eq_iff,
      map_mul, map_mul, map_neg, hom_classPre, hTpre]
    have hD : IsNullAlong levelUltrafilter (cardFam (doubleSet hG φ W)) (fun i =>
        permMat (doubleHom (wordPerm (folnerSet hG φ W i.down) φ c)) -
          permMat (flipPerm (folnerSet hG φ W i.down) hc2)) := by
      rw [isNullAlong_iff]
      refine tendsto_levelUltrafilter_of_le (2 * (c.length + 1)) (fun i => hsNormSq_nonneg _)
        fun i => ?_
      have h1 := card_flipPerm_ne_le (folnerSet hG φ W i.down) hc2
        (wordPerm (folnerSet hG φ W i.down) φ c)
      have h2 := folnerSet_card_le hG φ W i.down c hcW
      have hn : (0 : ℝ) < (folnerSet hG φ W i.down).card := by
        exact_mod_cast (folnerSet_nonempty hG φ W i.down).card_pos
      refine (hsNormSq_permMat_sub_le _ _).trans ?_
      rw [card_prod_bool, Fintype.card_coe]
      have h3 : (((Finset.univ : Finset (folnerSet hG φ W i.down × Bool)).filter fun x =>
          ¬ doubleHom (wordPerm (folnerSet hG φ W i.down) φ c) x =
            flipPerm (folnerSet hG φ W i.down) hc2 x).card : ℝ) ≤
          2 * ((c.length + 1) * (1 / ((i.down : ℝ) + 1)) * (folnerSet hG φ W i.down).card) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
        exact_mod_cast h1
      calc 2 * (((Finset.univ : Finset (folnerSet hG φ W i.down × Bool)).filter fun x =>
            ¬ doubleHom (wordPerm (folnerSet hG φ W i.down) φ c) x =
              flipPerm (folnerSet hG φ W i.down) hc2 x).card : ℝ) /
            ((2 * (folnerSet hG φ W i.down).card : ℕ) : ℝ) ≤
          2 * (2 * ((c.length + 1) * (1 / ((i.down : ℝ) + 1)) *
            (folnerSet hG φ W i.down).card)) / ((2 * (folnerSet hG φ W i.down).card : ℕ) : ℝ) := by
            gcongr
        _ = 2 * (c.length + 1) / ((i.down : ℝ) + 1) := by
            push_cast
            field_simp [hn.ne']
    refine ((hD.mul_left hT).mul_right hT |>.add hD).congr (Eventually.of_forall fun i => ?_)
    show signMat (folnerSet hG φ W i.down) hc2 *
        (permMat (doubleHom (wordPerm (folnerSet hG φ W i.down) φ c)) -
          permMat (flipPerm (folnerSet hG φ W i.down) hc2)) *
        signMat (folnerSet hG φ W i.down) hc2 +
      (permMat (doubleHom (wordPerm (folnerSet hG φ W i.down) φ c)) -
          permMat (flipPerm (folnerSet hG φ W i.down) hc2)) =
      signMat (folnerSet hG φ W i.down) hc2 *
        permMat (doubleHom (wordPerm (folnerSet hG φ W i.down) φ c)) *
        signMat (folnerSet hG φ W i.down) hc2 -
      -permMat (doubleHom (wordPerm (folnerSet hG φ W i.down) φ c))
    rw [mul_sub, sub_mul, signMat_conj _ hc2 hc1]
    abel

end Ultra

theorem FolnerCondition.doubleLevelHom_relations {G : Type*} [Group G] {α : Type*}
    (hG : FolnerCondition G) (φ : α → G) (R : List (List (α × Bool)))
    (hR : ∀ r ∈ R, wordVal φ r = 1) (c : List (α × Bool))
    (hc2 : wordVal φ c * wordVal φ c = 1) (hc1 : wordVal φ c ≠ 1)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (κ : CoordinateMap (cardFam (doubleSet hG φ (c :: R))) A) :
    (∀ r ∈ R, wordVal (fun x => doubleLevelHom hG φ (c :: R) κ
      (levelGenerator hG φ (c :: R) x)) r = 1) ∧
    ∃ T : κ.Ultraproduct levelUltrafilter, IsSelfAdjoint T ∧ T * T = 1 ∧
      T * (↑(wordVal (fun x => doubleLevelHom hG φ (c :: R) κ
        (levelGenerator hG φ (c :: R) x)) c) : κ.Ultraproduct levelUltrafilter) * T =
      -(↑(wordVal (fun x => doubleLevelHom hG φ (c :: R) κ
        (levelGenerator hG φ (c :: R) x)) c) : κ.Ultraproduct levelUltrafilter) := by
  refine ⟨fun r hr => ?_, ?_⟩
  · rw [wordVal_doubleLevelHom, doubleLevelHom_eq_one_iff]
    refine tendsto_levelUltrafilter_of_le (2 * (r.length + 1)) (fun i => hsNormSq_nonneg _)
      fun i => ?_
    set F := folnerSet hG φ (c :: R) i.down
    have h1 := card_moved_le_of_wordVal_eq_one F φ (hR r hr)
    have h2 := folnerSet_card_le hG φ (c :: R) i.down r (List.mem_cons_of_mem _ hr)
    have h3 : (Finset.univ.filter fun x => ¬ (wordPerm F φ r) x = x).card ≤
        ((Finset.univ : Finset F).filter fun a => wordPerm F φ r a ≠ a).card :=
      Finset.card_le_card fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    have h4 : ((Finset.univ.filter fun x => ¬ (wordPerm F φ r) x = x).card : ℝ) ≤
        (r.length + 1) * (1 / ((i.down : ℝ) + 1)) * F.card := by
      refine le_trans ?_ h2
      exact_mod_cast h3.trans h1
    have hn : (0 : ℝ) < F.card := by
      exact_mod_cast (folnerSet_nonempty hG φ (c :: R) i.down).card_pos
    refine (hsNormSq_permMat_sub_one_le _).trans ?_
    rw [card_moved_doubleHom, card_prod_bool, Fintype.card_coe]
    push_cast
    calc 2 * (2 * ((Finset.univ.filter fun x => ¬ (wordPerm F φ r) x = x).card : ℝ)) /
          (2 * F.card) ≤
          2 * (2 * ((r.length + 1) * (1 / ((i.down : ℝ) + 1)) * F.card)) / (2 * F.card) := by
          gcongr
      _ = 2 * (r.length + 1) / ((i.down : ℝ) + 1) := by field_simp [hn.ne']
  · rw [wordVal_doubleLevelHom]
    exact exists_sign hG φ (c :: R) κ c hc2 hc1 List.mem_cons_self

theorem FolnerCondition.exists_unitary_sign {G : Type*} [Group G] {α : Type*}
    (hG : FolnerCondition G) (φ : α → G) (R : List (List (α × Bool)))
    (hR : ∀ r ∈ R, wordVal φ r = 1) (c : List (α × Bool))
    (hc2 : wordVal φ c * wordVal φ c = 1) (hc1 : wordVal φ c ≠ 1) :
    ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), qaModel 𝒜 ∧
      ∃ (v : α → unitary 𝒜) (T : 𝒜), (∀ r ∈ R, wordVal v r = 1) ∧ IsSelfAdjoint T ∧
        T * T = 1 ∧ T * (↑(wordVal v c) : 𝒜) * T = -(↑(wordVal v c) : 𝒜) := by
  obtain ⟨h1, T, hT1, hT2, hT3⟩ := hG.doubleLevelHom_relations φ R hR c hc2 hc1
    (linftyCoordinateMap (cardFam (doubleSet hG φ (c :: R))))
  exact ⟨_, inferInstance, (linftyCoordinateMap _).ultraproduct_qaModel levelUltrafilter, _, T,
    h1, hT1, hT2, hT3⟩

end B0127.Groups
