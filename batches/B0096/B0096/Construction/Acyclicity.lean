module

public import B0096.Construction.Collapse
public import B0096.Homology.GroupHomology

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet Pointwise

section Abstract

variable {k : Type*} [Field k] {C C' : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
  [∀ n, AddCommGroup (C' n)] [∀ n, Module k (C' n)]

theorem isExactOnKernelAt_succ {d : ∀ n, C (n + 1) →ₗ[k] C n} {κ : ∀ n, C n →ₗ[k] C' n}
    (P : ∀ n, C n →ₗ[k] C n) (s : ∀ n, C' n →ₗ[k] C n) (Φ : ∀ n, C n →ₗ[k] C (n + 1))
    (hd : IsComplex d) (n : ℕ)
    (h1 : (P (n + 1)).comp ((d (n + 1)).comp (Φ (n + 1))) =
      P (n + 1) - (s (n + 1)).comp (κ (n + 1)))
    (h2 : (Φ n).comp ((P n).comp ((d n).comp (LinearMap.id - P (n + 1)))) =
      LinearMap.id - P (n + 1))
    (h3 : (κ (n + 2)).comp (Φ (n + 1)) = 0) : IsExactOnKernelAt d κ (n + 1) := by
  intro z hκ hz
  rw [cycles_succ, LinearMap.mem_ker] at hz
  refine ⟨Φ (n + 1) z, by rw [← LinearMap.comp_apply, h3, LinearMap.zero_apply], ?_⟩
  have hu : P (n + 1) (z - d (n + 1) (Φ (n + 1) z)) = 0 := by
    have e := DFunLike.congr_fun h1 z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, hκ, map_zero, sub_zero] at e
    rw [map_sub, e, sub_self]
  have hdu : d n (z - d (n + 1) (Φ (n + 1) z)) = 0 := by
    rw [map_sub, hz, hd.apply, sub_zero]
  have e := DFunLike.congr_fun h2 (z - d (n + 1) (Φ (n + 1) z))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hu, sub_zero, hdu,
    map_zero] at e
  exact (sub_eq_zero.1 e.symm).symm

theorem isExactOnKernelAt_zero {d : ∀ n, C (n + 1) →ₗ[k] C n} {κ : ∀ n, C n →ₗ[k] C' n}
    (s : C' 0 →ₗ[k] C 0) (Φ : C 0 →ₗ[k] C 1)
    (h1 : (d 0).comp Φ = LinearMap.id - s.comp (κ 0)) (h3 : (κ 1).comp Φ = 0) :
    IsExactOnKernelAt d κ 0 := by
  intro z hκ _
  refine ⟨Φ z, by rw [← LinearMap.comp_apply, h3, LinearMap.zero_apply], ?_⟩
  have e := DFunLike.congr_fun h1 z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hκ, map_zero,
    sub_zero] at e
  exact e

end Abstract

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V} (R : ℕ)

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

local notation "𝒵" => cubeComplex r L R

section Cubes

variable {m : ℕ} (σ : Fin m → L.faces)

def IsTreeVertex (t : FreeGroup (Fin r)) : Prop :=
  ∀ j, t ∈ treeSet R (σ j).1

def IsTreeEdge (e : FreeGroup (Fin r) × Fin r) : Prop :=
  ∀ j, e.1 ∈ treeSet R (σ j).1 ∧ e.1 * FreeGroup.of e.2 ∈ treeSet R (σ j).1

variable (a : RightAngledArtinGroup (subdivisionGraph L)) (hσ : StrictAnti σ)

def horizontalCube (t : FreeGroup (Fin r)) (ht : IsTreeVertex R σ t) : (𝒵).cube m :=
  ⟨((a, t), fun j => Sum.inl (σ j)), fun _ _ hjj' => hσ hjj', fun j s hs => by
    refine ⟨?_, fun j' i hi => absurd hi Sum.inl_ne_inr⟩
    rw [← Sum.inl_injective hs]
    exact ht j⟩

def verticalLabels (i : Fin r) : Fin (m + 1) → L.faces ⊕ Fin r :=
  Fin.snoc (α := fun _ => L.faces ⊕ Fin r) (fun j => Sum.inl (σ j)) (Sum.inr i)

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem verticalLabels_last (i : Fin r) : verticalLabels σ i (Fin.last m) = Sum.inr i :=
  Fin.snoc_last (α := fun _ => L.faces ⊕ Fin r) _ _

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem verticalLabels_castSucc (i : Fin r) (j : Fin m) :
    verticalLabels σ i j.castSucc = Sum.inl (σ j) :=
  Fin.snoc_castSucc (α := fun _ => L.faces ⊕ Fin r) _ _ _

def verticalCube (e : FreeGroup (Fin r) × Fin r) (he : IsTreeEdge R σ e) : (𝒵).cube (m + 1) :=
  ⟨((a, e.1), verticalLabels σ e.2), fun j j' hjj' => by
      induction j' using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hjj' (lt_irrefl _)
        | cast j =>
          change LabelPrecedes L (verticalLabels σ e.2 j.castSucc)
            (verticalLabels σ e.2 (Fin.last m))
          rw [verticalLabels_castSucc, verticalLabels_last]
          exact trivial
      | cast j' =>
        induction j using Fin.lastCases with
        | last => exact absurd hjj' (not_lt.2 (Fin.le_last _))
        | cast j =>
          change LabelPrecedes L (verticalLabels σ e.2 j.castSucc)
            (verticalLabels σ e.2 j'.castSucc)
          rw [verticalLabels_castSucc, verticalLabels_castSucc]
          exact hσ (Fin.castSucc_lt_castSucc_iff.1 hjj'),
    fun j s hs => by
      change verticalLabels σ e.2 j = Sum.inl s at hs
      change e.1 ∈ treeSet R s.1 ∧ ∀ (j' : Fin (m + 1)) (i : Fin r),
        verticalLabels σ e.2 j' = Sum.inr i → e.1 * FreeGroup.of i ∈ treeSet R s.1
      induction j using Fin.lastCases with
      | last => simp [verticalLabels_last] at hs
      | cast j =>
        simp only [verticalLabels_castSucc, Sum.inl.injEq] at hs
        subst hs
        refine ⟨(he j).1, fun j' i hi => ?_⟩
        induction j' using Fin.lastCases with
        | last =>
          simp only [verticalLabels_last, Sum.inr.injEq] at hi
          subst hi
          exact (he j).2
        | cast j' => simp [verticalLabels_castSucc] at hi⟩

omit [DecidableEq V] in
theorem isHorizontal_horizontalCube (t : FreeGroup (Fin r)) (ht : IsTreeVertex R σ t) :
    IsHorizontal R (horizontalCube R σ a hσ t ht) :=
  fun _ => rfl

omit [DecidableEq V] in
theorem verticalCube_last (e : FreeGroup (Fin r) × Fin r) (he : IsTreeEdge R σ e) :
    (verticalCube R σ a hσ e he).1.2 (Fin.last m) = Sum.inr e.2 :=
  verticalLabels_last σ e.2

omit [DecidableEq V] in
theorem not_isHorizontal_verticalCube (e : FreeGroup (Fin r) × Fin r) (he : IsTreeEdge R σ e) :
    ¬ IsHorizontal R (verticalCube R σ a hσ e he) := by
  intro h
  have := h (Fin.last m)
  rw [verticalCube_last] at this
  exact Bool.false_ne_true this

omit [DecidableEq V] in
omit [DecidableEq V] in
theorem isTreeVertex_fst {e : FreeGroup (Fin r) × Fin r} (he : IsTreeEdge R σ e) :
    IsTreeVertex R σ e.1 :=
  fun j => (he j).1

omit [DecidableEq V] in
theorem isTreeVertex_snd {e : FreeGroup (Fin r) × Fin r} (he : IsTreeEdge R σ e) :
    IsTreeVertex R σ (e.1 * FreeGroup.of e.2) :=
  fun j => (he j).2

omit [DecidableEq V] in
theorem isTreeVertex_end {e : FreeGroup (Fin r) × Fin r} (he : IsTreeEdge R σ e) (b : Bool) :
    IsTreeVertex R σ (e.1 * cond b (FreeGroup.of e.2) 1) := fun j => by
  cases b
  · simpa using (he j).1
  · simpa using (he j).2

omit [DecidableEq V] in
theorem face_last_verticalCube (e : FreeGroup (Fin r) × Fin r) (he : IsTreeEdge R σ e)
    (b : Bool) : (𝒵).face (Fin.last m) b (verticalCube R σ a hσ e he) =
      horizontalCube R σ a hσ _ (isTreeVertex_end R σ he b) := by
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun j => ?_)
  · change (a, e.1) * cond b (cubeGenerator L (verticalLabels σ e.2 (Fin.last m))) 1 =
      (a, e.1 * cond b (FreeGroup.of e.2) 1)
    rw [verticalLabels_last]
    cases b <;> simp [cubeGenerator]
  · change verticalLabels σ e.2 ((Fin.last m).succAbove j) = Sum.inl (σ j)
    rw [Fin.succAbove_last, verticalLabels_castSucc]

omit [DecidableEq V] in
theorem not_isHorizontal_face_verticalCube (e : FreeGroup (Fin r) × Fin r)
    (he : IsTreeEdge R σ e) (i : Fin m) (b : Bool) :
    ¬ IsHorizontal R ((𝒵).face i.castSucc b (verticalCube R σ a hσ e he)) :=
  not_isHorizontal_face R (verticalCube_last R σ a hσ e he) (Fin.castSucc_lt_last i).ne b

end Cubes

variable (k : Type) [Field k]

open Classical in
def horizontalProjection (n : ℕ) : ((𝒵).cube n →₀ k) →ₗ[k] ((𝒵).cube n →₀ k) :=
  linearCombination k fun x => if IsHorizontal R x then single x 1 else 0

omit [DecidableEq V] in
theorem horizontalProjection_single_of_isHorizontal {n : ℕ} {x : (𝒵).cube n}
    (h : IsHorizontal R x) : horizontalProjection R k n (single x 1) = single x 1 := by
  classical
  rw [horizontalProjection, linearCombination_single, one_smul, ite_eq_left h]

omit [DecidableEq V] in
theorem horizontalProjection_single_of_not_isHorizontal {n : ℕ} {x : (𝒵).cube n}
    (h : ¬ IsHorizontal R x) : horizontalProjection R k n (single x 1) = 0 := by
  classical
  rw [horizontalProjection, linearCombination_single, one_smul, ite_eq_right h]

section Lifts

variable {m : ℕ} (σ : Fin m → L.faces) (a : RightAngledArtinGroup (subdivisionGraph L))
  (hσ : StrictAnti σ)

open Classical in
def vertexLift : (FreeGroup (Fin r) →₀ k) →ₗ[k] ((𝒵).cube m →₀ k) :=
  linearCombination k fun t =>
    if h : IsTreeVertex R σ t then single (horizontalCube R σ a hσ t h) 1 else 0

open Classical in
def edgeLift : (FreeGroup (Fin r) × Fin r →₀ k) →ₗ[k] ((𝒵).cube (m + 1) →₀ k) :=
  linearCombination k fun e =>
    if h : IsTreeEdge R σ e then single (verticalCube R σ a hσ e h) 1 else 0

omit [DecidableEq V] in
theorem vertexLift_single {t : FreeGroup (Fin r)} (h : IsTreeVertex R σ t) :
    vertexLift R k σ a hσ (single t 1) = single (horizontalCube R σ a hσ t h) 1 := by
  classical
  rw [vertexLift, linearCombination_single, one_smul, dite_eq_left h]

omit [DecidableEq V] in
theorem edgeLift_single {e : FreeGroup (Fin r) × Fin r} (h : IsTreeEdge R σ e) :
    edgeLift R k σ a hσ (single e 1) = single (verticalCube R σ a hσ e h) 1 := by
  classical
  rw [edgeLift, linearCombination_single, one_smul, dite_eq_left h]

omit [DecidableEq V] in
theorem edgeLift_single_of_not {e : FreeGroup (Fin r) × Fin r} (h : ¬ IsTreeEdge R σ e) :
    edgeLift R k σ a hσ (single e 1) = 0 := by
  classical
  rw [edgeLift, linearCombination_single, one_smul, dite_eq_right h]

omit [DecidableEq V] in
theorem horizontalProjection_boundary_verticalCube (e : FreeGroup (Fin r) × Fin r)
    (he : IsTreeEdge R σ e) :
    horizontalProjection R k m (cubicalBoundary k 𝒵 m (single (verticalCube R σ a hσ e he) 1)) =
      (-1 : k) ^ m • vertexLift R k σ a hσ (cayleyBoundary k (single e 1)) := by
  rw [cubicalBoundary_single_eq, Fin.sum_univ_castSucc, map_add, map_sum,
    Finset.sum_eq_zero fun i _ => by
      rw [map_smul, map_sub, horizontalProjection_single_of_not_isHorizontal R k
        (not_isHorizontal_face_verticalCube R σ a hσ e he i true),
        horizontalProjection_single_of_not_isHorizontal R k
        (not_isHorizontal_face_verticalCube R σ a hσ e he i false), sub_self, smul_zero],
    zero_add, map_smul, map_sub, face_last_verticalCube, face_last_verticalCube,
    horizontalProjection_single_of_isHorizontal R k (isHorizontal_horizontalCube R σ a hσ _ _),
    horizontalProjection_single_of_isHorizontal R k (isHorizontal_horizontalCube R σ a hσ _ _),
    cayleyBoundary_single, one_smul, map_sub,
    vertexLift_single R k σ a hσ (t := e.1 * FreeGroup.of e.2) (isTreeVertex_snd R σ he),
    vertexLift_single R k σ a hσ (t := e.1) (isTreeVertex_fst R σ he), Fin.val_last]
  simp only [Bool.cond_true, Bool.cond_false, mul_one]

omit [DecidableEq V] in
theorem horizontalProjection_boundary_edgeLift {w : FreeGroup (Fin r) × Fin r →₀ k}
    (hw : w ∈ supported k k {e | IsTreeEdge R σ e}) :
    horizontalProjection R k m (cubicalBoundary k 𝒵 m (edgeLift R k σ a hσ w)) =
      (-1 : k) ^ m • vertexLift R k σ a hσ (cayleyBoundary k w) := by
  refine eq_of_supported ((horizontalProjection R k m).comp ((cubicalBoundary k 𝒵 m).comp
    (edgeLift R k σ a hσ))) (((-1 : k) ^ m) • (vertexLift R k σ a hσ).comp (cayleyBoundary k))
    (fun e he => ?_) hw
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [edgeLift_single R k σ a hσ he, horizontalProjection_boundary_verticalCube]

omit [DecidableEq V] in
theorem collapse_edgeLift (w : FreeGroup (Fin r) × Fin r →₀ k) :
    collapse R k (m + 1) (edgeLift R k σ a hσ w) = 0 := by
  classical
  have hc : (collapse R k (m + 1)).comp (edgeLift R k σ a hσ) = 0 :=
    linearMap_ext_single fun (e : FreeGroup (Fin r) × Fin r) => by
      rw [LinearMap.comp_apply, LinearMap.zero_apply]
      by_cases h : IsTreeEdge R σ e
      · rw [edgeLift_single R k σ a hσ h]
        exact collapse_single_of_not_isHorizontal R k (not_isHorizontal_verticalCube R σ a hσ e h)
      · rw [edgeLift_single_of_not R k σ a hσ h, map_zero]
  exact DFunLike.congr_fun hc w

end Lifts

variable (hL : IsInvariant (FreeGroup (Fin r)) L)

open Classical in
def verticalMap (n : ℕ) : ((𝒵).cube n →₀ k) →ₗ[k] ((𝒵).cube (n + 1) →₀ k) :=
  linearCombination k fun x =>
    if h : IsHorizontal R x then
      ((-1 : k) ^ n) • edgeLift R k (toSalvetti R x h).1.2 x.1.1.1 (toSalvetti R x h).2
        (foxDerivative k x.1.1.2 - foxDerivative k (chainBase hL (toSalvetti R x h).1.2))
    else 0

theorem verticalMap_horizontalCube {m : ℕ} (σ : Fin m → L.faces)
    (a : RightAngledArtinGroup (subdivisionGraph L)) (hσ : StrictAnti σ) (t : FreeGroup (Fin r))
    (ht : IsTreeVertex R σ t) :
    verticalMap R k hL m (single (horizontalCube R σ a hσ t ht) 1) =
      ((-1 : k) ^ m) •
        edgeLift R k σ a hσ (foxDerivative k t - foxDerivative k (chainBase hL σ)) := by
  classical
  rw [verticalMap, linearCombination_single, one_smul,
    dite_eq_left (isHorizontal_horizontalCube R σ a hσ t ht)]
  rfl

theorem verticalMap_single_of_not_isHorizontal {n : ℕ} {x : (𝒵).cube n}
    (h : ¬ IsHorizontal R x) : verticalMap R k hL n (single x 1) = 0 := by
  classical
  rw [verticalMap, linearCombination_single, one_smul, dite_eq_right h]

omit [DecidableEq V] in
theorem eq_horizontalCube {n : ℕ} (x : (𝒵).cube n) (h : IsHorizontal R x) :
    ∃ (σ : Fin n → L.faces) (a : RightAngledArtinGroup (subdivisionGraph L)) (hσ : StrictAnti σ)
      (t : FreeGroup (Fin r)) (ht : IsTreeVertex R σ t), x = horizontalCube R σ a hσ t ht := by
  refine ⟨(toSalvetti R x h).1.2, x.1.1.1, (toSalvetti R x h).2, x.1.1.2, fun j => ?_,
    Subtype.ext (Prod.ext rfl (funext fun j => (Sum.inl_getLeft _ _).symm))⟩
  have hj := Sum.inl_getLeft (x.1.2 j) (h j)
  exact (x.2.2 j _ hj.symm).1

theorem exists_eq_verticalCube {n : ℕ} (y : (𝒵).cube (n + 1)) (h : ¬ IsHorizontal R y) :
    ∃ (a : RightAngledArtinGroup (subdivisionGraph L)) (σ : Fin n → L.faces) (hσ : StrictAnti σ)
      (e : FreeGroup (Fin r) × Fin r) (he : IsTreeEdge R σ e), y = verticalCube R σ a hσ e he := by
  obtain ⟨p, i, hp⟩ := exists_eq_inr_of_not_isHorizontal R h
  have hpl : p = Fin.last n := by
    by_contra hne
    have := y.2.1 p (Fin.last n) (lt_of_le_of_ne (Fin.le_last p) hne)
    rw [hp] at this
    exact this
  subst hpl
  have hl : ∀ j : Fin n, (y.1.2 j.castSucc).isLeft = true := fun j => by
    rcases hj : y.1.2 j.castSucc with s | i'
    · rfl
    · exact absurd (eq_of_inr_of_inr y.2 hj hp) (Fin.castSucc_lt_last j).ne
  let σ : Fin n → L.faces := fun j => (y.1.2 j.castSucc).getLeft (hl j)
  have hσj : ∀ j, y.1.2 j.castSucc = Sum.inl (σ j) := fun j => (Sum.inl_getLeft _ _).symm
  have hσ : StrictAnti σ := fun j j' hjj' => by
    have := y.2.1 j.castSucc j'.castSucc (Fin.castSucc_lt_castSucc_iff.2 hjj')
    rw [hσj, hσj] at this
    exact this
  refine ⟨y.1.1.1, σ, hσ, (y.1.1.2, i),
    fun j => ⟨(y.2.2 _ _ (hσj j)).1, (y.2.2 _ _ (hσj j)).2 _ _ hp⟩, ?_⟩
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  induction j using Fin.lastCases with
  | last => exact hp.trans (verticalLabels_last σ i).symm
  | cast j => exact (hσj j).trans (verticalLabels_castSucc σ i j).symm

theorem isTreeVertex_chainBase {m : ℕ} {σ : Fin m → L.faces} (hσ : StrictAnti σ) :
    IsTreeVertex R σ (chainBase hL σ) :=
  fun j => chainBase_mem R hL hσ j

theorem liftCube_toSalvetti {m : ℕ} (σ : Fin m → L.faces)
    (a : RightAngledArtinGroup (subdivisionGraph L)) (hσ : StrictAnti σ) (t : FreeGroup (Fin r))
    (ht : IsTreeVertex R σ t) :
    liftCube R hL (toSalvetti R (horizontalCube R σ a hσ t ht)
      (isHorizontal_horizontalCube R σ a hσ t ht)) =
      horizontalCube R σ a hσ (chainBase hL σ) (isTreeVertex_chainBase R hL hσ) :=
  rfl

theorem neg_one_pow_smul_smul {M : Type*} [AddCommGroup M] [Module k M] (n : ℕ) (x : M) :
    (-1 : k) ^ n • (-1 : k) ^ n • x = x := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

variable {R₀ : ℕ} (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
    ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
  (hR : R₀ ≤ R)

include hR₀ hR in
theorem foxDerivative_sub_mem {m : ℕ} {σ : Fin m → L.faces} (hσ : StrictAnti σ)
    {t : FreeGroup (Fin r)} (ht : IsTreeVertex R σ t) :
    foxDerivative k t - foxDerivative k (chainBase hL σ) ∈
      supported k k {e | IsTreeEdge R σ e} := by
  cases m with
  | zero => exact (mem_supported k _).2 fun e _ j => j.elim0
  | succ m =>
    obtain ⟨w, hw, hwb⟩ := single_sub_mem_edgeSpan_treeSet k hR₀ hR (σ (Fin.last m)).2
      (baseVertex_mem hL (σ (Fin.last m))) t (ht (Fin.last m))
    have hD : cayleyBoundary k (foxDerivative k t - foxDerivative k (chainBase hL σ)) =
        cayleyBoundary k w := by
      rw [hwb, map_sub, cayleyBoundary_foxDerivative, cayleyBoundary_foxDerivative,
        sub_sub_sub_cancel_right]
      rfl
    rw [cayleyBoundary_injective k hD]
    exact mem_supported_mono hw fun e he j =>
      ⟨treeSet_mono (hσ.antitone (Fin.le_last j)) he.1,
        treeSet_mono (hσ.antitone (Fin.le_last j)) he.2⟩

include hR₀ hR in
theorem horizontalProjection_boundary_verticalMap (n : ℕ) :
    (horizontalProjection R k n).comp ((cubicalBoundary k 𝒵 n).comp (verticalMap R k hL n)) =
      horizontalProjection R k n - (liftMap R k hL n).comp (collapse R k n) := by
  classical
  refine linearMap_ext_single fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply]
  by_cases h : IsHorizontal R x
  · obtain ⟨σ, a, hσ, t, ht, rfl⟩ := eq_horizontalCube R x h
    rw [verticalMap_horizontalCube, map_smul, map_smul,
      horizontalProjection_boundary_edgeLift R k σ a hσ
        (foxDerivative_sub_mem R k hL hR₀ hR hσ ht), neg_one_pow_smul_smul, map_sub,
      cayleyBoundary_foxDerivative, cayleyBoundary_foxDerivative, sub_sub_sub_cancel_right,
      map_sub, vertexLift_single R k σ a hσ ht,
      vertexLift_single R k σ a hσ (isTreeVertex_chainBase R hL hσ),
      horizontalProjection_single_of_isHorizontal R k (isHorizontal_horizontalCube R σ _ hσ _ _),
      collapse_single_of_isHorizontal R k (isHorizontal_horizontalCube R σ _ hσ _ _), liftMap,
      lmapDomain_apply, mapDomain_single, liftCube_toSalvetti]
  · rw [verticalMap_single_of_not_isHorizontal R k hL h, map_zero, map_zero,
      horizontalProjection_single_of_not_isHorizontal R k h,
      collapse_single_of_not_isHorizontal R k h, map_zero, sub_zero]

theorem verticalMap_horizontalProjection_boundary (m : ℕ) :
    (verticalMap R k hL m).comp ((horizontalProjection R k m).comp ((cubicalBoundary k 𝒵 m).comp
      (LinearMap.id - horizontalProjection R k (m + 1)))) =
      LinearMap.id - horizontalProjection R k (m + 1) := by
  classical
  refine linearMap_ext_single fun y => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  by_cases h : IsHorizontal R y
  · rw [horizontalProjection_single_of_isHorizontal R k h, sub_self, map_zero, map_zero, map_zero]
  · rw [horizontalProjection_single_of_not_isHorizontal R k h, sub_zero]
    obtain ⟨a, σ, hσ, e, he, rfl⟩ := exists_eq_verticalCube R y h
    rw [horizontalProjection_boundary_verticalCube, cayleyBoundary_single, one_smul, map_sub,
      vertexLift_single R k σ _ hσ (t := e.1 * FreeGroup.of e.2) (isTreeVertex_snd R σ he),
      vertexLift_single R k σ _ hσ (t := e.1) (isTreeVertex_fst R σ he), map_smul, map_sub,
      verticalMap_horizontalCube, verticalMap_horizontalCube, ← smul_sub, ← map_sub,
      neg_one_pow_smul_smul, sub_sub_sub_cancel_right, foxDerivative_mul, foxDerivative_of,
      add_sub_cancel_left, leftTranslation_single, mul_one, edgeLift_single R k σ _ hσ he]

theorem collapse_verticalMap (m : ℕ) :
    (collapse R k (m + 1)).comp (verticalMap R k hL m) = 0 := by
  classical
  refine linearMap_ext_single fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases h : IsHorizontal R x
  · rw [verticalMap, linearCombination_single, one_smul, dite_eq_left h, map_smul,
      collapse_edgeLift, smul_zero]
  · rw [verticalMap_single_of_not_isHorizontal R k hL h, map_zero]

omit [DecidableEq V] in
theorem horizontalProjection_zero :
    horizontalProjection (r := r) (L := L) R k 0 = LinearMap.id :=
  linearMap_ext_single fun x => horizontalProjection_single_of_isHorizontal R k
    (x := x) fun j => j.elim0

include hL hR₀ hR in
theorem isExactOnKernelAt_collapse (n : ℕ) :
    IsExactOnKernelAt (C := fun n => (𝒵).cube n →₀ k) (cubicalBoundary k 𝒵)
      (collapse R k) n := by
  cases n with
  | zero =>
    refine isExactOnKernelAt_zero (liftMap R k hL 0) (verticalMap R k hL 0) ?_
      (collapse_verticalMap R k hL 0)
    have := horizontalProjection_boundary_verticalMap R k hL hR₀ hR 0
    rwa [horizontalProjection_zero, LinearMap.id_comp] at this
  | succ n =>
    exact isExactOnKernelAt_succ (horizontalProjection R k) (liftMap R k hL) (verticalMap R k hL)
      (isComplex_cubicalBoundary (k := k) (X := 𝒵)) n
      (horizontalProjection_boundary_verticalMap R k hL hR₀ hR (n + 1))
      (verticalMap_horizontalProjection_boundary R k hL n) (collapse_verticalMap R k hL (n + 1))

include hL hR₀ hR in
theorem cube_exists_boundary (n : ℕ) (z : (𝒵).cube (n + 1) →₀ k)
    (hz : cubicalBoundary k 𝒵 n z = 0) : ∃ y, cubicalBoundary k 𝒵 (n + 1) y = z := by
  have h := IsChainMap.cycles_le_range (C := fun n => (𝒵).cube n →₀ k)
    (C' := fun n => (𝒴).cube n →₀ k) (isComplex_cubicalBoundary (k := k) (X := 𝒵))
    (fun n => collapse_comp_cubicalBoundary R k n) (fun n => collapse_surjective R k hL n) (n + 1)
    (isExactOnKernelAt_collapse R k hL hR₀ hR (n + 1)) (fun w hw => ?_)
  · obtain ⟨y, hy⟩ := h (show z ∈ cycles (C := fun n => (𝒵).cube n →₀ k)
      (cubicalBoundary k 𝒵) (n + 1) from hz)
    exact ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := salvetti_exists_boundary (subdivisionGraph L) (subdivisionGraph_adj_iff L)
      k n w hw
    exact ⟨y, hy⟩

omit [DecidableEq V] in
theorem augmentation_collapse (z : (𝒵).cube 0 →₀ k) :
    augmentation ((𝒴).cube 0) (collapse R k 0 z) = augmentation ((𝒵).cube 0) z := by
  have e : (augmentation ((𝒴).cube 0)).comp (collapse R k 0) = augmentation ((𝒵).cube 0) :=
    Finsupp.lhom_ext fun x c => by
      rw [LinearMap.comp_apply, show single x c = c • single x 1 from (smul_single_one _ _).symm]
      simp only [map_smul, collapse_single_of_isHorizontal R k (x := x) fun j => j.elim0,
        augmentation_single]
  exact DFunLike.congr_fun e z

include hL hR₀ hR in
theorem cube_exists_boundary_zero (z : (𝒵).cube 0 →₀ k)
    (hz : augmentation ((𝒵).cube 0) z = 0) : ∃ y, cubicalBoundary k 𝒵 0 y = z := by
  obtain ⟨w, hw⟩ := salvetti_exists_boundary_zero (subdivisionGraph L)
    (subdivisionGraph_adj_iff L) k (collapse R k 0 z) (by rw [augmentation_collapse, hz])
  obtain ⟨w', hw'⟩ := collapse_surjective R k hL 1 w
  subst hw'
  have hk : collapse R k 0 (z - cubicalBoundary k 𝒵 0 w') = 0 := by
    rw [map_sub, ← LinearMap.comp_apply, collapse_comp_cubicalBoundary, LinearMap.comp_apply, hw,
      sub_self]
  obtain ⟨y, -, hy⟩ := isExactOnKernelAt_collapse R k hL hR₀ hR 0 _ hk Submodule.mem_top
  exact ⟨y + w', by rw [map_add, hy, sub_add_cancel]⟩

end

end B0096
