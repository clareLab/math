module

public import B0096.Construction.Salvetti
public import B0096.Construction.Chains
public import B0096.Homology.Subdivision

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet Pointwise

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  (L : AbstractSimplicialComplex V)

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem subdivisionGraph_adj_iff (s t : L.faces) :
    (subdivisionGraph L).Adj s t ↔ s < t ∨ t < s :=
  Iff.rfl

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

variable {L} (R : ℕ)

local notation "𝒵" => cubeComplex r L R

theorem getLeft_eq_of_eq_inl {α β : Type*} {d : α ⊕ β} (h : d.isLeft) {s : α}
    (hs : d = Sum.inl s) : d.getLeft h = s := by
  subst hs
  rfl

def IsHorizontal {n : ℕ} (x : (𝒵).cube n) : Prop :=
  ∀ j, (x.1.2 j).isLeft = true

omit [DecidableEq V] in
theorem strictAnti_getLeft {n : ℕ} (x : (𝒵).cube n) (h : IsHorizontal R x) :
    StrictAnti fun j => (x.1.2 j).getLeft (h j) := by
  intro j j' hjj'
  have hp := x.2.1 j j' hjj'
  obtain ⟨s, hs⟩ := Sum.isLeft_iff.1 (h j)
  obtain ⟨s', hs'⟩ := Sum.isLeft_iff.1 (h j')
  change (x.1.2 j').getLeft (h j') < (x.1.2 j).getLeft (h j)
  rw [getLeft_eq_of_eq_inl (h j) hs, getLeft_eq_of_eq_inl (h j') hs']
  rw [hs, hs'] at hp
  exact hp

def toSalvetti {n : ℕ} (x : (𝒵).cube n) (h : IsHorizontal R x) : (𝒴).cube n :=
  ⟨(x.1.1.1, fun j => (x.1.2 j).getLeft (h j)), strictAnti_getLeft R x h⟩

omit [DecidableEq V] in
theorem isHorizontal_face {n : ℕ} {x : (𝒵).cube (n + 1)} (h : IsHorizontal R x)
    (i : Fin (n + 1)) (b : Bool) : IsHorizontal R ((𝒵).face i b x) :=
  fun _ => h _

omit [DecidableEq V] in
theorem toSalvetti_face {n : ℕ} {x : (𝒵).cube (n + 1)} (h : IsHorizontal R x)
    (i : Fin (n + 1)) (b : Bool) :
    toSalvetti R ((𝒵).face i b x) (isHorizontal_face R h i b) =
      (𝒴).face i b (toSalvetti R x h) := by
  obtain ⟨s, hs⟩ := Sum.isLeft_iff.1 (h i)
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change (x.1.1 * cond b (cubeGenerator L (x.1.2 i)) 1).1 =
    x.1.1.1 * cond b (PresentedGroup.of ((x.1.2 i).getLeft (h i))) 1
  rw [getLeft_eq_of_eq_inl (h i) hs, hs]
  cases b <;> simp [cubeGenerator]

theorem exists_eq_inr_of_not_isHorizontal {n : ℕ} {x : (𝒵).cube n} (h : ¬ IsHorizontal R x) :
    ∃ p i, x.1.2 p = Sum.inr i := by
  by_contra hc
  push Not at hc
  refine h fun j => ?_
  rcases hj : x.1.2 j with s | i
  · rfl
  · exact absurd hj (hc j i)

omit [DecidableEq V] in
theorem isHorizontal_of_inr {n : ℕ} {x : (𝒵).cube (n + 1)} {p : Fin (n + 1)} {i : Fin r}
    (hp : x.1.2 p = Sum.inr i) (b : Bool) : IsHorizontal R ((𝒵).face p b x) := by
  intro j
  rcases hj : x.1.2 (p.succAbove j) with s | i'
  · change (x.1.2 (p.succAbove j)).isLeft = true
    simp only [hj, Sum.isLeft_inl]
  · exact absurd (eq_of_inr_of_inr x.2 hj hp) (Fin.succAbove_ne p j)

omit [DecidableEq V] in
theorem not_isHorizontal_face {n : ℕ} {x : (𝒵).cube (n + 1)} {p : Fin (n + 1)} {i : Fin r}
    (hp : x.1.2 p = Sum.inr i) {q : Fin (n + 1)} (hq : q ≠ p) (b : Bool) :
    ¬ IsHorizontal R ((𝒵).face q b x) := by
  intro h
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hq.symm
  have := h j
  change (x.1.2 (q.succAbove j)).isLeft = true at this
  simp [hj, hp] at this

omit [DecidableEq V] in
theorem toSalvetti_face_inr {n : ℕ} {x : (𝒵).cube (n + 1)} {p : Fin (n + 1)} {i : Fin r}
    (hp : x.1.2 p = Sum.inr i) :
    toSalvetti R ((𝒵).face p true x) (isHorizontal_of_inr R hp true) =
      toSalvetti R ((𝒵).face p false x) (isHorizontal_of_inr R hp false) := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change (x.1.1 * cond true (cubeGenerator L (x.1.2 p)) 1).1 =
    (x.1.1 * cond false (cubeGenerator L (x.1.2 p)) 1).1
  rw [hp]
  simp [cubeGenerator]

variable (k : Type) [Field k]

open Classical in
def collapse (n : ℕ) : ((𝒵).cube n →₀ k) →ₗ[k] ((𝒴).cube n →₀ k) :=
  linearCombination k fun x => if h : IsHorizontal R x then single (toSalvetti R x h) 1 else 0

omit [DecidableEq V] in
theorem collapse_single_of_isHorizontal {n : ℕ} {x : (𝒵).cube n} (h : IsHorizontal R x) :
    collapse R k n (single x 1) = single (toSalvetti R x h) 1 := by
  classical
  rw [collapse, linearCombination_single, one_smul, dite_eq_left h]

omit [DecidableEq V] in
theorem collapse_single_of_not_isHorizontal {n : ℕ} {x : (𝒵).cube n} (h : ¬ IsHorizontal R x) :
    collapse R k n (single x 1) = 0 := by
  classical
  rw [collapse, linearCombination_single, one_smul, dite_eq_right h]

theorem collapse_comp_cubicalBoundary (n : ℕ) :
    (collapse R k n).comp (cubicalBoundary k 𝒵 n) =
      (cubicalBoundary k 𝒴 n).comp (collapse R k (n + 1)) := by
  classical
  refine linearMap_ext_single fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cubicalBoundary_single_eq, map_sum]
  by_cases h : IsHorizontal R x
  · rw [collapse_single_of_isHorizontal R k h, cubicalBoundary_single_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_sub, collapse_single_of_isHorizontal R k (isHorizontal_face R h i true),
      collapse_single_of_isHorizontal R k (isHorizontal_face R h i false), toSalvetti_face,
      toSalvetti_face]
  · rw [collapse_single_of_not_isHorizontal R k h, map_zero]
    obtain ⟨p, i, hp⟩ := exists_eq_inr_of_not_isHorizontal R h
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [map_smul, map_sub]
    by_cases hq : q = p
    · subst hq
      rw [collapse_single_of_isHorizontal R k (isHorizontal_of_inr R hp true),
        collapse_single_of_isHorizontal R k (isHorizontal_of_inr R hp false),
        toSalvetti_face_inr R hp, sub_self, smul_zero]
    · rw [collapse_single_of_not_isHorizontal R k (not_isHorizontal_face R hp hq true),
        collapse_single_of_not_isHorizontal R k (not_isHorizontal_face R hp hq false), sub_self,
        smul_zero]

variable (hL : IsInvariant (FreeGroup (Fin r)) L)

def faceCoordinate (s : L.faces) : FreeGroup (Fin r) :=
  @orbitCoordinate (FreeGroup (Fin r)) L.faces _ (faceAction hL) s

def faceRepresentative (s : L.faces) : L.faces :=
  @Quotient.out _ (@MulAction.orbitRel (FreeGroup (Fin r)) L.faces _ (faceAction hL))
    (@Quotient.mk _ (@MulAction.orbitRel (FreeGroup (Fin r)) L.faces _ (faceAction hL)) s)

theorem faceSmul_faceCoordinate (s : L.faces) :
    faceSmul hL (faceCoordinate hL s) (faceRepresentative hL s) = s :=
  @orbitCoordinate_smul_out (FreeGroup (Fin r)) L.faces _ (faceAction hL) s

variable (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)

theorem faceRepresentative_faceSmul (γ : FreeGroup (Fin r)) (s : L.faces) :
    faceRepresentative hL (faceSmul hL γ s) = faceRepresentative hL s := by
  unfold faceRepresentative
  congr 1
  exact @mk_smul_eq (FreeGroup (Fin r)) L.faces _ (faceAction hL) γ s

include hfree in
theorem faceCoordinate_faceSmul (γ : FreeGroup (Fin r)) (s : L.faces) :
    faceCoordinate hL (faceSmul hL γ s) = γ * faceCoordinate hL s :=
  @orbitCoordinate_smul (FreeGroup (Fin r)) L.faces _ (faceAction hL)
    (fun _ t h => (faceSmul_injective hL hfree t).eq_iff.1 (h.trans (faceSmul_one hL t).symm))
    γ s

def faceVertex (u : L.faces) : V :=
  (L.isRelLowerSet_faces u.2).1.choose

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem faceVertex_mem (u : L.faces) : faceVertex u ∈ u.1 :=
  (L.isRelLowerSet_faces u.2).1.choose_spec

def baseVertex (s : L.faces) : V :=
  faceCoordinate hL s • faceVertex (faceRepresentative hL s)

theorem baseVertex_mem (s : L.faces) : baseVertex hL s ∈ s.1 := by
  have h := congrArg Subtype.val (faceSmul_faceCoordinate hL s)
  change faceCoordinate hL s • (faceRepresentative hL s).1 = s.1 at h
  rw [← h]
  exact Finset.smul_mem_smul_finset (faceVertex_mem _)

include hfree in
theorem baseVertex_faceSmul (γ : FreeGroup (Fin r)) (s : L.faces) :
    baseVertex hL (faceSmul hL γ s) = γ • baseVertex hL s := by
  unfold baseVertex
  rw [faceCoordinate_faceSmul hL hfree, mul_smul, faceRepresentative_faceSmul hL γ s]

def basePoint (s : L.faces) : FreeGroup (Fin r) :=
  orbitCoordinate (baseVertex hL s)

theorem basePoint_mem (s : L.faces) : basePoint hL s ∈ treeSet R s.1 :=
  orbitCoordinate_mem_treeSet (baseVertex_mem hL s)

include hfree in
theorem basePoint_faceSmul (γ : FreeGroup (Fin r)) (s : L.faces) :
    basePoint hL (faceSmul hL γ s) = γ * basePoint hL s := by
  unfold basePoint
  rw [baseVertex_faceSmul hL hfree, orbitCoordinate_smul hfree]

def chainBase : ∀ {n : ℕ}, (Fin n → L.faces) → FreeGroup (Fin r)
  | 0, _ => 1
  | _ + 1, σ => basePoint hL (σ (Fin.last _))

theorem chainBase_mem {n : ℕ} {σ : Fin n → L.faces} (hσ : StrictAnti σ) (j : Fin n) :
    chainBase hL σ ∈ treeSet R (σ j).1 := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    exact treeSet_mono (hσ.antitone (Fin.le_last j)) (basePoint_mem R hL _)

include hfree in
theorem chainBase_faceSmul {n : ℕ} (γ : FreeGroup (Fin r)) (σ : Fin (n + 1) → L.faces) :
    chainBase hL (fun j => faceSmul hL γ (σ j)) = γ * chainBase hL σ :=
  basePoint_faceSmul hL hfree γ _

def liftCube {n : ℕ} (y : (𝒴).cube n) : (𝒵).cube n :=
  ⟨((y.1.1, chainBase hL y.1.2), fun j => Sum.inl (y.1.2 j)),
    fun j j' hjj' => y.2 hjj', fun j s hs => by
      refine ⟨?_, fun j' i hi => absurd hi Sum.inl_ne_inr⟩
      rw [← Sum.inl_injective hs]
      exact chainBase_mem R hL y.2 j⟩

theorem isHorizontal_liftCube {n : ℕ} (y : (𝒴).cube n) : IsHorizontal R (liftCube R hL y) :=
  fun _ => rfl

theorem toSalvetti_liftCube {n : ℕ} (y : (𝒴).cube n) :
    toSalvetti R (liftCube R hL y) (isHorizontal_liftCube R hL y) = y :=
  rfl

def liftMap (n : ℕ) : ((𝒴).cube n →₀ k) →ₗ[k] ((𝒵).cube n →₀ k) :=
  lmapDomain k k (liftCube R hL)

theorem collapse_liftMap (n : ℕ) (w : (𝒴).cube n →₀ k) :
    collapse R k n (liftMap R k hL n w) = w := by
  have e : (collapse R k n).comp (liftMap R k hL n) = LinearMap.id :=
    linearMap_ext_single fun y => by
      rw [LinearMap.comp_apply, liftMap, lmapDomain_apply, mapDomain_single,
        collapse_single_of_isHorizontal R k (isHorizontal_liftCube R hL y), toSalvetti_liftCube,
        LinearMap.id_apply]
  exact DFunLike.congr_fun e w

include hL in
theorem collapse_surjective (n : ℕ) : Function.Surjective (collapse (r := r) (L := L) R k n) :=
  fun w => ⟨liftMap R k hL n w, collapse_liftMap R k hL n w⟩

variable (Γ' : Subgroup (FreeGroup (Fin r)))

def salvettiSmul {n : ℕ} (g : SemidirectGroup hL Γ') (y : (𝒴).cube n) : (𝒴).cube n :=
  ⟨(g.left * artinAction L hL g.right y.1.1, fun j => faceSmul hL g.right (y.1.2 j)),
    fun i j hij => by
      change (g.right : FreeGroup (Fin r)) • (y.1.2 j).1 <
        (g.right : FreeGroup (Fin r)) • (y.1.2 i).1
      rw [smul_finset_lt_smul_finset_iff]
      exact y.2 hij⟩

theorem salvettiSmul_one {n : ℕ} (y : (𝒴).cube n) : salvettiSmul hL Γ' 1 y = y :=
  Subtype.ext (Prod.ext (by simp [salvettiSmul]) (funext fun j => by
    simp [salvettiSmul, faceSmul_one]))

theorem salvettiSmul_mul {n : ℕ} (g h : SemidirectGroup hL Γ') (y : (𝒴).cube n) :
    salvettiSmul hL Γ' (g * h) y = salvettiSmul hL Γ' g (salvettiSmul hL Γ' h y) :=
  Subtype.ext (Prod.ext (by simp [salvettiSmul, mul_assoc, MulAut.mul_apply])
    (funext fun j => by simp [salvettiSmul, faceSmul_mul]))

instance salvettiMulAction (n : ℕ) : MulAction (SemidirectGroup hL Γ') ((𝒴).cube n) where
  smul := salvettiSmul hL Γ'
  one_smul := salvettiSmul_one hL Γ'
  mul_smul := salvettiSmul_mul hL Γ'

theorem salvetti_smul_val' {n : ℕ} (g : SemidirectGroup hL Γ') (y : (𝒴).cube n) :
    (g • y).1 = (g.left * artinAction L hL g.right y.1.1, fun j => faceSmul hL g.right (y.1.2 j)) :=
  rfl

theorem salvetti_face_smul' {n : ℕ} (i : Fin (n + 1)) (b : Bool) (g : SemidirectGroup hL Γ')
    (y : (𝒴).cube (n + 1)) : (𝒴).face i b (g • y) = g • (𝒴).face i b y := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change g.left * artinAction L hL g.right y.1.1 *
      cond b (PresentedGroup.of (faceSmul hL g.right (y.1.2 i))) 1 =
    g.left * artinAction L hL g.right (y.1.1 * cond b (PresentedGroup.of (y.1.2 i)) 1)
  cases b <;> simp [artinAction_of, faceSmul, mul_assoc]

theorem isEquivariant_salvettiBoundary (n : ℕ) :
    IsEquivariant (H := SemidirectGroup hL Γ') (cubicalBoundary k 𝒴 n) :=
  isEquivariant_cubicalBoundary (fun i b g y => salvetti_face_smul' hL Γ' i b g y) n

instance cubeMulAction [hf : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]
    (n : ℕ) : MulAction (SemidirectGroup hL Γ') ((𝒵).cube n) :=
  cubeAction hL Γ' R hf.out n

variable [hf : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]

theorem cube_smul_val {n : ℕ} (g : SemidirectGroup hL Γ') (x : (𝒵).cube n) :
    (g • x).1 = (vertexSmul hL Γ' g x.1.1, labelSmul hL g.right ∘ x.1.2) :=
  rfl

theorem cube_face_smul {n : ℕ} (i : Fin (n + 1)) (b : Bool) (g : SemidirectGroup hL Γ')
    (x : (𝒵).cube (n + 1)) : (𝒵).face i b (g • x) = g • (𝒵).face i b x :=
  isEquivariantFace_cubeComplex hL Γ' R hf.out i b g x

theorem isEquivariant_cubeBoundary (n : ℕ) :
    IsEquivariant (H := SemidirectGroup hL Γ') (cubicalBoundary k 𝒵 n) :=
  isEquivariant_cubicalBoundary (fun i b g x => cube_face_smul R hL Γ' i b g x) n

theorem isHorizontal_smul {n : ℕ} (g : SemidirectGroup hL Γ') (x : (𝒵).cube n) :
    IsHorizontal R (g • x) ↔ IsHorizontal R x := by
  refine forall_congr' fun j => ?_
  change (labelSmul hL g.right (x.1.2 j)).isLeft = true ↔ (x.1.2 j).isLeft = true
  rcases x.1.2 j with s | i <;> rfl

theorem toSalvetti_smul {n : ℕ} (g : SemidirectGroup hL Γ') (x : (𝒵).cube n)
    (h : IsHorizontal R x) :
    toSalvetti R (g • x) ((isHorizontal_smul R hL Γ' g x).2 h) = g • toSalvetti R x h := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  obtain ⟨s, hs⟩ := Sum.isLeft_iff.1 (h j)
  have hs' : (g • x).1.2 j = Sum.inl (faceSmul hL g.right s) := by
    rw [cube_smul_val]
    change labelSmul hL g.right (x.1.2 j) = _
    rw [hs]
    rfl
  change ((g • x).1.2 j).getLeft _ = faceSmul hL g.right ((x.1.2 j).getLeft (h j))
  rw [getLeft_eq_of_eq_inl _ hs', getLeft_eq_of_eq_inl _ hs]

theorem isEquivariant_collapse (n : ℕ) :
    IsEquivariant (H := SemidirectGroup hL Γ') (collapse (r := r) (L := L) R k n) := by
  classical
  refine isEquivariant_of_single fun g x => ?_
  by_cases h : IsHorizontal R x
  · rw [collapse_single_of_isHorizontal R k ((isHorizontal_smul R hL Γ' g x).2 h),
      collapse_single_of_isHorizontal R k h, actionMap_single, toSalvetti_smul]
  · rw [collapse_single_of_not_isHorizontal R k
      (fun h' => h ((isHorizontal_smul R hL Γ' g x).1 h')),
      collapse_single_of_not_isHorizontal R k h, map_zero]

theorem liftCube_smul {n : ℕ} (g : SemidirectGroup hL Γ') (y : (𝒴).cube (n + 1)) :
    liftCube R hL (g • y) = g • liftCube R hL y := by
  apply Subtype.ext
  refine Prod.ext (Prod.ext rfl ?_) rfl
  exact chainBase_faceSmul hL hf.out g.right y.1.2

theorem isEquivariant_liftMap (n : ℕ) :
    IsEquivariant (H := SemidirectGroup hL Γ') (liftMap R k hL (n + 1)) :=
  isEquivariant_of_single fun g y => by
    rw [liftMap, lmapDomain_apply, lmapDomain_apply, mapDomain_single, mapDomain_single,
      actionMap_single, liftCube_smul]

end

end B0096
