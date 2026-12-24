module

public import B0096.Cubical.Labelled
public import B0096.Cubical.Chains
public import B0096.ArtinGroup.Basic
public import B0096.FreeGroup.Fox

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet

section Supported

variable {k : Type*} [Field k]

theorem map_mem_supported {α β : Type*} {M : Set α} {N : Set β} (f : (α →₀ k) →ₗ[k] (β →₀ k))
    (hf : ∀ x ∈ M, f (single x 1) ∈ supported k k N) {z : α →₀ k} (hz : z ∈ supported k k M) :
    f z ∈ supported k k N := by
  rw [← z.sum_single, map_finsuppSum, Finsupp.sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [← smul_single_one, map_smul]
  exact Submodule.smul_mem _ _ (hf x ((mem_supported k z).1 hz hx))

theorem eq_of_supported {α β : Type*} {M : Set α} (f g : (α →₀ k) →ₗ[k] (β →₀ k))
    (hfg : ∀ x ∈ M, f (single x 1) = g (single x 1)) {z : α →₀ k} (hz : z ∈ supported k k M) :
    f z = g z := by
  rw [← z.sum_single, map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← smul_single_one, map_smul, map_smul, hfg x ((mem_supported k z).1 hz hx)]

theorem mem_supported_mono {α : Type*} {M N : Set α} {z : α →₀ k} (hz : z ∈ supported k k M)
    (h : ∀ x ∈ M, x ∈ N) : z ∈ supported k k N :=
  supported_mono h hz

theorem eq_zero_of_mem_supported {α : Type*} {M N : Set α} {z : α →₀ k}
    (hM : z ∈ supported k k M) (hN : z ∈ supported k k N) (h : Disjoint M N) : z = 0 :=
  Submodule.disjoint_def.1 (disjoint_supported_supported h) z hM hN

theorem cubicalBoundary_mem_supported {X : PrecubicalSet} {n : ℕ} {M : Set (X.cube (n + 1))}
    {M' : Set (X.cube n)} (hM : ∀ x ∈ M, ∀ i b, X.face i b x ∈ M') {z : X.cube (n + 1) →₀ k}
    (hz : z ∈ supported k k M) : cubicalBoundary k X n z ∈ supported k k M' := by
  refine map_mem_supported _ (fun x hx => ?_) hz
  rw [cubicalBoundary_single, one_smul]
  exact Submodule.sum_mem _ fun ib _ =>
    Submodule.smul_mem _ _ (single_mem_supported k 1 (hM x hx ib.1 ib.2))

end Supported

theorem exists_maximal_mem {P : Type*} [PartialOrder P] (S : Finset P) (h : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, ¬ v < u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd h Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      refine ⟨a, Finset.mem_insert_self a ∅, fun u hu => ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hu
      subst hu
      exact lt_irrefl _
    · obtain ⟨v, hv, hmax⟩ := ih hs
      by_cases hva : v < a
      · refine ⟨a, Finset.mem_insert_self a s, fun u hu hau => ?_⟩
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact lt_irrefl _ hau
        · exact hmax u hu (hva.trans hau)
      · refine ⟨v, Finset.mem_insert_of_mem hv, fun u hu hvu => ?_⟩
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hva hvu
        · exact hmax u hu hvu

variable {P : Type} [PartialOrder P] (Gr : SimpleGraph P)
  (hGr : ∀ a b, Gr.Adj a b ↔ a < b ∨ b < a)

include hGr in
theorem commute_of_strictAnti {n : ℕ} (κ : Fin n → P) (hκ : StrictAnti κ) (j j' : Fin n) :
    Commute (PresentedGroup.of (κ j) : RightAngledArtinGroup Gr) (PresentedGroup.of (κ j')) := by
  rcases lt_trichotomy j j' with h | rfl | h
  · exact RightAngledArtinGroup.commute_of ((hGr _ _).2 (Or.inr (hκ h)))
  · exact Commute.refl _
  · exact RightAngledArtinGroup.commute_of ((hGr _ _).2 (Or.inl (hκ h)))

def salvettiComplex : PrecubicalSet :=
  cubicalCayleyComplex (fun s : P => (PresentedGroup.of s : RightAngledArtinGroup Gr))
    (fun _ _ κ => StrictAnti κ) (fun _ _ _ j _ h => h.comp_strictMono (Fin.strictMono_succAbove j))
    (fun _ _ κ h => commute_of_strictAnti Gr hGr κ h)

local notation "𝒴" => salvettiComplex Gr hGr

theorem salvettiComplex_face {n : ℕ} (j : Fin (n + 1)) (b : Bool) (x : (𝒴).cube (n + 1)) :
    ((𝒴).face j b x).1 = (x.1.1 * cond b (PresentedGroup.of (x.1.2 j)) 1, x.1.2 ∘ j.succAbove) :=
  rfl

instance (n : ℕ) : MulAction (RightAngledArtinGroup Gr) ((𝒴).cube n) where
  smul a x := ⟨(a * x.1.1, x.1.2), x.2⟩
  one_smul _ := Subtype.ext (Prod.ext (one_mul _) rfl)
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_assoc _ _ _) rfl)

theorem salvetti_smul_val {n : ℕ} (a : RightAngledArtinGroup Gr) (x : (𝒴).cube n) :
    (a • x).1 = (a * x.1.1, x.1.2) :=
  rfl

theorem salvetti_face_smul {n : ℕ} (i : Fin (n + 1)) (b : Bool) (a : RightAngledArtinGroup Gr)
    (x : (𝒴).cube (n + 1)) : (𝒴).face i b (a • x) = a • (𝒴).face i b x :=
  Subtype.ext (Prod.ext (mul_assoc _ _ _) rfl)

variable (k : Type) [Field k]

theorem isEquivariant_salvetti (n : ℕ) :
    IsEquivariant (H := RightAngledArtinGroup Gr) (cubicalBoundary k 𝒴 n) :=
  isEquivariant_cubicalBoundary (fun i b a x => salvetti_face_smul Gr hGr i b a x) n

def chainSupport (S : Set P) (n : ℕ) : Set ((𝒴).cube n) :=
  {x | ∀ j, x.1.2 j ∈ S}

theorem face_mem_chainSupport {S : Set P} {n : ℕ} {x : (𝒴).cube (n + 1)}
    (hx : x ∈ chainSupport Gr hGr S (n + 1)) (i : Fin (n + 1)) (b : Bool) :
    (𝒴).face i b x ∈ chainSupport Gr hGr S n :=
  fun _ => hx _

theorem cubicalBoundary_mem_chainSupport {S : Set P} {n : ℕ} {z : (𝒴).cube (n + 1) →₀ k}
    (hz : z ∈ supported k k (chainSupport Gr hGr S (n + 1))) :
    cubicalBoundary k 𝒴 n z ∈ supported k k (chainSupport Gr hGr S n) :=
  cubicalBoundary_mem_supported (fun _ hx i b => face_mem_chainSupport Gr hGr hx i b) hz

def IsAcyclicOn (S : Set P) (m : ℕ) : Prop :=
  ∀ z ∈ supported k k (chainSupport Gr hGr S (m + 1)), cubicalBoundary k 𝒴 m z = 0 →
    ∃ y ∈ supported k k (chainSupport Gr hGr S (m + 2)), cubicalBoundary k 𝒴 (m + 1) y = z

section Prepend

variable (v : P)

theorem strictAnti_cons {n : ℕ} {τ : Fin n → P} (hτ : StrictAnti τ) (h : ∀ j, τ j < v) :
    StrictAnti (Fin.cons v τ : Fin (n + 1) → P) := by
  intro i j hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero _)
  | succ j =>
    induction i using Fin.cases with
    | zero => simpa using h j
    | succ i => simpa using hτ (Fin.succ_lt_succ_iff.1 hij)

def prependCube {n : ℕ} (x : (𝒴).cube n) (h : ∀ j, x.1.2 j < v) : (𝒴).cube (n + 1) :=
  ⟨(x.1.1, Fin.cons v x.1.2), strictAnti_cons v x.2 h⟩

def belowSet (n : ℕ) : Set ((𝒴).cube n) :=
  {x | ∀ j, x.1.2 j < v}

open Classical in
def prepend (n : ℕ) : ((𝒴).cube n →₀ k) →ₗ[k] ((𝒴).cube (n + 1) →₀ k) :=
  linearCombination k fun x =>
    if h : ∀ j, x.1.2 j < v then single (prependCube Gr hGr v x h) 1 else 0

theorem prepend_single {n : ℕ} (x : (𝒴).cube n) (h : ∀ j, x.1.2 j < v) :
    prepend Gr hGr k v n (single x 1) = single (prependCube Gr hGr v x h) 1 := by
  classical
  rw [prepend, linearCombination_single, one_smul, dite_eq_left h]

def rightMulCube (a : RightAngledArtinGroup Gr) {n : ℕ} (x : (𝒴).cube n) : (𝒴).cube n :=
  ⟨(x.1.1 * a, x.1.2), x.2⟩

theorem rightMulCube_one {n : ℕ} (x : (𝒴).cube n) : rightMulCube Gr hGr 1 x = x :=
  Subtype.ext (Prod.ext (mul_one _) rfl)

def shiftFace (n : ℕ) : ((𝒴).cube n →₀ k) →ₗ[k] ((𝒴).cube n →₀ k) :=
  linearCombination k fun x => single (rightMulCube Gr hGr (PresentedGroup.of v) x) 1 - single x 1

theorem shiftFace_single {n : ℕ} (x : (𝒴).cube n) :
    shiftFace Gr hGr k v n (single x 1) =
      single (rightMulCube Gr hGr (PresentedGroup.of v) x) 1 - single x 1 := by
  rw [shiftFace, linearCombination_single, one_smul]

theorem face_zero_prependCube {n : ℕ} (x : (𝒴).cube n) (h : ∀ j, x.1.2 j < v) (b : Bool) :
    (𝒴).face 0 b (prependCube Gr hGr v x h) =
      rightMulCube Gr hGr (cond b (PresentedGroup.of v) 1) x := by
  apply Subtype.ext
  rw [salvettiComplex_face]
  refine Prod.ext rfl ?_
  funext j
  simp [prependCube, Fin.succAbove_zero, rightMulCube]

theorem face_succ_prependCube {n : ℕ} (x : (𝒴).cube (n + 1)) (h : ∀ j, x.1.2 j < v)
    (i : Fin (n + 1)) (b : Bool) :
    (𝒴).face i.succ b (prependCube Gr hGr v x h) =
      prependCube Gr hGr v ((𝒴).face i b x) (fun _ => h _) := by
  apply Subtype.ext
  rw [salvettiComplex_face]
  refine Prod.ext (by simp [prependCube, salvettiComplex_face]) ?_
  funext j
  induction j using Fin.cases with
  | zero => simp [prependCube]
  | succ j => simp [prependCube, salvettiComplex_face, Fin.succ_succAbove_succ]

theorem cubicalBoundary_prepend {n : ℕ} {w : (𝒴).cube (n + 1) →₀ k}
    (hw : w ∈ supported k k (belowSet Gr hGr v (n + 1))) :
    cubicalBoundary k 𝒴 (n + 1) (prepend Gr hGr k v (n + 1) w) =
      shiftFace Gr hGr k v (n + 1) w - prepend Gr hGr k v n (cubicalBoundary k 𝒴 n w) := by
  refine eq_of_supported ((cubicalBoundary k 𝒴 (n + 1)).comp (prepend Gr hGr k v (n + 1)))
    (shiftFace Gr hGr k v (n + 1) - (prepend Gr hGr k v n).comp (cubicalBoundary k 𝒴 n))
    (fun x hx => ?_) hw
  have hx' : ∀ j, x.1.2 j < v := hx
  have e1 : ∀ i b, prepend Gr hGr k v n (single ((𝒴).face i b x) 1) =
      single ((𝒴).face i.succ b (prependCube Gr hGr v x hx')) 1 := fun i b => by
    rw [prepend_single Gr hGr k v ((𝒴).face i b x) (fun _ => hx' _), face_succ_prependCube]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply]
  rw [prepend_single Gr hGr k v x hx', cubicalBoundary_single_eq, Fin.sum_univ_succ,
    cubicalBoundary_single_eq, map_sum, shiftFace_single, face_zero_prependCube,
    face_zero_prependCube, Bool.cond_true, Bool.cond_false, rightMulCube_one]
  simp only [map_smul, map_sub, e1, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, one_smul,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib]
  abel

end Prepend

section Step

open Classical

variable (v : P)

def startSet (n : ℕ) : Set ((𝒴).cube (n + 1)) :=
  {x | x.1.2 0 = v}

theorem prependCube_face_zero {n : ℕ} (x : (𝒴).cube (n + 1)) (hx : x.1.2 0 = v)
    (h : ∀ j, ((𝒴).face 0 false x).1.2 j < v) :
    prependCube Gr hGr v ((𝒴).face 0 false x) h = x := by
  apply Subtype.ext
  refine Prod.ext (mul_one _) ?_
  funext j
  induction j using Fin.cases with
  | zero => exact hx.symm
  | succ j => simp [prependCube, salvettiComplex_face, Fin.succAbove_zero]

theorem face_zero_lt {n : ℕ} (x : (𝒴).cube (n + 1)) (j : Fin n) :
    ((𝒴).face 0 false x).1.2 j < x.1.2 0 :=
  x.2 (Fin.succ_pos j)

theorem prepend_mapDomain {n : ℕ} {z : (𝒴).cube (n + 1) →₀ k}
    (hz : z ∈ supported k k (startSet Gr hGr v n)) :
    prepend Gr hGr k v n (lmapDomain k k ((𝒴).face 0 false) z) = z := by
  refine eq_of_supported ((prepend Gr hGr k v n).comp (lmapDomain k k ((𝒴).face 0 false)))
    LinearMap.id (fun x hx => ?_) hz
  have hx' : x.1.2 0 = v := hx
  have h : ∀ j, ((𝒴).face 0 false x).1.2 j < v := fun j => hx' ▸ face_zero_lt Gr hGr x j
  rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, prepend_single Gr hGr k v _ h,
    prependCube_face_zero Gr hGr v x hx', LinearMap.id_apply]

theorem mapDomain_prepend {n : ℕ} {w : (𝒴).cube n →₀ k}
    (hw : w ∈ supported k k (belowSet Gr hGr v n)) :
    lmapDomain k k ((𝒴).face 0 false) (prepend Gr hGr k v n w) = w := by
  refine eq_of_supported ((lmapDomain k k ((𝒴).face 0 false)).comp (prepend Gr hGr k v n))
    LinearMap.id (fun x hx => ?_) hw
  have hx' : ∀ j, x.1.2 j < v := hx
  rw [LinearMap.comp_apply, prepend_single Gr hGr k v x hx', lmapDomain_apply, mapDomain_single,
    face_zero_prependCube, LinearMap.id_apply]
  congr 1
  exact Subtype.ext (Prod.ext (mul_one _) rfl)

theorem prepend_mem_startSet {n : ℕ} (w : (𝒴).cube n →₀ k) :
    prepend Gr hGr k v n w ∈ supported k k (startSet Gr hGr v n) := by
  classical
  refine map_mem_supported (M := Set.univ) _ (fun x _ => ?_)
    ((mem_supported k w).2 fun _ _ => trivial)
  rw [prepend, linearCombination_single, one_smul]
  split_ifs with h
  · exact single_mem_supported k 1 (show (Fin.cons v x.1.2 : Fin (n + 1) → P) 0 = v from
      Fin.cons_zero _ _)
  · exact Submodule.zero_mem _

theorem prepend_mem_chainSupport {S : Finset P} (hv : v ∈ S) {n : ℕ} {w : (𝒴).cube n →₀ k}
    (hw : w ∈ supported k k (chainSupport Gr hGr ↑(S.filter (· < v)) n)) :
    prepend Gr hGr k v n w ∈ supported k k (chainSupport Gr hGr ↑S (n + 1)) := by
  refine map_mem_supported _ (fun x hx => ?_) hw
  have hb : ∀ j, x.1.2 j < v := fun j => (Finset.mem_filter.1 (hx j)).2
  rw [prepend_single Gr hGr k v x hb]
  refine single_mem_supported k 1 fun j => ?_
  induction j using Fin.cases with
  | zero => exact hv
  | succ j => exact (Finset.mem_filter.1 (hx j)).1

theorem shiftFace_mem_chainSupport {T : Set P} {n : ℕ} {w : (𝒴).cube n →₀ k}
    (hw : w ∈ supported k k (chainSupport Gr hGr T n)) :
    shiftFace Gr hGr k v n w ∈ supported k k (chainSupport Gr hGr T n) := by
  refine map_mem_supported _ (fun x hx => ?_) hw
  rw [shiftFace_single]
  exact Submodule.sub_mem _ (single_mem_supported k 1 hx) (single_mem_supported k 1 hx)

theorem isAcyclicOn_step {S : Finset P} (hv : v ∈ S) (hmax : ∀ u ∈ S, ¬ v < u) (n : ℕ)
    (h1 : IsAcyclicOn Gr hGr k ↑(S.filter (· < v)) n)
    (h2 : IsAcyclicOn Gr hGr k ↑(S.erase v) (n + 1)) : IsAcyclicOn Gr hGr k ↑S (n + 1) := by
  classical
  intro z hz hcyc
  have hzS := (mem_supported k z).1 hz
  set zv := z.filter (fun x => x.1.2 0 = v) with hzv_def
  set z' := z.filter (fun x => ¬ x.1.2 0 = v) with hz'_def
  have hsplit : zv + z' = z := filter_add_filter_not _ _
  have hz' : z' ∈ supported k k (chainSupport Gr hGr ↑(S.erase v) (n + 2)) := by
    refine (mem_supported k _).2 fun x hx => ?_
    rw [hz'_def, Finset.mem_coe, support_filter, Finset.mem_filter] at hx
    intro j
    have hj : x.1.2 j ∈ S := hzS hx.1 j
    refine Finset.mem_erase.2 ⟨fun hjv => ?_, hj⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact hx.2 hjv
    · exact hmax _ (hzS hx.1 0) (hjv ▸ x.2 (Fin.succ_pos j'))
  have hzv : zv ∈ supported k k (startSet Gr hGr v (n + 1)) := by
    refine (mem_supported k _).2 fun x hx => ?_
    rw [hzv_def, Finset.mem_coe, support_filter, Finset.mem_filter] at hx
    exact hx.2
  set zh := lmapDomain k k ((𝒴).face 0 false) zv with hzh_def
  have hzh : zh ∈ supported k k (chainSupport Gr hGr ↑(S.filter (· < v)) (n + 1)) := by
    refine map_mem_supported (M := {x | x ∈ startSet Gr hGr v (n + 1) ∧
      x ∈ chainSupport Gr hGr ↑S (n + 2)}) _ (fun x hx => ?_) ?_
    · rw [lmapDomain_apply, mapDomain_single]
      refine single_mem_supported k 1 fun j => Finset.mem_filter.2 ⟨hx.2 _, ?_⟩
      exact hx.1 ▸ face_zero_lt Gr hGr x j
    · refine (mem_supported k _).2 fun x hx => ?_
      rw [hzv_def, Finset.mem_coe, support_filter, Finset.mem_filter] at hx
      exact ⟨hx.2, hzS hx.1⟩
  have hbelow : ∀ {m : ℕ} {w : (𝒴).cube m →₀ k},
      w ∈ supported k k (chainSupport Gr hGr ↑(S.filter (· < v)) m) →
        w ∈ supported k k (belowSet Gr hGr v m) := fun hw =>
    mem_supported_mono hw fun x hx j => (Finset.mem_filter.1 (hx j)).2
  have hprep : prepend Gr hGr k v (n + 1) zh = zv := prepend_mapDomain Gr hGr k v hzv
  have hbd : cubicalBoundary k 𝒴 (n + 1) zv =
      shiftFace Gr hGr k v (n + 1) zh - prepend Gr hGr k v n (cubicalBoundary k 𝒴 n zh) := by
    rw [← hprep]
    exact cubicalBoundary_prepend Gr hGr k v (hbelow hzh)
  have hne : ∀ {T : Finset P}, (∀ u ∈ T, u ≠ v) →
      chainSupport Gr hGr ↑T (n + 1) ⊆ {x | x.1.2 0 ≠ v} := fun hT x hx => hT _ (hx 0)
  have hdisj : Disjoint (startSet Gr hGr v n) {x | x.1.2 0 ≠ v} :=
    Set.disjoint_left.2 fun x hx hx' => hx' hx
  have hcyc' : cubicalBoundary k 𝒴 n zh = 0 := by
    have e : prepend Gr hGr k v n (cubicalBoundary k 𝒴 n zh) =
        shiftFace Gr hGr k v (n + 1) zh + cubicalBoundary k 𝒴 (n + 1) z' := by
      rw [← hsplit, map_add, hbd] at hcyc
      exact (eq_of_sub_eq_zero (by rw [← hcyc]; abel)).symm
    have h0 : prepend Gr hGr k v n (cubicalBoundary k 𝒴 n zh) = 0 := by
      refine eq_zero_of_mem_supported (prepend_mem_startSet Gr hGr k v _) ?_ hdisj
      rw [e]
      refine Submodule.add_mem _ (supported_mono (hne fun u hu => ?_)
        (shiftFace_mem_chainSupport Gr hGr k v hzh)) (supported_mono (hne fun u hu => ?_)
        (cubicalBoundary_mem_chainSupport Gr hGr k hz'))
      · exact ne_of_lt (Finset.mem_filter.1 hu).2
      · exact Finset.ne_of_mem_erase hu
    rw [← mapDomain_prepend Gr hGr k v (hbelow (cubicalBoundary_mem_chainSupport Gr hGr k hzh)),
      h0, map_zero]
  obtain ⟨yh, hyh, hyhb⟩ := h1 zh hzh hcyc'
  set y := prepend Gr hGr k v (n + 2) yh with hy_def
  have hyS : y ∈ supported k k (chainSupport Gr hGr ↑S (n + 3)) :=
    prepend_mem_chainSupport Gr hGr k v hv hyh
  have hby : cubicalBoundary k 𝒴 (n + 2) y = shiftFace Gr hGr k v (n + 2) yh - zv := by
    rw [hy_def, cubicalBoundary_prepend Gr hGr k v (hbelow hyh), hyhb, hprep]
  have hw : z + cubicalBoundary k 𝒴 (n + 2) y ∈
      supported k k (chainSupport Gr hGr ↑(S.erase v) (n + 2)) := by
    have e : z + cubicalBoundary k 𝒴 (n + 2) y = z' + shiftFace Gr hGr k v (n + 2) yh := by
      rw [hby, ← hsplit]
      abel
    rw [e]
    refine Submodule.add_mem _ hz' (mem_supported_mono
      (shiftFace_mem_chainSupport Gr hGr k v hyh) fun x hx j => ?_)
    obtain ⟨hj, hjv⟩ := Finset.mem_filter.1 (hx j)
    exact Finset.mem_erase.2 ⟨ne_of_lt hjv, hj⟩
  have hwc : cubicalBoundary k 𝒴 (n + 1) (z + cubicalBoundary k 𝒴 (n + 2) y) = 0 := by
    rw [map_add, hcyc, zero_add]
    exact (isComplex_cubicalBoundary (k := k) (X := 𝒴)).apply (n + 1) y
  obtain ⟨y', hy', hy'b⟩ := h2 _ hw hwc
  refine ⟨y' - y, Submodule.sub_mem _ (mem_supported_mono hy' fun x hx j =>
    Finset.mem_of_mem_erase (hx j)) hyS, ?_⟩
  rw [map_sub, hy'b]
  abel

end Step

section Fox

theorem actionMap_one' {H X : Type*} [Group H] [MulAction H X] (v : X →₀ k) :
    actionMap (1 : H) v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x c => rw [actionMap_single, one_smul]

def vertexCube (a : RightAngledArtinGroup Gr) : (𝒴).cube 0 :=
  ⟨(a, Fin.elim0), fun i => i.elim0⟩

theorem vertexCube_injective : Function.Injective (vertexCube Gr hGr) := fun _ _ h =>
  congrArg (fun x : (𝒴).cube 0 => x.1.1) h

def edgeCube (a : RightAngledArtinGroup Gr) (s : P) : (𝒴).cube 1 :=
  ⟨(a, fun _ => s), fun i j h => absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl j)⟩

theorem edgeCube_eq (x : (𝒴).cube 1) : edgeCube Gr hGr x.1.1 (x.1.2 0) = x :=
  Subtype.ext (Prod.ext rfl (funext fun j => by rw [Subsingleton.elim j 0]; rfl))

theorem smul_edgeCube (a b : RightAngledArtinGroup Gr) (s : P) :
    a • edgeCube Gr hGr b s = edgeCube Gr hGr (a * b) s :=
  rfl

theorem face_edgeCube (a : RightAngledArtinGroup Gr) (s : P) (b : Bool) :
    (𝒴).face 0 b (edgeCube Gr hGr a s) =
      vertexCube Gr hGr (a * cond b (PresentedGroup.of s) 1) :=
  Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))

theorem cubicalBoundary_edgeCube (a : RightAngledArtinGroup Gr) (s : P) (c : k) :
    cubicalBoundary k 𝒴 0 (single (edgeCube Gr hGr a s) c) =
      c • (single (vertexCube Gr hGr (a * PresentedGroup.of s)) 1 -
        single (vertexCube Gr hGr a) 1) := by
  rw [show single (edgeCube Gr hGr a s) c = c • single (edgeCube Gr hGr a s) 1 from
    (smul_single_one _ _).symm, map_smul, cubicalBoundary_single_eq, Fin.sum_univ_one,
    face_edgeCube, face_edgeCube]
  simp only [Fin.val_zero, pow_zero, one_smul, Bool.cond_true, Bool.cond_false, mul_one]

theorem strictAnti_pair {u v : P} (h : v < u) : StrictAnti ![u, v] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · exact h
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

def squareCube (a : RightAngledArtinGroup Gr) {u v : P} (h : v < u) : (𝒴).cube 2 :=
  ⟨(a, ![u, v]), strictAnti_pair h⟩

theorem cubicalBoundary_squareCube {u v : P} (h : v < u) :
    cubicalBoundary k 𝒴 1 (single (squareCube Gr hGr 1 h) 1) =
      single (edgeCube Gr hGr (PresentedGroup.of u) v) 1 - single (edgeCube Gr hGr 1 v) 1 -
        (single (edgeCube Gr hGr (PresentedGroup.of v) u) 1 - single (edgeCube Gr hGr 1 u) 1) := by
  have h0 : ∀ b, (𝒴).face 0 b (squareCube Gr hGr 1 h) =
      edgeCube Gr hGr (1 * cond b (PresentedGroup.of u) 1) v := fun b =>
    Subtype.ext (Prod.ext rfl (funext fun j => by
      rw [Subsingleton.elim j 0]; rfl))
  have h1 : ∀ b, (𝒴).face 1 b (squareCube Gr hGr 1 h) =
      edgeCube Gr hGr (1 * cond b (PresentedGroup.of v) 1) u := fun b =>
    Subtype.ext (Prod.ext rfl (funext fun j => by
      rw [Subsingleton.elim j 0]; rfl))
  rw [cubicalBoundary_single_eq, Fin.sum_univ_two, h0, h0, h1, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, Bool.cond_true,
    Bool.cond_false, one_mul, sub_eq_add_neg]

variable (S : Set P)

def wordMap : FreeGroup S →* RightAngledArtinGroup Gr :=
  (RightAngledArtinGroup.inclusion (Gr := Gr) S).comp (PresentedGroup.mk _)

omit [PartialOrder P] in
theorem wordMap_of (s : S) : wordMap Gr S (FreeGroup.of s) = PresentedGroup.of s.1 :=
  RightAngledArtinGroup.inclusion_of S s

omit [PartialOrder P] in
theorem wordMap_mem_range (g : FreeGroup S) :
    wordMap Gr S g ∈ (RightAngledArtinGroup.inclusion (Gr := Gr) S).range :=
  ⟨PresentedGroup.mk _ g, rfl⟩

omit [PartialOrder P] in
theorem exists_wordMap_eq {a : RightAngledArtinGroup Gr}
    (ha : a ∈ (RightAngledArtinGroup.inclusion (Gr := Gr) S).range) :
    ∃ g, wordMap Gr S g = a := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ a'
  exact ⟨w, rfl⟩

omit [PartialOrder P] in
theorem wordMap_eq_one_iff {g : FreeGroup S} :
    wordMap Gr S g = 1 ↔ g ∈ Subgroup.normalClosure (commutatorRelators (Gr.induce S)) := by
  rw [wordMap, MonoidHom.comp_apply,
    map_eq_one_iff _ (RightAngledArtinGroup.inclusion_injective (Gr := Gr) S),
    PresentedGroup.mk_eq_one_iff]

def edgeMap : (FreeGroup S × S →₀ k) →ₗ[k] ((𝒴).cube 1 →₀ k) :=
  lmapDomain k k fun p => edgeCube Gr hGr (wordMap Gr S p.1) p.2.1

def vertexMap : (FreeGroup S →₀ k) →ₗ[k] ((𝒴).cube 0 →₀ k) :=
  lmapDomain k k fun g => vertexCube Gr hGr (wordMap Gr S g)

theorem edgeMap_single (g : FreeGroup S) (s : S) (c : k) :
    edgeMap Gr hGr k S (single (g, s) c) = single (edgeCube Gr hGr (wordMap Gr S g) s.1) c := by
  rw [edgeMap, lmapDomain_apply, mapDomain_single]

theorem cubicalBoundary_edgeMap (w : FreeGroup S × S →₀ k) :
    cubicalBoundary k 𝒴 0 (edgeMap Gr hGr k S w) = vertexMap Gr hGr k S (cayleyBoundary k w) := by
  have e : (cubicalBoundary k 𝒴 0).comp (edgeMap Gr hGr k S) =
      (vertexMap Gr hGr k S).comp (cayleyBoundary k) := by
    refine Finsupp.lhom_ext fun p c => ?_
    obtain ⟨g, s⟩ := p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, edgeMap_single, cubicalBoundary_edgeCube,
      cayleyBoundary_single, map_smul, map_sub, vertexMap, lmapDomain_apply, lmapDomain_apply,
      mapDomain_single, mapDomain_single, map_mul, wordMap_of]
  exact DFunLike.congr_fun e w

theorem edgeMap_leftTranslation (h : FreeGroup S) (w : FreeGroup S × S →₀ k) :
    edgeMap Gr hGr k S (leftTranslation k h w) =
      actionMap (wordMap Gr S h) (edgeMap Gr hGr k S w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single p c =>
    obtain ⟨g, s⟩ := p
    rw [leftTranslation_single, edgeMap_single, edgeMap_single, actionMap_single, smul_edgeCube,
      map_mul]

def fullSupport (n : ℕ) : Set ((𝒴).cube n) :=
  {x | x.1.1 ∈ (RightAngledArtinGroup.inclusion (Gr := Gr) S).range ∧ ∀ j, x.1.2 j ∈ S}

theorem actionMap_mem_fullSupport {a : RightAngledArtinGroup Gr}
    (ha : a ∈ (RightAngledArtinGroup.inclusion (Gr := Gr) S).range) {n : ℕ} {w : (𝒴).cube n →₀ k}
    (hw : w ∈ supported k k (fullSupport Gr hGr S n)) :
    actionMap a w ∈ supported k k (fullSupport Gr hGr S n) := by
  refine map_mem_supported _ (fun x hx => ?_) hw
  rw [actionMap_single]
  exact single_mem_supported k 1 ⟨Subgroup.mul_mem _ ha hx.1, hx.2⟩

def boundarySpace : Submodule k ((𝒴).cube 1 →₀ k) :=
  (supported k k (fullSupport Gr hGr S 2)).map (cubicalBoundary k 𝒴 1)

theorem actionMap_mem_boundarySpace {a : RightAngledArtinGroup Gr}
    (ha : a ∈ (RightAngledArtinGroup.inclusion (Gr := Gr) S).range) {w : (𝒴).cube 1 →₀ k}
    (hw : w ∈ boundarySpace Gr hGr k S) : actionMap a w ∈ boundarySpace Gr hGr k S := by
  obtain ⟨y, hy, rfl⟩ := hw
  exact ⟨actionMap a y, actionMap_mem_fullSupport Gr hGr k S ha hy,
    isEquivariant_salvetti Gr hGr k 1 a y⟩

def foxSubgroup : Subgroup (FreeGroup S) where
  carrier := {g | wordMap Gr S g = 1 ∧
    edgeMap Gr hGr k S (foxDerivative k g) ∈ boundarySpace Gr hGr k S}
  one_mem' := ⟨map_one _, by rw [foxDerivative_one, map_zero]; exact Submodule.zero_mem _⟩
  mul_mem' := fun {g h} hg hh => ⟨by rw [map_mul, hg.1, hh.1, one_mul], by
    rw [foxDerivative_mul, map_add, edgeMap_leftTranslation, hg.1, actionMap_one']
    exact Submodule.add_mem _ hg.2 hh.2⟩
  inv_mem' := fun {g} hg => ⟨by rw [map_inv, hg.1, inv_one], by
    rw [foxDerivative_inv, map_neg, edgeMap_leftTranslation, map_inv, hg.1, inv_one,
      actionMap_one']
    exact Submodule.neg_mem _ hg.2⟩

instance : (foxSubgroup Gr hGr k S).Normal where
  conj_mem n hn g := by
    refine ⟨by rw [map_mul, map_mul, hn.1, mul_one, map_inv, mul_inv_cancel], ?_⟩
    have e : edgeMap Gr hGr k S (foxDerivative k (g * n * g⁻¹)) =
        actionMap (wordMap Gr S g) (edgeMap Gr hGr k S (foxDerivative k n)) := by
      simp only [foxDerivative_mul, foxDerivative_inv, map_add, map_neg, edgeMap_leftTranslation,
        map_mul, map_inv, hn.1, mul_one, ← actionMap_mul, mul_inv_cancel, actionMap_one']
      abel
    rw [e]
    exact actionMap_mem_boundarySpace Gr hGr k S (wordMap_mem_range Gr S g) hn.2

theorem relator_mem_foxSubgroup {r : FreeGroup S} (hr : r ∈ commutatorRelators (Gr.induce S)) :
    r ∈ foxSubgroup Gr hGr k S := by
  obtain ⟨u, v, huv, rfl⟩ := hr
  have hc : Commute (PresentedGroup.of u.1 : RightAngledArtinGroup Gr) (PresentedGroup.of v.1) :=
    RightAngledArtinGroup.commute_of huv
  refine ⟨?_, ?_⟩
  · simp only [map_mul, map_inv, wordMap_of]
    rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel]
  · have e : edgeMap Gr hGr k S (foxDerivative k (FreeGroup.of u * FreeGroup.of v *
        (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹)) =
        single (edgeCube Gr hGr 1 u.1) 1 + single (edgeCube Gr hGr (PresentedGroup.of u.1) v.1) 1 -
          single (edgeCube Gr hGr (PresentedGroup.of v.1) u.1) 1 -
            single (edgeCube Gr hGr 1 v.1) 1 := by
      simp only [foxDerivative_mul, foxDerivative_inv, foxDerivative_of, map_add, map_neg,
        edgeMap_leftTranslation, edgeMap_single, map_one, actionMap_single, smul_edgeCube,
        map_mul, map_inv, wordMap_of, mul_one]
      rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel]
      abel
    rw [e]
    rcases (hGr u.1 v.1).1 huv with h | h
    · refine ⟨-single (squareCube Gr hGr 1 h) 1, Submodule.neg_mem _ (single_mem_supported k _
        ⟨Subgroup.one_mem _, fun j => ?_⟩), ?_⟩
      · fin_cases j
        · exact v.2
        · exact u.2
      · rw [map_neg, cubicalBoundary_squareCube]
        abel
    · refine ⟨single (squareCube Gr hGr 1 h) 1, single_mem_supported k _
        ⟨Subgroup.one_mem _, fun j => ?_⟩, ?_⟩
      · fin_cases j
        · exact u.2
        · exact v.2
      · rw [cubicalBoundary_squareCube]
        abel

theorem exists_boundary_of_fullSupport {z : (𝒴).cube 1 →₀ k}
    (hz : z ∈ supported k k (fullSupport Gr hGr S 1)) (hcyc : cubicalBoundary k 𝒴 0 z = 0) :
    z ∈ boundarySpace Gr hGr k S := by
  classical
  have hker : ∀ g : FreeGroup S, wordMap Gr S g = 1 → g ∈ foxSubgroup Gr hGr k S := fun g hg =>
    Subgroup.normalClosure_le_normal (fun r hr => relator_mem_foxSubgroup Gr hGr k S hr)
      ((wordMap_eq_one_iff Gr S).1 hg)
  let sec : RightAngledArtinGroup Gr → FreeGroup S := fun a =>
    if h : a ∈ (RightAngledArtinGroup.inclusion (Gr := Gr) S).range then
      (exists_wordMap_eq Gr S h).choose else 1
  have hsec : ∀ {a}, a ∈ (RightAngledArtinGroup.inclusion (Gr := Gr) S).range →
      wordMap Gr S (sec a) = a := fun {a} h => by
    simp only [sec, dite_eq_left h]
    exact (exists_wordMap_eq Gr S h).choose_spec
  have hzS := (mem_supported k z).1 hz
  let zl : FreeGroup S × S →₀ k := z.sum fun x c =>
    if h : x ∈ fullSupport Gr hGr S 1 then single (sec x.1.1, ⟨x.1.2 0, h.2 0⟩) c else 0
  have hzl : edgeMap Gr hGr k S zl = z := by
    simp only [zl, map_finsuppSum]
    conv_rhs => rw [← z.sum_single]
    refine Finset.sum_congr rfl fun x hx => ?_
    dsimp only
    rw [dite_eq_left (hzS hx), edgeMap_single, hsec (hzS hx).1, edgeCube_eq]
  have hd : mapDomain (wordMap Gr S) (cayleyBoundary k zl) = 0 := by
    have h1 : vertexMap Gr hGr k S (cayleyBoundary k zl) = 0 := by
      rw [← cubicalBoundary_edgeMap, hzl, hcyc]
    rw [vertexMap, lmapDomain_apply, show (fun g => vertexCube Gr hGr (wordMap Gr S g)) =
      vertexCube Gr hGr ∘ wordMap Gr S from rfl, mapDomain_comp] at h1
    exact mapDomain_injective (vertexCube_injective Gr hGr) (h1.trans mapDomain_zero.symm)
  have hsum := eq_sum_of_mapDomain_eq_zero k (wordMap Gr S) sec _ hd
  let w : FreeGroup S × S →₀ k := (cayleyBoundary k zl).sum fun g c =>
    c • leftTranslation k (sec (wordMap Gr S g)) (foxDerivative k ((sec (wordMap Gr S g))⁻¹ * g))
  have hw : cayleyBoundary k w = cayleyBoundary k zl := by
    conv_rhs => rw [hsum]
    simp only [w, map_finsuppSum, map_smul, single_sub_single_eq]
  have hzw : zl = w := cayleyBoundary_injective k hw.symm
  rw [← hzl, hzw]
  simp only [w, map_finsuppSum, map_smul, edgeMap_leftTranslation]
  refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ ?_
  refine actionMap_mem_boundarySpace Gr hGr k S (wordMap_mem_range Gr S _) (hker _ ?_).2
  rw [map_mul, map_inv, hsec (wordMap_mem_range Gr S g), inv_mul_cancel]

end Fox

section Acyclic

open Classical

theorem actionMap_mem_chainSupport (a : RightAngledArtinGroup Gr) {T : Set P} {n : ℕ}
    {w : (𝒴).cube n →₀ k} (hw : w ∈ supported k k (chainSupport Gr hGr T n)) :
    actionMap a w ∈ supported k k (chainSupport Gr hGr T n) := by
  refine map_mem_supported _ (fun x hx => ?_) hw
  rw [actionMap_single]
  exact single_mem_supported k 1 hx

omit [PartialOrder P] in
theorem cond_mem_range {S : Set P} {s : P} (hs : s ∈ S) (b : Bool) :
    cond b (PresentedGroup.of s : RightAngledArtinGroup Gr) 1 ∈
      (RightAngledArtinGroup.inclusion (Gr := Gr) S).range := by
  cases b
  · exact Subgroup.one_mem _
  · exact ⟨PresentedGroup.of ⟨s, hs⟩, RightAngledArtinGroup.inclusion_of S ⟨s, hs⟩⟩

theorem isAcyclicOn_of_fullSupport (S : Set P) (m : ℕ)
    (h : ∀ z ∈ supported k k (fullSupport Gr hGr S (m + 1)), cubicalBoundary k 𝒴 m z = 0 →
      ∃ y ∈ supported k k (chainSupport Gr hGr S (m + 2)), cubicalBoundary k 𝒴 (m + 1) y = z) :
    IsAcyclicOn Gr hGr k S m := by
  classical
  suffices key : ∀ N : ℕ, ∀ z : (𝒴).cube (m + 1) →₀ k, z.support.card ≤ N →
      z ∈ supported k k (chainSupport Gr hGr S (m + 1)) → cubicalBoundary k 𝒴 m z = 0 →
      ∃ y ∈ supported k k (chainSupport Gr hGr S (m + 2)), cubicalBoundary k 𝒴 (m + 1) y = z from
    fun z hz hc => key _ z le_rfl hz hc
  intro N
  induction N with
  | zero =>
    intro z hN _ _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hN))]
  | succ N ih =>
    intro z hN hz hc
    rcases z.support.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · exact ⟨0, Submodule.zero_mem _, by rw [map_zero, Finsupp.support_eq_empty.1 he]⟩
    let R := (RightAngledArtinGroup.inclusion (Gr := Gr) S).range
    let p : (𝒴).cube (m + 1) → Prop := fun x => x₀.1.1⁻¹ * x.1.1 ∈ R
    have hzS := (mem_supported k z).1 hz
    have hsplit : z.filter p + z.filter (fun x => ¬ p x) = z := filter_add_filter_not _ _
    let M₁ : ∀ n, Set ((𝒴).cube n) := fun n => {x | x₀.1.1⁻¹ * x.1.1 ∈ R ∧ ∀ j, x.1.2 j ∈ S}
    let M₂ : ∀ n, Set ((𝒴).cube n) := fun n => {x | x₀.1.1⁻¹ * x.1.1 ∉ R ∧ ∀ j, x.1.2 j ∈ S}
    have hface₁ : ∀ x ∈ M₁ (m + 1), ∀ i b, (𝒴).face i b x ∈ M₁ m := fun x hx i b => by
      refine ⟨?_, fun j => hx.2 _⟩
      rw [salvettiComplex_face, ← mul_assoc]
      exact Subgroup.mul_mem _ hx.1 (cond_mem_range Gr (hx.2 i) b)
    have hface₂ : ∀ x ∈ M₂ (m + 1), ∀ i b, (𝒴).face i b x ∈ M₂ m := fun x hx i b => by
      refine ⟨fun h' => hx.1 ?_, fun j => hx.2 _⟩
      rw [salvettiComplex_face, ← mul_assoc] at h'
      have := Subgroup.mul_mem _ h' (Subgroup.inv_mem _ (cond_mem_range Gr (hx.2 i) b))
      rwa [mul_inv_cancel_right] at this
    have hz₁ : z.filter p ∈ supported k k (M₁ (m + 1)) := by
      refine (mem_supported k _).2 fun x hx => ?_
      rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hx
      exact ⟨hx.2, hzS hx.1⟩
    have hz₂ : z.filter (fun x => ¬ p x) ∈ supported k k (M₂ (m + 1)) := by
      refine (mem_supported k _).2 fun x hx => ?_
      rw [Finset.mem_coe, support_filter, Finset.mem_filter] at hx
      exact ⟨hx.2, hzS hx.1⟩
    have hb₁ := cubicalBoundary_mem_supported hface₁ hz₁ (k := k)
    have hb₂ := cubicalBoundary_mem_supported hface₂ hz₂ (k := k)
    have hc₁ : cubicalBoundary k 𝒴 m (z.filter p) = 0 := by
      refine eq_zero_of_mem_supported (N := M₂ m) hb₁ ?_
        (Set.disjoint_left.2 fun x hx hx' => hx'.1 hx.1)
      have e : cubicalBoundary k 𝒴 m (z.filter p) =
          -cubicalBoundary k 𝒴 m (z.filter fun x => ¬ p x) := by
        rw [eq_neg_iff_add_eq_zero, ← map_add, hsplit, hc]
      rw [e]
      exact Submodule.neg_mem _ hb₂
    have hc₂ : cubicalBoundary k 𝒴 m (z.filter fun x => ¬ p x) = 0 := by
      rw [← hsplit, map_add, hc₁, zero_add] at hc
      exact hc
    have hp₀ : p x₀ := by
      change x₀.1.1⁻¹ * x₀.1.1 ∈ R
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    have hss : (z.filter fun x => ¬ p x).support ⊂ z.support := by
      rw [support_filter]
      refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨x₀, hx₀, fun h' => ?_⟩
      exact (Finset.mem_filter.1 h').2 hp₀
    obtain ⟨y₂, hy₂, hy₂b⟩ := ih _ (Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.card_lt_card hss) hN))
      (mem_supported_mono hz₂ fun x hx => hx.2) hc₂
    have hw : actionMap x₀.1.1⁻¹ (z.filter p) ∈ supported k k (fullSupport Gr hGr S (m + 1)) := by
      refine map_mem_supported _ (fun x hx => ?_) hz₁
      rw [actionMap_single]
      exact single_mem_supported k 1 ⟨hx.1, hx.2⟩
    have hwc : cubicalBoundary k 𝒴 m (actionMap x₀.1.1⁻¹ (z.filter p)) = 0 := by
      rw [isEquivariant_salvetti Gr hGr k m, hc₁, map_zero]
    obtain ⟨y₁, hy₁, hy₁b⟩ := h _ hw hwc
    refine ⟨actionMap x₀.1.1 y₁ + y₂, Submodule.add_mem _
      (actionMap_mem_chainSupport Gr hGr k _ hy₁) hy₂, ?_⟩
    rw [map_add, isEquivariant_salvetti Gr hGr k (m + 1), hy₁b, ← actionMap_mul, mul_inv_cancel,
      actionMap_one', hy₂b, hsplit]

theorem isAcyclicOn_finset : ∀ (S : Finset P) (m : ℕ), IsAcyclicOn Gr hGr k ↑S m := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro m
  cases m with
  | zero =>
    refine isAcyclicOn_of_fullSupport Gr hGr k _ 0 fun z hz hc => ?_
    obtain ⟨y, hy, hyb⟩ := exists_boundary_of_fullSupport Gr hGr k _ hz hc
    exact ⟨y, mem_supported_mono hy fun x hx => hx.2, hyb⟩
  | succ n =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · intro z hz _
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      have hz0 : z = 0 := by
        rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact Finset.notMem_empty _ ((mem_supported k z).1 hz hx 0)
      rw [map_zero, hz0]
    · obtain ⟨v, hv, hmax⟩ := exists_maximal_mem S hS
      exact isAcyclicOn_step Gr hGr k v hv hmax n
        (ih (S.filter (· < v)) (Finset.filter_ssubset.2 ⟨v, hv, lt_irrefl v⟩) n)
        (ih (S.erase v) (Finset.erase_ssubset hv) (n + 1))

theorem salvetti_exists_boundary (m : ℕ) (z : (𝒴).cube (m + 1) →₀ k)
    (hz : cubicalBoundary k 𝒴 m z = 0) : ∃ y, cubicalBoundary k 𝒴 (m + 1) y = z := by
  classical
  let S : Finset P := z.support.biUnion fun x => Finset.univ.image x.1.2
  have hzS : z ∈ supported k k (chainSupport Gr hGr ↑S (m + 1)) :=
    (mem_supported k z).2 fun x hx j => Finset.mem_biUnion.2
      ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  obtain ⟨y, -, hy⟩ := isAcyclicOn_finset Gr hGr k S m z hzS hz
  exact ⟨y, hy⟩

theorem vertexCube_eq (x : (𝒴).cube 0) : vertexCube Gr hGr x.1.1 = x :=
  Subtype.ext (Prod.ext rfl (funext fun i => i.elim0))

theorem salvetti_exists_boundary_zero (z : (𝒴).cube 0 →₀ k)
    (hz : augmentation ((𝒴).cube 0) z = 0) : ∃ y, cubicalBoundary k 𝒴 0 y = z := by
  let B := LinearMap.range (cubicalBoundary k 𝒴 0)
  have hB : ∀ (a : RightAngledArtinGroup Gr) {w}, w ∈ B → actionMap a w ∈ B := by
    rintro a _ ⟨y, rfl⟩
    exact ⟨actionMap a y, isEquivariant_salvetti Gr hGr k 0 a y⟩
  have hsm : ∀ a b : RightAngledArtinGroup Gr,
      actionMap a (single (vertexCube Gr hGr b) (1 : k)) = single (vertexCube Gr hGr (a * b)) 1 :=
    fun a b => actionMap_single _ _ _
  have hQ : ∀ a : RightAngledArtinGroup Gr,
      single (vertexCube Gr hGr a) 1 - single (vertexCube Gr hGr 1) (1 : k) ∈ B := by
    intro a
    induction a using PresentedGroup.induction_on with
    | H w =>
    induction w using FreeGroup.induction_on with
    | one => rw [map_one, sub_self]; exact Submodule.zero_mem _
    | of s =>
      refine ⟨single (edgeCube Gr hGr 1 s) 1, ?_⟩
      rw [cubicalBoundary_edgeCube, one_smul, one_mul]
      rfl
    | inv_of s ih =>
      have := Submodule.neg_mem _ (hB (PresentedGroup.mk _ (FreeGroup.of s))⁻¹ ih)
      rw [map_sub, hsm, hsm, inv_mul_cancel, mul_one, neg_sub] at this
      simpa only [map_inv] using this
    | mul x y hx hy =>
      have := Submodule.add_mem _ (hB (PresentedGroup.mk _ x) hy) hx
      rw [map_sub, hsm, hsm, mul_one, sub_add_sub_cancel] at this
      simpa only [map_mul] using this
  have key : ∀ w : (𝒴).cube 0 →₀ k,
      w - augmentation ((𝒴).cube 0) w • single (vertexCube Gr hGr 1) 1 ∈ B := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp only [map_zero, zero_smul, sub_zero]; exact Submodule.zero_mem _
    | add v w hv hw =>
      rw [map_add, add_smul, add_sub_add_comm]
      exact Submodule.add_mem _ hv hw
    | single x c =>
      rw [augmentation_single, ← smul_single_one, ← smul_sub, ← vertexCube_eq Gr hGr x]
      exact Submodule.smul_mem _ _ (hQ _)
  have := key z
  rw [hz, zero_smul, sub_zero] at this
  exact this

end Acyclic

end

end B0096
