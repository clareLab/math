module

public import B0075.Rank.Partition
public import B0075.Multilinear.Form
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0075

open Finset Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def IsMultilinearOn (B : Finset (Fin d)) (f : (Fin d → V) → K) : Prop := f ∈ forms B

def IsSymmetricOn (B : Finset (Fin d)) (f : (Fin d → V) → K) : Prop :=
  ∀ σ : Equiv.Perm (Fin d), (∀ i, i ∉ B → σ i = i) → ∀ h, f (h ∘ σ) = f h

def IsClassicalOn (p : ℕ) (B : Finset (Fin d)) (f : (Fin d → V) → K) : Prop :=
  ∀ A ⊆ B, A.card = p → ∀ h : Fin d → V, (∀ i ∈ A, ∀ j ∈ A, h i = h j) → f h = 0

def IsClassicalOnChar (o : Option ℕ) (B : Finset (Fin d)) (f : (Fin d → V) → K) : Prop :=
  ∀ p ∈ o, IsClassicalOn p B f

theorem piecewise_update_of_mem {α : Type*} {I : Finset (Fin d)} {i : Fin d} (hi : i ∈ I)
    (h y : Fin d → α) (v : α) : I.piecewise (update h i v) y = update (I.piecewise h y) i v := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [Finset.piecewise, hj]

theorem piecewise_comp_perm {α : Type*} {I : Finset (Fin d)} (σ : Equiv.Perm (Fin d))
    (hσ : ∀ i, i ∉ I → σ i = i) (h y : Fin d → α) :
    I.piecewise (h ∘ σ) y = I.piecewise h y ∘ σ := by
  ext i
  by_cases hi : i ∈ I
  · have hσi : σ i ∈ I := by
      rw [← Finset.map_perm (s := I) (σ := σ) fun j hj =>
        Classical.byContradiction fun h => hj (hσ j h)]
      exact mem_map_of_mem _ hi
    simp [Finset.piecewise, hi, hσi]
  · simp [Finset.piecewise, hi, hσ i hi]

namespace IsMultilinearOn

variable {B J : Finset (Fin d)} {f g : (Fin d → V) → K}

theorem mk (eq_of_eqOn : ∀ h h' : Fin d → V, (∀ i ∈ B, h i = h' i) → f h = f h')
    (map_add : ∀ (h : Fin d → V) (i : Fin d), i ∈ B → ∀ a b : V,
      f (update h i (a + b)) = f (update h i a) + f (update h i b))
    (map_smul : ∀ (h : Fin d → V) (i : Fin d), i ∈ B → ∀ (c : K) (a : V),
      f (update h i (c • a)) = c * f (update h i a)) : IsMultilinearOn B f :=
  ⟨eq_of_eqOn, fun i hi h c a b => by rw [map_add h i hi, map_smul h i hi]⟩

theorem eq_of_eqOn (hf : IsMultilinearOn B f) (h h' : Fin d → V) (hh : ∀ i ∈ B, h i = h' i) :
    f h = f h' :=
  forms_apply_eq hf hh

theorem map_add (hf : IsMultilinearOn B f) (h : Fin d → V) (i : Fin d) (hi : i ∈ B) (a b : V) :
    f (update h i (a + b)) = f (update h i a) + f (update h i b) :=
  forms_update_add hf hi h a b

theorem map_smul (hf : IsMultilinearOn B f) (h : Fin d → V) (i : Fin d) (hi : i ∈ B) (c : K)
    (a : V) : f (update h i (c • a)) = c * f (update h i a) :=
  forms_update_smul hf hi h c a

theorem congr (hf : IsMultilinearOn B f) (hfg : ∀ h, f h = g h) : IsMultilinearOn B g := by
  have : f = g := funext hfg
  exact this ▸ hf

theorem const_mul (hf : IsMultilinearOn B f) (c : K) : IsMultilinearOn B (fun h => c * f h) :=
  Submodule.smul_mem _ c hf

theorem zero : IsMultilinearOn B (fun _ : Fin d → V => (0 : K)) :=
  Submodule.zero_mem _

theorem sub (hf : IsMultilinearOn B f) (hg : IsMultilinearOn B g) :
    IsMultilinearOn B (fun h => f h - g h) :=
  Submodule.sub_mem _ hf hg

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → V) → K}
    (hF : ∀ a ∈ s, IsMultilinearOn B (F a)) : IsMultilinearOn B (fun h => ∑ a ∈ s, F a h) := by
  have h := Submodule.sum_mem (forms B) hF
  rwa [Finset.sum_fn] at h

theorem prod {P : Finset (Finset (Fin d))} (hP : IsPartition J P)
    {F : Finset (Fin d) → (Fin d → V) → K} (hF : ∀ B ∈ P, IsMultilinearOn B (F B)) :
    IsMultilinearOn J (fun h => ∏ B ∈ P, F B h) := by
  have key : ∀ (h : Fin d → V) (i : Fin d) (B₀ : Finset (Fin d)), B₀ ∈ P → i ∈ B₀ → ∀ x,
      ∏ B ∈ P, F B (update h i x) = F B₀ (update h i x) * ∏ B ∈ P.erase B₀, F B h := by
    intro h i B₀ hB₀ hiB₀ x
    rw [← Finset.mul_prod_erase P _ hB₀]
    congr 1
    refine Finset.prod_congr rfl fun B hB => (hF B (mem_of_mem_erase hB)).eq_of_eqOn _ _ ?_
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      exact ne_of_mem_erase hB (hP.eq_of_mem (mem_of_mem_erase hB) hB₀ hj hiB₀)
    rw [Function.update_of_ne hji]
  refine mk (fun h h' hh => Finset.prod_congr rfl fun B hB =>
    (hF B hB).eq_of_eqOn h h' fun i hi => hh i (hP.subset hB hi)) (fun h i hi a b => ?_)
    (fun h i hi c a => ?_)
  · obtain ⟨B₀, hB₀, hiB₀⟩ := (hP.mem_iff i).1 hi
    rw [key h i B₀ hB₀ hiB₀, key h i B₀ hB₀ hiB₀, key h i B₀ hB₀ hiB₀,
      (hF B₀ hB₀).map_add h i hiB₀]
    ring
  · obtain ⟨B₀, hB₀, hiB₀⟩ := (hP.mem_iff i).1 hi
    rw [key h i B₀ hB₀ hiB₀, key h i B₀ hB₀ hiB₀, (hF B₀ hB₀).map_smul h i hiB₀]
    ring

theorem slice (hf : IsMultilinearOn J f) (I : Finset (Fin d)) (y : Fin d → V) :
    IsMultilinearOn (I ∩ J) (fun h => f (I.piecewise h y)) := by
  refine mk (fun h h' hh => hf.eq_of_eqOn _ _ fun i hi => ?_) (fun h i hi a b => ?_)
    (fun h i hi c a => ?_)
  · by_cases hiI : i ∈ I
    · simp only [Finset.piecewise, hiI, reduceIte]; exact hh i (mem_inter.2 ⟨hiI, hi⟩)
    · simp [Finset.piecewise, hiI]
  · simp only [piecewise_update_of_mem (mem_inter.1 hi).1]
    exact hf.map_add _ i (mem_inter.1 hi).2 a b
  · simp only [piecewise_update_of_mem (mem_inter.1 hi).1]
    exact hf.map_smul _ i (mem_inter.1 hi).2 c a

theorem comp_perm (hf : IsMultilinearOn B f) (σ : Equiv.Perm (Fin d)) :
    IsMultilinearOn (B.map σ.toEmbedding) (fun h => f (h ∘ σ)) := by
  refine mk (fun h h' hh => hf.eq_of_eqOn _ _ fun i hi => hh (σ i) (by simpa using hi))
    (fun h i hi a b => ?_) (fun h i hi c a => ?_)
  · have hi' : σ.symm i ∈ B := by simpa [Finset.mem_map_equiv] using hi
    simp only [Function.update_comp_equiv]
    exact hf.map_add _ _ hi' a b
  · have hi' : σ.symm i ∈ B := by simpa [Finset.mem_map_equiv] using hi
    simp only [Function.update_comp_equiv]
    exact hf.map_smul _ _ hi' c a

theorem exists_dual_of_singleton {i : Fin d} (hf : IsMultilinearOn {i} f) :
    ∃ ℓ : Module.Dual K V, ∀ h, f h = ℓ (h i) := by
  refine ⟨⟨⟨fun v => f (update 0 i v), fun a b => hf.map_add 0 i (mem_singleton_self i) a b⟩,
    fun c a => by simpa using hf.map_smul 0 i (mem_singleton_self i) c a⟩, fun h => ?_⟩
  exact hf.eq_of_eqOn _ _ fun j hj => by rw [mem_singleton.1 hj]; simp

theorem comp_injective {s : ℕ} {S : (Fin s → V) → K} (hS : IsMultilinearOn univ S)
    {e : Fin s → Fin d} (he : Injective e) (hB : ∀ i, i ∈ B ↔ ∃ j, e j = i) :
    IsMultilinearOn B (fun h => S (fun j => h (e j))) := by
  have e1 : ∀ (h : Fin d → V) (j : Fin s) (x : V),
      (fun j' => update h (e j) x (e j')) = update (fun j' => h (e j')) j x :=
    fun h j x => update_comp_eq_of_injective h he j x
  refine mk (fun h h' hh => by congr 1; funext j; exact hh _ ((hB _).2 ⟨j, rfl⟩))
    (fun h i hi a b => ?_) (fun h i hi c a => ?_)
  · obtain ⟨j, rfl⟩ := (hB i).1 hi
    rw [e1, e1, e1]
    exact hS.map_add (fun j => h (e j)) j (mem_univ j) a b
  · obtain ⟨j, rfl⟩ := (hB i).1 hi
    rw [e1, e1]
    exact hS.map_smul (fun j => h (e j)) j (mem_univ j) c a

end IsMultilinearOn

noncomputable def toMultilinearMap {s : ℕ} (S : (Fin s → V) → K) (hS : IsMultilinearOn univ S) :
    (Fin s → V) →ₘₗ[K] K where
  toFun := S
  map_update_add' m i a b := by convert hS.map_add m i (mem_univ i) a b
  map_update_smul' m i c a := by
    rw [RingHom.id_apply, smul_eq_mul]
    convert hS.map_smul m i (mem_univ i) c a

namespace IsSymmetricOn

omit [AddCommGroup V] [Module K V]

variable {B J : Finset (Fin d)} {f g : (Fin d → V) → K}

omit [Field K] in
theorem congr (hf : IsSymmetricOn B f) (hfg : ∀ h, f h = g h) : IsSymmetricOn B g := by
  have : f = g := funext hfg
  exact this ▸ hf

theorem const_mul (hf : IsSymmetricOn B f) (c : K) : IsSymmetricOn B (fun h => c * f h) :=
  fun σ hσ h => by show c * f (h ∘ σ) = c * f h; rw [hf σ hσ]

theorem sub (hf : IsSymmetricOn B f) (hg : IsSymmetricOn B g) :
    IsSymmetricOn B (fun h => f h - g h) := fun σ hσ h => by
    show f (h ∘ σ) - g (h ∘ σ) = f h - g h; rw [hf σ hσ, hg σ hσ]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → V) → K}
    (hF : ∀ a ∈ s, IsSymmetricOn B (F a)) : IsSymmetricOn B (fun h => ∑ a ∈ s, F a h) :=
  fun σ hσ h => Finset.sum_congr rfl fun a ha => hF a ha σ hσ h

omit [Field K] in
theorem slice (hf : IsSymmetricOn J f) (I : Finset (Fin d)) (y : Fin d → V) :
    IsSymmetricOn (I ∩ J) (fun h => f (I.piecewise h y)) := by
  intro σ hσ h
  have hσI : ∀ i, i ∉ I → σ i = i := fun i hi => hσ i fun h' => hi (mem_inter.1 h').1
  have hσJ : ∀ i, i ∉ J → σ i = i := fun i hi => hσ i fun h' => hi (mem_inter.1 h').2
  simp only
  rw [piecewise_comp_perm σ hσI, hf σ hσJ]

end IsSymmetricOn

namespace IsClassicalOn

omit [AddCommGroup V] [Module K V]

variable {p : ℕ} {B J : Finset (Fin d)} {f g : (Fin d → V) → K}

theorem congr (hf : IsClassicalOn p B f) (hfg : ∀ h, f h = g h) : IsClassicalOn p B g :=
  fun A hA hc h hh => by rw [← hfg]; exact hf A hA hc h hh

theorem const_mul (hf : IsClassicalOn p B f) (c : K) :
    IsClassicalOn p B (fun h => c * f h) := fun A hA hc h hh => by
  simp only; rw [hf A hA hc h hh, mul_zero]

theorem sub (hf : IsClassicalOn p B f) (hg : IsClassicalOn p B g) :
    IsClassicalOn p B (fun h => f h - g h) := fun A hA hc h hh => by
  simp only; rw [hf A hA hc h hh, hg A hA hc h hh, sub_zero]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → V) → K}
    (hF : ∀ a ∈ s, IsClassicalOn p B (F a)) : IsClassicalOn p B (fun h => ∑ a ∈ s, F a h) :=
  fun A hA hc h hh => Finset.sum_eq_zero fun a ha => hF a ha A hA hc h hh

theorem slice (hf : IsClassicalOn p J f) (I : Finset (Fin d)) (y : Fin d → V) :
    IsClassicalOn p (I ∩ J) (fun h => f (I.piecewise h y)) := by
  intro A hA hc h hh
  refine hf A (hA.trans inter_subset_right) hc _ fun i hi j hj => ?_
  have hiI := (mem_inter.1 (hA hi)).1
  have hjI := (mem_inter.1 (hA hj)).1
  simp only [Finset.piecewise, hiI, hjI, reduceIte]
  exact hh i hi j hj

end IsClassicalOn

namespace IsClassicalOnChar

omit [AddCommGroup V] [Module K V]

variable {o : Option ℕ} {B J : Finset (Fin d)} {f g : (Fin d → V) → K}

theorem congr (hf : IsClassicalOnChar o B f) (hfg : ∀ h, f h = g h) : IsClassicalOnChar o B g :=
  fun p hp => (hf p hp).congr hfg

theorem const_mul (hf : IsClassicalOnChar o B f) (c : K) :
    IsClassicalOnChar o B (fun h => c * f h) :=
  fun p hp => (hf p hp).const_mul c

theorem sub (hf : IsClassicalOnChar o B f) (hg : IsClassicalOnChar o B g) :
    IsClassicalOnChar o B (fun h => f h - g h) :=
  fun p hp => (hf p hp).sub (hg p hp)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → V) → K}
    (hF : ∀ a ∈ s, IsClassicalOnChar o B (F a)) :
    IsClassicalOnChar o B (fun h => ∑ a ∈ s, F a h) :=
  fun p hp => IsClassicalOn.sum s fun a ha => hF a ha p hp

theorem slice (hf : IsClassicalOnChar o J f) (I : Finset (Fin d)) (y : Fin d → V) :
    IsClassicalOnChar o (I ∩ J) (fun h => f (I.piecewise h y)) := fun p hp => (hf p hp).slice I y

end IsClassicalOnChar

theorem exists_perm_comp_eq {s : ℕ} {e e' : Fin s → Fin d}
    (he' : Injective e') (hr : ∀ i, (∃ j, e j = i) ↔ ∃ j, e' j = i) :
    ∃ τ : Equiv.Perm (Fin s), ∀ j, e' j = e (τ j) := by
  have hex : ∀ j, ∃ j', e j' = e' j := fun j => (hr (e' j)).2 ⟨j, rfl⟩
  choose τ₀ hτ₀ using hex
  have hinj : Injective τ₀ := fun a b hab => he' (by rw [← hτ₀ a, ← hτ₀ b, hab])
  exact ⟨Equiv.ofBijective τ₀ (Finite.injective_iff_bijective.1 hinj), fun j => (hτ₀ j).symm⟩

theorem exists_perm_comp_eq' {s : ℕ} {e e' : Fin s → Fin d} (he : Injective e)
    (he' : Injective e') : ∃ σ : Equiv.Perm (Fin d), ∀ j, σ (e j) = e' j := by
  classical
  let e₀ : {x // x ∈ Set.range e} ≃ {x // x ∈ Set.range e'} :=
    (Equiv.ofInjective e he).symm.trans (Equiv.ofInjective e' he')
  refine ⟨e₀.extendSubtype, fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e₀ (e j) ⟨j, rfl⟩]
  have : (Equiv.ofInjective e he).symm ⟨e j, ⟨j, rfl⟩⟩ = j :=
    (Equiv.ofInjective e he).symm_apply_eq.2 (Subtype.ext rfl)
  simp [e₀, this]

noncomputable def restrictForm {s : ℕ} (e : Fin s → Fin d) (f : (Fin d → V) → K) :
    (Fin s → V) → K :=
  fun z => f (Function.extend e z 0)

theorem extend_update {s : ℕ} {e : Fin s → Fin d} (he : Injective e) (z : Fin s → V)
    (j : Fin s) (x : V) :
    Function.extend e (update z j x) 0 = update (Function.extend e z 0) (e j) x := by
  funext i
  by_cases hi : ∃ j', e j' = i
  · obtain ⟨j', rfl⟩ := hi
    rw [he.extend_apply]
    by_cases hj : j' = j
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (he h)), he.extend_apply]
  · rw [extend_apply' _ _ _ hi, Function.update_of_ne (fun h => hi ⟨j, h.symm⟩),
      extend_apply' _ _ _ hi]

theorem restrictForm_isMultilinearOn {B : Finset (Fin d)} {s : ℕ} {e : Fin s → Fin d}
    (he : Injective e) (hB : ∀ i, i ∈ B ↔ ∃ j, e j = i) {f : (Fin d → V) → K}
    (hf : IsMultilinearOn B f) : IsMultilinearOn univ (restrictForm e f) := by
  refine .mk (fun z z' hz => ?_) (fun z j _ a b => ?_) (fun z j _ c a => ?_)
  · rw [funext fun j => hz j (mem_univ j)]
  · simp only [restrictForm, extend_update he]
    exact hf.map_add _ _ ((hB _).2 ⟨j, rfl⟩) a b
  · simp only [restrictForm, extend_update he]
    exact hf.map_smul _ _ ((hB _).2 ⟨j, rfl⟩) c a

omit [Field K] [Module K V] in
theorem restrictForm_isSymmetricOn {B : Finset (Fin d)} {s : ℕ} {e : Fin s → Fin d}
    (he : Injective e) (hB : ∀ i, i ∈ B ↔ ∃ j, e j = i) {f : (Fin d → V) → K}
    (hf : IsSymmetricOn B f) : IsSymmetricOn univ (restrictForm e f) := by
  classical
  intro τ _ z
  let σ : Equiv.Perm (Fin d) := τ.extendDomain (Equiv.ofInjective e he)
  have hσ : ∀ j, σ (e j) = e (τ j) := fun j => by
    have := Equiv.Perm.extendDomain_apply_image τ (Equiv.ofInjective e he) j
    simpa [σ] using this
  have hσ' : ∀ i, i ∉ B → σ i = i := fun i hi => by
    have hi' : i ∉ Set.range e := fun ⟨j, hj⟩ => hi ((hB i).2 ⟨j, hj⟩)
    exact Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.ofInjective e he) hi'
  have key : Function.extend e (z ∘ τ) 0 = Function.extend e z 0 ∘ σ := by
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      simp only [comp_apply, hσ, he.extend_apply]
    · have hi' : i ∉ B := fun h => hi ((hB i).1 h)
      simp only [comp_apply, hσ' i hi', extend_apply' _ _ _ hi]
  simp only [restrictForm]
  rw [key, hf σ hσ']

omit [Module K V] in
theorem restrictForm_isClassicalOn {p : ℕ} {B : Finset (Fin d)} {s : ℕ} {e : Fin s → Fin d}
    (he : Injective e) (hB : ∀ i, i ∈ B ↔ ∃ j, e j = i) {f : (Fin d → V) → K}
    (hf : IsClassicalOn p B f) : IsClassicalOn p univ (restrictForm e f) := by
  intro A _ hc z hz
  refine hf (A.map ⟨e, he⟩) ?_ (by rw [card_map, hc]) _ ?_
  · intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact (hB _).2 ⟨j, rfl⟩
  · intro i hi i' hi'
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    obtain ⟨j', hj', rfl⟩ := mem_map.1 hi'
    simp only [Embedding.coeFn_mk, he.extend_apply]
    exact hz j hj j' hj'

omit [Field K] [Module K V] in
theorem restrictForm_eq_of_symmetric {B : Finset (Fin d)} {s : ℕ} {e e' : Fin s → Fin d}
    (he : Injective e) (he' : Injective e') (hB : ∀ i, i ∈ B ↔ ∃ j, e j = i)
    (hB' : ∀ i, i ∈ B ↔ ∃ j, e' j = i) {f : (Fin d → V) → K} (hf : IsSymmetricOn B f) :
    restrictForm e' f = restrictForm e f := by
  obtain ⟨τ, hτ⟩ := exists_perm_comp_eq he' fun i => (hB i).symm.trans (hB' i)
  funext z
  have key : Function.extend e' z 0 = Function.extend e (z ∘ τ.symm) 0 := by
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      have : e j = e' (τ.symm j) := by rw [hτ, Equiv.apply_symm_apply]
      rw [this, he'.extend_apply, ← this, he.extend_apply]; rfl
    · have hi' : ¬∃ j, e' j = i := fun h => hi ((hB i).1 ((hB' i).2 h))
      rw [extend_apply' _ _ _ hi, extend_apply' _ _ _ hi']
  have hs := restrictForm_isSymmetricOn he hB hf τ.symm (fun i hi => absurd (mem_univ i) hi) z
  simp only [restrictForm] at hs ⊢
  rw [key, hs]

noncomputable def blockEval {s : ℕ} (S : (Fin s → V) → K) (B : Finset (Fin d))
    (h : Fin d → V) : K :=
  if hB : B.card = s then S fun j => h (B.orderEmbOfFin hB j) else 0

theorem mem_iff_orderEmbOfFin {B : Finset (Fin d)} {s : ℕ} (hB : B.card = s) (i : Fin d) :
    i ∈ B ↔ ∃ j, B.orderEmbOfFin hB j = i := by
  rw [← Finset.mem_coe, ← B.range_orderEmbOfFin hB, Set.mem_range]

theorem blockEval_isMultilinearOn {s : ℕ} {S : (Fin s → V) → K}
    (hS : IsMultilinearOn univ S) (B : Finset (Fin d)) :
    IsMultilinearOn B (blockEval S B) := by
  by_cases hB : B.card = s
  · refine (hS.comp_injective (B.orderEmbOfFin hB).injective
      (mem_iff_orderEmbOfFin hB)).congr fun h => ?_
    simp [blockEval, hB]
  · refine IsMultilinearOn.zero.congr fun h => ?_
    simp [blockEval, hB]

theorem blockEval_restrictForm {B : Finset (Fin d)} {s : ℕ} (hB : B.card = s)
    {f : (Fin d → V) → K} (hf : IsMultilinearOn B f) (h : Fin d → V) :
    blockEval (restrictForm (B.orderEmbOfFin hB) f) B h = f h := by
  simp only [blockEval, hB, restrictForm]
  refine hf.eq_of_eqOn _ _ fun i hi => ?_
  obtain ⟨j, rfl⟩ := (mem_iff_orderEmbOfFin hB i).1 hi
  rw [(B.orderEmbOfFin hB).injective.extend_apply]

omit [AddCommGroup V] [Module K V] in
theorem blockEval_map_perm {s : ℕ} {S : (Fin s → V) → K} (hS : IsSymmetricOn univ S)
    (B : Finset (Fin d)) (σ : Equiv.Perm (Fin d)) (h : Fin d → V) :
    blockEval S (B.map σ.toEmbedding) h = blockEval S B (h ∘ σ) := by
  by_cases hB : B.card = s
  · have hB' : (B.map σ.toEmbedding).card = s := by rw [card_map, hB]
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq (e := fun j => σ (B.orderEmbOfFin hB j))
      (e' := (B.map σ.toEmbedding).orderEmbOfFin hB')
      ((B.map σ.toEmbedding).orderEmbOfFin hB').injective (fun i => by
        rw [← mem_iff_orderEmbOfFin hB', mem_map_equiv]
        constructor
        · rintro ⟨j, rfl⟩; simp
        · intro hi
          obtain ⟨j, hj⟩ := (mem_iff_orderEmbOfFin hB _).1 hi
          exact ⟨j, by rw [hj]; simp⟩)
    simp only [blockEval, hB, hB', ↓reduceDIte, comp_apply]
    have := hS τ (fun i hi => absurd (mem_univ i) hi) (fun j => h (σ (B.orderEmbOfFin hB j)))
    rw [← this]
    congr 1
    funext j
    simp [hτ]
  · have hB' : (B.map σ.toEmbedding).card ≠ s := by rw [card_map]; exact hB
    simp [blockEval, hB]

end B0075
