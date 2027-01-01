module

public import B0198.Cohomology.Maps
public import B0198.Densities.Generating
public import B0198.Galois.Lattices

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

section Coordinates

variable {n : ℕ}

def pairFst : Space (n + n) →ₗ[ℚ_[2]] Space n := LinearMap.funLeft ℚ_[2] ℚ_[2] (Fin.castAdd n)

def pairSnd : Space (n + n) →ₗ[ℚ_[2]] Space n := LinearMap.funLeft ℚ_[2] ℚ_[2] (Fin.natAdd n)


def pairInl : Space n →ₗ[ℚ_[2]] Space (n + n) where
  toFun y := Fin.append y 0
  map_add' y z := funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Pi.zero_apply, add_zero]
  map_smul' c y := funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, Pi.zero_apply, smul_zero,
        RingHom.id_apply]

def pairInr : Space n →ₗ[ℚ_[2]] Space (n + n) where
  toFun y := Fin.append 0 y
  map_add' y z := funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Pi.zero_apply, add_zero]
  map_smul' c y := funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, Pi.zero_apply, smul_zero,
        RingHom.id_apply]

@[simp] theorem pairFst_apply (x : Space (n + n)) (j : Fin n) :
    pairFst x j = x (Fin.castAdd n j) := rfl

@[simp] theorem pairSnd_apply (x : Space (n + n)) (j : Fin n) :
    pairSnd x j = x (Fin.natAdd n j) := rfl

@[simp] theorem pairFst_inl (y : Space n) : pairFst (pairInl y) = y :=
  funext fun j => by
    simp only [pairFst_apply, pairInl, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left]

@[simp] theorem pairFst_inr (y : Space n) : pairFst (pairInr y) = 0 :=
  funext fun j => by
    simp only [pairFst_apply, pairInr, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left,
      Pi.zero_apply]

@[simp] theorem pairSnd_inl (y : Space n) : pairSnd (pairInl y) = 0 :=
  funext fun j => by
    simp only [pairSnd_apply, pairInl, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right,
      Pi.zero_apply]

@[simp] theorem pairSnd_inr (y : Space n) : pairSnd (pairInr y) = y :=
  funext fun j => by
    simp only [pairSnd_apply, pairInr, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right]

theorem pair_eq (x : Space (n + n)) : pairInl (pairFst x) + pairInr (pairSnd x) = x :=
  funext fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Pi.add_apply, pairInl, pairInr, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left,
        Fin.append_right, pairFst_apply, pairSnd_apply, Pi.zero_apply, add_zero, zero_add]

theorem pair_ext {x y : Space (n + n)} (h1 : pairFst x = pairFst y)
    (h2 : pairSnd x = pairSnd y) : x = y := by
  rw [← pair_eq x, ← pair_eq y, h1, h2]

theorem mem_integralPoints_pair {x : Space (n + n)} :
    x ∈ integralPoints (n + n) ↔
      pairFst x ∈ integralPoints n ∧ pairSnd x ∈ integralPoints n := by
  constructor
  · intro h
    exact ⟨fun j => h _, fun j => h _⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact h1 j
    · exact h2 j

def pairMap (M : Space n ≃ₗ[ℚ_[2]] Space n) : Space (n + n) ≃ₗ[ℚ_[2]] Space (n + n) where
  toFun x := pairInl (M (pairFst x)) + pairInr (M (pairSnd x))
  invFun x := pairInl (M.symm (pairFst x)) + pairInr (M.symm (pairSnd x))
  map_add' x y := by simp only [map_add]; abel
  map_smul' c x := by simp only [map_smul, smul_add, RingHom.id_apply]
  left_inv x := by
    apply pair_ext <;> simp
  right_inv x := by
    apply pair_ext <;> simp

@[simp] theorem pairFst_pairMap (M : Space n ≃ₗ[ℚ_[2]] Space n) (x : Space (n + n)) :
    pairFst (pairMap M x) = M (pairFst x) := by
  simp [pairMap]

@[simp] theorem pairSnd_pairMap (M : Space n ≃ₗ[ℚ_[2]] Space n) (x : Space (n + n)) :
    pairSnd (pairMap M x) = M (pairSnd x) := by
  simp [pairMap]

def pairLattice (T : Set (Space n)) : Set (Space (n + n)) :=
  {x | pairFst x ∈ T ∧ pairSnd x ∈ T}

theorem pairLattice_eq (M : Space n ≃ₗ[ℚ_[2]] Space n) :
    pairLattice (M '' integralPoints n) = pairMap M '' integralPoints (n + n) := by
  ext x
  constructor
  · rintro ⟨⟨y1, hy1, e1⟩, ⟨y2, hy2, e2⟩⟩
    refine ⟨pairInl y1 + pairInr y2, mem_integralPoints_pair.mpr (by simpa using ⟨hy1, hy2⟩), ?_⟩
    apply pair_ext <;> simp [e1, e2]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨pairFst y, (mem_integralPoints_pair.mp hy).1, by simp⟩,
      ⟨pairSnd y, (mem_integralPoints_pair.mp hy).2, by simp⟩⟩

end Coordinates

section Representation

variable {n : ℕ} {G : Type} [Monoid G]

def prodSelf (ρ : Representation ℚ_[2] G (Space n)) : Representation ℚ_[2] G (Space (n + n)) where
  toFun g := pairInl ∘ₗ ρ g ∘ₗ pairFst + pairInr ∘ₗ ρ g ∘ₗ pairSnd
  map_one' := LinearMap.ext fun x => by simp [pair_eq]
  map_mul' g h := LinearMap.ext fun x => by simp

variable (ρ : Representation ℚ_[2] G (Space n))

@[simp] theorem pairFst_prodSelf (g : G) (x : Space (n + n)) :
    pairFst (prodSelf ρ g x) = ρ g (pairFst x) := by
  simp [prodSelf]

@[simp] theorem pairSnd_prodSelf (g : G) (x : Space (n + n)) :
    pairSnd (prodSelf ρ g x) = ρ g (pairSnd x) := by
  simp [prodSelf]

@[simp] theorem prodSelf_inl (g : G) (y : Space n) :
    prodSelf ρ g (pairInl y) = pairInl (ρ g y) := by
  simp [prodSelf]

@[simp] theorem prodSelf_inr (g : G) (y : Space n) :
    prodSelf ρ g (pairInr y) = pairInr (ρ g y) := by
  simp [prodSelf]

theorem block_commute {f : Module.End ℚ_[2] (Space (n + n))}
    (hf : ∀ g x, f (prodSelf ρ g x) = prodSelf ρ g (f x)) {p : Space (n + n) →ₗ[ℚ_[2]] Space n}
    (hp : ∀ g x, p (prodSelf ρ g x) = ρ g (p x)) {i : Space n →ₗ[ℚ_[2]] Space (n + n)}
    (hi : ∀ g x, i (ρ g x) = prodSelf ρ g (i x)) (g : G) (x : Space n) :
    (p ∘ₗ f ∘ₗ i) (ρ g x) = ρ g ((p ∘ₗ f ∘ₗ i) x) := by
  simp only [LinearMap.comp_apply, hi, hf, hp]

theorem block_apply (f : Module.End ℚ_[2] (Space (n + n))) (p : Space (n + n) →ₗ[ℚ_[2]] Space n)
    (x : Space (n + n)) :
    p (f x) = (p ∘ₗ f ∘ₗ pairInl) (pairFst x) + (p ∘ₗ f ∘ₗ pairInr) (pairSnd x) := by
  conv_lhs => rw [← pair_eq x]
  simp

theorem eq_zero_of_blocks {f : Module.End ℚ_[2] (Space (n + n))}
    (h1 : pairFst ∘ₗ f ∘ₗ pairInl = 0) (h2 : pairFst ∘ₗ f ∘ₗ pairInr = 0)
    (h3 : pairSnd ∘ₗ f ∘ₗ pairInl = 0) (h4 : pairSnd ∘ₗ f ∘ₗ pairInr = 0) : f = 0 := by
  refine LinearMap.ext fun x => pair_ext ?_ ?_
  · rw [block_apply f pairFst, h1, h2]
    simp
  · rw [block_apply f pairSnd, h3, h4]
    simp

end Representation

section Hypotheses

variable {G : Type} [Group G] {n : ℕ}

theorem semisimple_prodSelf {ρ : Representation ℚ_[2] G (Space n)} (h : Semisimple ρ) :
    Semisimple (prodSelf ρ) := by
  intro W hW
  let P := W.map pairFst
  let K := W.comap pairInr
  have hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P := by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨prodSelf ρ g w, hW g w hw, pairFst_prodSelf ρ g w⟩
  have hK : ∀ g, ∀ x ∈ K, ρ g x ∈ K := fun g x hx => by
    change pairInr (ρ g x) ∈ W
    rw [← prodSelf_inr]
    exact hW g _ hx
  obtain ⟨P', hPc, hP'⟩ := h P hP
  obtain ⟨K', hKc, hK'⟩ := h K hK
  refine ⟨P'.comap pairFst ⊓ K'.comap pairSnd, ⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨h1, h2⟩
    have hf : pairFst x = 0 := (Submodule.disjoint_def.mp hPc.disjoint) _ ⟨x, hx, rfl⟩ h1
    have hx' : x = pairInr (pairSnd x) := by
      conv_lhs => rw [← pair_eq x]
      rw [hf, map_zero, zero_add]
    have hs : pairSnd x = 0 := (Submodule.disjoint_def.mp hKc.disjoint) _
      (by change pairInr _ ∈ W; rw [← hx']; exact hx) h2
    rw [hx', hs, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx1 : pairFst x ∈ P ⊔ P' := by
      rw [hPc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨p, ⟨w0, hw0, rfl⟩, p', hp', hpp⟩ := Submodule.mem_sup.mp hx1
    have hx2 : pairSnd (x - w0) ∈ K ⊔ K' := by
      rw [hKc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨k, hk, k', hk', hkk⟩ := Submodule.mem_sup.mp hx2
    refine Submodule.mem_sup.mpr ⟨w0 + pairInr k, W.add_mem hw0 hk, pairInl p' + pairInr k',
      ⟨by simpa using hp', by simpa using hk'⟩, ?_⟩
    apply pair_ext
    · simp only [map_add, pairFst_inl, pairFst_inr, add_zero]
      rw [← hpp]
    · simp only [map_add, pairSnd_inl, pairSnd_inr, zero_add, map_sub] at hkk ⊢
      rw [add_assoc, hkk]
      abel
  · rintro g x ⟨h1, h2⟩
    exact ⟨by simpa using hP' g _ h1, by simpa using hK' g _ h2⟩

end Hypotheses

end B0198.Twists
