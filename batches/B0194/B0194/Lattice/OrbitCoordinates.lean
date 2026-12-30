module

public import B0194.Lattice.OrbitDecomposition

@[expose] public noncomputable section

namespace B0194

universe u v w

structure OrbitCoordinates (G : Type u) [Group G] {V : Type v} [MulAction G V]
    {ι : Type w} (label : ι → V) where
  A : Type w
  J : A → Type w
  [finiteA : Fintype A]
  [finiteJ : ∀ a, Fintype (J a)]
  r : A → V
  e : (Σ a, J a) ≃ ι
  t : ∀ a, J a → G
  disjoint : ∀ a b (g : G), g • r a = r b → a = b
  transport : ∀ a i, t a i • r a = label (e ⟨a, i⟩)

attribute [instance] OrbitCoordinates.finiteA OrbitCoordinates.finiteJ

namespace OrbitCoordinates

variable {G : Type*} [Group G] {V : Type*} [MulAction G V] {ι : Type*} {label : ι → V}

def ofLabel (G : Type*) [Group G] {V : Type*} [MulAction G V] {ι : Type*} [Fintype ι]
    (label : ι → V) : OrbitCoordinates G label := by
  classical
  let s : Setoid ι :=
    { r := fun i j => ∃ g : G, g • label i = label j
      iseqv := ⟨fun i => ⟨1, one_smul _ _⟩, by
        rintro i j ⟨g, hg⟩
        exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩, by
        rintro i j k ⟨g, hg⟩ ⟨h, hh⟩
        exact ⟨h * g, by rw [mul_smul, hg, hh]⟩⟩ }
  let q := Quotient.mk s
  let r := fun a : Quotient s => label a.out
  have ht (a : Quotient s) (i : {i // q i = a}) : ∃ g : G, g • r a = label i.val :=
    Quotient.exact (a.out_eq.trans i.property.symm)
  exact
    { A := Quotient s
      J := fun a => {i // q i = a}
      finiteA := Fintype.ofSurjective q Quotient.mk_surjective
      r := r
      e := Equiv.sigmaFiberEquiv q
      t := fun a i => (ht a i).choose
      disjoint := fun a b g hg => a.out_eq.symm.trans
        ((Quotient.sound (s := s) (a := a.out) (b := b.out) ⟨g, hg⟩).trans b.out_eq)
      transport := fun a i => (ht a i).choose_spec }

variable (C : OrbitCoordinates G label)

abbrev H (a : C.A) := MulAction.stabilizer G (C.r a)

abbrev Family := ∀ a, InvariantSubspace (C.J a) (C.H a)

def assemble (W : C.Family) : InvariantSubspace ι G :=
  orbitSum C.r C.e C.t W

theorem mem_assemble (W : C.Family) (x : L2 (ι × G)) :
    x ∈ (C.assemble W).1 ↔ ∀ a g, orbitRestriction C.r C.e C.t a g x ∈ (W a).1 :=
  mem_orbitSum _ _ _ _ _

theorem select_mem (W : C.Family) (v : V) (x : L2 (ι × G)) (hx : x ∈ (C.assemble W).1) :
    l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ (C.assemble W).1 :=
  l2Select_mem_orbitSum _ _ _ W label C.transport v x hx

theorem dim_assemble [Fintype ι] (W : C.Family) :
    InvariantSubspace.dim (C.assemble W) = ∑ a, InvariantSubspace.dim (W a) :=
  dim_orbitSum _ _ _ W label C.disjoint C.transport

theorem exists_assemble [Fintype ι] (X : InvariantSubspace ι G)
    (hs : ∀ v, ∀ x ∈ X.1, l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ X.1) :
    ∃ W : C.Family, C.assemble W = X := by
  let W : C.Family := fun a =>
    ⟨fibreSpace _ (orbitEmbedding_injective C.r C.e C.t a) X.1,
      isClosed_fibreSpace _ _ _ X.2.1,
      isRightInvariant_orbit_fibre _ _ _ label C.disjoint C.transport _ X.2.2 hs a⟩
  exact ⟨W, orbitSum_eq _ _ _ W label C.disjoint C.transport X hs fun _ => rfl⟩

def prod (d : ℕ) : OrbitCoordinates G (fun i : ι × Fin d => label i.1) where
  A := C.A
  J := fun a => C.J a × Fin d
  r := C.r
  e :=
    { toFun := fun p => (C.e ⟨p.1, p.2.1⟩, p.2.2)
      invFun := fun p => ⟨(C.e.symm p.1).1, (C.e.symm p.1).2, p.2⟩
      left_inv := by
        rintro ⟨a, i, j⟩
        dsimp only
        rw [Equiv.symm_apply_apply]
      right_inv := by rintro ⟨i, j⟩; simp }
  t := fun a i => C.t a i.1
  disjoint := C.disjoint
  transport := fun a i => C.transport a i.1

end OrbitCoordinates

end B0194
