module

public import B0096.Cubical.Labelled
public import B0096.Cubical.Quotient
public import B0096.Construction.Tree
public import B0096.ArtinGroup.Basic

@[expose] public section

namespace B0096

noncomputable section

open Pointwise

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  (L : AbstractSimplicialComplex V)

def LabelPrecedes : L.faces ⊕ Fin r → L.faces ⊕ Fin r → Prop
  | Sum.inl s, Sum.inl s' => s'.1 ⊂ s.1
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, _ => False

def cubeGenerator :
    L.faces ⊕ Fin r → RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r)
  | Sum.inl s => (PresentedGroup.of s, 1)
  | Sum.inr i => (1, FreeGroup.of i)

def IsComplexCube (R n : ℕ) (p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r))
    (κ : Fin n → L.faces ⊕ Fin r) : Prop :=
  (∀ j j' : Fin n, j < j' → LabelPrecedes L (κ j) (κ j')) ∧
  ∀ (j : Fin n) (s : L.faces), κ j = Sum.inl s →
    p.2 ∈ treeSet R s.1 ∧ ∀ (j' : Fin n) (i : Fin r), κ j' = Sum.inr i →
      p.2 * FreeGroup.of i ∈ treeSet R s.1

variable {L}

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem LabelPrecedes.irrefl (d : L.faces ⊕ Fin r) : ¬ LabelPrecedes L d d := by
  rcases d with s | i
  · exact ssubset_irrefl s.1
  · exact id

omit [DecidableEq V] in
theorem eq_of_inr_of_inr {R n : ℕ} {p : RightAngledArtinGroup (subdivisionGraph L) ×
    FreeGroup (Fin r)} {κ : Fin n → L.faces ⊕ Fin r} (h : IsComplexCube L R n p κ) {j j' : Fin n}
    {i i' : Fin r} (hj : κ j = Sum.inr i) (hj' : κ j' = Sum.inr i') : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h.1 j j' hlt
    rw [hj] at this
    exact (this : False)
  · have := h.1 j' j hlt
    rw [hj'] at this
    exact (this : False)

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem snd_mul_cond_inl (p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r))
    (s : L.faces) (b : Bool) : (p * cond b (cubeGenerator L (Sum.inl s)) 1).2 = p.2 := by
  cases b <;> simp [cubeGenerator]

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem snd_mul_cond_inr (p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r))
    (i : Fin r) (b : Bool) :
    (p * cond b (cubeGenerator L (Sum.inr i)) 1).2 = p.2 * cond b (FreeGroup.of i) 1 := by
  cases b <;> simp [cubeGenerator]

omit [DecidableEq V] in
theorem isComplexCube_face {R n : ℕ} (p : RightAngledArtinGroup (subdivisionGraph L) ×
    FreeGroup (Fin r)) (κ : Fin (n + 1) → L.faces ⊕ Fin r) (j : Fin (n + 1)) (b : Bool)
    (h : IsComplexCube L R (n + 1) p κ) :
    IsComplexCube L R n (p * cond b (cubeGenerator L (κ j)) 1) (κ ∘ j.succAbove) := by
  refine ⟨fun j₁ j₂ hj => h.1 _ _ (Fin.strictMono_succAbove j hj), ?_⟩
  intro j₁ s hs
  have hs' : κ (j.succAbove j₁) = Sum.inl s := hs
  rcases hκ : κ j with s₀ | i₀
  · rw [snd_mul_cond_inl]
    refine ⟨(h.2 _ s hs').1, fun j₂ i hi => (h.2 _ s hs').2 _ i hi⟩
  · rw [snd_mul_cond_inr]
    have hno : ∀ (j₂ : Fin n) (i : Fin r), (κ ∘ j.succAbove) j₂ ≠ Sum.inr i := by
      intro j₂ i hi
      exact Fin.succAbove_ne j j₂ (eq_of_inr_of_inr h hi hκ)
    refine ⟨?_, fun j₂ i hi => absurd hi (hno j₂ i)⟩
    cases b
    · simpa using (h.2 _ s hs').1
    · simpa using (h.2 _ s hs').2 j i₀ hκ

omit [DecidableEq V] in
theorem commute_cubeGenerator {R n : ℕ} (p : RightAngledArtinGroup (subdivisionGraph L) ×
    FreeGroup (Fin r)) (κ : Fin n → L.faces ⊕ Fin r) (h : IsComplexCube L R n p κ)
    (j j' : Fin n) : Commute (cubeGenerator L (κ j)) (cubeGenerator L (κ j')) := by
  have key : ∀ d d' : L.faces ⊕ Fin r, LabelPrecedes L d d' →
      Commute (cubeGenerator L d) (cubeGenerator L d') := by
    rintro (s | i) (s' | i') hd
    · exact Prod.ext (RightAngledArtinGroup.commute_of (Or.inr hd)).eq (by simp [cubeGenerator])
    · exact Prod.ext (by simp [cubeGenerator]) (by simp [cubeGenerator])
    · exact (hd : False).elim
    · exact (hd : False).elim
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · exact key _ _ (h.1 j j' hlt)
  · exact Commute.refl _
  · exact (key _ _ (h.1 j' j hlt)).symm

variable (L)

variable (r) in
def cubeComplex (R : ℕ) : PrecubicalSet :=
  PrecubicalSet.cubicalCayleyComplex (cubeGenerator (r := r) L) (IsComplexCube (r := r) L R)
    (fun _ p κ j b h => isComplexCube_face p κ j b h)
    (fun _ p κ h => commute_cubeGenerator p κ h)

variable {L} (hL : IsInvariant (FreeGroup (Fin r)) L)

def labelSmul (γ : FreeGroup (Fin r)) : L.faces ⊕ Fin r → L.faces ⊕ Fin r :=
  Sum.map (fun s => ⟨γ • s.1, hL γ s.1 s.2⟩) id

theorem artinAction_of (γ : FreeGroup (Fin r)) (s : L.faces) :
    artinAction L hL γ (PresentedGroup.of s) = PresentedGroup.of ⟨γ • s.1, hL γ s.1 s.2⟩ :=
  RightAngledArtinGroup.ofIso_of _ s

variable (Γ' : Subgroup (FreeGroup (Fin r)))

abbrev SemidirectGroup : Type :=
  RightAngledArtinGroup (subdivisionGraph L) ⋊[(artinAction L hL).comp Γ'.subtype] Γ'

def vertexSmul (g : SemidirectGroup hL Γ')
    (p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r)) :
    RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r) :=
  (g.left * artinAction L hL g.right p.1, (g.right : FreeGroup (Fin r)) * p.2)

theorem vertexSmul_one (p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r)) :
    vertexSmul hL Γ' 1 p = p := by
  simp [vertexSmul]

theorem vertexSmul_mul (g h : SemidirectGroup hL Γ')
    (p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r)) :
    vertexSmul hL Γ' (g * h) p = vertexSmul hL Γ' g (vertexSmul hL Γ' h p) := by
  ext <;> simp [vertexSmul, mul_assoc, MulAut.mul_apply]

theorem vertexSmul_mul_cubeGenerator (g : SemidirectGroup hL Γ')
    (p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r))
    (d : L.faces ⊕ Fin r) (b : Bool) :
    vertexSmul hL Γ' g p * cond b (cubeGenerator L (labelSmul hL g.right d)) 1 =
      vertexSmul hL Γ' g (p * cond b (cubeGenerator L d) 1) := by
  rcases d with s | i <;> cases b <;>
    simp [vertexSmul, labelSmul, cubeGenerator, artinAction_of, mul_assoc]

theorem isComplexCube_smul {R n : ℕ}
    (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) (g : SemidirectGroup hL Γ')
    (p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r))
    (κ : Fin n → L.faces ⊕ Fin r) (h : IsComplexCube L R n p κ) :
    IsComplexCube L R n (vertexSmul hL Γ' g p) (labelSmul hL g.right ∘ κ) := by
  refine ⟨fun j j' hj => ?_, fun j s hs => ?_⟩
  · have h1 := h.1 j j' hj
    simp only [Function.comp_apply]
    rcases hκ : κ j with s | i <;> rcases hκ' : κ j' with s' | i' <;> rw [hκ, hκ'] at h1
    · change (g.right : FreeGroup (Fin r)) • s'.1 ⊂ (g.right : FreeGroup (Fin r)) • s.1
      simp only [ssubset_iff_subset_not_subset, Finset.smul_finset_subset_smul_finset_iff] at h1 ⊢
      exact h1
    · exact trivial
    · exact (h1 : False).elim
    · exact (h1 : False).elim
  · obtain ⟨s₀, hs₀, rfl⟩ : ∃ s₀, κ j = Sum.inl s₀ ∧
        s = ⟨(g.right : FreeGroup (Fin r)) • s₀.1, hL _ _ s₀.2⟩ := by
      rcases hκ : κ j with s₀ | i
      · refine ⟨s₀, rfl, ?_⟩
        simp only [Function.comp_apply, hκ, labelSmul, Sum.map_inl] at hs
        exact (Sum.inl_injective hs).symm
      · simp [Function.comp_apply, hκ, labelSmul] at hs
    obtain ⟨h1, h2⟩ := h.2 j s₀ hs₀
    refine ⟨(mul_mem_treeSet_iff hfree _ _ _).2 h1, fun j' i hi => ?_⟩
    have hi' : κ j' = Sum.inr i := by
      rcases hκ : κ j' with s' | i'
      · simp [Function.comp_apply, hκ, labelSmul] at hi
      · simp only [Function.comp_apply, hκ, labelSmul, Sum.map_inr, id, Sum.inr.injEq] at hi
        rw [hi]
    change (g.right : FreeGroup (Fin r)) * p.2 * FreeGroup.of i ∈ _
    rw [mul_assoc]
    exact (mul_mem_treeSet_iff hfree _ _ _).2 (h2 j' i hi')

theorem labelSmul_one (d : L.faces ⊕ Fin r) : labelSmul hL 1 d = d := by
  rcases d with s | i <;> simp [labelSmul]

theorem labelSmul_mul (γ δ : FreeGroup (Fin r)) (d : L.faces ⊕ Fin r) :
    labelSmul hL (γ * δ) d = labelSmul hL γ (labelSmul hL δ d) := by
  rcases d with s | i <;> simp [labelSmul, mul_smul]

variable (R : ℕ) (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)

abbrev cubeAction (n : ℕ) : MulAction (SemidirectGroup hL Γ') ((cubeComplex r L R).cube n) where
  smul g x := ⟨(vertexSmul hL Γ' g x.1.1, labelSmul hL g.right ∘ x.1.2),
    isComplexCube_smul hL Γ' hfree g _ _ x.2⟩
  one_smul x := Subtype.ext (Prod.ext (vertexSmul_one hL Γ' x.1.1)
    (funext fun j => labelSmul_one hL (x.1.2 j)))
  mul_smul g h x := Subtype.ext (Prod.ext (vertexSmul_mul hL Γ' g h x.1.1)
    (funext fun j => by
      change labelSmul hL ((g.right : FreeGroup (Fin r)) * h.right) (x.1.2 j) = _
      rw [labelSmul_mul]
      rfl))

theorem cubeAction_smul_val {n : ℕ} (g : SemidirectGroup hL Γ') (x : (cubeComplex r L R).cube n) :
    (@HSMul.hSMul _ _ _ (@instHSMul _ _ (cubeAction hL Γ' R hfree n).toSMul) g x).1 =
      (vertexSmul hL Γ' g x.1.1, labelSmul hL g.right ∘ x.1.2) :=
  rfl

theorem isEquivariantFace_cubeComplex :
    @PrecubicalSet.IsEquivariantFace (cubeComplex r L R) (SemidirectGroup hL Γ') _
      (cubeAction hL Γ' R hfree) := by
  intro n i b g x
  apply Subtype.ext
  apply Prod.ext
  · exact vertexSmul_mul_cubeGenerator hL Γ' g x.1.1 (x.1.2 i) b
  · rfl

theorem cubeAction_free (g : SemidirectGroup hL Γ') (x : (cubeComplex r L R).cube 0)
    (h : @HSMul.hSMul _ _ _ (@instHSMul _ _ (cubeAction hL Γ' R hfree 0).toSMul) g x = x) :
    g = 1 := by
  have h1 := congrArg (fun y => y.1.1) h
  simp only [cubeAction_smul_val, vertexSmul] at h1
  have hr : g.right = 1 := Subtype.ext (by
    have := congrArg Prod.snd h1
    simpa using this)
  have hl : g.left = 1 := by
    have := congrArg Prod.fst h1
    simpa [hr] using this
  exact SemidirectProduct.ext hl hr

end

end B0096
