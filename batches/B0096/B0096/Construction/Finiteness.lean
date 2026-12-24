module

public import B0096.Construction.Complex
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace B0096

noncomputable section

open Pointwise

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V}

def labelRank : L.faces ⊕ Fin r → ℕ
  | Sum.inl s => s.1.card
  | Sum.inr _ => 0

omit [DecidableEq V] in
theorem strictAnti_labelRank {R n : ℕ}
    {p : RightAngledArtinGroup (subdivisionGraph L) × FreeGroup (Fin r)}
    {κ : Fin n → L.faces ⊕ Fin r} (h : IsComplexCube L R n p κ) :
    StrictAnti (labelRank ∘ κ) := by
  intro j j' hj
  have h1 := h.1 j j' hj
  simp only [Function.comp_apply]
  rcases hκ : κ j with s | i <;> rcases hκ' : κ j' with s' | i' <;> rw [hκ, hκ'] at h1
  · exact Finset.card_lt_card h1
  · exact Finset.card_pos.2 (L.isRelLowerSet_faces s.2).1
  · exact (h1 : False).elim
  · exact (h1 : False).elim

omit [DecidableEq V] [MulAction (FreeGroup (Fin r)) V] in
theorem labelRank_le {d : ℕ} (hd : ∀ s ∈ L.faces, s.card ≤ d + 1)
    (x : L.faces ⊕ Fin r) : labelRank x ≤ d + 1 := by
  rcases x with s | i
  · exact hd s.1 s.2
  · exact Nat.zero_le _

omit [DecidableEq V] in
theorem isEmpty_cube {d : ℕ} (hd : ∀ s ∈ L.faces, s.card ≤ d + 1) (R n : ℕ) (hn : d + 2 < n) :
    IsEmpty ((cubeComplex r L R).cube n) := by
  refine ⟨fun x => ?_⟩
  have hm := strictAnti_labelRank x.2
  let f : Fin n → Fin (d + 2) := fun j => ⟨labelRank (x.1.2 j), Nat.lt_succ_of_le
    (labelRank_le hd _)⟩
  have hf : Function.Injective f := fun a b h => hm.injective (congrArg Fin.val h)
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at this
  omega

theorem finite_orbits (hL : IsInvariant (FreeGroup (Fin r)) L)
    (hfree : ∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)
    (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
    (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite)
    (Γ' : Subgroup (FreeGroup (Fin r))) [Γ'.FiniteIndex] (R n : ℕ) :
    Finite (@MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((cubeComplex r L R).cube n) _
      (cubeAction hL Γ' R hfree n)) := by
  let _ := cubeAction hL Γ' R hfree n
  let T₀ : Set (FreeGroup (Fin r)) := Set.range fun q : FreeGroup (Fin r) ⧸ Γ' => q.out⁻¹
  have hT₀ : T₀.Finite := Set.finite_range _
  let F : Set L.faces := ⋃ t ∈ T₀, {s : L.faces | t ∈ treeSet R s.1}
  have hF : F.Finite := hT₀.biUnion fun t _ =>
    ((finite_setOf_mem_treeSet (L := L) horb hloc t).preimage
      Subtype.val_injective.injOn).subset fun s hs => ⟨s.2, hs⟩
  let Lab : Set (L.faces ⊕ Fin r) := Sum.inl '' F ∪ Set.range Sum.inr
  have hLab : Lab.Finite := (hF.image _).union (Set.finite_range _)
  let S : Set ((cubeComplex r L R).cube n) :=
    {x | x.1.1.1 = 1 ∧ x.1.1.2 ∈ T₀ ∧ ∀ j, x.1.2 j ∈ Lab}
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun x => (x.1.1.2, x.1.2))
      ((hT₀.prod (Set.Finite.pi (t := fun _ : Fin n => Lab) fun _ => hLab)).subset ?_) ?_
    · rintro _ ⟨x, ⟨-, hx2, hx3⟩, rfl⟩
      exact ⟨hx2, fun j _ => hx3 j⟩
    · intro x hx y hy hxy
      have h := Prod.ext_iff.1 hxy
      exact Subtype.ext (Prod.ext (Prod.ext (hx.1.trans hy.1.symm) h.1) h.2)
  have := hS.to_subtype
  refine Finite.of_surjective (fun x : S => Quotient.mk _ x.1) ?_
  intro o
  induction o using Quotient.inductionOn with
  | h x =>
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Γ' x.1.1.2⁻¹
  let γ : Γ' := h⁻¹
  let g : SemidirectGroup hL Γ' := ⟨(artinAction L hL γ x.1.1.1)⁻¹, γ⟩
  have hγt : (γ : FreeGroup (Fin r)) * x.1.1.2 = (QuotientGroup.mk x.1.1.2⁻¹ :
      FreeGroup (Fin r) ⧸ Γ').out⁻¹ := by
    rw [hh, mul_inv_rev, inv_inv]
    rfl
  refine ⟨⟨g • x, ?_, ?_, fun j => ?_⟩, mk_smul_eq g x⟩
  · change (artinAction L hL γ x.1.1.1)⁻¹ * artinAction L hL γ x.1.1.1 = 1
    exact inv_mul_cancel _
  · exact ⟨_, hγt.symm⟩
  · change labelSmul hL γ (x.1.2 j) ∈ Lab
    rcases hκ : x.1.2 j with s | i
    · refine Or.inl ⟨⟨(γ : FreeGroup (Fin r)) • s.1, hL _ _ s.2⟩,
        Set.mem_iUnion₂.2 ⟨_, ⟨_, hγt.symm⟩, ?_⟩, rfl⟩
      change (γ : FreeGroup (Fin r)) * x.1.1.2 ∈ treeSet R ((γ : FreeGroup (Fin r)) • s.1)
      rw [mul_mem_treeSet_iff hfree]
      exact (x.2.2 j s hκ).1
    · exact Or.inr ⟨i, rfl⟩
theorem nonempty_cube_top (hr : 0 < r) {R : ℕ} (hR : 1 ≤ R) {d : ℕ} {s : Finset V}
    (hs : s ∈ L.faces) (hcard : s.card = d + 1) : Nonempty ((cubeComplex r L R).cube (d + 2)) := by
  let e : Fin (d + 1) → V := fun m => (s.equivFin.symm (Fin.cast hcard.symm m)).1
  have he : Function.Injective e := fun a b h =>
    Fin.cast_injective _ (s.equivFin.symm.injective (Subtype.ext h))
  have hes : ∀ m, e m ∈ s := fun m => (s.equivFin.symm (Fin.cast hcard.symm m)).2
  let c : ℕ → Finset V := fun j => (Finset.univ.filter fun m : Fin (d + 1) => j ≤ m.1).image e
  have hlast : ∀ j, j ≤ d → e (Fin.last d) ∈ c j := fun j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  have hface : ∀ j, j ≤ d → c j ∈ L.faces := fun j hj =>
    L.isRelLowerSet_faces.mem_of_le hs (fun v hv => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hv
      exact hes m) ⟨_, hlast j hj⟩
  have hlt : ∀ j j', j < j' → j' ≤ d → c j' ⊂ c j := by
    intro j j' hjj hj'
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.image_subset_image fun m hm => ?_, fun h => ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans hjj.le (Finset.mem_filter.1 hm).2⟩
    · have hm : e ⟨j, by omega⟩ ∈ c j :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩)
      rw [← h] at hm
      obtain ⟨m, hm', hme⟩ := Finset.mem_image.1 hm
      have := congrArg Fin.val (he hme)
      have := (Finset.mem_filter.1 hm').2
      simp only at *
      omega
  let κ : Fin (d + 2) → L.faces ⊕ Fin r := fun m =>
    if h : m.1 ≤ d then Sum.inl ⟨c m.1, hface m.1 h⟩ else Sum.inr ⟨0, hr⟩
  refine ⟨⟨((1, orbitCoordinate (e (Fin.last d))), κ), fun j j' hj => ?_, fun j t ht => ?_⟩⟩
  · have hj' : (j' : ℕ) ≤ d + 1 := Nat.lt_succ_iff.1 j'.2
    have hjd : (j : ℕ) ≤ d := by rw [Fin.lt_def] at hj; omega
    simp only [κ, dite_eq_left hjd]
    by_cases h : (j' : ℕ) ≤ d
    · rw [dite_eq_left h]
      exact hlt _ _ hj h
    · rw [dite_eq_right h]
      exact trivial
  · have hjd : (j : ℕ) ≤ d := by
      by_contra h
      simp only [κ, dite_eq_right h] at ht
      exact Sum.inr_ne_inl ht
    simp only [κ, dite_eq_left hjd, Sum.inl.injEq] at ht
    subst ht
    refine ⟨orbitCoordinate_mem_treeSet (hlast _ hjd), fun j' i _ => ?_⟩
    refine wordBall_subset_treeSet (hlast _ hjd) ?_
    rw [mem_wordBall, inv_mul_cancel_left, FreeGroup.norm_of]
    exact hR

end

end B0096
