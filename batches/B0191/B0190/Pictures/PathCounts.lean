module

public import B0190.Pictures.EvaluationPaths

@[expose] public section

namespace B0190.Statements.Diagram.CutPermutations

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {V : Type} {M D N : ℕ} {d : I → Fin (M + 1) → ℕ} {Δ : Diagram P G a b}
  {S T : Finset (Fin Δ.cells)} {l : List (Fin Δ.cells)} {i : Fin Δ.cells}
  {A : ∀ i, Δ.CellTable V d N i} [Fintype I] [Fintype V] (C : CutPermutations A D)

def forbidden (h : Δ.CutStep S i T) : Finset (Fin D) :=
  Finset.univ.filter fun x =>
    ((C.state S x).1.2 ((A i).selected h (C.state S x).1.1)).1 = (A i).excluded

theorem card_forbidden [Nonempty V] (h : Δ.CutStep S i T)
    (hd : IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D) :
    (C.forbidden h).card * (M + 1) = D := by
  refine Eq.trans ?_ (card_configurations_level d _ hd ((A i).selected h) (fun _ => (A i).excluded))
  congr 1
  apply Finset.card_equiv (C.index S).symm
  intro x
  simp only [forbidden, Finset.mem_filter, Finset.mem_univ, true_and]

theorem solves_cons (h : Δ.CutStep S i T) (hl : Δ.CellOrder T l) (x y : Fin D)
    (hx : x ∉ C.forbidden h) (hy : C.Solves T l ((C.perm S i)⁻¹ x) y) :
    C.Solves S (i :: l) x y := by
  obtain ⟨F, hf, he⟩ := C.action h
  let p := C.state S x
  have hh : C.state T ((C.perm S i)⁻¹ x) = F p := by
    apply (C.index T).injective
    simp only [p, state, Equiv.apply_symm_apply, ← he]
  obtain ⟨v, hv, hw, hp, hc⟩ := hy
  rw [hh] at hv hp hc
  let e := splitCoordinates (h.inputs h.ready) (A i).input
  let z := e.symm p.1.1
  let t := z.1
  have hn : (p.1.2 ((A i).factor t)).1 ≠ (A i).excluded :=
    fun hu => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  obtain ⟨k, hk⟩ := (A i).covers t z.2.1 (p.1.2 ((A i).factor t)) hn
  have hu : p.1.1 = e (t, ((A i).source t k).1, z.2.2) := by
    rw [show ((A i).source t k).1 = z.2.1 from congrArg Prod.fst hk]
    exact (e.apply_symm_apply _).symm
  have ht := (congrArg Prod.snd hk).symm
  obtain ⟨ha, hb, hd⟩ := hf t k z.2.2 p hu ht
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := h.extend_values (A i) t k z.2.2 v (hv.symm.trans ha)
  refine ⟨u, hu.trans h₃.symm, hw.trans ?_, .cons ⟨t, k, h₁, h₂, ht, hb⟩
    (hp.congr hl h.next ?_), hc.trans hd⟩
  · funext w
    exact (h₄ w.val fun hi => w.property.2 i hi (Finset.mem_univ _)).symm
  · intro w h'
    exact (h₄ w fun hi => h' i hi (by rw [h.eq]; simp)).symm

def unsolved (S : Finset (Fin Δ.cells)) (l : List (Fin Δ.cells)) :=
  Finset.univ.filter fun x => ¬ C.Solves S l x ((orderProduct C.perm S l)⁻¹ x)

theorem card_unsolved [Nonempty V]
    (hd : ∀ S, IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
    (hs : Δ.IsCut S) (hl : Δ.CellOrder S l) :
    (C.unsolved S l).card * (M + 1) ≤ l.length * D := by
  induction hl with
  | nil =>
    have hh : C.unsolved Finset.univ [] = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply (Finset.mem_filter.mp hx).2
      let p := C.state Finset.univ x
      let u := Function.extend (Subtype.val : Δ.Frontier Finset.univ → _) p.1.1
        (fun _ => Classical.choice (inferInstance : Nonempty V))
      have hu : p.1.1 = Δ.restrictValues u Finset.univ := by
        funext j
        unfold restrictValues u
        rw [Function.Injective.extend_apply Subtype.val_injective]
      exact ⟨u, hu, hu, .nil _, rfl⟩
    rw [hh, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  | @cons S i l hi hl ih =>
    have h : Δ.CutStep S i (insert i S) := ⟨hs, hi, rfl⟩
    have hk : C.unsolved S (i :: l) ⊆
        C.forbidden h ∪ (C.unsolved (insert i S) l).image (C.perm S i) := by
      intro x hx
      by_cases he : x ∈ C.forbidden h
      · exact Finset.mem_union_left _ he
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(C.perm S i)⁻¹ x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply _ _⟩
      intro hy
      apply (Finset.mem_filter.mp hx).2
      rw [orderProduct, mul_inv_rev, Equiv.Perm.mul_apply]
      exact C.solves_cons h hl x _ he hy
    have ha := (Finset.card_le_card hk).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
    apply le_trans (Nat.mul_le_mul_right _ ha)
    rw [add_mul, C.card_forbidden h (hd _), List.length_cons, Nat.succ_mul, add_comm _ D]
    exact Nat.add_le_add_left (ih h.next) _

end

end B0190.Statements.Diagram.CutPermutations
