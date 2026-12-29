module

public import B0190.Pictures.MatrixReindexing

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {M N D : ℕ} {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  (R : FiniteReadings E A 1 hn D) {Δ : E}
  {S T : Finset (Fin Δ.val.cells)} {i : Fin Δ.val.cells}
  (h : Δ.val.CutStep S i T)

namespace FiniteReadings

def Passage (x y : Fin D) : Prop :=
  let u := (R.cuts Δ).state S x
  let v := (R.cuts Δ).state T y
  Transition A hn (Δ.val.rule i) (factorIndex E Δ i) (fun _ => rfl)
    (fun j => u.1.1 (h.inputs h.ready (.inl j)))
    (fun j => v.1.1 (h.outputs h (.inl j))) u.1.2 v.1.2 ∧
  (∀ w, u.1.1 (h.inputs h.ready (.inr w)) = v.1.1 (h.outputs h (.inr w))) ∧
  u.2.val = v.2.val

theorem passage {x : Fin D} (hx : x ∉ (R.cuts Δ).forbidden h) :
    R.Passage h x (((R.cuts Δ).perm S i)⁻¹ x) := by
  let C := R.cuts Δ
  let B := cellModel A hn 1 Δ.val (factorDimension E V N M) (factorIndex E Δ)
    (fun _ _ => rfl) i
  obtain ⟨F, hf, he⟩ := C.action h
  let u := C.state S x
  have hh : C.state T ((C.perm S i)⁻¹ x) = F u := by
    apply (C.index _).injective
    simp only [u, CutPermutations.state, Equiv.apply_symm_apply, ← he]
  let e := splitCoordinates (h.inputs h.ready) B.input
  let q := e.symm u.1.1
  have hn' : (u.1.2 (B.factor q.1)).1 ≠ B.excluded :=
    fun ht => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  obtain ⟨l, hl⟩ := B.covers q.1 q.2.1 (u.1.2 (B.factor q.1)) hn'
  have hu : u.1.1 = e (q.1, (B.source q.1 l).1, q.2.2) := by
    rw [show (B.source q.1 l).1 = q.2.1 from congrArg Prod.fst hl]
    exact (e.apply_symm_apply _).symm
  have ht := (congrArg Prod.snd hl).symm
  obtain ⟨hv, hv', hc⟩ := hf q.1 l q.2.2 u hu ht
  unfold Passage
  dsimp only
  rw [hh]
  unfold e at hu
  refine ⟨⟨q.1, l, ?_, ?_, ht, hv'⟩, ?_, hc.symm⟩
  · funext j
    rw [hu, splitCoordinates_left]
    rfl
  · funext j
    rw [hv, splitCoordinates_left]
    rfl
  · intro j
    rw [hu, hv, splitCoordinates_right, splitCoordinates_right]

theorem Passage.eq {R : FiniteReadings E A 1 hn D} {h : Δ.val.CutStep S i T} {x y : Fin D}
    (hp : R.Passage h x y) : ((R.cuts Δ).perm S i)⁻¹ x = y := by
  let C := R.cuts Δ
  let B := cellModel A hn 1 Δ.val (factorDimension E V N M) (factorIndex E Δ)
    (fun _ _ => rfl) i
  let u := C.state S x
  let v := C.state T y
  obtain ⟨⟨t, l, hx, hy, ht, hv⟩, hs, hc⟩ := hp
  let s := fun w => u.1.1 (h.inputs h.ready (.inr w))
  have hu : u.1.1 = splitCoordinates (h.inputs h.ready) B.input
      (t, (B.source t l).1, s) := by
    funext w
    obtain ⟨j | j, rfl⟩ := (h.inputs h.ready).surjective w
    · rw [splitCoordinates_left]
      exact congrFun hx j
    · rw [splitCoordinates_right]
  obtain ⟨F, hf, he⟩ := C.action h
  obtain ⟨hw, ha, hb⟩ := hf t l s u hu ht
  have hh : F u = v := by
    refine copies_ext D _ _ (Prod.ext (hw.trans ?_) (ha.trans hv.symm)) (hb.trans hc)
    funext w
    obtain ⟨j | j, rfl⟩ := (h.outputs h).surjective w
    · rw [splitCoordinates_left]
      exact (congrFun hy j).symm
    · rw [splitCoordinates_right]
      exact hs j
  have h₁ := he u
  rw [hh] at h₁
  simpa only [u, v, CutPermutations.state, Equiv.apply_symm_apply] using h₁

end FiniteReadings

end

end B0190.Statements.Diagram
