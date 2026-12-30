module

public import B0194.Rank.RationalExpression

@[expose] public noncomputable section

namespace B0194

open Multiset (mem_add mem_singleton)
open MonoidAlgebra

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U)

inductive WordSpan (P : Weight → Prop) : U → Prop
  | zero : WordSpan P 0
  | word {a : Weight} {x : U} : Word φ a x → P a → WordSpan P x
  | add {x y : U} : WordSpan P x → WordSpan P y → WordSpan P (x + y)

variable {φ} {P Q R : Weight → Prop} {a b c : Weight} {x y : U}

namespace WordSpan

theorem mono (hx : WordSpan φ P x) (h : ∀ a, P a → Q a) : WordSpan φ Q x := by
  induction hx with
  | zero => exact .zero
  | word hw ha => exact .word hw (h _ ha)
  | add _ _ ih ij => exact .add ih ij

theorem mul (hx : WordSpan φ P x) (hy : WordSpan φ Q y)
    (h : ∀ a b, P a → Q b → R (a + b)) : WordSpan φ R (x * y) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ij => rw [add_mul]; exact .add ih ij
  | word hw ha =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih ij => rw [mul_add]; exact .add ih ij
    | word hv hb => exact .word (hw.mul hv) (h _ _ ha hb)

theorem exists_sum (hx : WordSpan φ P x) :
    x = 0 ∨ ∃ c, RationalSum φ c x ∧ ∀ i ∈ c, ∃ a, P a ∧ i = Weight.degree a := by
  induction hx with
  | zero => exact .inl rfl
  | word hw ha =>
    exact .inr ⟨_, hw.term, fun _ hi => ⟨_, ha, mem_singleton.mp hi⟩⟩
  | add _ _ ih ij =>
    rcases ih with rfl | ⟨a, ha, hp⟩
    · rwa [zero_add]
    rcases ij with rfl | ⟨b, hb, hq⟩
    · rw [add_zero]
      exact .inr ⟨a, ha, hp⟩
    exact .inr ⟨_, ha.add hb, fun i hi => (mem_add.mp hi).elim (hp i) (hq i)⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → U) (h : ∀ i ∈ s, WordSpan φ P (f i)) :
    WordSpan φ P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end WordSpan

theorem Word.neg_one (φ : MonoidAlgebra E G →+* U) : Word φ 0 (-1) := by
  have he : homogeneousUnit φ (1, -1) = -1 := by
    simp [homogeneousUnit, single_neg, ← MonoidAlgebra.one_def]
  rw [← he]
  exact ⟨_, _, .monomial _⟩

def wordSubring (φ : MonoidAlgebra E G →+* U) (i : Ordinal.{0}) : Subring U where
  carrier := {x | WordSpan φ (fun w => ∀ j ∈ w, j < i) x}
  zero_mem' := .zero
  one_mem' := .word (Word.one _) (by simp)
  add_mem' hx hy := WordSpan.add hx hy
  mul_mem' hx hy := WordSpan.mul hx hy fun _ _ ha hb j hj =>
    (mem_add.mp hj).elim (ha j) (hb j)
  neg_mem' {x} hx := by
    rw [← neg_one_mul x]
    exact WordSpan.mul (P := fun w => w = 0) (.word (Word.neg_one φ) rfl) hx
      fun _ _ ha hb => by rwa [ha, zero_add]

theorem RationalSum.span (hx : RationalSum φ c x) (h : ∀ w, Weight.degree w ∈ c → P w) :
    WordSpan φ P x := by
  obtain ⟨g, S, he⟩ := hx
  suffices ∀ {k g S c x}, RationalExpression φ k g S c x → k = true →
      (∀ w, Weight.degree w ∈ c → P w) → WordSpan φ P x from this he rfl h
  intro k g S c x hh
  induction hh with
  | monomial | inverse => simp
  | term hw => exact fun _ hp => .word ⟨_, _, hw⟩ (hp _ (by simp))
  | add _ _ ih ij =>
    exact fun _ hp => .add (ih rfl fun w hw => hp w (mem_add.mpr (.inl hw)))
      (ij rfl fun w hw => hp w (mem_add.mpr (.inr hw)))

theorem RationalSum.mem_wordSubring (hx : RationalSum φ a x) {i : Ordinal.{0}}
    (ha : Weight.degree a ≤ i) : x ∈ wordSubring φ i :=
  hx.span fun _ hw _ hj =>
    (Weight.lt_degree_of_mem hj).trans ((Weight.lt_degree_of_mem hw).trans_le ha)

theorem exists_rationalSum_of_mem_divisionClosure (φ : MonoidAlgebra E G →+* U)
    (hx : x ∈ divisionClosure φ.range) (hn : x ≠ 0) : ∃ c, RationalSum φ c x := by
  let S : Subring U :=
    { carrier := {x | WordSpan φ (fun _ => True) x}
      zero_mem' := .zero
      one_mem' := .word (Word.one _) trivial
      add_mem' hx hy := WordSpan.add hx hy
      mul_mem' hx hy := WordSpan.mul hx hy fun _ _ _ _ => trivial
      neg_mem' {x} hx := by
        rw [← neg_one_mul x]
        exact WordSpan.mul (P := fun _ => True) (.word (Word.neg_one φ) trivial) hx
          fun _ _ _ _ => trivial }
  have hs : divisionClosure φ.range ≤ S := by
    apply sInf_le
    constructor
    · rintro _ ⟨z, rfl⟩
      induction z using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact S.zero_mem
      | add _ _ ih ij => rw [map_add]; exact S.add_mem ih ij
      | single g a =>
        by_cases ha : a = 0
        · rw [ha, single_zero, map_zero]; exact S.zero_mem
        exact WordSpan.word (a := 0) ⟨_, _, .monomial (g, Units.mk0 a ha)⟩ trivial
    · intro z t hz hzt htz
      have hw : WordSpan φ (fun _ => True) z := hz
      rcases hw.exists_sum with rfl | ⟨_, hh, _⟩
      · rw [zero_mul] at hzt
        rw [← one_mul t, ← hzt, zero_mul]
        exact S.zero_mem
      exact WordSpan.word (hh.inverse hzt htz) trivial
  have hw : WordSpan φ (fun _ => True) x := hs hx
  obtain ⟨c, hc, _⟩ := hw.exists_sum.resolve_left hn
  exact ⟨c, hc⟩

end B0194
