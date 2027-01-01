module

public import B0194.Rank.WordSpan

@[expose] public noncomputable section

namespace B0194

open Multiset

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U)

def LowerSum (c : Weight) (x : U) : Prop :=
  ∃ a, IsDershowitzMannaLT a c ∧ (x = 0 ∧ a = 0 ∨ RationalSum φ a x)

abbrev LowerWords (w : Weight) (x : U) : Prop :=
  WordSpan φ (fun v => IsDershowitzMannaLT v w) x

variable {φ} {a b c d : Weight} {x y : U}

theorem LowerWords.lowerSum (h : LowerWords φ a x) :
    LowerSum φ {Weight.degree a} x := by
  rcases h.exists_sum with rfl | ⟨c, hc, he⟩
  · exact ⟨0, Weight.lt_singleton (by simp), .inl ⟨rfl, rfl⟩⟩
  refine ⟨c, Weight.lt_singleton ?_, .inr hc⟩
  intro i hi
  obtain ⟨w, hw, rfl⟩ := he i hi
  exact Weight.degree_lt hw

theorem LowerWords.mul_word (h : LowerWords φ a x) (hy : Word φ b y) :
    LowerWords φ (a + b) (x * y) :=
  h.mul (Q := fun w => w = b) (.word hy rfl) fun _ _ ht he =>
    he.symm ▸ Weight.add_right ht b

theorem Word.mul_lowerWords (h : Word φ a x) (hy : LowerWords φ b y) :
    LowerWords φ (a + b) (x * y) :=
  WordSpan.mul (P := fun w => w = a) (.word h rfl) hy fun _ _ he ht =>
    he.symm ▸ Weight.add_left a ht

theorem LowerWords.mul_lowerWords (h : LowerWords φ a x) (hy : LowerWords φ b y) :
    LowerWords φ (a + b) (x * y) :=
  h.mul hy fun _ _ ha hb => (Weight.add_right ha _).trans (Weight.add_left _ hb)

theorem LowerSum.add_sum (h : LowerSum φ a x) (hy : RationalSum φ b y) :
    LowerSum φ (a + b) (x + y) := by
  obtain ⟨c, hc, ⟨rfl, rfl⟩ | he⟩ := h
  · rw [zero_add]
    exact ⟨b, by simpa using Weight.add_right hc b, .inr hy⟩
  exact ⟨_, Weight.add_right hc b, .inr (he.add hy)⟩

theorem RationalSum.add_lowerSum (h : RationalSum φ a x) (hy : LowerSum φ b y) :
    LowerSum φ (a + b) (x + y) := by
  rw [add_comm a, add_comm x]
  exact hy.add_sum h

theorem LowerSum.add (h : LowerSum φ a x) (hy : LowerSum φ b y) :
    LowerSum φ (a + b) (x + y) := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨d, hd, hf⟩ := hy
  refine ⟨_, (Weight.add_right hc d).trans (Weight.add_left a hd), ?_⟩
  rcases he with ⟨rfl, rfl⟩ | he
  · rwa [zero_add, zero_add]
  rcases hf with ⟨rfl, rfl⟩ | hf
  · rw [add_zero, add_zero]
    exact .inr he
  exact .inr (he.add hf)

theorem LowerSum.mem (h : LowerSum φ a x) :
    x ∈ wordSubring φ (Weight.degree a) := by
  obtain ⟨c, hc, ⟨rfl, _⟩ | he⟩ := h
  · exact Subring.zero_mem _
  exact he.mem_wordSubring (Weight.degree_lt hc).le

theorem LowerSum.inverse_mem (h : LowerSum φ a x) (hn : x ≠ 0)
    (hxy : x * y = 1) (hyx : y * x = 1) :
    y ∈ wordSubring φ (Weight.degree a) := by
  obtain ⟨c, hc, hz | he⟩ := h
  · exact (hn hz.1).elim
  exact WordSpan.word (he.inverse hxy hyx) fun j hj =>
    (mem_singleton.mp hj).symm ▸ Weight.degree_lt hc

theorem LowerWords.of_mem {i : Ordinal.{0}} (h : x ∈ wordSubring φ i) :
    LowerWords φ {i} x :=
  WordSpan.mono h fun _ ha => Weight.lt_singleton ha

end B0194
