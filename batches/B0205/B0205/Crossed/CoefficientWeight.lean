module

public import B0205.Crossed.WordSpan

@[expose] public noncomputable section

namespace B0205

open Multiset
open B0194 (Weight)

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U]

namespace CrossedProduct

variable (C : CrossedProduct E G R) (φ : R →+* U)

def LowerSum (c : Weight) (x : U) : Prop :=
  ∃ a, IsDershowitzMannaLT a c ∧ (x = 0 ∧ a = 0 ∨ C.RationalSum φ a x)

abbrev LowerWords (w : Weight) (x : U) : Prop :=
  C.WordSpan φ (fun v => IsDershowitzMannaLT v w) x

variable {C φ} {a b c d : Weight} {x y : U}

theorem LowerWords.lowerSum (h : C.LowerWords φ a x) :
    C.LowerSum φ {B0194.Weight.degree a} x := by
  rcases h.exists_sum with rfl | ⟨c, hc, he⟩
  · exact ⟨0, B0194.Weight.lt_singleton (by simp), .inl ⟨rfl, rfl⟩⟩
  refine ⟨c, B0194.Weight.lt_singleton ?_, .inr hc⟩
  intro i hi
  obtain ⟨w, hw, rfl⟩ := he i hi
  exact B0194.Weight.degree_lt hw

theorem LowerWords.mul_word (h : C.LowerWords φ a x) (hy : C.Word φ b y) :
    C.LowerWords φ (a + b) (x * y) :=
  h.mul (Q := fun w => w = b) (.word hy rfl) fun _ _ ht he =>
    he.symm ▸ B0194.Weight.add_right ht b

theorem Word.mul_lowerWords (h : C.Word φ a x) (hy : C.LowerWords φ b y) :
    C.LowerWords φ (a + b) (x * y) :=
  WordSpan.mul (P := fun w => w = a) (.word h rfl) hy fun _ _ he ht =>
    he.symm ▸ B0194.Weight.add_left a ht

theorem LowerWords.mul_lowerWords (h : C.LowerWords φ a x) (hy : C.LowerWords φ b y) :
    C.LowerWords φ (a + b) (x * y) :=
  h.mul hy fun _ _ ha hb => (B0194.Weight.add_right ha _).trans (B0194.Weight.add_left _ hb)

theorem LowerSum.add_sum (h : C.LowerSum φ a x) (hy : C.RationalSum φ b y) :
    C.LowerSum φ (a + b) (x + y) := by
  obtain ⟨c, hc, ⟨rfl, rfl⟩ | he⟩ := h
  · rw [zero_add]
    exact ⟨b, by simpa using B0194.Weight.add_right hc b, .inr hy⟩
  exact ⟨_, B0194.Weight.add_right hc b, .inr (he.add hy)⟩

theorem RationalSum.add_lowerSum (h : C.RationalSum φ a x) (hy : C.LowerSum φ b y) :
    C.LowerSum φ (a + b) (x + y) := by
  rw [add_comm a, add_comm x]
  exact hy.add_sum h

theorem LowerSum.add (h : C.LowerSum φ a x) (hy : C.LowerSum φ b y) :
    C.LowerSum φ (a + b) (x + y) := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨d, hd, hf⟩ := hy
  refine ⟨_, (B0194.Weight.add_right hc d).trans (B0194.Weight.add_left a hd), ?_⟩
  rcases he with ⟨rfl, rfl⟩ | he
  · rwa [zero_add, zero_add]
  rcases hf with ⟨rfl, rfl⟩ | hf
  · rw [add_zero, add_zero]
    exact .inr he
  exact .inr (he.add hf)

theorem LowerSum.mem (h : C.LowerSum φ a x) :
    x ∈ C.wordSubring φ (B0194.Weight.degree a) := by
  obtain ⟨c, hc, ⟨rfl, _⟩ | he⟩ := h
  · exact Subring.zero_mem _
  exact he.mem_wordSubring (B0194.Weight.degree_lt hc).le

theorem LowerSum.inverse_mem (h : C.LowerSum φ a x) (hn : x ≠ 0)
    (hxy : x * y = 1) (hyx : y * x = 1) :
    y ∈ C.wordSubring φ (B0194.Weight.degree a) := by
  obtain ⟨c, hc, hz | he⟩ := h
  · exact (hn hz.1).elim
  exact WordSpan.word (he.inverse hxy hyx) fun j hj =>
    (mem_singleton.mp hj).symm ▸ B0194.Weight.degree_lt hc

theorem LowerWords.of_mem {i : Ordinal.{0}} (h : x ∈ C.wordSubring φ i) :
    C.LowerWords φ {i} x :=
  WordSpan.mono h fun _ ha => B0194.Weight.lt_singleton ha

end CrossedProduct

end B0205
