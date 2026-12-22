module

public import B0029.Words.One
public import B0029.ResidueColoring.Stable
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace B0029.ResidueColoring
open Finset

def InInterval (p : Finset ℕ × Finset ℕ) (X : Finset ℕ) := p.1 ⊆ X ∧ X ⊆ p.2

structure IsIntervalFn (S : Finset ℕ) (f : Finset ℕ → Finset ℕ × Finset ℕ) : Prop where
  valid : ∀ X ⊆ S, X.Nonempty →
    InInterval (f X) X ∧ (f X).1.Nonempty ∧ (f X).2 ⊆ S ∧ S.card ≤ 2 * (f X).2.card
  constant : ∀ X ⊆ S, X.Nonempty → ∀ Y, InInterval (f X) Y → f Y = f X

private theorem exists_isIntervalFn_range (n : ℕ) (pos : 0 < n) :
    ∃ f, IsIntervalFn (range n) f := by
  classical
  obtain ⟨P, valid, cover⟩ := Words.One.hasPartition_one n pos
  choose! f hit only using cover
  refine ⟨f, ?_, ?_⟩
  · intro X sub big
    obtain ⟨mem, l, u⟩ := hit X sub (card_pos.mpr big)
    obtain ⟨low, _, high, size⟩ := valid _ mem
    exact ⟨⟨l, u⟩, card_pos.mp low, high, by rw [card_range]; omega⟩
  intro X sub big Y p
  have mem := (hit X sub (card_pos.mpr big)).1
  obtain ⟨low, _, high, _⟩ := valid _ mem
  exact (only Y (p.2.trans high) (low.trans (card_le_card p.1)) (f X) ⟨mem, p⟩).symm

theorem exists_isIntervalFn (S : Finset ℕ) (nonempty : S.Nonempty) :
    ∃ f, IsIntervalFn S f := by
  classical
  let e := S.equivFin
  let index := fun x => if h : x ∈ S then (e ⟨x, h⟩).val else 0
  let unindex := fun i => if h : i < S.card then (e.symm ⟨i, h⟩).val else 0
  let encode := fun X : Finset ℕ => X.image index
  let decode := fun X : Finset ℕ => X.image unindex
  have a (x) (hx : x ∈ S) : index x ∈ range S.card ∧ unindex (index x) = x := by
    have lt : index x < S.card := by
      simp only [index, dite_eq_left hx]
      exact Fin.isLt _
    refine ⟨mem_range.mpr lt, ?_⟩
    simp [unindex, index, hx]
  have b (i) (hi : i ∈ range S.card) : unindex i ∈ S ∧ index (unindex i) = i := by
    have lt := mem_range.mp hi
    have z : unindex i ∈ S := by simpa only [unindex, dite_eq_left lt] using
      (e.symm ⟨i, lt⟩).property
    refine ⟨z, ?_⟩
    simp [index, unindex, lt]
  have enc {X} (h : X ⊆ S) : encode X ⊆ range S.card :=
    image_subset_iff.mpr (fun x hx => (a x (h hx)).1)
  have dec {X} (h : X ⊆ range S.card) : decode X ⊆ S :=
    image_subset_iff.mpr (fun i hi => (b i (h hi)).1)
  have back {X} (h : X ⊆ S) : decode (encode X) = X := by
    rw [show decode (encode X) = _ from image_image ..]
    exact (image_congr (g := id) (fun x hx => (a x (h hx)).2)).trans image_id
  have forth {X} (h : X ⊆ range S.card) : encode (decode X) = X := by
    rw [show encode (decode X) = _ from image_image ..]
    exact (image_congr (g := id) (fun x hx => (b x (h hx)).2)).trans image_id
  obtain ⟨f, loc⟩ := exists_isIntervalFn_range S.card (card_pos.mpr nonempty)
  let pick := fun X => (decode (f (encode X)).1, decode (f (encode X)).2)
  refine ⟨pick, ?_, ?_⟩
  · intro X sub big
    obtain ⟨⟨l, u⟩, floor, ceil, size⟩ := loc.valid (encode X) (enc sub) (big.image _)
    have low : decode (f (encode X)).1 ⊆ decode (encode X) := image_subset_image l
    have high : decode (encode X) ⊆ decode (f (encode X)).2 := image_subset_image u
    rw [back sub] at low high
    have le : (encode (decode (f (encode X)).2)).card ≤ (decode (f (encode X)).2).card :=
      card_image_le
    rw [forth ceil] at le
    rw [card_range] at size
    exact ⟨⟨low, high⟩, floor.image _, dec ceil, size.trans (Nat.mul_le_mul_left _ le)⟩
  intro X sub big Y cover
  obtain ⟨⟨l, _⟩, _, ceil, _⟩ := loc.valid (encode X) (enc sub) (big.image _)
  have low : encode (decode (f (encode X)).1) ⊆ encode Y := image_subset_image cover.1
  have high : encode Y ⊆ encode (decode (f (encode X)).2) := image_subset_image cover.2
  rw [forth (l.trans (enc sub))] at low
  rw [forth ceil] at high
  have eq := loc.constant _ (enc sub) (big.image _) _ ⟨low, high⟩
  simp only [pick, eq]

end B0029.ResidueColoring
