module

public import B0023.Main
public import B0027.Statements.Basic

@[expose] public section

namespace B0027
open Finset B0027.Statements

variable {ι : Type} [Fintype ι] [DecidableEq ι] (size : ι → ℕ)

theorem vcDim_tuple (two : ∀ i, 2 ≤ size i) :
    vcDimOf (tupleEval size) = Fintype.card ι := by
  apply le_antisymm
  · unfold vcDimOf Finset.vcDim
    refine Finset.sup_le fun S hS => ?_
    have sh := mem_shatterer.mp hS
    have inj : Set.InjOn (fun p : Σ i, Fin (size i) => p.1) S := by
      rintro ⟨i, x⟩ hx ⟨j, y⟩ hy (rfl : i = j)
      have pair : ({⟨i, x⟩, ⟨i, y⟩} : Finset (Σ i, Fin (size i))) ⊆ S := by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact hx
        · rw [mem_singleton.mp hp]
          exact hy
      obtain ⟨u, hu, eq⟩ := sh pair
      obtain ⟨h, -, rfl⟩ := mem_image.mp hu
      have a : (⟨i, x⟩ : Σ i, Fin (size i)) ∈ S ∩ univ.filter (tupleEval size h · = true) := by
        rw [eq]
        exact mem_insert_self _ _
      have b : (⟨i, y⟩ : Σ i, Fin (size i)) ∈ S ∩ univ.filter (tupleEval size h · = true) := by
        rw [eq]
        exact mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_inter, mem_filter, mem_univ, true_and, tupleEval,
        decide_eq_true_eq] at a b
      rw [a.2, b.2]
    calc S.card = (S.image Sigma.fst).card := (card_image_of_injOn inj).symm
      _ ≤ Fintype.card ι := card_le_univ _
  · let pt (i : ι) : Σ i, Fin (size i) := ⟨i, ⟨0, by have := two i; omega⟩⟩
    have inj : Function.Injective pt := fun i j e => congrArg Sigma.fst e
    have sh : (family (tupleEval size)).Shatters (univ.map ⟨pt, inj⟩) := by
      intro t ht
      let h : ∀ i, Fin (size i) := fun i =>
        if pt i ∈ t then ⟨0, by have := two i; omega⟩ else ⟨1, by have := two i; omega⟩
      have pick (i : ι) : (pt i).2 = h i ↔ pt i ∈ t := by
        by_cases hi : pt i ∈ t
        · simp [h, hi, pt]
        · simp [h, hi, pt, Fin.ext_iff]
      refine ⟨univ.filter fun z => tupleEval size h z = true, mem_image_of_mem _ (mem_univ h), ?_⟩
      ext p
      constructor
      · intro hp
        obtain ⟨hp₁, hp₂⟩ := mem_inter.mp hp
        obtain ⟨i, -, rfl⟩ := mem_map.mp hp₁
        simp only [mem_filter, mem_univ, true_and, tupleEval, decide_eq_true_eq] at hp₂
        exact (pick i).mp hp₂
      · intro hp
        obtain ⟨i, -, rfl⟩ := mem_map.mp (ht hp)
        refine mem_inter.mpr ⟨ht hp, ?_⟩
        simp only [mem_filter, mem_univ, true_and, tupleEval, decide_eq_true_eq]
        exact (pick i).mpr hp
    simpa [vcDimOf] using sh.card_le_vcDim

omit [Fintype ι] in
private theorem star_all (two : ∀ i, 2 ≤ size i) (i₀ : ι) :
    IsHollowStar (tupleEval size)
      (fun j : Fin (size i₀) => ((⟨i₀, j⟩ : Σ i, Fin (size i)), false)) := by
  constructor
  · rintro ⟨h, hh⟩
    have := hh (h i₀)
    simp [fitsOf, tupleEval] at this
  · rintro T ⟨pts, j, hj, rest⟩
    let h₀ : ∀ i, Fin (size i) := fun i => ⟨0, by have := two i; omega⟩
    refine ⟨Function.update h₀ i₀ j, fun l => ?_⟩
    unfold fitsOf
    rw [pts l]
    simp only [tupleEval, Function.update_self]
    by_cases e : l = j
    · subst e
      simpa using hj
    · simp only [rest l e, e, decide_false]

private theorem star_le {k : ℕ} {S : Fin k → (Σ i, Fin (size i)) × Bool}
    (hS : IsHollowStar (tupleEval size) S) : k ≤ 2 ∨ ∃ i, k ≤ size i := by
  let flip (j : Fin k) := Function.update S j ((S j).1, !(S j).2)
  have off {j l : Fin k} (ne : l ≠ j) : flip j l = S l := Function.update_of_ne ne _ _
  have re (j : Fin k) : Realizable (tupleEval size) (flip j) := by
    refine hS.2 _ ⟨fun l => ?_, j, by simp [flip], fun l hl => by rw [off hl]⟩
    by_cases e : l = j
    · subst e
      simp [flip]
    · rw [off e]
  by_cases hdisj : ∃ j₁ j₂, j₁ ≠ j₂ ∧
      ∀ h, ¬ (fitsOf (tupleEval size) (S j₁) h ∧ fitsOf (tupleEval size) (S j₂) h)
  · left
    obtain ⟨j₁, j₂, ne, no⟩ := hdisj
    by_contra big
    obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := {j₁, j₂})
      (t := univ) ((card_le_two).trans_lt (by simp; omega))
    simp only [mem_insert, mem_singleton, not_or] at hj
    obtain ⟨h, hh⟩ := re j
    have a := hh j₁
    have b := hh j₂
    rw [off (Ne.symm hj.1)] at a
    rw [off (Ne.symm hj.2)] at b
    exact no h ⟨a, b⟩
  right
  push Not at hdisj
  have block (i : ι) : (∀ x : Fin (size i), ∃ j, S j = (⟨i, x⟩, false)) ∨
      ∃ x : Fin (size i), ∀ j (x' : Fin (size i)) y, S j = (⟨i, x'⟩, y) → decide (x' = x) = y := by
    by_cases pos : ∃ j x, S j = (⟨i, x⟩, true)
    · obtain ⟨j₀, x₀, e₀⟩ := pos
      refine .inr ⟨x₀, fun j x' y e => ?_⟩
      by_cases hj : j = j₀
      · subst hj
        rw [e₀] at e
        simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
        obtain ⟨rfl, rfl⟩ := e
        simp
      · obtain ⟨h, f₁, f₂⟩ := hdisj j j₀ hj
        rw [e] at f₁
        rw [e₀] at f₂
        simp only [fitsOf, tupleEval, decide_eq_true_eq] at f₁ f₂
        rw [f₂]
        exact f₁
    · push Not at pos
      by_cases full : ∀ x : Fin (size i), ∃ j, S j = (⟨i, x⟩, false)
      · exact .inl full
      push Not at full
      obtain ⟨x, hx⟩ := full
      refine .inr ⟨x, fun j x' y e => ?_⟩
      cases y
      · simp only [decide_eq_false_iff_not]
        rintro rfl
        exact hx j e
      · exact absurd e (pos j x')
  by_cases some : ∃ i, ∀ x : Fin (size i), ∃ j, S j = (⟨i, x⟩, false)
  · obtain ⟨i, full⟩ := some
    have all (j : Fin k) : ∃ x, S j = (⟨i, x⟩, false) := by
      by_contra hn
      push Not at hn
      obtain ⟨h, hh⟩ := re j
      obtain ⟨j₀, e₀⟩ := full (h i)
      have ne : j₀ ≠ j := fun eq => hn _ (eq ▸ e₀)
      have := hh j₀
      rw [off ne, e₀] at this
      simp [fitsOf, tupleEval] at this
    choose x hx using all
    have inj : Function.Injective x := by
      intro j₁ j₂ eq
      by_contra ne
      obtain ⟨h, hh⟩ := re j₁
      have a := hh j₁
      have b := hh j₂
      simp only [flip, Function.update_self] at a
      rw [hx j₁] at a
      rw [off (Ne.symm ne), hx j₂, ← eq] at b
      simp only [fitsOf, tupleEval, Bool.not_false, decide_eq_true_eq,
        decide_eq_false_iff_not] at a b
      exact b a
    exact ⟨i, by simpa using Fintype.card_le_of_injective x inj⟩
  push Not at some
  choose g hg using fun i => (block i).resolve_left (by
    push Not
    exact some i)
  refine absurd ⟨g, fun j => ?_⟩ hS.1
  rcases e : S j with ⟨⟨i, x'⟩, y⟩
  exact hg i j x' y e

theorem hollow_tuple [Nonempty ι] (two : ∀ i, 2 ≤ size i) :
    HollowStarNumber (tupleEval size) (univ.sup size) := by
  obtain ⟨i₀, -, top⟩ := exists_mem_eq_sup univ univ_nonempty size
  have below (i : ι) : size i ≤ size i₀ := top ▸ le_sup (mem_univ i)
  rw [top]
  refine ⟨⟨_, star_all size two i₀⟩, fun k S hS => ?_⟩
  rcases star_le size hS with le | ⟨i, le⟩
  · exact le.trans (two i₀)
  · exact le.trans (below i)

end B0027
