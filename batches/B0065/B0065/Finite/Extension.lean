module

public import B0065.Finite.Stability
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

variable {X : Type*} [Fintype X] [DecidableEq X] {l : ℕ}

omit [Fintype X] [DecidableEq X] in
theorem orbitMap_orbitMap_neg {u : Fin l → Equiv.Perm X} (hu : PairwiseCommuting u) (x : X)
    (c : Fin l → ℤ) : orbitMap u (orbitMap u x c) (-c) = x := by
  rw [orbitMap_add_of_pairwiseCommuting hu, add_neg_cancel, orbitMap_zero]

def OrbitAvoids (u : Fin l → Equiv.Perm X) (B : Finset X) (x : X) : Prop :=
  ∀ c : Fin l → ℤ, orbitMap u x c ∉ B

theorem exists_commuting_extension (u : Fin l → Equiv.Perm X) (hu : PairwiseCommuting u)
    (q : Fin l → ℕ) (hq : ∀ ν, u ν ^ q ν = 1) (hq1 : ∀ ν, 1 ≤ q ν) (a : Equiv.Perm X) :
    ∃ a' : Equiv.Perm X, (∀ ν, a' * u ν = u ν * a') ∧
      (univ.filter fun x => a x ≠ a' x).card ≤
        (∏ ν, q ν) * (univ.filter fun x => ∃ ν, a (u ν x) ≠ u ν (a x)).card := by
  classical
  set B := univ.filter fun x => ∃ ν, a (u ν x) ≠ u ν (a x)
  have hcount : (univ.filter fun x => ¬ OrbitAvoids u B x).card ≤ (∏ ν, q ν) * B.card := by
    have hsub : (univ.filter fun x => ¬ OrbitAvoids u B x) ⊆
        B.biUnion fun g => (residueBox q 0).image (orbitMap u g) := by
      intro x hx
      have hx' := (mem_filter.1 hx).2
      unfold OrbitAvoids at hx'
      push Not at hx'
      obtain ⟨c, hc⟩ := hx'
      refine mem_biUnion.2 ⟨orbitMap u x c, hc, mem_image.2 ⟨residue q (-c),
        residue_mem_residueBox fun k hk => absurd hk (by have := hq1 k; omega), ?_⟩⟩
      rw [← orbitMap_eq_of_dvd_of_pow_eq_one hq _ (c := -c) (c' := residue q (-c))
        (fun _ => Int.dvd_self_sub_emod),
        orbitMap_orbitMap_neg hu]
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ g ∈ B, ((residueBox q 0).image (orbitMap u g)).card := card_biUnion_le
      _ ≤ ∑ _g ∈ B, (∏ ν, q ν) := sum_le_sum fun g _ => card_image_le.trans
          (by rw [card_residueBox, boxVolume_of_pos hq1])
      _ = (∏ ν, q ν) * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hP1 : ∀ x c, OrbitAvoids u B x → OrbitAvoids u B (orbitMap u x c) := by
    intro x c h c'
    rw [orbitMap_add_of_pairwiseCommuting hu]
    exact h _
  have hP2 : ∀ x c, OrbitAvoids u B (orbitMap u x c) → OrbitAvoids u B x := by
    intro x c h
    have := hP1 _ (-c) h
    rwa [orbitMap_orbitMap_neg hu] at this
  have hPu : ∀ ν x, OrbitAvoids u B (u ν x) ↔ OrbitAvoids u B x := by
    intro ν x
    rw [← orbitMap_single_of_pairwiseCommuting hu x ν]
    exact ⟨hP2 x _, hP1 x _⟩
  have hA : ∀ ν x, OrbitAvoids u B x → a (u ν x) = u ν (a x) := by
    intro ν x h
    by_contra hne
    have := h 0
    rw [orbitMap_zero] at this
    exact this (mem_filter.2 ⟨mem_univ x, ν, hne⟩)
  have hab : ∀ y, a (a⁻¹ y) = y := fun y => perm_apply_inv a y
  have hba : ∀ x, a⁻¹ (a x) = x := fun x => perm_inv_apply a x
  have hBc : ∀ ν y, OrbitAvoids u B (a⁻¹ y) → a⁻¹ (u ν y) = u ν (a⁻¹ y) := by
    intro ν y h
    have := hA ν (a⁻¹ y) h
    rw [hab] at this
    rw [← this, hba]
  have hC : ∀ ν y, OrbitAvoids u B (a⁻¹ (u ν y)) ↔ OrbitAvoids u B (a⁻¹ y) := by
    intro ν y
    constructor
    · intro h
      have hx : OrbitAvoids u B ((u ν)⁻¹ (a⁻¹ (u ν y))) :=
        (hPu ν _).1 (by rw [perm_apply_inv]; exact h)
      have h1 := hA ν _ hx
      rw [perm_apply_inv, hab] at h1
      have h2 := (u ν).injective h1
      rw [h2, hba]
      exact hx
    · intro h
      rw [hBc ν y h]
      exact (hPu ν _).2 h
  have hex : ∀ x, ¬ OrbitAvoids u B x → ∃ n, ¬ OrbitAvoids u B ((a⁻¹ ^ (n + 1)) x) := by
    intro x hx
    refine ⟨orderOf a⁻¹ - 1, ?_⟩
    rw [Nat.sub_add_cancel (orderOf_pos a⁻¹), pow_orderOf_eq_one, Equiv.Perm.one_apply]
    exact hx
  set e : X → ℕ := fun x => if h : OrbitAvoids u B x then 0 else Nat.find (hex x h) with he
  have he1 : ∀ x, ¬ OrbitAvoids u B x → ∀ i < e x, OrbitAvoids u B ((a⁻¹ ^ (i + 1)) x) := by
    intro x hx i hi
    simp only [he, hx, ↓reduceDIte] at hi
    have := Nat.find_min (hex x hx) hi
    push Not at this
    exact this
  have he2 : ∀ x, ¬ OrbitAvoids u B x → ¬ OrbitAvoids u B ((a⁻¹ ^ (e x + 1)) x) := by
    intro x hx
    simp only [he, hx, ↓reduceDIte]
    exact Nat.find_spec (hex x hx)
  set f : X → X := fun x => if OrbitAvoids u B x then a x else (a⁻¹ ^ e x) x with hf
  have hfP : ∀ x, OrbitAvoids u B x → f x = a x := fun x hx => by
    simp only [hf, hx, ↓reduceIte]
  have hfN : ∀ x, ¬ OrbitAvoids u B x → f x = (a⁻¹ ^ e x) x := fun x hx => by
    simp only [hf, hx, ↓reduceIte]
  have hkey : ∀ x y, ¬ OrbitAvoids u B x → ¬ OrbitAvoids u B y → ∀ i j : ℕ,
      (a⁻¹ ^ i) x = (a⁻¹ ^ j) y → i < j → j ≤ e y → False := by
    intro x y hx hy i j hxy hij hje
    have e1 : a⁻¹ ^ j = a⁻¹ ^ i * a⁻¹ ^ (j - i - 1 + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1, Equiv.Perm.mul_apply] at hxy
    have hx' := (a⁻¹ ^ i).injective hxy
    rw [hx'] at hx
    exact hx (he1 y hy (j - i - 1) (by omega))
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : OrbitAvoids u B x <;> by_cases hy : OrbitAvoids u B y
    · rw [hfP x hx, hfP y hy] at hxy
      exact a.injective hxy
    · rw [hfP x hx, hfN y hy] at hxy
      have := congrArg (⇑(a⁻¹)) hxy
      rw [hba, ← Equiv.Perm.mul_apply, ← pow_succ'] at this
      exact absurd (this ▸ hx) (he2 y hy)
    · rw [hfN x hx, hfP y hy] at hxy
      have := congrArg (⇑(a⁻¹)) hxy.symm
      rw [hba, ← Equiv.Perm.mul_apply, ← pow_succ'] at this
      exact absurd (this ▸ hy) (he2 x hx)
    · rw [hfN x hx, hfN y hy] at hxy
      rcases lt_trichotomy (e x) (e y) with h | h | h
      · exact (hkey x y hx hy _ _ hxy h le_rfl).elim
      · rw [h] at hxy
        exact (a⁻¹ ^ e y).injective hxy
      · exact (hkey y x hy hx _ _ hxy.symm h le_rfl).elim
  set a' : Equiv.Perm X := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have ha'f : ∀ x, a' x = f x := fun x => rfl
  refine ⟨a', fun ν => ?_, ?_⟩
  · ext x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha'f, ha'f]
    by_cases hx : OrbitAvoids u B x
    · rw [hfP x hx, hfP _ ((hPu ν x).2 hx), hA ν x hx]
    · have hux : ¬ OrbitAvoids u B (u ν x) := fun h => hx ((hPu ν x).1 h)
      rw [hfN x hx, hfN _ hux]
      have hA1 : ∀ i ≤ e x, (a⁻¹ ^ i) (u ν x) = u ν ((a⁻¹ ^ i) x) := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          have hP : OrbitAvoids u B (a⁻¹ ((a⁻¹ ^ i) x)) := by
            have := he1 x hx i (by omega)
            rwa [pow_succ', Equiv.Perm.mul_apply] at this
          rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega), hBc ν _ hP]
      have hB1 : ∀ i ≤ e x, OrbitAvoids u B ((a⁻¹ ^ (i + 1)) (u ν x)) ↔
          OrbitAvoids u B ((a⁻¹ ^ (i + 1)) x) := by
        intro i hi
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hA1 i hi]
        exact hC ν _
      have heq : e (u ν x) = e x := by
        rcases lt_trichotomy (e (u ν x)) (e x) with h | h | h
        · exact absurd ((hB1 _ h.le).2 (he1 x hx _ h)) (he2 _ hux)
        · exact h
        · exact absurd ((hB1 _ le_rfl).1 (he1 _ hux _ h)) (he2 x hx)
      rw [heq, hA1 _ le_rfl]
  · refine (card_le_card ?_).trans hcount
    intro x hx
    refine mem_filter.2 ⟨mem_univ x, fun h => (mem_filter.1 hx).2 ?_⟩
    rw [ha'f, hfP x h]

end B0065
