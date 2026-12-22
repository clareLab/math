module

public import B0046.Weighting
public import Mathlib.Algebra.Ring.Int.Units

@[expose] public section

namespace B0046

variable {n : ℕ}

def flipAt {U : Finset (Fin n)} (i : {x // x ∈ U}) (u : Partial U) : Partial U :=
  Function.update u i (!u i)

def parity (U : Finset (Fin n)) (u : Partial U) : ℤ :=
  ∏ y, if u y then 1 else -1

theorem flipAt_flipAt {U : Finset (Fin n)} (i : {x // x ∈ U}) (u : Partial U) :
    flipAt i (flipAt i u) = u := by
  funext y
  by_cases hy : y = i
  · subst hy
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne hy]

theorem restrict_flipAt {V U : Finset (Fin n)} (h : V ⊆ U) (i : {x // x ∈ U}) (hi : i.1 ∉ V)
    (u : Partial U) : restrict h (flipAt i u) = restrict h u := by
  funext y
  have hy : (⟨y.1, h y.2⟩ : {x // x ∈ U}) ≠ i := by
    intro e
    exact hi (e ▸ y.2)
  simp only [restrict, flipAt]
  rw [Function.update_of_ne hy]

theorem eq_or_eq_flipAt {V U : Finset (Fin n)} (h : V ⊆ U) (i : {x // x ∈ U})
    (hV : ∀ y : {x // x ∈ U}, y ≠ i → y.1 ∈ V) {u w : Partial U}
    (e : restrict h w = restrict h u) : w = u ∨ w = flipAt i u := by
  have hoff : ∀ y, y ≠ i → w y = u y := fun y hy => by
    simpa [restrict] using congrFun e ⟨y.1, hV y hy⟩
  by_cases hwi : w i = u i
  · left
    funext y
    by_cases hy : y = i
    · subst hy
      exact hwi
    · exact hoff y hy
  · right
    funext y
    by_cases hy : y = i
    · subst hy
      simp only [flipAt, Function.update_self]
      revert hwi
      cases w y <;> cases u y <;> simp
    · simp [flipAt, Function.update_of_ne hy, hoff y hy]

theorem marginal_erase {U : Finset (Fin n)} (f : Partial U → ℤ) (i : {x // x ∈ U})
    (u : Partial U) :
    marginal (Finset.erase_subset i.1 U) f (restrict (Finset.erase_subset i.1 U) u) =
      f u + f (flipAt i u) := by
  have hi : i.1 ∉ U.erase i.1 := Finset.notMem_erase i.1 U
  have hV : ∀ y : {x // x ∈ U}, y ≠ i → y.1 ∈ U.erase i.1 := fun y hy =>
    Finset.mem_erase.2 ⟨fun e => hy (Subtype.ext e), y.2⟩
  unfold marginal
  rw [Finset.sum_eq_add_of_mem u (flipAt i u) (Finset.mem_univ _) (Finset.mem_univ _)
    fun e => by simpa [flipAt] using congrFun e i]
  · simp [restrict_flipAt _ i hi]
  · rintro w - ⟨h1, h2⟩
    split_ifs with e
    · rcases eq_or_eq_flipAt _ i hV e with h | h
      · exact absurd h h1
      · exact absurd h h2
    · rfl

theorem parity_flipAt {U : Finset (Fin n)} (i : {x // x ∈ U}) (u : Partial U) :
    parity U (flipAt i u) = -parity U u := by
  unfold parity
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i (fun y => _)]
  have hrest : ∏ y ∈ ({i}ᶜ : Finset {x // x ∈ U}), (if flipAt i u y then (1 : ℤ) else -1) =
      ∏ y ∈ ({i}ᶜ : Finset {x // x ∈ U}), (if u y then (1 : ℤ) else -1) := by
    refine Finset.prod_congr rfl fun y hy => ?_
    have hy' : y ≠ i := by simpa using hy
    simp [flipAt, Function.update_of_ne hy']
  rw [hrest]
  simp only [flipAt, Function.update_self]
  cases u i <;> simp

theorem parity_top (U : Finset (Fin n)) : parity U (fun _ => true) = 1 := by
  simp [parity]

theorem marginal_parity {V U : Finset (Fin n)} (h : V ⊆ U) (hne : V ≠ U) :
    marginal h (parity U) = 0 := by
  obtain ⟨y, hyU, hyV⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩)
  let i : {x // x ∈ U} := ⟨y, hyU⟩
  funext v
  have e' : marginal h (parity U) v = -marginal h (parity U) v := by
    unfold marginal
    calc ∑ w, (if restrict h w = v then parity U w else 0)
        = ∑ w, (if restrict h (flipAt i w) = v then parity U (flipAt i w) else 0) :=
          (Fintype.sum_bijective (flipAt i) (Function.Involutive.bijective (flipAt_flipAt i))
            _ _ fun _ => rfl).symm
      _ = ∑ w, -(if restrict h w = v then parity U w else 0) :=
          Finset.sum_congr rfl fun w _ => by
            rw [restrict_flipAt h i hyV, parity_flipAt]
            split_ifs <;> simp
      _ = -∑ w, (if restrict h w = v then parity U w else 0) := Finset.sum_neg_distrib _
  simp only [Pi.zero_apply]
  omega

theorem dvd_of_flipAt {U : Finset (Fin n)} {c : ℤ} (f : Partial U → ℤ) (u₀ : Partial U)
    (h₀ : c ∣ f u₀) (hf : ∀ i u, c ∣ f u + f (flipAt i u)) : ∀ u, c ∣ f u := by
  suffices key : ∀ d u, (Finset.univ.filter fun y => u y ≠ u₀ y).card = d → c ∣ f u from
    fun u => key _ u rfl
  intro d
  induction d with
  | zero =>
    intro u hu
    have e : u = u₀ := by
      funext y
      by_contra hy
      have hmem : y ∈ Finset.univ.filter fun y => u y ≠ u₀ y :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
      rw [Finset.card_eq_zero.1 hu] at hmem
      simp at hmem
    rw [e]
    exact h₀
  | succ d ih =>
    intro u hu
    obtain ⟨i, hi⟩ : (Finset.univ.filter fun y => u y ≠ u₀ y).Nonempty :=
      Finset.card_pos.1 (by omega)
    have hset : (Finset.univ.filter fun y => flipAt i u y ≠ u₀ y) =
        (Finset.univ.filter fun y => u y ≠ u₀ y).erase i := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hy : y = i
      · subst hy
        have hi' : u y ≠ u₀ y := (Finset.mem_filter.1 hi).2
        rw [show flipAt y u y = !u y from Function.update_self _ _ _]
        constructor
        · intro h
          exfalso
          revert h hi'
          cases u y <;> cases u₀ y <;> simp
        · rintro ⟨h, -⟩
          exact absurd rfl h
      · rw [show flipAt i u y = u y from Function.update_of_ne hy _ _]
        exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    have hc := ih (flipAt i u) (by rw [hset, Finset.card_erase_of_mem hi, hu]; rfl)
    exact (dvd_add_left hc).1 (hf i u)

end B0046
