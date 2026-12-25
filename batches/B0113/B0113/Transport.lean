module

public import B0113.Merge

@[expose] public section

namespace B0113

open Finset

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] {w : ℕ}

omit [Fintype Y] in
theorem voteErrorBound_transport {B : Finset I} {V D : Finset Y} {m : ℕ}
    {α : Word I → Fin w ↪ I} {β : Word Y → Fin w ↪ Y} (π : Y → I) (place : I → Y)
    (hαB : ∀ x j, α x j ∈ B) (hdep : ∀ x x' : Word I, (∀ i ∉ B, x i = x' i) → α x = α x')
    (hβ : ∀ x j, β x j ∈ V ∧ β x j ∈ D)
    (hplace : ∀ i ∉ B, place i ∈ V ∧ place i ∉ D ∧ π (place i) = i)
    (hroute : ∀ x j, π (β x j) = α (fun i => x (place i)) j)
    (hα : VoteErrorBound univ B m α) : VoteErrorBound V D m β := by
  intro S b
  obtain ⟨z, hzB, hz⟩ := hα ((V ∩ S).image π) b
  let fill : Word Y := fun k => if k ∈ D then b else z (π k)
  refine ⟨fill, fun k hk => by simp [fill, hk], fun x T hx => ?_⟩
  let y : Word I := fun i => x (place i)
  let wd : Word I := fun i => if h : ∃ j, α y j = i then x (β x h.choose) else
    if i ∈ B then z i else y i
  have hoff : ∀ i ∉ B, wd i = y i := by
    intro i hi
    have hno : ¬ ∃ j, α y j = i := fun ⟨j, hj⟩ => hi (hj ▸ hαB y j)
    simp only [wd, hi, ↓reduceIte]
    rw [dite_eq_right hno]
  have hαw : α wd = α y := hdep wd y hoff
  have hvote : ∀ j, wd (α wd j) = x (β x j) := by
    intro j
    rw [hαw]
    have hex : ∃ j', α y j' = α y j := ⟨j, rfl⟩
    simp only [wd]
    rw [dite_eq_left hex, (α y).injective hex.choose_spec]
  have herr : voteErr β x b = voteErr α wd b := by
    unfold voteErr
    congr 1
    exact filter_congr fun j _ => by rw [hvote j]
  have hmem : ∀ k ∈ V, k ∉ S → k ∉ T → x k = fill k := hx
  have hcond : ∀ i ∈ (univ : Finset I), i ∉ (V ∩ S).image π → i ∉ (V ∩ T).image π →
      wd i = z i := by
    intro i _ hiS hiT
    by_cases hex : ∃ j, α y j = i
    · obtain ⟨j, hj⟩ := hex
      have hex' : ∃ j, α y j = i := ⟨j, hj⟩
      have hk := hβ x hex'.choose
      have hπ : π (β x hex'.choose) = i := by rw [hroute]; exact hex'.choose_spec
      have hkS : β x hex'.choose ∉ S := fun h =>
        hiS (mem_image.mpr ⟨_, mem_inter.mpr ⟨hk.1, h⟩, hπ⟩)
      have hkT : β x hex'.choose ∉ T := fun h =>
        hiT (mem_image.mpr ⟨_, mem_inter.mpr ⟨hk.1, h⟩, hπ⟩)
      simp only [wd]
      rw [dite_eq_left hex', hmem _ hk.1 hkS hkT]
      simp only [fill, hk.2, ↓reduceIte]
      rw [hzB i (hj ▸ hαB y j)]
    · by_cases hiB : i ∈ B
      · simp only [wd, hiB, ↓reduceIte]
        rw [dite_eq_right hex]
      · rw [hoff i hiB]
        obtain ⟨hpV, hpD, hpπ⟩ := hplace i hiB
        have hpS : place i ∉ S := fun h => hiS (mem_image.mpr ⟨_, mem_inter.mpr ⟨hpV, h⟩, hpπ⟩)
        have hpT : place i ∉ T := fun h => hiT (mem_image.mpr ⟨_, mem_inter.mpr ⟨hpV, h⟩, hpπ⟩)
        simp only [y]
        rw [hmem _ hpV hpS hpT]
        simp only [fill, hpD, ↓reduceIte, hpπ]
  have h1 := hz wd ((V ∩ T).image π) hcond
  rw [univ_inter, univ_inter] at h1
  have h2 := card_image_le (s := V ∩ S) (f := π)
  have h3 := card_image_le (s := V ∩ T) (f := π)
  rw [herr]
  omega

end B0113
