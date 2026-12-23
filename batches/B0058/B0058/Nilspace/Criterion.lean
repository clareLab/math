module

public import B0058.Nilspace.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace B0058

open Function Finset

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem faceMap_update_zero (T : Finset ι) (b : ι → Fin 2) (w : T → Fin 2) (j : T) :
    faceMap T b (Function.update w j 0) =
      faceMap (T.erase j) (Function.update b j 0)
        (fun i : T.erase j => w ⟨i.1, Finset.mem_of_mem_erase i.2⟩) := by
  funext x
  by_cases hx : x ∈ T
  · by_cases hxj : x = j
    · subst hxj
      simp [faceMap]
    · have hxj' : (⟨x, hx⟩ : T) ≠ j := fun h => hxj (congrArg Subtype.val h)
      have hxe : x ∈ T.erase j := Finset.mem_erase.2 ⟨hxj, hx⟩
      simp [faceMap, hx, hxe, Function.update_of_ne hxj']
  · have hxe : x ∉ T.erase j := fun h => hx (Finset.mem_of_mem_erase h)
    have hxj : x ≠ j := fun h => hx (h ▸ j.2)
    simp [faceMap, hx, hxe, Function.update_of_ne hxj]

omit [Fintype ι] in
theorem faceMap_upper (T T' : Finset ι) (hT' : T' ⊆ T) (b : ι → Fin 2) (w : T' → Fin 2) :
    faceMap T b (fun t : T => if h : t.1 ∈ T' then w ⟨t.1, h⟩ else 1) =
      faceMap T' (faceMap T b 1) w := by
  funext x
  by_cases hx' : x ∈ T'
  · simp [faceMap, hx', hT' hx']
  · by_cases hx : x ∈ T <;> simp [faceMap, hx, hx']

theorem mem_cubeOn_of_faces {k : ℕ} (hk : N.IsStep k) {c : (ι → Fin 2) → X}
    (hc : ∀ T : Finset ι, T.card ≤ k + 1 → ∀ b : ι → Fin 2,
      (fun w : T → Fin 2 => c (faceMap T b w)) ∈ N.cubeOn T) : c ∈ N.cubeOn ι := by
  have key : ∀ n, ∀ T : Finset ι, T.card = n → ∀ b : ι → Fin 2,
      (fun w : T → Fin 2 => c (faceMap T b w)) ∈ N.cubeOn T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih => ?_
    intro T hT b
    by_cases hn : n ≤ k + 1
    · exact hc T (hT ▸ hn) b
    · have hcorner : N.IsCorner (fun w : T → Fin 2 => c (faceMap T b w)) := by
        intro j
        have hlt : (T.erase j).card < n := by
          rw [Finset.card_erase_of_mem j.2]
          omega
        have h := ih _ hlt (T.erase j) rfl (Function.update b j 0)
        have hψ : IsDiscreteCubeMorphism (fun (w : T → Fin 2) (i : T.erase j) =>
            w ⟨i.1, Finset.mem_of_mem_erase i.2⟩) :=
          IsDiscreteCubeMorphism.of_forall fun i =>
            Or.inr ⟨⟨i.1, Finset.mem_of_mem_erase i.2⟩, fun x => x, fun _ => rfl⟩
        convert comp_mem_cubeOn h hψ using 1
        funext w
        simp only [Function.comp_apply]
        rw [faceMap_update_zero]
      obtain ⟨c', hc', hcc⟩ := exists_completion hcorner
      obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ T.card by omega)
      have hφ : IsDiscreteCubeMorphism (fun (w : T' → Fin 2) (t : T) =>
          if h : t.1 ∈ T' then w ⟨t.1, h⟩ else 1) := by
        refine IsDiscreteCubeMorphism.of_forall fun t => ?_
        by_cases h : t.1 ∈ T'
        · exact Or.inr ⟨⟨t.1, h⟩, fun x => x, fun w => by simp [h]⟩
        · exact Or.inl ⟨1, fun w => by simp [h]⟩
      have hφ1 : ∀ w : T' → Fin 2, (fun t : T => if h : t.1 ∈ T' then w ⟨t.1, h⟩ else 1) = 1 ↔
          w = 1 := by
        intro w
        constructor
        · intro h
          funext t
          have := congrFun h ⟨t.1, hT'T t.2⟩
          simpa [t.2] using this
        · rintro rfl
          funext t
          by_cases h : t.1 ∈ T' <;> simp [h]
      have h1 := comp_mem_cubeOn hc' hφ
      have h2 := hc T' (by omega) (faceMap T b 1)
      have heq := hk.eq (by simp [hT'card]) h1 h2 (fun w hw => by
        simp only [Function.comp_apply]
        rw [hcc _ (fun h => hw ((hφ1 w).1 h))]
        show c (faceMap T b (fun t : T => if h : t.1 ∈ T' then w ⟨t.1, h⟩ else 1)) =
          c (faceMap T' (faceMap T b 1) w)
        rw [faceMap_upper T T' hT'T])
      have htop := congrFun heq 1
      simp only [Function.comp_apply] at htop
      rw [(hφ1 1).2 rfl, ← faceMap_upper T T' hT'T, (hφ1 1).2 rfl] at htop
      convert hc' using 1
      funext w
      by_cases hw : w = 1
      · rw [hw, htop]
      · rw [hcc w hw]
  have h := key _ Finset.univ rfl 0
  convert comp_mem_cubeOn h (IsDiscreteCubeMorphism.reindex
    (Subtype.val : {x // x ∈ (Finset.univ : Finset ι)} → ι)) using 1
  funext v
  simp only [Function.comp_apply]
  congr 1
  funext x
  simp [faceMap]

end Nilspace

end B0058
