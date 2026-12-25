module

public import B0058.Cube.Basic
public import Mathlib.Data.Fin.Embedding

@[expose] public section

namespace B0058

open Function

namespace Nilspace

variable {X : Type*} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem cube_zero (N : Nilspace X) (c : (Fin 0 → Fin 2) → X) : c ∈ N.cube 0 := by
  have h := N.comp_mem _ (IsDiscreteCubeMorphism.const (ι := Fin 0) (0 : Fin 1 → Fin 2)) _
    (N.ergodic fun _ => c Fin.elim0)
  convert h using 1
  funext v
  exact congrArg c (funext fun i => i.elim0)

def cubeOn (N : Nilspace X) (ι : Type*) [Fintype ι] : Set ((ι → Fin 2) → X) :=
  {c | ∃ (n : ℕ) (e : Fin n ≃ ι), (fun v => c (v ∘ e.symm)) ∈ N.cube n}

variable {N : Nilspace X}

theorem comp_mem_cubeOn {c : (κ → Fin 2) → X} (hc : c ∈ N.cubeOn κ)
    {φ : (ι → Fin 2) → κ → Fin 2} (hφ : IsDiscreteCubeMorphism φ) : c ∘ φ ∈ N.cubeOn ι := by
  obtain ⟨n, e, he⟩ := hc
  refine ⟨Fintype.card ι, (Fintype.equivFin ι).symm, ?_⟩
  have hψ : IsDiscreteCubeMorphism (fun v : Fin (Fintype.card ι) → Fin 2 =>
      φ (v ∘ Fintype.equivFin ι) ∘ e) :=
    ((IsDiscreteCubeMorphism.reindex e).comp hφ).comp
      (IsDiscreteCubeMorphism.reindex (Fintype.equivFin ι))
  have h := N.comp_mem _ hψ _ he
  convert h using 1
  funext v
  simp [Function.comp_def]

theorem mem_cubeOn_fin {n : ℕ} {c : (Fin n → Fin 2) → X} :
    c ∈ N.cubeOn (Fin n) ↔ c ∈ N.cube n := by
  constructor
  · rintro ⟨m, e, he⟩
    have h := N.comp_mem _ (IsDiscreteCubeMorphism.reindex e) _ he
    convert h using 1
    funext v
    simp [Function.comp_def]
  · intro h
    exact ⟨n, Equiv.refl _, by simpa using h⟩

theorem mem_cubeOn_equiv (e : ι ≃ κ) {c : (κ → Fin 2) → X} :
    (fun v : ι → Fin 2 => c (v ∘ e.symm)) ∈ N.cubeOn ι ↔ c ∈ N.cubeOn κ := by
  constructor
  · intro h
    have h' := comp_mem_cubeOn h (IsDiscreteCubeMorphism.reindex e)
    convert h' using 1
    funext v
    simp [Function.comp_def]
  · intro h
    exact comp_mem_cubeOn h (IsDiscreteCubeMorphism.reindex e.symm)

theorem const_mem_cubeOn (x : X) : (fun _ : ι → Fin 2 => x) ∈ N.cubeOn ι := by
  have h0 : (fun _ : Fin 0 → Fin 2 => x) ∈ N.cubeOn (Fin 0) := mem_cubeOn_fin.2 (N.cube_zero _)
  exact comp_mem_cubeOn h0 (IsDiscreteCubeMorphism.const (ι := ι) (fun i => i.elim0))

theorem mem_cubeOn_of_card_le_one (h : Fintype.card ι ≤ 1) (c : (ι → Fin 2) → X) :
    c ∈ N.cubeOn ι := by
  rcases (by omega : Fintype.card ι = 0 ∨ Fintype.card ι = 1) with h | h
  · exact ⟨0, (Fintype.equivFinOfCardEq h).symm, N.cube_zero _⟩
  · exact ⟨1, (Fintype.equivFinOfCardEq h).symm, N.ergodic _⟩

variable (N) in
def IsCorner [DecidableEq ι] (c : (ι → Fin 2) → X) : Prop :=
  ∀ i, (fun v => c (Function.update v i 0)) ∈ N.cubeOn ι

theorem exists_completion [DecidableEq ι] {l : (ι → Fin 2) → X} (hl : N.IsCorner l) :
    ∃ c ∈ N.cubeOn ι, ∀ v, v ≠ 1 → c v = l v := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  cases n with
  | zero => exact ⟨l, mem_cubeOn_of_card_le_one (by omega) l, fun _ _ => rfl⟩
  | succ m =>
    set e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
    have hface : ∀ i : Fin (m + 1),
        (fun w : Fin m → Fin 2 => l (Fin.insertNth i 0 w ∘ e.symm)) ∈ N.cube m := by
      intro i
      have hψ : IsDiscreteCubeMorphism
          (fun w : Fin m → Fin 2 => Fin.insertNth i 0 w ∘ e.symm) := by
        refine IsDiscreteCubeMorphism.of_forall fun x => ?_
        by_cases hx : e.symm x = i
        · exact Or.inl ⟨0, fun w => by simp [hx]⟩
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hx
          exact Or.inr ⟨j, fun y => y, fun w => by simp [← hj]⟩
      have h := comp_mem_cubeOn (hl (e i)) hψ
      rw [mem_cubeOn_fin] at h
      convert h using 1
      funext w
      simp only [Function.comp_apply]
      congr 1
      funext x
      by_cases hx : x = e i
      · subst hx
        simp
      · rw [Function.update_of_ne hx]
    obtain ⟨c', hc', hcl⟩ := N.corner_completion m (fun v => l (v ∘ e.symm)) hface
    refine ⟨fun u => c' (u ∘ e), ⟨m + 1, e, ?_⟩, fun u hu => ?_⟩
    · convert hc' using 1
      funext v
      simp [Function.comp_def]
    · have hu' : u ∘ e ≠ 1 := by
        intro h
        apply hu
        funext x
        have := congrFun h (e.symm x)
        simpa using this
      show c' (u ∘ e) = l u
      rw [hcl _ hu']
      simp [Function.comp_def]

theorem IsStep.eq_of_card_eq {k : ℕ} (hk : N.IsStep k) (hι : Fintype.card ι = k + 1)
    {c c' : (ι → Fin 2) → X} (hc : c ∈ N.cubeOn ι) (hc' : c' ∈ N.cubeOn ι)
    (h : ∀ v, v ≠ 1 → c v = c' v) : c = c' := by
  set e : ι ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hι
  have h1 := mem_cubeOn_fin.1 ((mem_cubeOn_equiv e.symm).2 hc)
  have h2 := mem_cubeOn_fin.1 ((mem_cubeOn_equiv e.symm).2 hc')
  have h3 := hk _ h1 _ h2 (fun v hv => h _ (by
    intro h0
    apply hv
    funext x
    have := congrFun h0 (e.symm x)
    simpa using this))
  funext u
  have := congrFun h3 (u ∘ e.symm)
  simpa [Function.comp_def] using this

theorem IsStep.eq {k : ℕ} (hk : N.IsStep k) (hι : k + 1 ≤ Fintype.card ι)
    {c c' : (ι → Fin 2) → X} (hc : c ∈ N.cubeOn ι) (hc' : c' ∈ N.cubeOn ι)
    (h : ∀ v, v ≠ 1 → c v = c' v) : c = c' := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin (k + 1)).trans_le hι)
  have hψ := IsDiscreteCubeMorphism.extend j.injective (1 : ι → Fin 2)
  have h3 := hk.eq_of_card_eq (Fintype.card_fin _) (comp_mem_cubeOn hc hψ)
    (comp_mem_cubeOn hc' hψ)
    (fun w hw => h _ (fun h0 => hw ((extend_one_eq_one_iff j.injective w).1 h0)))
  funext v
  by_cases hv : v = 1
  · subst hv
    have := congrFun h3 1
    simp only [Function.comp_apply] at this
    rwa [(extend_one_eq_one_iff j.injective 1).2 rfl] at this
  · exact h v hv

end Nilspace

end B0058
