module

public import B0075.Statements.Main
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0075

open Finset Function

variable {ι κ μ : Type*}

theorem ite_eq_ite_of_iff {α : Sort*} {p q : Prop} {hp : Decidable p} {hq : Decidable q}
    {a b : α} (h : p ↔ q) : @ite α p hp a b = @ite α q hq a b := by
  obtain rfl := propext h
  rw [Subsingleton.elim hp hq]

theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

namespace IsCubeMorphism

variable [Fintype ι]

theorem of_coord {φ : (ι → Fin 2) → κ → Fin 2}
    (h : ∀ i, ∃ (a : ι → ℤ) (t : ℤ), ∀ v, ((φ v i : ℕ) : ℤ) = t + ∑ j, a j * ((v j : ℕ) : ℤ)) :
    IsCubeMorphism φ := by
  choose A t hA using h
  exact ⟨A, t, fun v i => hA i v⟩

theorem of_forall {φ : (ι → Fin 2) → κ → Fin 2}
    (h : ∀ i, (∃ b, ∀ v, φ v i = b) ∨ ∃ (j : ι) (g : Fin 2 → Fin 2), ∀ v, φ v i = g (v j)) :
    IsCubeMorphism φ := by
  classical
  refine of_coord fun i => ?_
  rcases h i with ⟨b, hb⟩ | ⟨j, g, hg⟩
  · exact ⟨0, ((b : ℕ) : ℤ), fun v => by simp [hb v]⟩
  · refine ⟨fun l => if l = j then ((g 1 : ℕ) : ℤ) - ((g 0 : ℕ) : ℤ) else 0, ((g 0 : ℕ) : ℤ),
      fun v => ?_⟩
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hg v]
    rcases fin_two_cases (v j) with h | h <;> simp [h]

theorem comp [Fintype κ] {φ : (κ → Fin 2) → μ → Fin 2} {ψ : (ι → Fin 2) → κ → Fin 2}
    (hφ : IsCubeMorphism φ) (hψ : IsCubeMorphism ψ) :
    IsCubeMorphism (φ ∘ ψ) := by
  obtain ⟨A, t, hA⟩ := hφ
  obtain ⟨B, s, hB⟩ := hψ
  refine ⟨fun i l => ∑ j, A i j * B j l, fun i => t i + ∑ j, A i j * s j, fun v i => ?_⟩
  have e : ∑ j, A i j * ((ψ v j : ℕ) : ℤ) =
      ∑ j, A i j * s j + ∑ l, (∑ j, A i j * B j l) * ((v l : ℕ) : ℤ) := by
    simp only [hB, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    congr 1
    exact Finset.sum_comm
  rw [Function.comp_apply, hA, e, add_assoc]

theorem reindex (σ : κ → ι) : IsCubeMorphism (fun v : ι → Fin 2 => v ∘ σ) :=
  of_forall fun i => Or.inr ⟨σ i, fun x => x, fun _ => rfl⟩

theorem const (w : κ → Fin 2) : IsCubeMorphism (fun _ : ι → Fin 2 => w) :=
  of_forall fun i => Or.inl ⟨w i, fun _ => rfl⟩

omit [Fintype ι] in
theorem extend [Fintype κ] {j : κ → ι} (hj : Injective j) (w : ι → Fin 2) :
    IsCubeMorphism (fun v : κ → Fin 2 => Function.extend j v w) := by
  refine of_forall fun i => ?_
  by_cases h : ∃ a, j a = i
  · obtain ⟨a, rfl⟩ := h
    exact Or.inr ⟨a, fun x => x, fun v => hj.extend_apply v w a⟩
  · exact Or.inl ⟨w i, fun v => Function.extend_apply' v w i h⟩

end IsCubeMorphism

theorem extend_one_eq_one_iff {j : κ → ι} (hj : Injective j) (w : κ → Fin 2) :
    Function.extend j w 1 = 1 ↔ w = 1 := by
  constructor
  · intro h
    funext a
    have := congrFun h (j a)
    rwa [hj.extend_apply] at this
  · rintro rfl
    funext x
    by_cases hx : ∃ a, j a = x
    · obtain ⟨a, rfl⟩ := hx
      rw [hj.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hx]

def support [Fintype ι] (v : ι → Fin 2) : Finset ι :=
  univ.filter fun i => v i = 1

theorem mem_support [Fintype ι] {v : ι → Fin 2} {i : ι} : i ∈ support v ↔ v i = 1 := by
  simp [support]

section

variable [DecidableEq ι]

def faceProjection (T : Finset ι) (v : ι → Fin 2) : ι → Fin 2 :=
  fun i => if i ∈ T then v i else 0

def faceMap (T : Finset ι) (b : ι → Fin 2) (w : T → Fin 2) : ι → Fin 2 :=
  fun i => if h : i ∈ T then w ⟨i, h⟩ else b i

theorem faceProjection_univ [Fintype ι] (v : ι → Fin 2) : faceProjection univ v = v := by
  funext i
  simp [faceProjection]

theorem faceProjection_eq_faceMap (T : Finset ι) (v : ι → Fin 2) :
    faceProjection T v = faceMap T 0 (fun j => v j) := by
  funext i
  by_cases h : i ∈ T <;> simp [faceProjection, faceMap, h]

theorem faceMap_apply_val (T : Finset ι) (b : ι → Fin 2) (w : T → Fin 2) (j : T) :
    faceMap T b w j = w j := by
  simp [faceMap]

theorem faceMap_injective (T : Finset ι) (b : ι → Fin 2) : Injective (faceMap T b) := by
  intro w w' h
  funext j
  have := congrFun h j
  rwa [faceMap_apply_val, faceMap_apply_val] at this

theorem support_faceMap_one [Fintype ι] (T : Finset ι) : support (faceMap T 0 1) = T := by
  ext i
  by_cases h : i ∈ T <;> simp [mem_support, faceMap, h]

theorem IsCubeMorphism.faceProjection [Fintype ι] (T : Finset ι) :
    IsCubeMorphism (B0075.faceProjection T) := by
  refine IsCubeMorphism.of_forall fun i => ?_
  by_cases h : i ∈ T
  · exact Or.inr ⟨i, fun x => x, fun v => by simp [B0075.faceProjection, h]⟩
  · exact Or.inl ⟨0, fun v => by simp [B0075.faceProjection, h]⟩

theorem IsCubeMorphism.faceMap (T : Finset ι) (b : ι → Fin 2) :
    IsCubeMorphism (B0075.faceMap T b) := by
  refine IsCubeMorphism.of_forall fun i => ?_
  by_cases h : i ∈ T
  · exact Or.inr ⟨⟨i, h⟩, fun x => x, fun v => by simp [B0075.faceMap, h]⟩
  · exact Or.inl ⟨b i, fun v => by simp [B0075.faceMap, h]⟩

end

end B0075
