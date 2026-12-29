module

public import B0189.Bounds
public import B0189.Pencil.Duality

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0189.LinearPencil B0189.Pencil
open scoped Classical

abbrev Arc (G : Graph) := {e : Fin G.n × Fin G.n // e.1 ≠ e.2 ∧ G.rel e.1 e.2}

abbrev Variables (G : Graph) := Option (Arc G)

def size (G : Graph) := Fintype.card (Variables G)

def index (G : Graph) : Fin (size G) ≃ Variables G := (Fintype.equivFin _).symm

theorem size_pos (G : Graph) : 1 ≤ size G :=
  Fintype.card_pos_iff.mpr ⟨none⟩

def coefficient (G : Graph) : Variables G → Matrix (Fin G.n) (Fin G.n) ℂ
  | none => 1
  | some e => Matrix.of fun i j => if i = e.val.1 then if j = e.val.2 then 1 else 0 else 0

def scalar (G : Graph) : Variables G → Matrix (Fin 1) (Fin 1) ℂ
  | none => 1
  | some _ => 0

def source (G : Graph) (a : Fin (size G)) := coefficient G (index G a)

def target (G : Graph) (a : Fin (size G)) := scalar G (index G a)

variable {G : Graph}

theorem diagonal (v : Fin G.n) (a : Fin (size G)) :
    source G a v v = if a = (index G).symm none then 1 else 0 := by
  simp only [Equiv.eq_symm_apply]
  unfold source
  cases index G a with
  | none => simp [coefficient]
  | some e =>
    by_cases h : v = e.val.1
    · simp [coefficient, h, e.property.1]
    · simp [coefficient, h]

theorem entry (e : Arc G) (a : Fin (size G)) :
    source G a e.val.1 e.val.2 = if a = (index G).symm (some e) then 1 else 0 := by
  simp only [Equiv.eq_symm_apply]
  unfold source
  cases index G a with
  | none => simp [coefficient, e.property.1]
  | some f =>
    by_cases h : f = e
    · subst f
      simp [coefficient]
    have hn : e.val.1 = f.val.1 → e.val.2 ≠ f.val.2 :=
      fun h₁ h₂ => h (Subtype.ext (Prod.ext h₁ h₂)).symm
    by_cases h₁ : e.val.1 = f.val.1
    · simp [coefficient, h, h₁, hn h₁]
    · simp [coefficient, h, h₁]

theorem zero_entry {v w : Fin G.n} (h : ¬ G.rel v w) (a : Fin (size G)) :
    source G a v w = 0 := by
  unfold source
  cases index G a with
  | none =>
    have hn : v ≠ w := fun e => h (e ▸ G.refl v)
    simp [coefficient, hn]
  | some e =>
    have hn : v = e.val.1 → w ≠ e.val.2 := by
      rintro rfl rfl
      exact h e.property.2
    by_cases hv : v = e.val.1
    · simp [coefficient, hv, hn hv]
    · simp [coefficient, hv]

theorem spans (hg : 0 < G.n) : SpansLinearForms (source G) := by
  apply top_unique
  intro x _
  have hx : x = ∑ a : Fin (size G), x a • (fun b => if b = a then (1 : ℂ) else 0) := by
    funext b
    simp [Finset.sum_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨u, rfl⟩ := (index G).symm.surjective a
  cases u with
  | none => exact ⟨(⟨0, hg⟩, ⟨0, hg⟩), funext (diagonal _)⟩
  | some e => exact ⟨e.val, funext (entry e)⟩

variable {R : Type} [Ring R] [Algebra ℂ R]

theorem ev_target (x : Fin (size G) → R) :
    ev x (target G) = Matrix.of fun _ _ : Fin 1 => x ((index G).symm none) := by
  have he (a : Fin (size G)) (i j : Fin 1) :
      target G a i j = if a = (index G).symm none then 1 else 0 := by
    simp only [Equiv.eq_symm_apply]
    unfold target
    cases index G a <;> simp [scalar, Matrix.one_apply, Subsingleton.elim i j]
  ext i j
  simp [ev, he, apply_ite, ite_mul]

theorem ev_diagonal (x : Fin (size G) → R) (v : Fin G.n) :
    ev x (source G) v v = x ((index G).symm none) := by
  simp [ev, diagonal, apply_ite, ite_mul]

theorem ev_entry (x : Fin (size G) → R) (e : Arc G) :
    ev x (source G) e.val.1 e.val.2 = x ((index G).symm (some e)) := by
  simp [ev, entry e, apply_ite, ite_mul]

theorem ev_zero (x : Fin (size G) → R) {v w : Fin G.n} (h : ¬ G.rel v w) :
    ev x (source G) v w = 0 := by
  simp [ev, zero_entry h]

theorem exists_evaluation {M : Matrix (Fin G.n) (Fin G.n) R} {a : R}
    (hd : ∀ v, M v v = a) (hz : ∀ v w, ¬ G.rel v w → M v w = 0) :
    ∃ x : Fin (size G) → R, ev x (source G) = M ∧
      ev x (target G) = Matrix.of fun _ _ : Fin 1 => a := by
  let f : Variables G → R := fun o => o.elim a fun e => M e.val.1 e.val.2
  let x := fun i => f (index G i)
  refine ⟨x, ?_, by rw [ev_target]; simp [x, f]⟩
  ext i j
  by_cases hij : i = j
  · subst j
    rw [ev_diagonal, hd]
    simp [x, f]
  by_cases h : G.rel i j
  · rw [ev_entry x (⟨(i, j), hij, h⟩ : Arc G)]
    simp [x, f]
  · rw [ev_zero x h, hz i j h]

end B0189.FittingPencil

end
