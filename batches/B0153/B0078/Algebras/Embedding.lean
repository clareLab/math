module

public import B0078.Algebras.Functor
public import B0078.Algebras.Quotient

@[expose] public section

open Module Matrix

namespace B0078.Algebras

noncomputable section

variable {A : Type*} [Ring A] [Algebra ℂ A] (E : ExactFunctor A) {d₀ d₁ e₀ e₁ f₀ f₁ : ℕ}

lemma _root_.B0078.ExactFunctor.map_mem {U : Rep ℂ d₀ d₁}
    {V : Rep ℂ e₀ e₁}
    {g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ} (hg : g ∈ Rep.Hom U V) :
    E.map g ∈ AHom (E.obj U) (E.obj V) := fun a => by
  rw [map_eq, obj_eq, obj_eq]
  show ((tri E).bmap g).submatrix _ _ * ((tri E).blk U a).submatrix _ _ =
    ((tri E).blk V a).submatrix _ _ * ((tri E).bmap g).submatrix _ _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, (tri E).bmap_mem hg a]

lemma _root_.B0078.ExactFunctor.map_comp
    (g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ)
    (g' : Matrix (Fin f₀) (Fin e₀) ℂ × Matrix (Fin f₁) (Fin e₁) ℂ) :
    E.map g' * E.map g = E.map (g'.1 * g.1, g'.2 * g.2) := by
  rw [map_eq, map_eq, map_eq, Matrix.submatrix_mul_equiv, (tri E).bmap_mul]

lemma _root_.B0078.ExactFunctor.map_add
    (g g' : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) :
    E.map (g + g') = E.map g + E.map g' := by
  rw [map_eq, map_eq, map_eq, (tri E).bmap_add]; rfl

lemma _root_.B0078.ExactFunctor.map_smul
    (r : ℂ) (g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) :
    E.map (r • g) = r • E.map g := by
  rw [map_eq, map_eq, (tri E).bmap_smul]; rfl

lemma _root_.B0078.ExactFunctor.map_zero :
    E.map (0 : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) = 0 := by
  have h := E.map_smul 0 (0 : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ)
  rwa [zero_smul, zero_smul] at h

lemma _root_.B0078.ExactFunctor.map_neg
    (g : Matrix (Fin e₀) (Fin d₀) ℂ × Matrix (Fin e₁) (Fin d₁) ℂ) :
    E.map (-g) = -E.map g := by
  rw [← neg_one_smul ℂ g, E.map_smul, neg_one_smul]

def P₀ : Rep ℂ 1 3 := fun j => Matrix.of fun r _ => if r = j then 1 else 0

def P₁ : Rep ℂ 0 1 := fun _ => 0

def incl (j : Fin 3) : Matrix (Fin 1) (Fin 0) ℂ × Matrix (Fin 3) (Fin 1) ℂ :=
  (0, Matrix.of fun r _ => if r = j then 1 else 0)

lemma incl_mem (j : Fin 3) : incl j ∈ Rep.Hom P₁ P₀ := fun _ =>
  Matrix.ext fun _ c => Fin.elim0 c

abbrev homData {c : ℕ} (C : A → Matrix (Fin c) (Fin c) ℂ) : HomData A where
  m₀ := E.p * 1 + E.q * 3
  m₁ := E.p * 0 + E.q * 1
  B₀ := E.obj P₀
  B₁ := E.obj P₁
  arr j := E.map (incl j)
  arr_mem j := E.map_mem (incl_mem j)
  c := c
  C := C

variable {c : ℕ} (C : A → Matrix (Fin c) (Fin c) ℂ)

lemma factors_iff {m k : ℕ} (ρ : A → Matrix (Fin m) (Fin m) ℂ) (σ : A → Matrix (Fin k) (Fin k) ℂ)
    (f : Matrix (Fin k) (Fin m) ℂ) :
    MatRep.Factors C ρ σ f ↔ f ∈ (homData E C).Dsp ρ σ := by
  constructor
  · rintro ⟨r, g, h, hg, hh, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨g i, hg i, h i, hh i, rfl⟩
  · intro hf
    refine Submodule.span_induction (p := fun f _ => MatRep.Factors C ρ σ f)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨g, hg, h, hh, rfl⟩
      exact ⟨1, fun _ => g, fun _ => h, fun _ => hg, fun _ => hh, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
    · rintro f f' _ _ ⟨r, g, h, hg, hh, rfl⟩ ⟨r', g', h', hg', hh', rfl⟩
      refine ⟨r + r', Fin.append g g', Fin.append h h', fun i => ?_, fun i => ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact hg i
        · rw [Fin.append_right]; exact hg' i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact hh i
        · rw [Fin.append_right]; exact hh' i
      · rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
    · rintro a f _ ⟨r, g, h, hg, hh, rfl⟩
      refine ⟨r, fun i => a • g i, h, fun i => (AHom C σ).smul_mem a (hg i), hh, ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (Matrix.smul_mul _ _ _).symm

end

end B0078.Algebras
