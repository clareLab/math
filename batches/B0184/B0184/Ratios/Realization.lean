module

public import B0184.Cost.Equality

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios

def Attainable (x y z t : ℝ) :=
  RealizesTriple x y z (fun _ _ Q => E Q = t)

theorem attainable_of_law (hP : IsLaw P) :
    Attainable (hX P) (hY P) (M P) (E P) := by
  let e := Fintype.equivFin A
  let f := Fintype.equivFin B
  let Q : Table (Fin (Fintype.card A)) (Fin (Fintype.card B)) :=
    fun z => P (e.symm z.1, f.symm z.2)
  have he : ∀ z, Q z = P (e.symm z.1, f.symm z.2) := fun _ => rfl
  refine ⟨_, _, Q, isLaw_congr e f he hP, ?_, ?_, M_congr e f he hP, E_congr e f he⟩
  · unfold hX
    exact (entropy_equiv hP.1 (e.prodCongr f).symm Prod.fst).trans
      (entropy_comp_injective hP.1 Prod.fst e.injective)
  · unfold hY
    exact (entropy_equiv hP.1 (e.prodCongr f).symm Prod.snd).trans
      (entropy_comp_injective hP.1 Prod.snd f.injective)

theorem Attainable.add {x y z t x' y' z' t' : ℝ} (h : Attainable x y z t)
    (h' : Attainable x' y' z' t') : Attainable (x + x') (y + y') (z + z') (t + t') := by
  obtain ⟨_, _, P, hP, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, Q, hQ, rfl, rfl, rfl, rfl⟩ := h'
  have := attainable_of_law (isLaw_tensor hP hQ)
  rwa [hX_tensor hP hQ, hY_tensor hP hQ, M_tensor hP hQ, E_tensor hP hQ] at this

theorem Attainable.multiple {x y z t : ℝ} (h : Attainable x y z t) (n : ℕ) :
    Attainable (n * x) (n * y) (n * z) (n * t) := by
  induction n with
  | zero =>
    let P : Table Unit Unit := fun _ => 1
    have hp : IsLaw P := ⟨fun _ => zero_le_one, by simp [P]⟩
    have hh := attainable_of_law hp
    have hm : M P = 0 := by simp [M, mutualInfo, entropy_subsingleton hp]
    have he : E P = 0 := le_antisymm ((E_le_M hp).trans_eq hm) (E_nonneg _)
    simpa [hX, hY, entropy_subsingleton hp, hm, he] using hh
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact ih.add h

theorem exists_binary {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ log 2) :
    ∃ μ : Bool → ℝ, IsLaw μ ∧ entropy μ id = x := by
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    Real.binEntropy_continuous.continuousOn
    (show x ∈ Set.Icc (binEntropy 0) (binEntropy 2⁻¹) by simpa using And.intro hx hl)
  let μ : Bool → ℝ := fun b => if b then p else 1 - p
  refine ⟨μ, ⟨?_, ?_⟩, ?_⟩
  · intro b
    cases b <;> simp [μ] <;> linarith [hp.1, hp.2]
  · simp [μ]
  · rw [← Alphabet.H_id, Alphabet.H, Fintype.sum_bool, ← he,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rfl

theorem exists_entropy {x : ℝ} (hx : 0 ≤ x) :
    ∃ (I : Type) (_ : Fintype I) (μ : I → ℝ), IsLaw μ ∧ entropy μ id = x := by
  let n := ⌈x / log 2⌉₊ + 1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he : x / n ≤ log 2 := by
    rw [div_le_iff₀' hn, ← div_le_iff₀ h2]
    simpa [n] using (Nat.le_ceil (x / log 2)).trans
      (show (⌈x / log 2⌉₊ : ℝ) ≤ n by unfold n; push_cast; linarith)
  obtain ⟨μ, hμ, hh⟩ := exists_binary (div_nonneg hx hn.le) he
  have h : ∀ k : ℕ, ∃ (I : Type) (_ : Fintype I) (ν : I → ℝ),
      IsLaw ν ∧ entropy ν id = k * (x / n) := by
    intro k
    induction k with
    | zero =>
      have hu : IsLaw (fun _ : Unit => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
      exact ⟨Unit, inferInstance, _, hu, by simp [entropy_subsingleton hu]⟩
    | succ k ih =>
      obtain ⟨I, f, ν, hν, h'⟩ := ih
      refine ⟨I × Bool, inferInstance, _, isLaw_prodWeight hν hμ, ?_⟩
      have eq : entropy (prodWeight ν μ) id = entropy ν id + entropy μ id :=
        entropy_prodWeight_pair hν hμ id id
      rw [eq, hh, h', Nat.cast_succ k, add_mul, one_mul]
  simpa only [mul_div_cancel₀ _ hn.ne'] using h n

end Ratios

end B0184
