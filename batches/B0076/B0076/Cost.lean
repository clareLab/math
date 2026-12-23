module

public import B0076.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.ENNReal.Inv

@[expose] public section

namespace B0076

open Statements

def HasDecomposition {ι κ : Type} (S : Map ι κ → Prop) (N : Map ι κ) (x : ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (G : Fin m → Map ι κ), (∀ t, S (G t)) ∧
    (∀ X, N X = ∑ t, (c t : ℂ) • G t X) ∧ ∑ t, |c t| ≤ x

variable {ι κ : Type} {S : Map ι κ → Prop}

theorem cost_le_of_hasDecomposition {N : Map ι κ} {x : ℝ} (h : HasDecomposition S N x) :
    cost S N ≤ ENNReal.ofReal x := by
  obtain ⟨m, c, G, hS, hN, hx⟩ := h
  unfold cost
  refine iInf_le_of_le m ?_
  refine iInf_le_of_le c ?_
  refine iInf_le_of_le G ?_
  exact iInf_le_of_le ⟨hS, hN⟩ (ENNReal.ofReal_le_ofReal hx)

theorem HasDecomposition.mono {N : Map ι κ} {x y : ℝ} (h : HasDecomposition S N x)
    (hxy : x ≤ y) : HasDecomposition S N y := by
  obtain ⟨m, c, G, hS, hN, hx⟩ := h
  exact ⟨m, c, G, hS, hN, hx.trans hxy⟩

theorem HasDecomposition.congr {N N' : Map ι κ} {x : ℝ} (h : HasDecomposition S N x)
    (hN : ∀ X, N' X = N X) : HasDecomposition S N' x := by
  obtain ⟨m, c, G, hS, hN', hx⟩ := h
  exact ⟨m, c, G, hS, fun X => (hN X).trans (hN' X), hx⟩

theorem hasDecomposition_zero {x : ℝ} (hx : 0 ≤ x) : HasDecomposition S (fun _ => 0) x :=
  ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun _ => by simp, by simpa using hx⟩

theorem hasDecomposition_of_mem {G : Map ι κ} (hG : S G) : HasDecomposition S G 1 :=
  ⟨1, fun _ => 1, fun _ => G, fun _ => hG, fun X => by simp, by simp⟩

theorem HasDecomposition.add {N₁ N₂ : Map ι κ} {x₁ x₂ : ℝ} (h₁ : HasDecomposition S N₁ x₁)
    (h₂ : HasDecomposition S N₂ x₂) :
    HasDecomposition S (fun X => N₁ X + N₂ X) (x₁ + x₂) := by
  obtain ⟨m₁, c₁, G₁, hS₁, hN₁, hx₁⟩ := h₁
  obtain ⟨m₂, c₂, G₂, hS₂, hN₂, hx₂⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append G₁ G₂, fun t => ?_, fun X => ?_, ?_⟩
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · rw [Fin.append_left]
      exact hS₁ t
    · rw [Fin.append_right]
      exact hS₂ t
  · show N₁ X + N₂ X = _
    rw [Fin.sum_univ_add, hN₁, hN₂]
    simp only [Fin.append_left, Fin.append_right]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact add_le_add hx₁ hx₂

theorem HasDecomposition.smul {N : Map ι κ} {x : ℝ} (r : ℝ) (h : HasDecomposition S N x) :
    HasDecomposition S (fun X => (r : ℂ) • N X) (|r| * x) := by
  obtain ⟨m, c, G, hS, hN, hx⟩ := h
  refine ⟨m, fun t => r * c t, G, hS, fun X => ?_, ?_⟩
  · show (r : ℂ) • N X = _
    rw [hN, Finset.smul_sum]
    simp only [smul_smul, Complex.ofReal_mul]
  · simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg r)

theorem HasDecomposition.sum {υ : Type} (s : Finset υ) {N : υ → Map ι κ} {x : υ → ℝ}
    (h : ∀ u ∈ s, HasDecomposition S (N u) (x u)) :
    HasDecomposition S (fun X => ∑ u ∈ s, N u X) (∑ u ∈ s, x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDecomposition_zero (S := S) (le_refl (0 : ℝ))
  | @insert a s ha ih =>
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))
    refine (h'.congr fun X => ?_).mono (by rw [Finset.sum_insert ha])
    rw [Finset.sum_insert ha]

theorem cost_le_mul_cost {T : Map ι κ → Prop} {N : Map ι κ} {k : ℝ} (hk : 0 < k)
    (h : ∀ G, S G → ∀ η : ℝ, 0 < η → HasDecomposition T G (k + η)) :
    cost T N ≤ ENNReal.ofReal k * cost S N := by
  have h0 : ENNReal.ofReal k ≠ 0 := by simpa using hk
  unfold cost
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun m => le_iInf fun c => le_iInf fun G => le_iInf fun hG => ?_
  rw [← ENNReal.ofReal_mul hk.le]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hσ : 0 ≤ ∑ t, |c t| := Finset.sum_nonneg fun t _ => abs_nonneg _
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hη : 0 < (ε : ℝ) / (∑ t, |c t| + 1) := div_pos hε' (by linarith)
  have hdec := (HasDecomposition.sum Finset.univ fun t _ =>
    (h (G t) (hG.1 t) _ hη).smul (c t)).congr hG.2
  refine (cost_le_of_hasDecomposition hdec).trans ?_
  have e : ∑ t, |c t| * (k + (ε : ℝ) / (∑ t, |c t| + 1)) =
      k * ∑ t, |c t| + (ε : ℝ) / (∑ t, |c t| + 1) * ∑ t, |c t| := by
    rw [← Finset.sum_mul]
    ring
  rw [e]
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

end B0076
