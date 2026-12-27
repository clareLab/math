module

public import B0118.Laplacian.Reduction
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0167

open Finset Matrix
open B0118 (IsWeight laplacian dirichletEnergy dotProduct_laplacian_mulVec)

noncomputable section

variable {n : ℕ}

theorem exists_inner_eq_of_posSemidef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n), ∀ x y, inner ℝ (u x) (u y) = G x y := by
  have hH := hG.1
  set b := hH.eigenvectorBasis with hb
  set lam := hH.eigenvalues with hlam
  have hspec := hH.spectral_theorem
  have entry : ∀ x y, G x y = ∑ k, b k x * lam k * b k y := by
    intro x y
    conv_lhs => rw [hspec]
    simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.star_apply,
      Matrix.diagonal_apply, Finset.sum_ite_eq', hb, hlam]
  refine ⟨fun x => WithLp.toLp 2 fun k => √(lam k) * b k x, fun x y => ?_⟩
  rw [entry, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : 0 ≤ lam k := hG.eigenvalues_nonneg k
  have hs : √(lam k) * √(lam k) = lam k := Real.mul_self_sqrt h0
  linear_combination (b k x * b k y) * hs

def tableGram (x₀ : Fin n) (t : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun x y => (t (x, x₀) + t (y, x₀) - t (x, y)) / 2

def distanceTables (x₀ : Fin n) : Set (Fin n × Fin n → ℝ) :=
  {t | (∀ x, t (x, x) = 0) ∧ (∀ x y, t (x, y) = t (y, x)) ∧ (tableGram x₀ t).PosSemidef}

theorem tableGram_add_smul (x₀ : Fin n) (t t' : Fin n × Fin n → ℝ) (a b : ℝ) :
    tableGram x₀ (a • t + b • t') = a • tableGram x₀ t + b • tableGram x₀ t' := by
  ext x y
  simp only [tableGram, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply]
  ring

theorem convex_distanceTables (x₀ : Fin n) : Convex ℝ (distanceTables x₀) := by
  intro t ht t' ht' a b ha hb _
  refine ⟨fun x => ?_, fun x y => ?_, ?_⟩
  · simp [ht.1 x, ht'.1 x]
  · simp [ht.2.1 x y, ht'.2.1 x y]
  · rw [tableGram_add_smul]
    exact (ht.2.2.smul ha).add (ht'.2.2.smul hb)

theorem smul_mem_distanceTables {x₀ : Fin n} {t : Fin n × Fin n → ℝ}
    (ht : t ∈ distanceTables x₀) {c : ℝ} (hc : 0 ≤ c) : c • t ∈ distanceTables x₀ := by
  have e : c • t = c • t + (0 : ℝ) • t := by simp
  refine ⟨fun x => by simp [ht.1 x], fun x y => by simp [ht.2.1 x y], ?_⟩
  rw [e, tableGram_add_smul]
  simpa using ht.2.2.smul hc

theorem zero_mem_distanceTables (x₀ : Fin n) : (0 : Fin n × Fin n → ℝ) ∈ distanceTables x₀ := by
  refine ⟨fun x => rfl, fun x y => rfl, ?_⟩
  have e : tableGram x₀ 0 = 0 := by
    ext x y
    simp [tableGram]
  rw [e]
  exact PosSemidef.zero

theorem isClosed_distanceTables (x₀ : Fin n) : IsClosed (distanceTables x₀) := by
  have hc : Continuous (tableGram x₀) := by
    refine continuous_pi fun x => continuous_pi fun y => ?_
    show Continuous fun t : Fin n × Fin n → ℝ => (t (x, x₀) + t (y, x₀) - t (x, y)) / 2
    fun_prop
  have e : distanceTables x₀ = ((⋂ x, {t : Fin n × Fin n → ℝ | t (x, x) = 0}) ∩
      ⋂ x, ⋂ y, {t : Fin n × Fin n → ℝ | t (x, y) = t (y, x)}) ∩
        tableGram x₀ ⁻¹' {A | A.PosSemidef} := by
    ext t
    simp [distanceTables, and_assoc]
  rw [e]
  refine ((isClosed_iInter fun x => isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) (continuous_apply _))).inter
    (isClosed_setOfPred_posSemidef.preimage hc)

theorem table_mem_distanceTables (x₀ : Fin n) (g : Fin n → ℝ) :
    (fun p : Fin n × Fin n => (g p.1 - g p.2) ^ 2) ∈ distanceTables x₀ := by
  refine ⟨fun x => by simp, fun x y => by ring, ?_⟩
  have e : tableGram x₀ (fun p : Fin n × Fin n => (g p.1 - g p.2) ^ 2) =
      Matrix.of fun x y => (g x - g x₀) * (g y - g x₀) := by
    ext x y
    simp only [tableGram, Matrix.of_apply]
    ring
  rw [e]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · refine Matrix.IsHermitian.ext fun x y => ?_
    simp only [Matrix.of_apply, star_trivial]
    ring
  · have h : star z ⬝ᵥ ((Matrix.of fun x y => (g x - g x₀) * (g y - g x₀)) *ᵥ z) =
        (∑ x, z x * (g x - g x₀)) ^ 2 := by
      simp only [dotProduct, mulVec, Matrix.of_apply, star_trivial]
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [h]
    exact sq_nonneg _

theorem sum_mul_eq_half_sum_symm (l s : Fin n → Fin n → ℝ) (hs : ∀ x y, s x y = s y x) :
    ∑ x, ∑ y, l x y * s x y = (∑ x, ∑ y, (l x y + l y x) * s x y) / 2 := by
  have h : ∑ x, ∑ y, l y x * s x y = ∑ x, ∑ y, l x y * s x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs]
  have e : ∑ x, ∑ y, (l x y + l y x) * s x y =
      ∑ x, ∑ y, l x y * s x y + ∑ x, ∑ y, l y x * s x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_add_distrib]; simp [add_mul]
  rw [e, h]
  ring

theorem posSemidef_laplacian_sub_of_le {a b : Matrix (Fin n) (Fin n) ℝ} (ha : a.IsSymm)
    (hb : b.IsSymm) (h : ∀ g, dirichletEnergy b g ≤ dirichletEnergy a g) :
    (laplacian a - laplacian b).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.2 (((isSymm_diagonal _).sub ha).sub ((isSymm_diagonal _).sub hb)))
    fun x => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_laplacian_mulVec _ ha,
    dotProduct_laplacian_mulVec _ hb, sub_nonneg]
  exact h x

theorem exists_embedding_of_comparison (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ)
    (hd0 : ∀ x y, 0 ≤ d x y) (hds : ∀ x y, d x y = d y x) (hdd : ∀ x, d x x = 0) {C : ℝ}
    (hC : 1 ≤ C)
    (hcomp : ∀ v w : Matrix (Fin n) (Fin n) ℝ, IsWeight v → IsWeight w →
      (laplacian w - laplacian v).PosSemidef →
        ∑ x, ∑ y, v x y * d x y ≤ C * ∑ x, ∑ y, w x y * d x y) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n), ∀ x y,
      d x y ≤ ‖u x - u y‖ ^ 2 ∧ ‖u x - u y‖ ^ 2 ≤ C * d x y := by
  set x₀ : Fin n := ⟨0, hn⟩
  set K := distanceTables x₀ with hK
  set Q : Set (Fin n × Fin n → ℝ) :=
    Set.Icc (fun p => d p.1 p.2) (fun p => C * d p.1 p.2) with hQ
  suffices hne : (Q ∩ K).Nonempty by
    obtain ⟨t, htQ, htK⟩ := hne
    obtain ⟨u, hu⟩ := exists_inner_eq_of_posSemidef htK.2.2
    refine ⟨u, fun x y => ?_⟩
    have e : ‖u x - u y‖ ^ 2 = t (x, y) := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hu, hu,
        hu]
      simp only [tableGram, Matrix.of_apply, htK.1 x, htK.1 y]
      ring
    rw [e]
    exact ⟨htQ.1 (x, y), htQ.2 (x, y)⟩
  by_contra hdisj
  have disj : Disjoint Q K := Set.disjoint_iff_inter_eq_empty.2
    (Set.not_nonempty_iff_eq_empty.1 hdisj)
  obtain ⟨f, a, b, hfa, hab, hfb⟩ := geometric_hahn_banach_compact_closed (convex_Icc _ _)
    isCompact_Icc (convex_distanceTables x₀) (isClosed_distanceTables x₀) disj
  have hb0 : b < 0 := by
    have := hfb 0 (zero_mem_distanceTables x₀)
    simpa using this
  have hfK : ∀ t ∈ K, 0 ≤ f t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    have hc : 0 ≤ 2 * b / f t := (div_pos_of_neg_of_neg (by linarith) hneg).le
    have h1 := hfb _ (smul_mem_distanceTables ht hc)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h1
    linarith
  set l : Fin n → Fin n → ℝ := fun x y => f (Pi.single (x, y) 1) with hl
  have hf : ∀ t, f t = ∑ x, ∑ y, l x y * t (x, y) := by
    intro t
    conv_lhs => rw [← Finset.univ_sum_single t]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have e : (Pi.single (x, y) (t (x, y)) : Fin n × Fin n → ℝ) =
        t (x, y) • Pi.single (x, y) 1 := by
      ext p
      by_cases hp : p = (x, y)
      · subst hp
        simp
      · simp [hp]
    rw [e, map_smul, smul_eq_mul, mul_comm]
  set c : Fin n → Fin n → ℝ := fun x y => l x y + l y x with hc
  have hcs : ∀ x y, c x y = c y x := fun x y => by simp only [hc]; ring
  set wa : Matrix (Fin n) (Fin n) ℝ := fun x y => if x = y then 0 else max (c x y) 0 with hwa
  set wb : Matrix (Fin n) (Fin n) ℝ := fun x y => if x = y then 0 else max (-c x y) 0 with hwb
  have hwa' : IsWeight wa := by
    refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x => by simp [hwa], fun x y => ?_⟩
    · simp only [hwa]
      by_cases h : x = y
      · subst h
        rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hcs]
    · simp only [hwa]
      split_ifs
      · exact le_rfl
      · exact le_max_right _ _
  have hwb' : IsWeight wb := by
    refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x => by simp [hwb], fun x y => ?_⟩
    · simp only [hwb]
      by_cases h : x = y
      · subst h
        rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hcs]
    · simp only [hwb]
      split_ifs
      · exact le_rfl
      · exact le_max_right _ _
  have hquad : ∀ g : Fin n → ℝ, dirichletEnergy wb g ≤ dirichletEnergy wa g := by
    intro g
    have h1 := hfK _ (table_mem_distanceTables x₀ g)
    rw [hf] at h1
    simp only at h1
    rw [sum_mul_eq_half_sum_symm l (fun x y => (g x - g y) ^ 2) fun x y => by ring] at h1
    have e : ∑ x, ∑ y, (l x y + l y x) * (g x - g y) ^ 2 =
        ∑ x, ∑ y, wa x y * (g x - g y) ^ 2 - ∑ x, ∑ y, wb x y * (g x - g y) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hwa, hwb]
      by_cases hxy : x = y
      · subst hxy
        simp
      · rw [ite_eq_right hxy, ite_eq_right hxy]
        rcases le_total 0 (l x y + l y x) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]
          ring
        · rw [max_eq_right h, max_eq_left (by linarith)]
          ring
    rw [e] at h1
    unfold dirichletEnergy
    linarith
  have hpsd := posSemidef_laplacian_sub_of_le hwa'.1 hwb'.1 hquad
  have hcmp := hcomp wb wa hwb' hwa' hpsd
  set q : Fin n × Fin n → ℝ := fun p => if 0 < c p.1 p.2 then C * d p.1 p.2 else d p.1 p.2
    with hqdef
  have hqQ : q ∈ Q := by
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp only [hqdef]
      split_ifs
      · nlinarith [hd0 p.1 p.2]
      · exact le_rfl
    · simp only [hqdef]
      split_ifs
      · exact le_rfl
      · nlinarith [hd0 p.1 p.2]
  have hqpt : ∀ x y, c x y * q (x, y) = C * (wa x y * d x y) - wb x y * d x y := by
    intro x y
    simp only [hqdef, hwa, hwb]
    by_cases hxy : x = y
    · subst hxy
      simp [hdd]
    · rw [ite_eq_right hxy, ite_eq_right hxy]
      split_ifs with hcp
      · rw [max_eq_left hcp.le, max_eq_right (by linarith)]
        ring
      · push Not at hcp
        rw [max_eq_right hcp, max_eq_left (by linarith)]
        ring
  have hqs : ∀ x y, q (x, y) = q (y, x) := fun x y => by
    simp only [hqdef]
    rw [hcs, hds]
  have hfq : f q = (C * ∑ x, ∑ y, wa x y * d x y - ∑ x, ∑ y, wb x y * d x y) / 2 := by
    rw [hf, sum_mul_eq_half_sum_symm l (fun x y => q (x, y)) hqs]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => hqpt x y
  have h1 := hfa q hqQ
  rw [hfq] at h1
  linarith

end

end B0167
