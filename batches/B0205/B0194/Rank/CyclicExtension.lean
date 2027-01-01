module

public import B0194.Rank.Amplification
public import B0194.Rank.RankExtension
public import B0194.Rank.CyclicRepresentation

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  {C : Type} [Group C] (b : Multiplicative ℤ →* C)

def cyclicTranslation (x : MonoidAlgebra E H) : Matrix C C U :=
  fun i j => x.coeff.sum fun g a => if b (χ g) * j = i then φ (single g.val a) else 0

theorem cyclicTranslation_add (x y : MonoidAlgebra E H) :
    cyclicTranslation φ χ b (x + y) = cyclicTranslation φ χ b x + cyclicTranslation φ χ b y := by
  refine Matrix.ext fun i j => ?_
  simp only [cyclicTranslation, coeff_add, Matrix.add_apply]
  refine Finsupp.sum_add_index' (fun g => by simp) (fun g a c => ?_)
  by_cases h : b (χ g) * j = i <;> simp [h, single_add]

theorem cyclicTranslation_single (g : H) (a : E) (i j : C) :
    cyclicTranslation φ χ b (single g a) i j =
      if b (χ g) * j = i then φ (single g.val a) else 0 := by
  simp [cyclicTranslation, Finsupp.sum_single_index]

variable [Fintype C]

theorem cyclicTranslation_mul (x y : MonoidAlgebra E H) :
    cyclicTranslation φ χ b (x * y) = cyclicTranslation φ χ b x * cyclicTranslation φ χ b y := by
  have hz : cyclicTranslation φ χ b 0 = 0 := by ext; simp [cyclicTranslation]
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, hz, Matrix.zero_mul]
  | add x z hx hz' =>
    rw [add_mul, cyclicTranslation_add, cyclicTranslation_add, Matrix.add_mul, hx, hz']
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, hz, Matrix.mul_zero]
    | add y z hy hz' =>
      rw [mul_add, cyclicTranslation_add, cyclicTranslation_add, Matrix.mul_add, hy, hz']
    | single h c =>
      refine Matrix.ext fun i j => ?_
      rw [single_mul_single, cyclicTranslation_single, Matrix.mul_apply]
      simp only [cyclicTranslation_single, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, map_mul, mul_assoc, ite_mul, zero_mul, Subgroup.coe_mul]
      rw [← map_mul, single_mul_single]

def cyclicHom : MonoidAlgebra E H →+* Matrix C C U where
  toFun := cyclicTranslation φ χ b
  map_zero' := by ext; simp [cyclicTranslation]
  map_one' := by
    refine Matrix.ext fun i j => ?_
    rw [MonoidAlgebra.one_def, cyclicTranslation_single, map_one, map_one, one_mul,
      Subgroup.coe_one, ← MonoidAlgebra.one_def, map_one, Matrix.one_apply, eq_comm (a := j)]
  map_add' := cyclicTranslation_add φ χ b
  map_mul' := cyclicTranslation_mul φ χ b

theorem cyclicHom_single (g : H) (a : E) (i j : C) :
    cyclicHom φ χ b (single g a) i j =
      if b (χ g) * j = i then φ (single g.val a) else 0 :=
  cyclicTranslation_single φ χ b g a i j

theorem cyclicExpansion_eq_flatten {m n l s : ℕ} (T : Finset H) (A : H → Mat E m n)
    (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C) :
    (cyclicExpansion χ b T A e f).map φ =
      (SylvesterRank.flatten ((groupMatrix A T).map (cyclicHom φ χ b))).submatrix e f := by
  refine Matrix.ext fun i j => ?_
  simp only [cyclicExpansion, Matrix.map_apply, Matrix.submatrix_apply, SylvesterRank.flatten,
    groupMatrix, map_sum, Matrix.sum_apply, cyclicHom_single, apply_ite φ, map_zero]

variable (p : SylvesterRank U) {r : SylvesterRank (MonoidAlgebra E G)}

theorem CyclicInvariant.rank_cyclicHom
    (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
    (h : CyclicInvariant r χ) (m n : ℕ) (X : Mat (MonoidAlgebra E H) m n) :
    p.rank (X.map (φ.comp (mapDomainRingHom E H.subtype))) =
      (p.amplification C).rank (X.map (cyclicHom φ χ b)) := by
  obtain ⟨T, A, rfl⟩ := exists_groupMatrix X
  have hh := h C b T m n A _ _ (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  rw [hr, hr, cyclicExpansion_eq_flatten, p.rank_submatrix_eq_rankOf, subgroupSum_eq] at hh
  change _ = p.rankOf (SylvesterRank.flatten ((groupMatrix A T).map (cyclicHom φ χ b))) /
    Fintype.card C
  rw [hh, mul_div_cancel_left₀]
  · rfl
  · exact_mod_cast Fintype.card_ne_zero

theorem CyclicInvariant.divisionClosure_extension
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
    (h : CyclicInvariant r χ) :
    let T := divisionClosure (φ.comp (mapDomainRingHom E H.subtype)).range
    ∃ f : T →+* Matrix C C U,
      (∀ (g : H) (a : E) (x : T), x.val = φ (single g.val a) →
        ∀ i j, f x i j = if b (χ g) * j = i then x.val else 0) ∧
      ∀ (x : T) (n : ℕ) (e : Fin n ≃ C),
        p.rank ((f x).submatrix e e) = Fintype.card C * p.scalarRank x.val := by
  let ψ := φ.comp (mapDomainRingHom E H.subtype)
  obtain ⟨f, hf, he, _⟩ := B0194.divisionClosure_extension ψ
    (cyclicHom φ χ b) p (p.amplification C) (p.amplification_faithful hz)
    (p.amplification_isUnit hu) (h.rank_cyclicHom φ χ b p hr)
  refine ⟨f, ?_, ?_⟩
  · intro g a x hx i j
    have hg : ψ (single g a) = φ (single g.val a) := by simp [ψ]
    rw [hf (single g a) x (hx.trans hg.symm), cyclicHom_single, hx]
  · intro x n e
    have hh : p.scalarRank x.val = (p.amplification C).scalarRank (f x) :=
      he 1 1 (Matrix.of fun _ _ => x)
    have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [p.rank_submatrix_eq_rankOf, hh, p.scalarRank_amplification, mul_div_cancel₀ _ hc]

end B0194
