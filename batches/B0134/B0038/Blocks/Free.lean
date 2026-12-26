module

public import B0038.Seq.Select
public import B0038.Linear.Generators
public import B0038.Algebra.FinAlg

@[expose] public section

namespace B0038

open Module Polynomial Filter

universe u

noncomputable section

section BlockDiag

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable {Z₁ Z₂ C : Submodule k V} (h₁ : IsCompl Z₁ (Z₂ ⊔ C)) (h₂ : IsCompl Z₂ (Z₁ ⊔ C))
  (hC : IsCompl C (Z₁ ⊔ Z₂))

theorem rk_sub_dsum_le_comp [FiniteDimensional k V] (A : Module.End k V) (A₁ : Module.End k Z₁)
    (A₂ : Module.End k Z₂) :
    rk (A - dsum h₁ h₂ hC A₁ A₂) ≤ rk (A ∘ₗ Z₁.subtype - Z₁.subtype ∘ₗ A₁) +
      rk (A ∘ₗ Z₂.subtype - Z₂.subtype ∘ₗ A₂) + finrank k C := by
  have e : A - dsum h₁ h₂ hC A₁ A₂ =
      (A ∘ₗ Z₁.subtype - Z₁.subtype ∘ₗ A₁) ∘ₗ Submodule.projectionOnto _ _ h₁ +
      (A ∘ₗ Z₂.subtype - Z₂.subtype ∘ₗ A₂) ∘ₗ Submodule.projectionOnto _ _ h₂ +
      (A ∘ₗ C.subtype - C.subtype) ∘ₗ Submodule.projectionOnto _ _ hC := by
    refine LinearMap.ext fun x => ?_
    have hx := congrArg A (sum_projectionOnto_three h₁ h₂ hC x)
    rw [map_add, map_add] at hx
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, dsum_apply,
      Submodule.subtype_apply]
    rw [← hx]
    abel
  rw [e]
  exact rk_three_le _ _ _ _ _ _

end BlockDiag

section Finite

variable {k : Type u} [Field k] {V U Q : Type*} [AddCommGroup V] [Module k V] [AddCommGroup U]
  [Module k U] [AddCommGroup Q] [Module k Q]

theorem linearIndependent_snoc {s : ℕ} {ι : Type*} [Fintype ι] (T : ι → U →ₗ[k] Q)
    (v : Fin s → U) (u : U)
    (hv : LinearIndependent k fun x : Fin s × ι => T x.2 (v x.1))
    (hu : LinearIndependent k fun i =>
      (Submodule.span k (Set.range fun x : Fin s × ι => T x.2 (v x.1))).mkQ (T i u)) :
    LinearIndependent k fun x : Fin (s + 1) × ι => T x.2 (Fin.snoc (α := fun _ => U) v u x.1) := by
  classical
  rw [Fintype.linearIndependent_iff] at hv hu ⊢
  intro c hc
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hmem : ∑ l : Fin s, ∑ i, c (l.castSucc, i) • T i (v l) ∈
      Submodule.span k (Set.range fun x : Fin s × ι => T x.2 (v x.1)) :=
    Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, i), rfl⟩)
  have hlast : ∀ i, c (Fin.last s, i) = 0 := by
    have h1 : (Submodule.span k (Set.range fun x : Fin s × ι => T x.2 (v x.1))).mkQ
        (∑ l : Fin s, ∑ i, c (l.castSucc, i) • T i (v l)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmem
    have h2 := congrArg (Submodule.span k (Set.range fun x : Fin s × ι => T x.2 (v x.1))).mkQ hc
    rw [map_add, h1, zero_add, map_zero, map_sum] at h2
    simp only [map_smul] at h2
    exact hu _ h2
  have hrest : ∀ l : Fin s, ∀ i, c (l.castSucc, i) = 0 := by
    have h0 : ∑ l : Fin s, ∑ i, c (l.castSucc, i) • T i (v l) = 0 := by
      simpa [hlast] using hc
    have := hv (fun x => c (x.1.castSucc, x.2)) (by rw [Fintype.sum_prod_type]; exact h0)
    exact fun l i => this (l, i)
  intro x
  obtain ⟨l, i⟩ := x
  induction l using Fin.lastCases with
  | last => exact hlast i
  | cast l => exact hrest l i

theorem exists_gens [FiniteDimensional k U] [FiniteDimensional k Q] {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (T : ι → U →ₗ[k] Q) (R : ℕ)
    (hT : ∀ c : ι → k, c ≠ 0 → R ≤ rk (∑ j, c j • T j)) :
    ∃ (s : ℕ) (v : Fin s → U), LinearIndependent k (fun x : Fin s × ι => T x.2 (v x.1)) ∧
      R < (s + 1) * Fintype.card ι := by
  classical
  have hbound : ∀ s, (∃ v : Fin s → U,
      LinearIndependent k (fun x : Fin s × ι => T x.2 (v x.1))) → s ≤ finrank k Q := by
    rintro s ⟨v, hv⟩
    have := hv.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    exact (Nat.le_mul_of_pos_right s hι).trans this
  have hP0 : ∃ v : Fin 0 → U, LinearIndependent k (fun x : Fin 0 × ι => T x.2 (v x.1)) :=
    ⟨Fin.elim0, linearIndependent_empty_type⟩
  obtain ⟨v, hv⟩ := Nat.findGreatest_spec (P := fun s => ∃ v : Fin s → U,
    LinearIndependent k (fun x : Fin s × ι => T x.2 (v x.1))) (Nat.zero_le (finrank k Q)) hP0
  refine ⟨_, v, hv, ?_⟩
  by_contra hlt
  have hlt' := not_lt.1 hlt
  rw [add_mul, one_mul] at hlt'
  have hW := finrank_span_eq_card hv
  simp only [Fintype.card_prod, Fintype.card_fin] at hW
  let e := Fintype.equivFin ι
  obtain ⟨u, hu⟩ := exists_gen (fun j => T (e.symm j))
    (Submodule.span k (Set.range fun x : Fin _ × ι => T x.2 (v x.1))) fun c hc => by
      have hc' : (fun i => c (e i)) ≠ 0 := by
        intro h0
        apply hc
        funext j
        simpa using congrFun h0 (e.symm j)
      have h1 := hT _ hc'
      have h2 : ∑ i, c (e i) • T i = ∑ j, c j • T (e.symm j) := by
        rw [← e.sum_comp (fun j => c j • T (e.symm j))]
        simp
      rw [h2] at h1
      rw [hW]
      omega
  have hu' : LinearIndependent k fun i => (Submodule.span k
      (Set.range fun x : Fin _ × ι => T x.2 (v x.1))).mkQ (T i u) := by
    have := hu.comp e e.injective
    simpa [Function.comp_def] using this
  have hP1 := Nat.le_findGreatest (P := fun s => ∃ v : Fin s → U,
    LinearIndependent k (fun x : Fin s × ι => T x.2 (v x.1)))
    (hbound _ ⟨Fin.snoc (α := fun _ => U) v u, linearIndependent_snoc T v u hv hu'⟩)
    ⟨Fin.snoc (α := fun _ => U) v u, linearIndependent_snoc T v u hv hu'⟩
  omega

def boxPoly {L M : ℕ} (c : Fin L × Fin M → k) : k[X][X] :=
  ∑ x : Fin L × Fin M, monomial (x.2 : ℕ) (monomial (x.1 : ℕ) (c x))

theorem ev2_boxPoly [FiniteDimensional k V] (F G : Module.End k V) {L M : ℕ}
    (c : Fin L × Fin M → k) :
    ev2 F G (boxPoly c) = ∑ x : Fin L × Fin M, c x • (F ^ (x.1 : ℕ) * G ^ (x.2 : ℕ)) := by
  unfold boxPoly
  rw [ev2_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ev2_monomial, aeval_monomial, ← Algebra.smul_def, smul_mul_assoc]

theorem coeff_coeff_boxPoly {L M : ℕ} (c : Fin L × Fin M → k) (a : Fin L) (b : Fin M) :
    ((boxPoly c).coeff b).coeff a = c (a, b) := by
  classical
  rw [boxPoly, finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single (a, b)]
  · simp
  · rintro ⟨a', b'⟩ _ hne
    rw [coeff_monomial_apply]
    split_ifs with hb
    · rw [coeff_monomial_apply]
      exact ite_eq_right fun ha => hne (Prod.ext (Fin.ext ha) (Fin.ext hb))
    · rw [coeff_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem boxPoly_ne_zero {L M : ℕ} {c : Fin L × Fin M → k} (hc : c ≠ 0) : boxPoly c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hc
  intro h
  apply hx
  have := coeff_coeff_boxPoly c x.1 x.2
  rw [h] at this
  simpa using this.symm

theorem natDegree_boxPoly_le {L M : ℕ} (c : Fin L × Fin M → k) :
    (boxPoly c).natDegree ≤ M - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_monomial_le _).trans (by have := x.2.isLt; omega)

theorem natDegree_coeff_boxPoly_le {L M : ℕ} (c : Fin L × Fin M → k) (b : ℕ) :
    ((boxPoly c).coeff b).natDegree ≤ L - 1 := by
  rw [boxPoly, finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  rw [coeff_monomial_apply]
  split_ifs
  · exact (natDegree_monomial_le _).trans (by have := x.1.isLt; omega)
  · simp

theorem boxLE_boxPoly {L : ℕ} (c : Fin L × Fin L → k) : BoxLE (L - 1) (boxPoly c) :=
  ⟨natDegree_boxPoly_le c, natDegree_coeff_boxPoly_le c⟩

def freeOp (A B : Module.End k V) (a b : ℕ) : Module.End k V :=
  B * A ^ a * B ^ b - A ^ a * B ^ (b + 1)

def freeGens (A B : Module.End k V) (L : ℕ) : Submodule k V :=
  ⨅ x ∈ (Finset.univ.filter fun x : Fin L × Fin L => (x.2 : ℕ) + 1 < L),
    LinearMap.ker (freeOp A B x.1 x.2)

theorem freeOp_apply_of_mem {A B : Module.End k V} {L : ℕ} {v : V} (hv : v ∈ freeGens A B L)
    (x : Fin L × Fin L) (hx : (x.2 : ℕ) + 1 < L) : freeOp A B x.1 x.2 v = 0 := by
  have := (Submodule.mem_iInf _).1 hv x
  rw [Submodule.mem_iInf] at this
  exact LinearMap.mem_ker.1 (this (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))

theorem rk_freeOp_le [FiniteDimensional k V] (A B : Module.End k V) (a b : ℕ) :
    rk (freeOp A B a b) ≤ a * rk (comm A B) := by
  have e : freeOp A B a b = comm B (A ^ a) * B ^ b := by
    simp only [freeOp, comm, sub_mul, pow_succ', mul_assoc]
  rw [e]
  refine (rk_mul_le_left _ _).trans ?_
  rw [rk_comm_symm]
  exact rk_comm_pow_left_le A B a

theorem finrank_le_freeGens [FiniteDimensional k V] (A B : Module.End k V) (L : ℕ) :
    finrank k V ≤ finrank k (freeGens A B L) + L * L * (L * rk (comm A B)) := by
  classical
  have h1 := finrank_le_iInf_ker_add
    (Finset.univ.filter fun x : Fin L × Fin L => (x.2 : ℕ) + 1 < L)
    (fun x => freeOp A B x.1 x.2)
  have h2 := sum_le_of_le (Finset.univ.filter fun x : Fin L × Fin L => (x.2 : ℕ) + 1 < L)
    (fun x => rk (freeOp A B x.1 x.2)) (L * rk (comm A B)) fun x _ =>
      (rk_freeOp_le A B _ _).trans (Nat.mul_le_mul_right _ x.1.isLt.le)
  have h3 : (Finset.univ.filter fun x : Fin L × Fin L => (x.2 : ℕ) + 1 < L).card ≤ L * L := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  have h4 := Nat.mul_le_mul_right (L * rk (comm A B)) h3
  have : finrank k ↥(⨅ x ∈ (Finset.univ.filter fun x : Fin L × Fin L => (x.2 : ℕ) + 1 < L),
      LinearMap.ker (freeOp A B x.1 x.2)) = finrank k (freeGens A B L) := rfl
  omega

def shiftA (s L : ℕ) : Equiv.Perm (Fin s × (Fin L × Fin L)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (finRotate L) (Equiv.refl _))

def shiftB (s L : ℕ) : Equiv.Perm (Fin s × (Fin L × Fin L)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (finRotate L))

theorem shiftA_apply (s L : ℕ) (x : Fin s × (Fin L × Fin L)) :
    shiftA s L x = (x.1, (finRotate L x.2.1, x.2.2)) := rfl

theorem shiftB_apply (s L : ℕ) (x : Fin s × (Fin L × Fin L)) :
    shiftB s L x = (x.1, (x.2.1, finRotate L x.2.2)) := rfl

theorem exists_commApprox_of_shift_basis [FiniteDimensional k V] (A B : Module.End k V) (L' s : ℕ)
    (W : Submodule k V) (b : Basis (Fin s × (Fin (L' + 1) × Fin (L' + 1))) k W)
    (hA : ∀ x, x.2.1 ≠ Fin.last L' → A (b x) = b (shiftA s (L' + 1) x))
    (hB : ∀ x, x.2.2 ≠ Fin.last L' → B (b x) = b (shiftB s (L' + 1) x)) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ IsUnit A' ∧ IsUnit B' ∧
      rk (A - A') ≤ s * (L' + 1) + (finrank k V - finrank k W) ∧
      rk (B - B') ≤ s * (L' + 1) + (finrank k V - finrank k W) := by
  classical
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  have hdimC := Submodule.finrank_add_eq_of_isCompl hWC
  have h₁ : IsCompl W (⊥ ⊔ C) := by rwa [bot_sup_eq]
  have h₂ : IsCompl (⊥ : Submodule k V) (W ⊔ C) := by
    rw [hWC.sup_eq_top]; exact isCompl_bot_top
  have hC : IsCompl C (W ⊔ ⊥) := by rw [sup_bot_eq]; exact hWC.symm
  have hcomm : (b.equiv b (shiftA s (L' + 1))).toLinearMap *
      (b.equiv b (shiftB s (L' + 1))).toLinearMap =
      (b.equiv b (shiftB s (L' + 1))).toLinearMap *
      (b.equiv b (shiftA s (L' + 1))).toLinearMap := by
    refine b.ext fun x => ?_
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe, Basis.equiv_apply]
    rfl
  have uA : IsUnit (b.equiv b (shiftA s (L' + 1))).toLinearMap :=
    (Module.End.isUnit_iff _).2 (b.equiv b (shiftA s (L' + 1))).bijective
  have uB : IsUnit (b.equiv b (shiftB s (L' + 1))).toLinearMap :=
    (Module.End.isUnit_iff _).2 (b.equiv b (shiftB s (L' + 1))).bijective
  have g2 : ∀ F : Module.End k V, rk (F ∘ₗ (⊥ : Submodule k V).subtype -
      (⊥ : Submodule k V).subtype ∘ₗ (1 : Module.End k (⊥ : Submodule k V))) = 0 :=
    fun F => Nat.le_zero.1 ((rk_le_finrank_dom _).trans_eq (finrank_bot k V))
  have hcard1 : (Finset.univ ×ˢ ({Fin.last L'} ×ˢ Finset.univ) :
      Finset (Fin s × (Fin (L' + 1) × Fin (L' + 1)))).card = s * (L' + 1) := by simp
  have hcard2 : (Finset.univ ×ˢ (Finset.univ ×ˢ {Fin.last L'}) :
      Finset (Fin s × (Fin (L' + 1) × Fin (L' + 1)))).card = s * (L' + 1) := by simp
  refine ⟨dsum h₁ h₂ hC (b.equiv b (shiftA s (L' + 1))).toLinearMap 1,
    dsum h₁ h₂ hC (b.equiv b (shiftB s (L' + 1))).toLinearMap 1,
    dsum_mul_comm h₁ h₂ hC hcomm rfl, isUnit_dsum h₁ h₂ hC uA isUnit_one,
    isUnit_dsum h₁ h₂ hC uB isUnit_one, ?_, ?_⟩
  · have g1 := rk_sub_dsum_le_comp h₁ h₂ hC A (b.equiv b (shiftA s (L' + 1))).toLinearMap 1
    have g3 := rk_le_card_of_basis b
      (A ∘ₗ W.subtype - W.subtype ∘ₗ (b.equiv b (shiftA s (L' + 1))).toLinearMap)
      (Finset.univ ×ˢ ({Fin.last L'} ×ˢ Finset.univ)) fun x hx => by
        have hx' : x.2.1 ≠ Fin.last L' := fun h => hx (Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨Finset.mem_singleton.2 h, Finset.mem_univ _⟩⟩)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearEquiv.coe_coe, Basis.equiv_apply]
        rw [hA x hx', sub_self]
    have := g2 A
    omega
  · have g1 := rk_sub_dsum_le_comp h₁ h₂ hC B (b.equiv b (shiftB s (L' + 1))).toLinearMap 1
    have g3 := rk_le_card_of_basis b
      (B ∘ₗ W.subtype - W.subtype ∘ₗ (b.equiv b (shiftB s (L' + 1))).toLinearMap)
      (Finset.univ ×ˢ (Finset.univ ×ˢ {Fin.last L'})) fun x hx => by
        have hx' : x.2.2 ≠ Fin.last L' := fun h => hx (Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_singleton.2 h⟩⟩)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearEquiv.coe_coe, Basis.equiv_apply]
        rw [hB x hx', sub_self]
    have := g2 B
    omega

theorem free_level [FiniteDimensional k V] (A B : Module.End k V) (L κ : ℕ) (hL : 1 ≤ L)
    (hK : ∀ c : Fin L × Fin L → k, c ≠ 0 →
      finrank k (LinearMap.ker (∑ x : Fin L × Fin L, c x • (A ^ (x.1 : ℕ) * B ^ (x.2 : ℕ)))) ≤
        κ) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ IsUnit A' ∧ IsUnit B' ∧
      L * rk (A - A') ≤ finrank k V + L * (κ + L * L + L * L * (L * rk (comm A B))) ∧
      L * rk (B - B') ≤ finrank k V + L * (κ + L * L + L * L * (L * rk (comm A B))) := by
  classical
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hUs := finrank_le_freeGens A B (L' + 1)
  obtain ⟨s, v, hv, hR⟩ := exists_gens Fintype.card_pos
    (fun x : Fin (L' + 1) × Fin (L' + 1) =>
      (A ^ (x.1 : ℕ) * B ^ (x.2 : ℕ)) ∘ₗ (freeGens A B (L' + 1)).subtype)
    (finrank k (freeGens A B (L' + 1)) - κ) fun c hc => by
      have e : (∑ x, c x • ((A ^ (x.1 : ℕ) * B ^ (x.2 : ℕ)) ∘ₗ
          (freeGens A B (L' + 1)).subtype)) =
          (∑ x, c x • (A ^ (x.1 : ℕ) * B ^ (x.2 : ℕ))) ∘ₗ (freeGens A B (L' + 1)).subtype :=
        LinearMap.ext fun w => by simp
      rw [e]
      have h1 := rk_add_finrank_ker
        ((∑ x, c x • (A ^ (x.1 : ℕ) * B ^ (x.2 : ℕ))) ∘ₗ (freeGens A B (L' + 1)).subtype)
      have h2 := finrank_ker_comp_le (freeGens A B (L' + 1)).subtype
        (∑ x, c x • (A ^ (x.1 : ℕ) * B ^ (x.2 : ℕ)))
      rw [Submodule.ker_subtype, finrank_bot, add_zero] at h2
      have h3 := hK c hc
      omega
  simp only [Fintype.card_prod, Fintype.card_fin] at hR
  replace hv : LinearIndependent k (fun x : Fin s × (Fin (L' + 1) × Fin (L' + 1)) =>
      (A ^ (x.2.1 : ℕ) * B ^ (x.2.2 : ℕ)) (v x.1 : V)) := hv
  have hWdim := finrank_span_eq_card hv
  simp only [Fintype.card_prod, Fintype.card_fin] at hWdim
  obtain ⟨A', B', hc, uA, uB, hA, hB⟩ := exists_commApprox_of_shift_basis A B L' s _ (Basis.span hv)
    (fun x hx => by
      simp only [Basis.coe_span_apply, shiftA_apply]
      rw [coe_finRotate_of_ne_last hx, pow_succ', mul_assoc]
      exact (mul_apply_eq_comp _ _ _).symm)
    (fun x hx => by
      simp only [Basis.coe_span_apply, shiftB_apply]
      have hlt : (x.2.2 : ℕ) + 1 < L' + 1 := by
        have h1 : (x.2.2 : ℕ) ≠ L' := fun h => hx (Fin.ext h)
        have h2 := x.2.2.isLt
        omega
      have hfree := freeOp_apply_of_mem (v x.1).2 x.2 hlt
      rw [coe_finRotate_of_ne_last hx]
      simp only [freeOp, LinearMap.sub_apply, mul_apply_eq_comp, sub_eq_zero] at hfree
      simpa only [mul_apply_eq_comp] using hfree)
  refine ⟨A', B', hc, uA, uB, ?_, ?_⟩
  · have hCb : finrank k V - finrank k (Submodule.span k (Set.range
        fun x : Fin s × (Fin (L' + 1) × Fin (L' + 1)) =>
          (A ^ (x.2.1 : ℕ) * B ^ (x.2.2 : ℕ)) (v x.1 : V))) ≤ κ + (L' + 1) * (L' + 1) +
        (L' + 1) * (L' + 1) * ((L' + 1) * rk (comm A B)) := by
      have := add_mul s 1 ((L' + 1) * (L' + 1))
      omega
    have m1 := Nat.mul_le_mul_left (L' + 1) hCb
    have m2 : (L' + 1) * (s * (L' + 1)) = s * ((L' + 1) * (L' + 1)) := by ring
    have m3 := Nat.mul_le_mul_left (L' + 1) hA
    rw [mul_add] at m3
    have hle := Submodule.finrank_le (Submodule.span k (Set.range
        fun x : Fin s × (Fin (L' + 1) × Fin (L' + 1)) =>
          (A ^ (x.2.1 : ℕ) * B ^ (x.2.2 : ℕ)) (v x.1 : V)))
    omega
  · have hCb : finrank k V - finrank k (Submodule.span k (Set.range
        fun x : Fin s × (Fin (L' + 1) × Fin (L' + 1)) =>
          (A ^ (x.2.1 : ℕ) * B ^ (x.2.2 : ℕ)) (v x.1 : V))) ≤ κ + (L' + 1) * (L' + 1) +
        (L' + 1) * (L' + 1) * ((L' + 1) * rk (comm A B)) := by
      have := add_mul s 1 ((L' + 1) * (L' + 1))
      omega
    have m1 := Nat.mul_le_mul_left (L' + 1) hCb
    have m2 : (L' + 1) * (s * (L' + 1)) = s * ((L' + 1) * (L' + 1)) := by ring
    have m3 := Nat.mul_le_mul_left (L' + 1) hB
    rw [mul_add] at m3
    have hle := Submodule.finrank_le (Submodule.span k (Set.range
        fun x : Fin s × (Fin (L' + 1) × Fin (L' + 1)) =>
          (A ^ (x.2.1 : ℕ) * B ^ (x.2.2 : ℕ)) (v x.1 : V)))
    omega

end Finite

namespace System

variable {σ : Setting.{u}} (S : System σ)

theorem free_blocks (η : ℝ) (hη : ∀ g : σ.PolySeq, S.kerDensity g ≤ η) (L : ℕ) (hL : 1 ≤ L)
    (ε : ℝ) (hε : 0 < ε) : S.HasCommApprox (η + 1 / L + ε) := by
  classical
  have hη0 : 0 ≤ η := by
    obtain ⟨one, -⟩ : ∃ one : σ.PolySeq, ∀ i, one.1 i = 1 :=
      ⟨⟨fun _ => 1, ⟨0, Eventually.of_forall fun _ => ⟨BoxLE.one 0, one_ne_zero⟩⟩⟩,
        fun _ => rfl⟩
    exact (S.kerDensity_mem_Icc one).1.trans (hη one)
  have hboxker : ∀ᶠ i in (σ.ω : Filter ℕ), ∀ c : Fin L × Fin L → σ.k i, c ≠ 0 →
      (finrank (σ.k i) (LinearMap.ker
        (∑ x : Fin L × Fin L, c x • (S.A i ^ (x.1 : ℕ) * S.B i ^ (x.2 : ℕ)))) : ℝ) ≤
        (η + ε / 2) * σ.n i := by
    by_contra hcon
    obtain ⟨c, hc⟩ := Setting.exists_seq_of_not_eventually
      (fun i (c : Fin L × Fin L → σ.k i) => c ≠ 0 ∧ (η + ε / 2) * σ.n i <
        finrank (σ.k i) (LinearMap.ker
          (∑ x : Fin L × Fin L, c x • (S.A i ^ (x.1 : ℕ) * S.B i ^ (x.2 : ℕ))))) (fun _ => 0)
      (fun h => hcon (by
        filter_upwards [h] with i hi c hc0
        exact not_lt.1 fun hlt => hi c ⟨hc0, hlt⟩))
    obtain ⟨g, hg⟩ : ∃ g : σ.PolySeq, ∀ i, g.1 i = boxPoly (c i) :=
      ⟨⟨fun i => boxPoly (c i), ⟨L - 1, by
        filter_upwards [hc] with i hi
        exact ⟨boxLE_boxPoly _, boxPoly_ne_zero hi.1⟩⟩⟩, fun _ => rfl⟩
    have h1 : η + ε / 2 ≤ S.kerDensity g := by
      refine Setting.le_limUnder_ratio_of_eventually
        (x := fun i => finrank (σ.k i) (LinearMap.ker (ev2 (S.A i) (S.B i) (g.1 i))))
        (fun i => S.finrank_le_n i _) ?_
      filter_upwards [hc] with i hi
      rw [hg, ev2_boxPoly]
      exact hi.2.le
    linarith [hη g]
  have hsmall := ((Setting.negl_const ((L : ℝ) * L)).add_fun
    (S.comm_negl.const_mul ((L : ℝ) * L * L) (by positivity))) (ε / 2) (by positivity)
  filter_upwards [hboxker, hsmall] with i h1 h2
  obtain ⟨A', B', hc, uA, uB, hA, hB⟩ := free_level (S.A i) (S.B i) L
    ⌊(η + ε / 2) * σ.n i⌋₊ hL (fun c hc => Nat.le_floor (h1 c hc))
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hn : (0 : ℝ) ≤ σ.n i := Nat.cast_nonneg _
  have hκ : (⌊(η + ε / 2) * σ.n i⌋₊ : ℝ) ≤ (η + ε / 2) * σ.n i :=
    Nat.floor_le (mul_nonneg (by linarith) hn)
  have hdim : (finrank (σ.k i) (S.X i) : ℝ) ≤ σ.n i := by exact_mod_cast S.dim_le i
  have key : ∀ r : ℕ, L * r ≤ finrank (σ.k i) (S.X i) + L * (⌊(η + ε / 2) * σ.n i⌋₊ + L * L +
      L * L * (L * rk (comm (S.A i) (S.B i)))) → (r : ℝ) ≤ (η + 1 / L + ε) * σ.n i := by
    intro r hr
    have hr' : (L : ℝ) * r ≤ finrank (σ.k i) (S.X i) + L * ((⌊(η + ε / 2) * σ.n i⌋₊ : ℝ) +
        L * L + L * L * (L * rk (comm (S.A i) (S.B i)))) := by exact_mod_cast hr
    have hX : (⌊(η + ε / 2) * σ.n i⌋₊ : ℝ) + L * L + L * L * (L * rk (comm (S.A i) (S.B i))) ≤
        (η + ε / 2) * σ.n i + ε / 2 * σ.n i := by
      have : (L : ℝ) * L * L * rk (comm (S.A i) (S.B i)) =
          L * L * (L * rk (comm (S.A i) (S.B i))) := by ring
      linarith
    have hY := mul_le_mul_of_nonneg_left hX hLpos.le
    have hinv : (L : ℝ) * (1 / L) = 1 := mul_one_div_cancel hLpos.ne'
    have e : (L : ℝ) * ((η + 1 / L + ε) * σ.n i) =
        L * ((η + ε / 2) * σ.n i + ε / 2 * σ.n i) + (L * (1 / L)) * σ.n i := by ring
    rw [hinv, one_mul] at e
    refine le_of_mul_le_mul_left ?_ hLpos
    rw [e]
    linarith
  exact ⟨A', B', hc, key _ hA, key _ hB, fun _ => uA, fun _ => uB⟩

end System

end

end B0038
