module

public import B0139.Minors.Monomial
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0139

open Finset

namespace MonomialMatrix

variable {n : ℕ} {K : Type*} [Field K] {Q : Type*} [AddCommGroup Q]

def toPerm (φ : Kˣ → Q) (d : MonomialMatrix n K) : Equiv.Perm (Q × Fin n) where
  toFun p := (φ (d.weight p.2) + p.1, d.perm p.2)
  invFun p := (p.1 - φ (d.weight (d.perm⁻¹ p.2)), d.perm⁻¹ p.2)
  left_inv p := by
    obtain ⟨x, j⟩ := p
    refine Prod.ext ?_ ?_
    · show φ (d.weight j) + x - φ (d.weight (d.perm⁻¹ (d.perm j))) = x
      rw [MonomialMatrix.perm_inv_apply_self, add_sub_cancel_left]
    · exact MonomialMatrix.perm_inv_apply_self _ _
  right_inv p := by
    obtain ⟨y, i⟩ := p
    refine Prod.ext ?_ ?_
    · show φ (d.weight (d.perm⁻¹ i)) + (y - φ (d.weight (d.perm⁻¹ i))) = y
      rw [add_sub_cancel]
    · exact MonomialMatrix.perm_apply_inv_self _ _

theorem toPerm_apply (φ : Kˣ → Q) (d : MonomialMatrix n K) (x : Q) (j : Fin n) :
    toPerm φ d (x, j) = (φ (d.weight j) + x, d.perm j) := rfl

theorem toPerm_mul (φ : Kˣ → Q) (d d' : MonomialMatrix n K)
    (hφ : ∀ j, φ (d.weight (d'.perm j) * d'.weight j) =
      φ (d.weight (d'.perm j)) + φ (d'.weight j)) :
    toPerm φ (d * d') = toPerm φ d * toPerm φ d' := by
  refine Equiv.ext fun p => ?_
  obtain ⟨x, j⟩ := p
  rw [Equiv.Perm.mul_apply, toPerm_apply, toPerm_apply, toPerm_apply, mul_weight, hφ, add_assoc]
  rfl

theorem toPerm_one (φ : Kˣ → Q) (hφ : φ 1 = 0) : toPerm φ (1 : MonomialMatrix n K) = 1 := by
  refine Equiv.ext fun p => ?_
  obtain ⟨x, j⟩ := p
  rw [toPerm_apply, one_weight, hφ, zero_add, one_perm]
  rfl

theorem card_toPerm_ne_le [DecidableEq K] [Fintype Q] [DecidableEq Q] (φ : Kˣ → Q)
    (d d' : MonomialMatrix n K) :
    (univ.filter fun p => toPerm φ d p ≠ toPerm φ d' p).card ≤
      Fintype.card Q *
        (univ.filter fun j => d.perm j ≠ d'.perm j ∨ d.weight j ≠ d'.weight j).card := by
  classical
  calc (univ.filter fun p => toPerm φ d p ≠ toPerm φ d' p).card ≤
        (univ ×ˢ univ.filter fun j => d.perm j ≠ d'.perm j ∨ d.weight j ≠ d'.weight j).card := by
        refine card_le_card fun p hp => ?_
        obtain ⟨x, j⟩ := p
        rw [mem_filter] at hp
        simp only [mem_product, mem_filter, mem_univ, true_and]
        by_contra hc
        push Not at hc
        apply hp.2
        rw [toPerm_apply, toPerm_apply, hc.1, hc.2]
    _ = _ := by rw [card_product, card_univ]

theorem card_toPerm_fixed_le [DecidableEq K] [Fintype Q] [DecidableEq Q] (φ : Kˣ → Q)
    (d : MonomialMatrix n K)
    (hsep : ∀ j, d.perm j = j → d.weight j ≠ 1 → φ (d.weight j) ≠ 0) :
    (univ.filter fun p => toPerm φ d p = p).card ≤
      Fintype.card Q * (univ.filter fun j => d.perm j = j ∧ d.weight j = 1).card := by
  classical
  calc (univ.filter fun p => toPerm φ d p = p).card ≤
        (univ ×ˢ univ.filter fun j => d.perm j = j ∧ d.weight j = 1).card := by
        refine card_le_card fun p hp => ?_
        obtain ⟨x, j⟩ := p
        rw [mem_filter, toPerm_apply, Prod.mk.injEq] at hp
        simp only [mem_product, mem_filter, mem_univ, true_and]
        refine ⟨hp.2.2, ?_⟩
        by_contra hc
        exact hsep j hp.2.2 hc (by simpa using hp.2.1)
    _ = _ := by rw [card_product, card_univ]

end MonomialMatrix

section Amplification

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem card_pi_coord_mem (r : ℕ) (i : Fin r) (B : Finset Ω) :
    (univ.filter fun x : Fin r → Ω => x i ∈ B).card = B.card * Fintype.card Ω ^ (r - 1) := by
  classical
  have h : (univ.filter fun x : Fin r → Ω => x i ∈ B) =
      Fintype.piFinset fun l => if l = i then B else univ := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · intro hx l
      by_cases hl : l = i
      · rw [ite_eq_left hl, hl]
        exact hx.2
      · rw [ite_eq_right hl]
        exact mem_univ _
    · intro hx
      refine ⟨mem_univ _, ?_⟩
      have := hx i
      rwa [ite_eq_left rfl] at this
  rw [h, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ => (univ : Finset Ω).card)
    (fun l hl => by rw [ite_eq_right (ne_of_mem_erase hl)]), prod_const,
    card_erase_of_mem (mem_univ i)]
  simp only [card_univ, Fintype.card_fin]

theorem card_pi_ne_le (r : ℕ) (p q : Equiv.Perm Ω) (δ : ℝ)
    (h : ((univ.filter fun y => p y ≠ q y).card : ℝ) ≤ δ * Fintype.card Ω) :
    ((univ.filter fun x : Fin r → Ω =>
      Equiv.piCongrRight (fun _ => p) x ≠ Equiv.piCongrRight (fun _ => q) x).card : ℝ) ≤
      r * δ * (Fintype.card Ω : ℝ) ^ r := by
  classical
  set B := univ.filter fun y => p y ≠ q y
  have hsub : (univ.filter fun x : Fin r → Ω =>
      Equiv.piCongrRight (fun _ => p) x ≠ Equiv.piCongrRight (fun _ => q) x) ⊆
      univ.biUnion fun i => univ.filter fun x : Fin r → Ω => x i ∈ B := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_biUnion]
    by_contra hc
    push Not at hc
    apply hx.2
    funext i
    have := hc i (mem_univ i)
    rw [mem_filter] at this
    by_contra hne
    exact this ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have h0 : (univ.filter fun x : Fin 0 → Ω =>
        Equiv.piCongrRight (fun _ => p) x ≠ Equiv.piCongrRight (fun _ => q) x) = ∅ := by
      refine filter_eq_empty_iff.mpr fun x _ => ?_
      push Not
      funext i
      exact i.elim0
    rw [h0, card_empty]
    simp
  · have h2 : ∑ i : Fin r, (univ.filter fun x : Fin r → Ω => x i ∈ B).card =
        r * (B.card * Fintype.card Ω ^ (r - 1)) := by
      rw [Finset.sum_congr rfl (fun i _ => card_pi_coord_mem r i B), sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [h2] at h1
    have h3 : ((r * (B.card * Fintype.card Ω ^ (r - 1)) : ℕ) : ℝ) ≤
        r * δ * (Fintype.card Ω : ℝ) ^ r := by
      push_cast
      have hpow : (Fintype.card Ω : ℝ) ^ r =
          (Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ) ^ (r - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpow]
      have hnn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) ^ (r - 1) := by positivity
      have h4 := mul_le_mul_of_nonneg_right h hnn
      calc (r : ℝ) * ((B.card : ℝ) * (Fintype.card Ω : ℝ) ^ (r - 1)) ≤
          r * (δ * Fintype.card Ω * (Fintype.card Ω : ℝ) ^ (r - 1)) :=
            mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg r)
        _ = r * δ * ((Fintype.card Ω : ℝ) * (Fintype.card Ω : ℝ) ^ (r - 1)) := by ring
    exact (Nat.cast_le.mpr h1).trans h3

theorem card_pi_fixed_le (r : ℕ) (p : Equiv.Perm Ω) (γ : ℝ)
    (h : ((univ.filter fun y => p y = y).card : ℝ) ≤ γ * Fintype.card Ω) :
    ((univ.filter fun x : Fin r → Ω => Equiv.piCongrRight (fun _ => p) x = x).card : ℝ) ≤
      γ ^ r * (Fintype.card Ω : ℝ) ^ r := by
  classical
  set B := univ.filter fun y => p y = y
  have hc : (univ.filter fun x : Fin r → Ω => Equiv.piCongrRight (fun _ => p) x = x) =
      Fintype.piFinset fun _ => B := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · intro hx l
      rw [mem_filter]
      exact ⟨mem_univ _, congrFun hx.2 l⟩
    · intro hx
      refine ⟨mem_univ _, funext fun l => ?_⟩
      exact (mem_filter.mp (hx l)).2
  rw [hc, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h r

theorem card_filter_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (P : Y → Prop)
    [DecidablePred P] : (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  refine Finset.card_bij' (fun x _ => e x) (fun y _ => e.symm y) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, hx.2⟩
  · intro y hy
    rw [mem_filter] at hy ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hy.2
  · intro x _
    exact e.symm_apply_apply x
  · intro y _
    exact e.apply_symm_apply y

end Amplification

end B0139
