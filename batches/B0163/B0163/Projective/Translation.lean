module

public import B0163.Projective.Averages

@[expose] public section

namespace B0163

open Matrix Statements

variable {G : Type*} [Group G] {d : ℕ} (α : NormalisedCocycle G)

theorem rank_sub_inv_smul (e : ℂˣ) (A M : Matrix (Fin d) (Fin d) ℂ) :
    (A - ((e⁻¹ : ℂˣ) : ℂ) • M).rank = (M - (e : ℂ) • A).rank := by
  rw [← rank_smul_of_ne_zero (e : ℂ) (Units.ne_zero e), smul_sub, smul_smul, Units.mul_inv,
    one_smul, rank_sub_comm]

theorem units_smul_mul_inv (a : ℂˣ) (A B : GL (Fin d) ℂ) :
    ((a : ℂ) • ((A : Matrix (Fin d) (Fin d) ℂ) * (B⁻¹ : GL (Fin d) ℂ))) *
      (((a⁻¹ : ℂˣ) : ℂ) • ((B : Matrix (Fin d) (Fin d) ℂ) * (A⁻¹ : GL (Fin d) ℂ))) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul]
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv]

noncomputable def translatedMap (f : G → GL (Fin d) ℂ) (g x : G) : GL (Fin d) ℂ :=
  ⟨((α.α g x : ℂˣ) : ℂ) • ((f (g * x) : Matrix (Fin d) (Fin d) ℂ) * ((f x)⁻¹ : GL (Fin d) ℂ)),
    (((α.α g x)⁻¹ : ℂˣ) : ℂ) • ((f x : Matrix (Fin d) (Fin d) ℂ) * ((f (g * x))⁻¹ : GL (Fin d) ℂ)),
    units_smul_mul_inv _ _ _, by
      have := units_smul_mul_inv (α.α g x)⁻¹ (f x) (f (g * x))
      rwa [inv_inv] at this⟩

theorem translatedMap_val (f : G → GL (Fin d) ℂ) (g x : G) :
    (translatedMap α f g x : Matrix (Fin d) (Fin d) ℂ) =
      ((α.α g x : ℂˣ) : ℂ) • ((f (g * x) : Matrix (Fin d) (Fin d) ℂ) *
        ((f x)⁻¹ : GL (Fin d) ℂ)) :=
  rfl

theorem translatedMap_one (f : G → GL (Fin d) ℂ) (x : G) : translatedMap α f 1 x = 1 := by
  apply Units.ext
  rw [translatedMap_val, α.one_left, one_mul, Units.val_one, one_smul, Units.mul_inv,
    Units.val_one]

noncomputable def defect (f : G → GL (Fin d) ℂ) (g l : G) : ℕ :=
  ((f g : Matrix (Fin d) (Fin d) ℂ) * f l -
    ((α.α g l : ℂˣ) : ℂ) • (f (g * l) : Matrix (Fin d) (Fin d) ℂ)).rank

theorem rank_sub_translatedMap (f : G → GL (Fin d) ℂ) (g x : G) :
    ((f g : Matrix (Fin d) (Fin d) ℂ) - translatedMap α f g x).rank = defect α f g x := by
  rw [← rank_mul_units _ (f x), defect, translatedMap_val, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem rank_translatedMap_sub_le (f : G → GL (Fin d) ℂ) (g x y : G) :
    ((translatedMap α f g (x * y) : Matrix (Fin d) (Fin d) ℂ) - translatedMap α f g x).rank ≤
      defect α f (g * x) y + defect α f x y := by
  set A : Matrix (Fin d) (Fin d) ℂ := (f (g * x * y) : Matrix (Fin d) (Fin d) ℂ) with hA
  set B : Matrix (Fin d) (Fin d) ℂ := (f (g * x) : Matrix (Fin d) (Fin d) ℂ) with hB
  set C : Matrix (Fin d) (Fin d) ℂ := (f x : Matrix (Fin d) (Fin d) ℂ) with hC
  set E : Matrix (Fin d) (Fin d) ℂ := (f y : Matrix (Fin d) (Fin d) ℂ) with hE
  set F : Matrix (Fin d) (Fin d) ℂ := (f (x * y) : Matrix (Fin d) (Fin d) ℂ) with hF
  have hcoc := α.cocycle g x y
  set a := α.α g (x * y)
  set b := α.α g x
  set c := α.α x y
  set e := α.α (g * x) y
  have hab : (a : ℂ) * ((e⁻¹ : ℂˣ) : ℂ) = (b : ℂ) * ((c⁻¹ : ℂˣ) : ℂ) := by
    have h1 : (b : ℂ) * e = c * a := by exact_mod_cast hcoc
    have he : (e : ℂ) ≠ 0 := Units.ne_zero e
    have hc : (c : ℂ) ≠ 0 := Units.ne_zero c
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination -h1
  have hmain : ((translatedMap α f g (x * y) : Matrix (Fin d) (Fin d) ℂ) -
      translatedMap α f g x) * F =
      (a : ℂ) • (A - ((e⁻¹ : ℂˣ) : ℂ) • (B * E)) -
        ((b : ℂ) • (B * ((f x)⁻¹ : GL (Fin d) ℂ))) * (F - ((c⁻¹ : ℂˣ) : ℂ) • (C * E)) := by
    rw [translatedMap_val, translatedMap_val, ← mul_assoc g x y]
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc, hF, hC, Units.inv_mul, Units.inv_mul_cancel_left,
      Matrix.mul_one]
    rw [hab]
    rw [mul_comm ((c⁻¹ : ℂˣ) : ℂ) (b : ℂ)]
    abel
  rw [← rank_mul_units _ (f (x * y))]
  change (((translatedMap α f g (x * y) : Matrix (Fin d) (Fin d) ℂ) -
      translatedMap α f g x) * F).rank ≤ _
  rw [hmain]
  refine (rank_sub_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [rank_smul_of_ne_zero _ (Units.ne_zero _), rank_sub_inv_smul, defect, ← hA]
  · refine (Matrix.rank_mul_le_right _ _).trans ?_
    rw [rank_sub_inv_smul, defect]

theorem translatedMap_mul_translatedMap (f : G → GL (Fin d) ℂ) (g l x : G) :
    (translatedMap α f g (l * x) : Matrix (Fin d) (Fin d) ℂ) * translatedMap α f l x =
      ((α.α g l : ℂˣ) : ℂ) • (translatedMap α f (g * l) x : Matrix (Fin d) (Fin d) ℂ) := by
  have hcoc := α.cocycle g l x
  have h1 : ((α.α g (l * x) : ℂˣ) : ℂ) * ((α.α l x : ℂˣ) : ℂ) =
      ((α.α g l : ℂˣ) : ℂ) * ((α.α (g * l) x : ℂˣ) : ℂ) := by
    have := congrArg (fun u : ℂˣ => (u : ℂ)) hcoc
    simp only [Units.val_mul] at this
    rw [this, mul_comm]
  rw [translatedMap_val, translatedMap_val, translatedMap_val, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_comm ((α.α g (l * x) : ℂˣ) : ℂ), h1.symm.trans (mul_comm _ _),
    ← mul_assoc g l x]
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem exists_translated_map [Fintype G] (f : G → GL (Fin d) ℂ) :
    ∃ f' : G → GL (Fin d) ℂ, f' 1 = 1 ∧
      Fintype.card G * ∑ g, ((f g : Matrix (Fin d) (Fin d) ℂ) - f' g).rank ≤
        3 * ∑ g, ∑ l, defect α f g l ∧
      ∀ g l, Fintype.card G ^ 2 * defect α f' g l ≤ 6 * ∑ g, ∑ l, defect α f g l := by
  set S := ∑ g, ∑ l, defect α f g l with hS
  set D := translatedMap α f with hD
  set q := Fintype.card G with hq
  have hq0 : 0 < q := Fintype.card_pos
  have hx0 : ∀ g, ∃ x, q * ∑ z, ((D g z : Matrix (Fin d) (Fin d) ℂ) - D g x).rank ≤
      ∑ x', ∑ z, ((D g z : Matrix (Fin d) (Fin d) ℂ) - D g x').rank :=
    fun g => exists_card_mul_le_sum (fun x => ∑ z, ((D g z : Matrix (Fin d) (Fin d) ℂ) -
      D g x).rank)
  choose x0 hx0 using hx0
  set f' : G → GL (Fin d) ℂ := fun g => D g (x0 g) with hf'
  set ρ : G → G → ℕ := fun g z => ((D g z : Matrix (Fin d) (Fin d) ℂ) - f' g).rank with hρ
  have hB1 : ∀ g, ∑ x, ∑ z, ((D g z : Matrix (Fin d) (Fin d) ℂ) - D g x).rank ≤ 2 * S := by
    intro g
    have e1 : ∀ x, ∑ z, ((D g z : Matrix (Fin d) (Fin d) ℂ) - D g x).rank =
        ∑ y, ((D g (x * y) : Matrix (Fin d) (Fin d) ℂ) - D g x).rank := fun x =>
      (sum_mul_left_eq (fun z => ((D g z : Matrix (Fin d) (Fin d) ℂ) - D g x).rank) x).symm
    simp only [e1]
    calc ∑ x, ∑ y, ((D g (x * y) : Matrix (Fin d) (Fin d) ℂ) - D g x).rank
        ≤ ∑ x, ∑ y, (defect α f (g * x) y + defect α f x y) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            rank_translatedMap_sub_le α f g x y
      _ = ∑ x, ∑ y, defect α f (g * x) y + S := by
          simp only [Finset.sum_add_distrib, hS]
      _ = S + S := by
          rw [sum_mul_left_eq (fun x => ∑ y, defect α f x y) g]
      _ = 2 * S := by ring
  have hB2 : ∀ g, q * ∑ z, ρ g z ≤ 2 * S := fun g => (hx0 g).trans (hB1 g)
  refine ⟨f', translatedMap_one α f _, ?_, ?_⟩
  · have hB3 : ∀ g, q * ((f g : Matrix (Fin d) (Fin d) ℂ) - f' g).rank ≤
        ∑ x, defect α f g x + ∑ x, ρ g x := by
      intro g
      rw [← Finset.sum_add_distrib]
      refine card_mul_le_of_forall_le fun x => ?_
      refine (rank_sub_le_sub_add_sub _ (D g x : Matrix (Fin d) (Fin d) ℂ) _).trans ?_
      rw [rank_sub_translatedMap]
    have h1 : q * (q * ∑ g, ((f g : Matrix (Fin d) (Fin d) ℂ) - f' g).rank) ≤ q * (3 * S) := by
      calc q * (q * ∑ g, ((f g : Matrix (Fin d) (Fin d) ℂ) - f' g).rank)
          = ∑ g, q * (q * ((f g : Matrix (Fin d) (Fin d) ℂ) - f' g).rank) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ g, (q * ∑ x, defect α f g x + q * ∑ x, ρ g x) :=
            Finset.sum_le_sum fun g _ => by
              rw [← Nat.mul_add]
              exact Nat.mul_le_mul_left _ (hB3 g)
        _ ≤ ∑ g, (q * ∑ x, defect α f g x + 2 * S) :=
            Finset.sum_le_sum fun g _ => Nat.add_le_add_left (hB2 g) _
        _ = q * S + q * (2 * S) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              smul_eq_mul, hS]
        _ = q * (3 * S) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hq0
  · intro g l
    have hpt : ∀ x, defect α f' g l ≤ ρ g (l * x) + ρ l x + ρ (g * l) x := by
      intro x
      set a : ℂ := ((α.α g l : ℂˣ) : ℂ)
      have hDD := translatedMap_mul_translatedMap α f g l x
      have e : (f' g : Matrix (Fin d) (Fin d) ℂ) * f' l -
          a • (f' (g * l) : Matrix (Fin d) (Fin d) ℂ) =
          ((f' g : Matrix (Fin d) (Fin d) ℂ) - D g (l * x)) * f' l +
            (D g (l * x) : Matrix (Fin d) (Fin d) ℂ) * ((f' l : Matrix (Fin d) (Fin d) ℂ) - D l x) +
              a • ((D (g * l) x : Matrix (Fin d) (Fin d) ℂ) - f' (g * l)) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, smul_sub, hD, hDD]
        abel
      unfold defect
      change ((f' g : Matrix (Fin d) (Fin d) ℂ) * f' l -
        a • (f' (g * l) : Matrix (Fin d) (Fin d) ℂ)).rank ≤ _
      rw [e]
      refine (rank_add_le _ _).trans (Nat.add_le_add ((rank_add_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_)
      · rw [rank_mul_units, rank_sub_comm]
      · rw [rank_units_mul, rank_sub_comm]
      · rw [rank_smul_of_ne_zero _ (Units.ne_zero _)]
    have h1 : q * defect α f' g l ≤ ∑ x, ρ g x + ∑ x, ρ l x + ∑ x, ρ (g * l) x := by
      rw [← sum_mul_left_eq (fun x => ρ g x) l, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact card_mul_le_of_forall_le hpt
    have h2 := hB2 g
    have h3 := hB2 l
    have h4 := hB2 (g * l)
    calc q ^ 2 * defect α f' g l = q * (q * defect α f' g l) := by ring
      _ ≤ q * (∑ x, ρ g x + ∑ x, ρ l x + ∑ x, ρ (g * l) x) := Nat.mul_le_mul_left _ h1
      _ ≤ 6 * S := by rw [Nat.mul_add, Nat.mul_add]; omega

end B0163
