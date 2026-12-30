module

public import B0192.SkewLaurent.Transport
public import B0192.Sylvester.FullSubmatrix
public import B0192.Sylvester.RowPartition

@[expose] public section

namespace B0192.SkewLaurentSeries

open Matrix

variable {D : Type*} [DivisionRing D] {σ : RingAut D} {x y : SkewLaurentSeries D σ}
  {a b : D}

def HasConstantTerm (x : SkewLaurentSeries D σ) (a : D) : Prop :=
  (∀ i < 0, x.coeff i = 0) ∧ x.coeff 0 = a

theorem HasConstantTerm.add (h : x.HasConstantTerm a) (k : y.HasConstantTerm b) :
    (x + y).HasConstantTerm (a + b) :=
  ⟨fun i hi => by rw [coeff_add, h.1 i hi, k.1 i hi, add_zero],
    by rw [coeff_add, h.2, k.2]⟩

theorem HasConstantTerm.one : (1 : SkewLaurentSeries D σ).HasConstantTerm 1 :=
  ⟨fun i hi => by rw [coeff_one, ite_eq_right hi.ne], by rw [coeff_one, ite_eq_left rfl]⟩

theorem HasConstantTerm.constant (a : D) : (C σ a).HasConstantTerm a :=
  ⟨fun i hi => by rw [C_apply, coeff_single, ite_eq_right hi.ne],
    by rw [C_apply, coeff_single, ite_eq_left rfl]⟩

theorem HasConstantTerm.coeff_mul (h : x.HasConstantTerm a) (n : ℤ)
    (hy : ∀ i < n, y.coeff i = 0) : (x * y).coeff n = a * y.coeff n := by
  have he := coeff_mul_eq_sum_range x y h.1 hy 0
  simpa [h.2] using he

theorem HasConstantTerm.mul (h : x.HasConstantTerm a) (k : y.HasConstantTerm b) :
    (x * y).HasConstantTerm (a * b) :=
  ⟨fun _ hi => coeff_mul_eq_zero_of_lt x y h.1 k.1 (by simpa using hi),
    by rw [h.coeff_mul 0 k.1, k.2]⟩

theorem HasConstantTerm.inv (h : x.HasConstantTerm a) (ha : a ≠ 0) :
    x⁻¹.HasConstantTerm a⁻¹ := by
  have hx : x ≠ 0 := fun he => ha (by rw [← h.2, he, coeff_zero])
  obtain ⟨n, hn, hl⟩ := exists_order (inv_ne_zero hx)
  have he := h.coeff_mul n hl
  rw [mul_inv_cancel₀ hx, coeff_one] at he
  have hn' : n = 0 := by
    by_contra ht
    rw [ite_eq_right ht] at he
    exact mul_ne_zero ha hn he.symm
  subst n
  rw [ite_eq_left rfl] at he
  exact ⟨hl, by rw [← inv_mul_cancel_left₀ ha (x⁻¹.coeff 0), ← he, mul_one]⟩

theorem HasConstantTerm.pow (h : x.HasConstantTerm a) (n : ℕ) :
    (x ^ n).HasConstantTerm (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem HasConstantTerm.zpow (h : x.HasConstantTerm a) (ha : a ≠ 0) (n : ℤ) :
    (x ^ n).HasConstantTerm (a ^ n) := by
  cases n with
  | ofNat m => simpa using h.pow m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]
    exact (h.pow _).inv (pow_ne_zero _ ha)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem isUnit_of_constantTerm [DecidableEq ι] {A : Matrix ι ι (SkewLaurentSeries D σ)}
    {B : Matrix ι ι D} (h : ∀ i j, (A i j).HasConstantTerm (B i j)) (hb : IsUnit B) :
    IsUnit A := by
  classical
  rw [isUnit_iff_mulVec_injective] at hb ⊢
  intro v hv
  by_contra hn
  have hex : ∃ n : ℤ, ∃ i, (v i).coeff n ≠ 0 := by
    by_contra! h'
    exact hn (funext fun i => (eq_zero_iff_coeff _).mpr fun n => h' n i)
  choose b hbound using fun i => exists_coeff_eq_zero_of_lt (v i)
  obtain ⟨m, hm⟩ := (Set.finite_range b).bddBelow
  obtain ⟨n, ⟨j, hj⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun n => ∃ i, (v i).coeff n ≠ 0)
    ⟨m, by
      rintro n ⟨i, hi⟩
      exact le_trans (hm (Set.mem_range_self i)) (le_of_not_gt fun h' => hi (hbound i n h'))⟩ hex
  have hz : B *ᵥ (fun i => (v i).coeff n) = 0 := by
    funext i
    have hc : (∑ k, A i k * v k).coeff n = 0 := by
      rw [show ∑ k, A i k * v k = 0 from congrFun hv i, coeff_zero]
    rw [coeff_sum] at hc
    refine (Finset.sum_congr rfl fun k _ => ?_).trans hc
    exact ((h i k).coeff_mul n (fun r hr =>
      not_not.mp fun h' => hr.not_ge (hmin r ⟨k, h'⟩))).symm
  exact hj (congrFun (hb _ hz) j)

theorem columnRank_le_of_constantTerm {A : Matrix ι κ (SkewLaurentSeries D σ)}
    {B : Matrix ι κ D} (h : ∀ i j, (A i j).HasConstantTerm (B i j)) :
    columnRank B ≤ columnRank A := by
  obtain ⟨r, c, he⟩ := (isSylvesterDomain_divisionRing D).exists_full_submatrix B
  have hb : IsUnit (B.submatrix r c) := by
    rw [isUnit_iff_columnRank_eq, columnRank_eq_innerRank, he, Fintype.card_fin]
  have ha := isUnit_of_constantTerm (A := A.submatrix r c) (fun i j => h (r i) (c j)) hb
  have hh := columnRank_submatrix_le A r c
  rwa [columnRank_of_isUnit ha, Fintype.card_fin, ← columnRank_eq_innerRank] at hh

end B0192.SkewLaurentSeries
