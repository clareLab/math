module

public import B0192.SkewLaurent.DivisionRing
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace B0192

noncomputable section

universe u

namespace SkewLaurentSeries

variable {S : Type*} [Semiring S] {σ : RingAut S}

theorem bddBelow_support_single (e : S) (n : ℤ) :
    BddBelow (Function.support fun m : ℤ => if m = n then e else 0) :=
  ⟨n, fun _ hm => le_of_not_gt fun h => hm (ite_eq_right h.ne)⟩

def single (e : S) (n : ℤ) : SkewLaurentSeries S σ :=
  mk (fun m => if m = n then e else 0) (bddBelow_support_single e n)

theorem coeff_single (e : S) (n m : ℤ) :
    (single e n : SkewLaurentSeries S σ).coeff m = if m = n then e else 0 :=
  coeff_mk _ _ m

theorem single_zero_left (n : ℤ) : (single 0 n : SkewLaurentSeries S σ) = 0 :=
  ext fun m => by rw [coeff_single, coeff_zero, ite_self]

theorem single_add (e e' : S) (n : ℤ) :
    (single (e + e') n : SkewLaurentSeries S σ) = single e n + single e' n :=
  ext fun m => by
    rw [coeff_add, coeff_single, coeff_single, coeff_single]
    by_cases h : m = n
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

theorem single_zero_one : (single 1 0 : SkewLaurentSeries S σ) = 1 :=
  ext fun m => by rw [coeff_single, coeff_one]

theorem coeff_single_mul (e : S) (i : ℤ) (f : SkewLaurentSeries S σ) (d : ℤ) :
    (single e i * f).coeff d = e * (σ ^ i) (f.coeff (d - i)) := by
  classical
  rw [coeff_mul]
  have hz : ∀ p : ℤ × ℤ, p.1 ≠ i →
      (single e i : SkewLaurentSeries S σ).coeff p.1 * (σ ^ p.1) (f.coeff p.2) = 0 :=
    fun p hp => by rw [coeff_single, ite_eq_right hp, zero_mul]
  by_cases hmem : (i, d - i) ∈ Finset.antidiagonal
      (single e i : SkewLaurentSeries S σ).toHahnSeries.isPWO_support
      f.toHahnSeries.isPWO_support d
  · rw [Finset.sum_eq_single_of_mem _ hmem fun p hp hne => hz p fun h => hne (Prod.ext h (by
      have h3 := (Finset.mem_antidiagonal.1 hp).2.2
      change p.2 = d - i
      omega))]
    rw [coeff_single, ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun p hp => hz p fun h => hmem (by
      have h3 := (Finset.mem_antidiagonal.1 hp).2.2
      have h4 : p = (i, d - i) := Prod.ext h (by change p.2 = d - i; omega)
      exact h4 ▸ hp)]
    by_cases he : e = 0
    · rw [he, zero_mul]
    · by_cases hf : f.coeff (d - i) = 0
      · rw [hf, map_zero, mul_zero]
      · refine absurd (Finset.mem_antidiagonal.2 ⟨?_, ?_, by show i + (d - i) = d; omega⟩) hmem
        · intro h0
          apply he
          have h0' : (single e i : SkewLaurentSeries S σ).toHahnSeries.coeff i = 0 := h0
          have h1 : (single e i : SkewLaurentSeries S σ).coeff i = 0 := by
            rw [coeff, h0']
            rfl
          rwa [coeff_single, ite_eq_left rfl] at h1
        · intro h0
          apply hf
          have h0' : f.toHahnSeries.coeff (d - i) = 0 := h0
          rw [coeff, h0']
          rfl

theorem single_mul_single (e e' : S) (a b : ℤ) :
    (single e a * single e' b : SkewLaurentSeries S σ) = single (e * (σ ^ a) e') (a + b) :=
  ext fun d => by
    rw [coeff_single_mul, coeff_single, coeff_single]
    by_cases h : d = a + b
    · rw [h, show a + b - a = b by omega, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right (show d - a ≠ b by omega), map_zero,
        mul_zero]

def coeffAddMonoidHom (n : ℤ) : SkewLaurentSeries S σ →+ S where
  toFun f := f.coeff n
  map_zero' := coeff_zero n
  map_add' f g := coeff_add f g n

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewLaurentSeries S σ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (coeffAddMonoidHom n) f s

variable (σ) in
def C : S →+* SkewLaurentSeries S σ where
  toFun e := single e 0
  map_one' := single_zero_one
  map_mul' e e' := by
    rw [single_mul_single, zpow_zero, add_zero]
    rfl
  map_zero' := single_zero_left 0
  map_add' e e' := single_add e e' 0

theorem C_apply (e : S) : C σ e = single e 0 :=
  rfl

variable (σ) in
def zpowHom : Multiplicative ℤ →* SkewLaurentSeries S σ where
  toFun n := single 1 n.toAdd
  map_one' := single_zero_one
  map_mul' m n := by
    change single 1 (m.toAdd + n.toAdd) = single 1 m.toAdd * single 1 n.toAdd
    rw [single_mul_single, map_one, mul_one]

theorem zpowHom_apply (n : ℤ) : zpowHom σ (.ofAdd n) = single 1 n :=
  rfl

theorem C_mul_zpowHom (e : S) (n : ℤ) :
    C σ ((σ ^ n) e) * zpowHom σ (.ofAdd n) = zpowHom σ (.ofAdd n) * C σ e := by
  rw [C_apply, C_apply, zpowHom_apply, single_mul_single, single_mul_single, map_one, mul_one,
    one_mul, zero_add, add_zero]

end SkewLaurentSeries

@[instance_reducible]
def zpowMulSemiringAction {E : Type*} [Ring E] (σ : RingAut E) :
    MulSemiringAction (Multiplicative ℤ) E where
  smul n x := (σ ^ n.toAdd) x
  one_smul x := by
    change (σ ^ (0 : ℤ)) x = x
    rw [zpow_zero]
    rfl
  mul_smul m n x := by
    change (σ ^ (m.toAdd + n.toAdd)) x = (σ ^ m.toAdd) ((σ ^ n.toAdd) x)
    rw [zpow_add]
    rfl
  smul_zero n := map_zero (σ ^ n.toAdd)
  smul_add n x y := map_add (σ ^ n.toAdd) x y
  smul_one n := map_one (σ ^ n.toAdd)
  smul_mul n x y := map_mul (σ ^ n.toAdd) x y

def SkewLaurentPolynomial (E : Type u) [Ring E] (_σ : RingAut E) : Type u :=
  SkewMonoidAlgebra E (Multiplicative ℤ)

namespace SkewLaurentPolynomial

section Ring

variable {E : Type*} [Ring E] {σ : RingAut E}

instance : Ring (SkewLaurentPolynomial E σ) :=
  letI := zpowMulSemiringAction σ
  inferInstanceAs (Ring (SkewMonoidAlgebra E (Multiplicative ℤ)))

def single (e : E) (n : ℤ) : SkewLaurentPolynomial E σ :=
  SkewMonoidAlgebra.single (Multiplicative.ofAdd n) e

def coeff (p : SkewLaurentPolynomial E σ) (n : ℤ) : E :=
  SkewMonoidAlgebra.coeff p (Multiplicative.ofAdd n)

theorem ext {p q : SkewLaurentPolynomial E σ} (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  SkewMonoidAlgebra.ext fun g => h g.toAdd

theorem coeff_zero (n : ℤ) : (0 : SkewLaurentPolynomial E σ).coeff n = 0 :=
  rfl

theorem coeff_add (p q : SkewLaurentPolynomial E σ) (n : ℤ) :
    (p + q).coeff n = p.coeff n + q.coeff n :=
  (congrArg (fun f : Multiplicative ℤ →₀ E => f (.ofAdd n))
    (SkewMonoidAlgebra.coeff_add p q)).trans (Finsupp.add_apply _ _ _)

theorem coeff_single (e : E) (n m : ℤ) :
    (single e n : SkewLaurentPolynomial E σ).coeff m = if m = n then e else 0 := by
  classical
  change Finsupp.single (Multiplicative.ofAdd n) e (Multiplicative.ofAdd m) = _
  rw [Finsupp.single_apply]
  by_cases h : m = n
  · rw [h, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right fun h' => h (Multiplicative.ofAdd.injective h').symm, ite_eq_right h]

def coeffAddMonoidHom (n : ℤ) : SkewLaurentPolynomial E σ →+ E where
  toFun p := p.coeff n
  map_zero' := coeff_zero n
  map_add' p q := coeff_add p q n

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewLaurentPolynomial E σ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (coeffAddMonoidHom n) f s

@[elab_as_elim]
theorem induction {P : SkewLaurentPolynomial E σ → Prop} (p : SkewLaurentPolynomial E σ)
    (h0 : P 0) (hs : ∀ e n, P (single e n)) (ha : ∀ f g, P f → P g → P (f + g)) : P p :=
  SkewMonoidAlgebra.induction_on (p := P) p h0 (fun g e => hs e g.toAdd) ha

theorem exists_bounds (p : SkewLaurentPolynomial E σ) :
    ∃ L H : ℤ, ∀ n, p.coeff n ≠ 0 → L ≤ n ∧ n ≤ H := by
  obtain ⟨L, hL⟩ := ((SkewMonoidAlgebra.support p).image Multiplicative.toAdd).bddBelow
  obtain ⟨H, hH⟩ := ((SkewMonoidAlgebra.support p).image Multiplicative.toAdd).bddAbove
  refine ⟨L, H, fun n hn => ?_⟩
  have hmem : n ∈ (SkewMonoidAlgebra.support p).image Multiplicative.toAdd :=
    Finset.mem_image.2 ⟨Multiplicative.ofAdd n, SkewMonoidAlgebra.mem_support_iff.2 hn, rfl⟩
  exact ⟨hL hmem, hH hmem⟩

variable {R : Type*} [Semiring R]

def lift (φ : E →+* R) (g : Multiplicative ℤ →* R)
    (h : ∀ (x : E) (n : ℤ), φ ((σ ^ n) x) * g (.ofAdd n) = g (.ofAdd n) * φ x) :
    SkewLaurentPolynomial E σ →+* R :=
  letI := zpowMulSemiringAction σ
  SkewMonoidAlgebra.liftNCRingHom φ g fun {x y} => h x y.toAdd

theorem lift_single (φ : E →+* R) (g : Multiplicative ℤ →* R)
    (h : ∀ (x : E) (n : ℤ), φ ((σ ^ n) x) * g (.ofAdd n) = g (.ofAdd n) * φ x) (e : E) (n : ℤ) :
    lift φ g h (single e n) = φ e * g (.ofAdd n) :=
  letI := zpowMulSemiringAction σ
  SkewMonoidAlgebra.liftNC_single (φ : E →+ R) g (.ofAdd n) e

def toSeries : SkewLaurentPolynomial E σ →+* SkewLaurentSeries E σ :=
  lift (SkewLaurentSeries.C σ) (SkewLaurentSeries.zpowHom σ) SkewLaurentSeries.C_mul_zpowHom

theorem toSeries_single (e : E) (n : ℤ) :
    toSeries (single e n : SkewLaurentPolynomial E σ) = SkewLaurentSeries.single e n := by
  rw [toSeries, lift_single, SkewLaurentSeries.C_apply, SkewLaurentSeries.zpowHom_apply,
    SkewLaurentSeries.single_mul_single, map_one, mul_one, zero_add]

theorem coeff_toSeries (p : SkewLaurentPolynomial E σ) (n : ℤ) :
    (toSeries p).coeff n = p.coeff n := by
  refine induction p ?_ ?_ ?_
  · rw [map_zero, SkewLaurentSeries.coeff_zero, coeff_zero]
  · intro e m
    rw [toSeries_single, SkewLaurentSeries.coeff_single, coeff_single]
  · intro f g hf hg
    rw [map_add, SkewLaurentSeries.coeff_add, hf, hg, coeff_add]

theorem toSeries_injective :
    Function.Injective (toSeries : SkewLaurentPolynomial E σ → SkewLaurentSeries E σ) :=
  fun p q h => ext fun n => by rw [← coeff_toSeries, h, coeff_toSeries]

theorem coeff_single_mul (e : E) (i : ℤ) (x : SkewLaurentPolynomial E σ) (d : ℤ) :
    (single e i * x).coeff d = e * (σ ^ i) (x.coeff (d - i)) := by
  rw [← coeff_toSeries, map_mul, toSeries_single, SkewLaurentSeries.coeff_single_mul,
    coeff_toSeries]

theorem coeff_single_mul_eq (e : E) (i : ℤ) (x : SkewLaurentPolynomial E σ) (d : ℤ) :
    (single e i * x).coeff d = e * (single 1 i * x).coeff d := by
  rw [coeff_single_mul, coeff_single_mul, one_mul]

theorem coeff_sum_single {m : ℕ} (c : Fin m → E) (i₀ : Fin m) :
    (∑ i, (single (c i) ((i : ℕ) : ℤ) : SkewLaurentPolynomial E σ)).coeff ((i₀ : ℕ) : ℤ) =
      c i₀ := by
  rw [coeff_sum, Finset.sum_eq_single i₀]
  · rw [coeff_single, ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_single, ite_eq_right fun h => hi (Fin.ext (by omega))]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Ring

section DivisionRing

variable {E : Type*} [DivisionRing E] {σ : RingAut E}

instance : NoZeroDivisors (SkewLaurentPolynomial E σ) :=
  Function.Injective.noZeroDivisors toSeries toSeries_injective (map_zero _) (map_mul _)

instance : Nontrivial (SkewLaurentPolynomial E σ) :=
  nontrivial_of_ne 0 1 fun h => zero_ne_one (by
    have h' := congrArg (toSeries (σ := σ)) h
    rwa [map_zero, map_one] at h')

theorem ore_condition (b : SkewLaurentPolynomial E σ) {a : SkewLaurentPolynomial E σ}
    (ha : a ≠ 0) : ∃ p q : SkewLaurentPolynomial E σ, q ≠ 0 ∧ q * b = p * a := by
  classical
  obtain ⟨La, Ha, hA⟩ := exists_bounds a
  obtain ⟨Lb, Hb, hB⟩ := exists_bounds b
  obtain ⟨L, H, hbound⟩ : ∃ L H : ℤ, ∀ x, x = a ∨ x = b → ∀ n, x.coeff n ≠ 0 →
      L ≤ n ∧ n ≤ H := ⟨min La Lb, max Ha Hb, fun x hx n hn => by
    rcases hx with rfl | rfl
    · have h := hA n hn
      exact ⟨le_trans (min_le_left _ _) h.1, le_trans h.2 (le_max_left _ _)⟩
    · have h := hB n hn
      exact ⟨le_trans (min_le_right _ _) h.1, le_trans h.2 (le_max_right _ _)⟩⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, H - L ≤ k := ⟨(H - L).toNat, Int.self_le_toNat _⟩
  have hzero : ∀ x, (x = a ∨ x = b) → ∀ (i : Fin (k + 1)) (n : ℤ),
      ¬(L ≤ n ∧ n ≤ L + 2 * k) → (single 1 ((i : ℕ) : ℤ) * x).coeff n = 0 := by
    intro x hx i n hn
    rw [coeff_single_mul, one_mul]
    have hi := i.isLt
    have hx0 : x.coeff (n - ((i : ℕ) : ℤ)) = 0 := by
      by_contra hne
      have h := hbound x hx _ hne
      omega
    rw [hx0, map_zero]
  let w : SkewLaurentPolynomial E σ → Fin (k + 1) → Fin (2 * k + 1) → E :=
    fun x i j => (single 1 ((i : ℕ) : ℤ) * x).coeff (L + ((j : ℕ) : ℤ))
  let v : Fin (k + 1) ⊕ Fin (k + 1) → Fin (2 * k + 1) → E := Sum.elim (w a) (w b)
  have hnot : ¬LinearIndependent E v := fun hli => by
    have h := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card E, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin] at h
    omega
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨g, hg, i₀, hi₀⟩ := hnot
  set P : SkewLaurentPolynomial E σ := ∑ i : Fin (k + 1), single (g (Sum.inl i)) ((i : ℕ) : ℤ)
    with hP
  set Q : SkewLaurentPolynomial E σ := ∑ i : Fin (k + 1), single (g (Sum.inr i)) ((i : ℕ) : ℤ)
    with hQ
  have hPi : ∀ i : Fin (k + 1), P.coeff ((i : ℕ) : ℤ) = g (Sum.inl i) :=
    fun i => coeff_sum_single (fun i => g (Sum.inl i)) i
  have hQi : ∀ i : Fin (k + 1), Q.coeff ((i : ℕ) : ℤ) = g (Sum.inr i) :=
    fun i => coeff_sum_single (fun i => g (Sum.inr i)) i
  have hcoeff : ∀ n, (P * a + Q * b).coeff n = ∑ c, g c * Sum.elim
      (fun i : Fin (k + 1) => (single 1 ((i : ℕ) : ℤ) * a).coeff n)
      (fun i : Fin (k + 1) => (single 1 ((i : ℕ) : ℤ) * b).coeff n) c := by
    intro n
    rw [coeff_add, hP, hQ, Finset.sum_mul, Finset.sum_mul, coeff_sum, coeff_sum,
      Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => coeff_single_mul_eq _ _ _ _
    · exact Finset.sum_congr rfl fun i _ => coeff_single_mul_eq _ _ _ _
  have hsum : P * a + Q * b = 0 := by
    refine ext fun n => ?_
    rw [coeff_zero, hcoeff]
    by_cases hn : L ≤ n ∧ n ≤ L + 2 * k
    · obtain ⟨j, hj⟩ : ∃ j : Fin (2 * k + 1), n = L + ((j : ℕ) : ℤ) :=
        ⟨⟨(n - L).toNat, by omega⟩, by show n = L + (((n - L).toNat : ℕ) : ℤ); omega⟩
      have h := congrFun hg j
      rw [Finset.sum_apply, Pi.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, hj]
      cases c <;> rfl
    · refine Finset.sum_eq_zero fun c _ => ?_
      cases c with
      | inl i => rw [Sum.elim_inl, hzero a (Or.inl rfl) i n hn, mul_zero]
      | inr i => rw [Sum.elim_inr, hzero b (Or.inr rfl) i n hn, mul_zero]
  have hQ0 : Q ≠ 0 := by
    intro hQ0
    have hPa : P * a = 0 := by rw [← hsum, hQ0, zero_mul, add_zero]
    have hP0 : P = 0 := (mul_eq_zero.1 hPa).resolve_right ha
    rcases i₀ with i | i
    · exact hi₀ (by rw [← hPi i, hP0, coeff_zero])
    · exact hi₀ (by rw [← hQi i, hQ0, coeff_zero])
  refine ⟨P, -Q, neg_ne_zero.2 hQ0, ?_⟩
  rw [neg_mul, neg_eq_iff_eq_neg, ← sub_eq_zero, sub_neg_eq_add, add_comm, hsum]

instance : OreLocalization.OreSet (nonZeroDivisors (SkewLaurentPolynomial E σ)) :=
  OreLocalization.oreSetOfNoZeroDivisors
    (fun r s => Classical.choose (ore_condition r (nonZeroDivisors.ne_zero s.2)))
    (fun r s => ⟨Classical.choose (Classical.choose_spec
      (ore_condition r (nonZeroDivisors.ne_zero s.2))), mem_nonZeroDivisors_of_ne_zero
        (Classical.choose_spec (Classical.choose_spec
          (ore_condition r (nonZeroDivisors.ne_zero s.2)))).1⟩)
    (fun r s => (Classical.choose_spec (Classical.choose_spec
      (ore_condition r (nonZeroDivisors.ne_zero s.2)))).2)

end DivisionRing

end SkewLaurentPolynomial

def nonZeroDivisorsUnitsHom {A T : Type*} [Ring A] [Nontrivial A] [DivisionRing T] (f : A →+* T)
    (hf : Function.Injective f) : nonZeroDivisors A →* Tˣ where
  toFun s := Units.mk0 (f s) ((map_ne_zero_iff f hf).2 (nonZeroDivisors.ne_zero s.2))
  map_one' := Units.ext (by simp)
  map_mul' s t := Units.ext (by simp)

namespace SkewLaurentPolynomial

variable {E : Type*} [DivisionRing E] {σ : RingAut E}

theorem exists_ringHom_closure {D : Type*} [DivisionRing D] (φ : E →+* D)
    (g : Multiplicative ℤ →* D)
    (h : ∀ (x : E) (n : ℤ), φ ((σ ^ n) x) * g (.ofAdd n) = g (.ofAdd n) * φ x)
    (hinj : Function.Injective (lift φ g h)) :
    ∃ j : Subfield.closure (Set.range (lift φ g h)) →+* SkewLaurentSeries E σ,
      ∀ x : SkewLaurentPolynomial E σ,
        j ⟨lift φ g h x, Subfield.subset_closure ⟨x, rfl⟩⟩ = toSeries x := by
  let κQ := OreLocalization.universalHom (lift φ g h)
    (nonZeroDivisorsUnitsHom (lift φ g h) hinj) fun _ => rfl
  let ψQ := OreLocalization.universalHom (toSeries (σ := σ))
    (nonZeroDivisorsUnitsHom toSeries toSeries_injective) fun _ => rfl
  have hle : Subfield.closure (Set.range (lift φ g h)) ≤ κQ.fieldRange :=
    Subfield.closure_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact RingHom.mem_fieldRange.2
        ⟨OreLocalization.numeratorHom x, OreLocalization.universalHom_commutes _ _ _⟩)
  refine ⟨ψQ.comp (κQ.rangeRestrictFieldEquiv.symm.toRingHom.comp (Subfield.inclusion hle)),
    fun x => ?_⟩
  have he : κQ.rangeRestrictFieldEquiv.symm ⟨lift φ g h x,
      hle (Subfield.subset_closure ⟨x, rfl⟩)⟩ = OreLocalization.numeratorHom x :=
    (RingEquiv.symm_apply_eq _).2 (Subtype.ext (by
      rw [RingHom.rangeRestrictFieldEquiv_apply_coe]
      exact (OreLocalization.universalHom_commutes _ _ _).symm))
  change ψQ (κQ.rangeRestrictFieldEquiv.symm ⟨lift φ g h x, _⟩) = _
  rw [he]
  exact OreLocalization.universalHom_commutes _ _ _

end SkewLaurentPolynomial

end

end B0192
