module

public import B0166.Cone.PowerMaps
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

noncomputable section

namespace B0166

open Module

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

def productSpace (μ : BilinearProduct F A) (i : ℕ) : Submodule F A :=
  Submodule.span F
    {x | ∃ (xs : List A) (z : A), xs.length + 1 = i ∧ xs.foldr (binaryProduct μ) z = x}

variable (μ : BilinearProduct F A)

theorem productSpace_one : productSpace μ 1 = ⊤ :=
  eq_top_iff.mpr fun z _ => Submodule.subset_span ⟨[], z, rfl, rfl⟩

theorem productSpace_succ_le {i : ℕ} (hi : 1 ≤ i) :
    productSpace μ (i + 1) ≤ productSpace μ i := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨xs, z, hlen, rfl⟩
  have hne : xs ≠ [] := by rintro rfl; simp at hlen; omega
  obtain ⟨ys, x, rfl⟩ : ∃ ys x, xs = ys ++ [x] :=
    ⟨xs.dropLast, xs.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  refine Submodule.subset_span ⟨ys, binaryProduct μ x z, ?_, ?_⟩
  · simp at hlen ⊢
    omega
  · rw [List.foldr_append]
    rfl

theorem productSpace_eq_bot {n : ℕ} (h : ProductsVanish (binaryProduct μ) (n + 1)) :
    productSpace μ (n + 1) = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨xs, z, hlen, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  exact h.2 xs z hlen

theorem power_mem_productSpace {i : ℕ} (hi : 1 ≤ i) (v : A) : power μ i v ∈ productSpace μ i :=
  Submodule.subset_span ⟨List.replicate (i - 1) v, v, by simp; omega, rfl⟩

theorem foldr_mul_assoc (hassoc : IsAssociativeProduct μ) (xs : List A) (z y : A) :
    μ (xs.foldr (binaryProduct μ) z) y = xs.foldr (binaryProduct μ) (μ z y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    change μ (μ x (xs.foldr (binaryProduct μ) z)) y = μ x (xs.foldr (binaryProduct μ) (μ z y))
    rw [hassoc, ih]

theorem foldr_replicate_power (v : A) {k : ℕ} (j : ℕ) (hk : 1 ≤ k) :
    (List.replicate j v).foldr (binaryProduct μ) (power μ k v) = power μ (k + j) v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.foldr_cons, ih, ← add_assoc, power_succ μ (by omega)]
    rfl

theorem power_add_assoc (hassoc : IsAssociativeProduct μ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (v : A) : power μ (a + b) v = μ (power μ a v) (power μ b v) := by
  have e : power μ a v = (List.replicate (a - 1) v).foldr (binaryProduct μ) v := rfl
  rw [e, foldr_mul_assoc μ hassoc, ← power_succ μ hb, foldr_replicate_power μ v (a - 1)
    (by omega)]
  congr 1
  omega

theorem product_kills (hassoc : IsAssociativeProduct μ) {n : ℕ}
    (h : ProductsVanish (binaryProduct μ) (n + 1)) {i : ℕ} (hin : i < n) (v : A) {y : A}
    (hy : y ∈ productSpace μ (i + 1)) : μ (power μ (n - i) v) y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨xs, z, hlen, rfl⟩ := hy
    have e : power μ (n - i) v = (List.replicate (n - i - 1) v).foldr (binaryProduct μ) v := rfl
    rw [e, foldr_mul_assoc μ hassoc]
    have e2 : μ v (xs.foldr (binaryProduct μ) z) = (v :: xs).foldr (binaryProduct μ) z := rfl
    rw [e2, ← List.foldr_append]
    exact foldr_eq_zero_of_productsVanish μ h _ z (by simp; omega)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

theorem shortLengthBound :
    ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 1 ≤ n →
      ∀ (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
        (μ : BilinearProduct F A), IsAssociativeProduct μ →
        ProductsVanish (binaryProduct μ) (n + 1) →
        ∀ V : Submodule F A, NonzeroPowers μ n V → n * finrank F V ≤ finrank F A := by
  intro F _ _ n hn A _ _ _ μ hassoc hvan V hV
  have key : ∀ i, 1 ≤ i → i ≤ n →
      finrank F V + finrank F (productSpace μ (i + 1)) ≤ finrank F (productSpace μ i) := by
    intro i hi hin
    set R := productSpace μ i with hRdef
    set R' := (productSpace μ (i + 1)).comap R.subtype with hR'def
    obtain ⟨L, hL⟩ := LinearMap.exists_extend R'.mkQ
    have hdim : finrank F V ≤ finrank F (R ⧸ R') := by
      refine finrank_le_of_power_map μ V L (i - 1) fun v hv h0 => ?_
      rw [show i - 1 + 1 = i by omega] at h0
      have hmem : power μ i v ∈ productSpace μ i := power_mem_productSpace μ hi v
      have hL' : L (power μ i v) = R'.mkQ ⟨power μ i v, hmem⟩ := by
        rw [← hL]
        rfl
      rw [hL', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
      by_contra hv0
      apply hV v hv hv0
      rcases Nat.lt_or_ge i n with hlt | hge
      · rw [← Nat.sub_add_cancel hlt.le, power_add_assoc μ hassoc (by omega) hi]
        exact product_kills μ hassoc hvan hlt v h0
      · have hi' : i = n := by omega
        subst hi'
        rw [productSpace_eq_bot μ hvan, Submodule.mem_bot] at h0
        exact h0
    have hQ := Submodule.finrank_quotient_add_finrank R'
    have hR' : finrank F R' = finrank F (productSpace μ (i + 1)) :=
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (productSpace_succ_le μ hi))
    omega
  have tele : ∀ k, k ≤ n →
      k * finrank F V + finrank F (productSpace μ (k + 1)) ≤ finrank F A := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_mul, zero_add, productSpace_one, finrank_top]
    | succ k ih =>
      intro hk
      have h1 := key (k + 1) (by omega) hk
      have h2 := ih (by omega)
      rw [add_mul, one_mul]
      omega
  have := tele n le_rfl
  rw [productSpace_eq_bot μ hvan, finrank_bot, add_zero, mul_comm] at this
  rw [mul_comm]
  exact this

end B0166
