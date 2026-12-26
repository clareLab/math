module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import B0134.Polynomial.OrderedEvaluation

@[expose] public section

namespace B0134

open Module MvPolynomial

universe u

noncomputable section

variable {K : Type u} [Field K] {s : ℕ} {A : Type*} [CommRing A] [Algebra K A]

theorem orderedMonomial_add (x : Fin s → A) (b c : Fin s →₀ ℕ) :
    orderedMonomial x (b + c) = orderedMonomial x b * orderedMonomial x c := by
  rw [orderedMonomial, orderedMonomial, orderedMonomial, List.prod_ofFn, List.prod_ofFn,
    List.prod_ofFn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finsupp.add_apply, pow_add]

theorem mul_orderedMonomial (x : Fin s → A) (b : Fin s →₀ ℕ) (j : Fin s) :
    x j * orderedMonomial x b = orderedMonomial x (b + Finsupp.single j 1) := by
  rw [orderedMonomial_add, mul_comm]
  congr 1
  rw [orderedMonomial, List.prod_ofFn, Finset.prod_eq_single j (fun i _ hi => by
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm hi), pow_zero]) (by simp),
    Finsupp.single_apply, ite_eq_left rfl, pow_one]

def monomialSpan (x : Fin s → A) (e : ℕ) : Submodule K A :=
  Submodule.span K (orderedMonomial x '' {b | b.degree ≤ e})

def monomialSpanAll (x : Fin s → A) : Submodule K A :=
  Submodule.span K (Set.range (orderedMonomial x))

theorem monomialSpan_mono (x : Fin s → A) {e e' : ℕ} (h : e ≤ e') :
    monomialSpan (K := K) x e ≤ monomialSpan x e' :=
  Submodule.span_mono (Set.image_mono fun _ hb => le_trans hb h)

theorem monomialSpan_le (x : Fin s → A) (e : ℕ) :
    monomialSpan (K := K) x e ≤ monomialSpanAll x :=
  Submodule.span_mono (Set.image_subset_range _ _)

theorem one_mem_monomialSpan (x : Fin s → A) (e : ℕ) : (1 : A) ∈ monomialSpan (K := K) x e := by
  rw [← orderedMonomial_zero x]
  exact Submodule.subset_span ⟨0, by simp, rfl⟩

theorem mul_mem_monomialSpan (x : Fin s → A) {e : ℕ} (j : Fin s) {z : A}
    (hz : z ∈ monomialSpan (K := K) x e) : x j * z ∈ monomialSpan (K := K) x (e + 1) := by
  have h : monomialSpan (K := K) x e ≤
      (monomialSpan (K := K) x (e + 1)).comap (LinearMap.mulLeft K (x j)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.subset_span ⟨b + Finsupp.single j 1, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, map_add, Finsupp.degree_single] at hb ⊢
      omega
    · exact (mul_orderedMonomial x b j).symm
  exact h hz

theorem monomialSpan_eq_of_eq (x : Fin s → A) {e : ℕ}
    (h : monomialSpan (K := K) x (e + 1) = monomialSpan x e) :
    monomialSpan (K := K) x e = monomialSpanAll x := by
  refine le_antisymm (monomialSpan_le x e) (Submodule.span_le.2 ?_)
  let M : Submonoid A :=
    { carrier := {y | ∀ z ∈ monomialSpan (K := K) x e, y * z ∈ monomialSpan (K := K) x e}
      one_mem' := fun z hz => by rwa [one_mul]
      mul_mem' := fun {a b} ha hb z hz => by
        rw [mul_assoc]
        exact ha _ (hb z hz) }
  have hx : ∀ j, x j ∈ M := fun j z hz => h ▸ mul_mem_monomialSpan x j hz
  rintro _ ⟨b, rfl⟩
  have hb : orderedMonomial x b ∈ M := by
    refine Submonoid.list_prod_mem M fun y hy => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    exact pow_mem (hx j) _
  have := hb 1 (one_mem_monomialSpan x e)
  rwa [mul_one] at this

theorem mul_mem_monomialSpanAll (x : Fin s → A) {z w : A} (hz : z ∈ monomialSpanAll (K := K) x)
    (hw : w ∈ monomialSpanAll (K := K) x) : z * w ∈ monomialSpanAll (K := K) x := by
  have h₁ : ∀ b, monomialSpanAll (K := K) x ≤
      (monomialSpanAll (K := K) x).comap (LinearMap.mulLeft K (orderedMonomial x b)) := by
    intro b
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    show orderedMonomial x b * orderedMonomial x c ∈ monomialSpanAll (K := K) x
    rw [← orderedMonomial_add]
    exact Submodule.subset_span ⟨_, rfl⟩
  have h₂ : monomialSpanAll (K := K) x ≤
      (monomialSpanAll (K := K) x).comap (LinearMap.mulRight K w) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    exact h₁ b hw
  exact h₂ hz

theorem one_mem_monomialSpanAll (x : Fin s → A) : (1 : A) ∈ monomialSpanAll (K := K) x := by
  rw [← orderedMonomial_zero x]
  exact Submodule.subset_span ⟨0, rfl⟩

def monomialSubalgebra (x : Fin s → A) : Subalgebra K A :=
  (monomialSpanAll (K := K) x).toSubalgebra (one_mem_monomialSpanAll x)
    fun _ _ => mul_mem_monomialSpanAll x

theorem mem_monomialSubalgebra (x : Fin s → A) (j : Fin s) :
    x j ∈ monomialSubalgebra (K := K) x := by
  have h := mul_orderedMonomial x 0 j
  rw [orderedMonomial_zero, mul_one, zero_add] at h
  show x j ∈ monomialSpanAll (K := K) x
  rw [h]
  exact Submodule.subset_span ⟨_, rfl⟩

variable [FiniteDimensional K A]

theorem monomialSpan_eq_or_le_finrank [Nontrivial A] (x : Fin s → A) (e : ℕ) :
    monomialSpan (K := K) x e = monomialSpanAll x ∨
      e + 1 ≤ finrank K ↥(monomialSpan (K := K) x e) := by
  induction e with
  | zero =>
    right
    rw [Nat.zero_add, Nat.one_le_iff_ne_zero]
    intro h0
    have h1 := one_mem_monomialSpan (K := K) x 0
    rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  | succ e ih =>
    by_cases hS : monomialSpan (K := K) x (e + 1) = monomialSpanAll x
    · exact Or.inl hS
    right
    have hne : monomialSpan (K := K) x e ≠ monomialSpanAll x := fun h' =>
      hS (le_antisymm (monomialSpan_le x _) (h' ▸ monomialSpan_mono x (Nat.le_succ e)))
    have h₁ := ih.resolve_left hne
    have hlt : monomialSpan (K := K) x e < monomialSpan x (e + 1) :=
      lt_of_le_of_ne (monomialSpan_mono x (Nat.le_succ e))
        (fun h' => hne (monomialSpan_eq_of_eq x h'.symm))
    have h₂ := Submodule.finrank_lt_finrank_of_lt hlt
    omega

theorem monomialSpan_finrank_sub_one [Nontrivial A] (x : Fin s → A) :
    monomialSpan (K := K) x (finrank K ↥(monomialSpanAll (K := K) x) - 1) =
      monomialSpanAll x := by
  set D := finrank K ↥(monomialSpanAll (K := K) x)
  rcases monomialSpan_eq_or_le_finrank (K := K) x (D - 1) with h | h
  · exact h
  have hD : 1 ≤ D := by
    have := Submodule.finrank_mono (monomialSpan_le (K := K) x (D - 1))
    omega
  refine Submodule.eq_of_le_of_finrank_le (monomialSpan_le x _) ?_
  omega

theorem exists_monomial_basis [Nontrivial A] (x : Fin s → A) :
    ∃ Δ : Finset (Fin s →₀ ℕ), 0 ∈ Δ ∧
      (∀ b ∈ Δ, b.degree ≤ finrank K ↥(monomialSpanAll (K := K) x) - 1) ∧
      LinearIndependent K (fun b : Δ => orderedMonomial x (b : Fin s →₀ ℕ)) ∧
      Submodule.span K (Set.range fun b : Δ => orderedMonomial x (b : Fin s →₀ ℕ)) =
        monomialSpanAll x := by
  set e := finrank K ↥(monomialSpanAll (K := K) x) - 1
  have h0 : LinearIndepOn K (orderedMonomial x) ({0} : Set (Fin s →₀ ℕ)) := by
    rw [linearIndepOn_singleton_iff, orderedMonomial_zero]
    exact one_ne_zero
  obtain ⟨B, hBt, h0B, hspan, hind⟩ := exists_linearIndepOn_extension h0
    (t := {b | b.degree ≤ e}) (by simp)
  have hfin : B.Finite := by
    have : Finite ↥B := LinearIndependent.finite hind
    exact Set.toFinite B
  refine ⟨hfin.toFinset, hfin.mem_toFinset.2 (h0B (Set.mem_singleton 0)),
    fun b hb => hBt (hfin.mem_toFinset.1 hb), ?_, ?_⟩
  · have e' : (fun b : hfin.toFinset => orderedMonomial x (b : Fin s →₀ ℕ)) =
        (fun b : B => orderedMonomial x b) ∘
          (fun b : hfin.toFinset => (⟨b.1, hfin.mem_toFinset.1 b.2⟩ : B)) := rfl
    rw [e']
    exact hind.comp _ fun b c h => Subtype.ext (congrArg Subtype.val h :)
  · have hr : Set.range (fun b : hfin.toFinset => orderedMonomial x (b : Fin s →₀ ℕ)) =
        orderedMonomial x '' B := by
      ext y
      simp
    rw [hr]
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨b, _, rfl⟩
      exact Submodule.subset_span ⟨b, rfl⟩
    · rw [← monomialSpan_finrank_sub_one (K := K) x]
      exact Submodule.span_le.2 hspan

theorem card_le_of_linearIndependent {Δ : Finset (Fin s →₀ ℕ)} (x : Fin s → A)
    (h : LinearIndependent K (fun b : Δ => orderedMonomial x (b : Fin s →₀ ℕ))) :
    Δ.card ≤ finrank K A := by
  have := h.fintype_card_le_finrank
  simpa using this

end

end B0134
