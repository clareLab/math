module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0127.Groups

theorem commute_of_mul_commute {G : Type*} [Group G] {p q r s : G}
    (h : Commute (p * q) (r * s)) (hpr : Commute p r) (hps : Commute p s)
    (hqs : Commute q s) : Commute q r := by
  have h1 : p * (q * r * s) = p * (r * q * s) := by
    calc p * (q * r * s) = p * q * (r * s) := by simp only [mul_assoc]
      _ = r * s * (p * q) := h.eq
      _ = r * s * p * q := by simp only [mul_assoc]
      _ = p * (r * s) * q := by rw [(hpr.mul_right hps).eq]
      _ = p * (r * q * s) := by rw [mul_assoc r q s, hqs.eq]; simp only [mul_assoc]
  exact mul_right_cancel (mul_left_cancel h1)

theorem update_add_single {ι : Type*} [DecidableEq ι] (α : ι → ℤ) (c : ι) (z : ℤ) :
    Function.update α c (z + 1) = Function.update α c z + Pi.single c 1 := by
  funext d
  by_cases h : d = c
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

theorem commute_map {G : Type*} [Group G] (f : MulAut G) {a b : G} (h : Commute a b) :
    Commute (f a) (f b) := by
  show f a * f b = f b * f a
  rw [← map_mul, h.eq, map_mul]

namespace BaumslagRemeslennikov

variable {G : Type*} [Group G] {ι : Type*} (S T : Multiplicative (ι → ℤ) →* MulAut G)

theorem apply_mul (a b : Multiplicative (ι → ℤ)) (z : G) : S (a * b) z = S a (S b z) := by
  rw [map_mul, MulAut.mul_apply]

theorem apply_inv_apply (a : Multiplicative (ι → ℤ)) (z : G) : S a⁻¹ (S a z) = z := by
  rw [← apply_mul, inv_mul_cancel, map_one, MulAut.one_apply]

variable {S} {X : Set G}

theorem commute_inv {g : Multiplicative (ι → ℤ)}
    (h : ∀ x ∈ X, ∀ y ∈ X, Commute (S g x) y) : ∀ x ∈ X, ∀ y ∈ X, Commute (S g⁻¹ x) y := by
  intro x hx y hy
  have k := commute_map (S g⁻¹) (h y hy x hx)
  rw [apply_inv_apply] at k
  exact k.symm

variable {T} [DecidableEq ι]

def unitVector (c : ι) : Multiplicative (ι → ℤ) := Multiplicative.ofAdd (Pi.single c 1)

theorem commute_step (hST : ∀ g h, Commute (S g) (T h))
    (hX : ∀ x ∈ X, ∀ c, T (unitVector c) x = x * S (unitVector c) x ∨
      (S (unitVector c) x = x ∧ T (unitVector c) x = x))
    {g : Multiplicative (ι → ℤ)} (c : ι)
    (h₀ : ∀ x ∈ X, ∀ y ∈ X, Commute (S g x) y)
    (h₁ : ∀ x ∈ X, ∀ y ∈ X, Commute (S (g * (unitVector c)⁻¹) x) y) :
    ∀ x ∈ X, ∀ y ∈ X, Commute (S (g * unitVector c) x) y := by
  intro x hx y hy
  have hge : g * unitVector c = unitVector c * g := mul_comm _ _
  rcases hX x hx c with hxT | ⟨hxS, -⟩
  · rcases hX y hy c with hyT | ⟨hyS, -⟩
    · have k := commute_map (T (unitVector c)) (h₀ x hx y hy)
      rw [← MulAut.mul_apply, ← (hST g (unitVector c)).eq, MulAut.mul_apply, hxT, map_mul,
        hyT, ← apply_mul] at k
      refine commute_of_mul_commute k (h₀ x hx y hy) ?_ ?_
      · have k' := commute_map (S (unitVector c)) (h₁ x hx y hy)
        rwa [← apply_mul, mul_comm (unitVector c), mul_assoc, inv_mul_cancel, mul_one] at k'
      · have k' := commute_map (S (unitVector c)) (h₀ x hx y hy)
        rwa [← apply_mul, ← hge] at k'
    · have k := commute_map (S (unitVector c)) (h₀ x hx y hy)
      rwa [← apply_mul, ← hge, hyS] at k
  · rw [apply_mul, hxS]
    exact h₀ x hx y hy

theorem commute_step_inv (hST : ∀ g h, Commute (S g) (T h))
    (hX : ∀ x ∈ X, ∀ c, T (unitVector c) x = x * S (unitVector c) x ∨
      (S (unitVector c) x = x ∧ T (unitVector c) x = x))
    {g : Multiplicative (ι → ℤ)} (c : ι)
    (h₀ : ∀ x ∈ X, ∀ y ∈ X, Commute (S g x) y)
    (h₁ : ∀ x ∈ X, ∀ y ∈ X, Commute (S (g * unitVector c) x) y) :
    ∀ x ∈ X, ∀ y ∈ X, Commute (S (g * (unitVector c)⁻¹) x) y := by
  have k₁ := commute_inv h₁
  rw [mul_inv_rev, mul_comm] at k₁
  have k := commute_inv (commute_step hST hX c (commute_inv h₀) k₁)
  have he : (g⁻¹ * unitVector c)⁻¹ = g * (unitVector c)⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_comm]
  rwa [he] at k

theorem ofAdd_update_mul (α : ι → ℤ) (c : ι) (z : ℤ) :
    Multiplicative.ofAdd (Function.update α c z) * unitVector c =
      Multiplicative.ofAdd (Function.update α c (z + 1)) := by
  rw [update_add_single, ofAdd_add]
  rfl

theorem ofAdd_update_mul_inv (α : ι → ℤ) (c : ι) (z : ℤ) :
    Multiplicative.ofAdd (Function.update α c (z + 1)) * (unitVector c)⁻¹ =
      Multiplicative.ofAdd (Function.update α c z) := by
  rw [← ofAdd_update_mul, mul_assoc, mul_inv_cancel, mul_one]

theorem commute_all [Fintype ι] (hST : ∀ g h, Commute (S g) (T h))
    (hX : ∀ x ∈ X, ∀ c, T (unitVector c) x = x * S (unitVector c) x ∨
      (S (unitVector c) x = x ∧ T (unitVector c) x = x))
    (hb : ∀ α : ι → ℤ, (∀ c, |α c| ≤ 1) →
      ∀ x ∈ X, ∀ y ∈ X, Commute (S (Multiplicative.ofAdd α) x) y)
    (α : ι → ℤ) : ∀ x ∈ X, ∀ y ∈ X, Commute (S (Multiplicative.ofAdd α) x) y := by
  suffices H : ∀ D : Finset ι, ∀ α : ι → ℤ, (∀ c ∉ D, |α c| ≤ 1) →
      ∀ x ∈ X, ∀ y ∈ X, Commute (S (Multiplicative.ofAdd α) x) y from
    H Finset.univ α fun c hc => absurd (Finset.mem_univ c) hc
  intro D
  induction D using Finset.induction_on with
  | empty => exact fun α h => hb α fun c => h c (by simp)
  | insert c D hcD ih =>
    intro α hα
    have base : ∀ z : ℤ, |z| ≤ 1 → ∀ x ∈ X, ∀ y ∈ X,
        Commute (S (Multiplicative.ofAdd (Function.update α c z)) x) y := fun z hz =>
      ih _ fun d hd => by
        by_cases hdc : d = c
        · subst hdc
          simpa using hz
        · rw [Function.update_of_ne hdc]
          exact hα d (by simp [hdc, hd])
    have up : ∀ n : ℕ, (∀ x ∈ X, ∀ y ∈ X,
        Commute (S (Multiplicative.ofAdd (Function.update α c n)) x) y) ∧
        ∀ x ∈ X, ∀ y ∈ X,
          Commute (S (Multiplicative.ofAdd (Function.update α c (n + 1))) x) y := by
      intro n
      induction n with
      | zero =>
        exact ⟨by simpa using base 0 (abs_zero.le.trans zero_le_one),
          by simpa using base 1 abs_one.le⟩
      | succ n ihn =>
        have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
        refine ⟨by rw [e]; exact ihn.2, ?_⟩
        have k := commute_step hST hX c ihn.2 (by rw [ofAdd_update_mul_inv]; exact ihn.1)
        rw [ofAdd_update_mul] at k
        rw [e]
        exact k
    have down : ∀ n : ℕ, (∀ x ∈ X, ∀ y ∈ X,
        Commute (S (Multiplicative.ofAdd (Function.update α c (-n))) x) y) ∧
        ∀ x ∈ X, ∀ y ∈ X,
          Commute (S (Multiplicative.ofAdd (Function.update α c (-n - 1))) x) y := by
      intro n
      induction n with
      | zero =>
        exact ⟨by simpa using base 0 (abs_zero.le.trans zero_le_one),
          by simpa using base (-1) (by rw [abs_neg, abs_one])⟩
      | succ n ihn =>
        have e : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
        refine ⟨by rw [e]; exact ihn.2, ?_⟩
        have e₁ : -(n : ℤ) - 1 = (-n - 1 - 1) + 1 := by ring
        have h₁ : ∀ x ∈ X, ∀ y ∈ X, Commute (S (Multiplicative.ofAdd
            (Function.update α c (-n - 1)) * unitVector c) x) y := by
          rw [ofAdd_update_mul, sub_add_cancel]
          exact ihn.1
        have k := commute_step_inv hST hX c ihn.2 h₁
        rw [e₁, ofAdd_update_mul_inv] at k
        rw [e]
        exact k
    have hall : ∀ z : ℤ, ∀ x ∈ X, ∀ y ∈ X,
        Commute (S (Multiplicative.ofAdd (Function.update α c z)) x) y := by
      intro z
      rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · exact (up n).1
      · exact (down n).1
    have := hall (α c)
    rwa [Function.update_eq_self] at this

theorem commute_of_closure {Y : Set G} (hY : ∀ a ∈ Y, ∀ b ∈ Y, Commute a b) :
    ∀ a ∈ Subgroup.closure Y, ∀ b ∈ Subgroup.closure Y, Commute a b := by
  have h₁ : Subgroup.closure Y ≤ Subgroup.centralizer Y := Subgroup.closure_le _ |>.mpr
    fun a ha => Subgroup.mem_centralizer_iff.mpr fun b hb => (hY b hb a ha).eq
  have h₂ : Subgroup.closure Y ≤ Subgroup.centralizer (Subgroup.closure Y) :=
    Subgroup.closure_le _ |>.mpr fun a ha => Subgroup.mem_centralizer_iff.mpr fun b hb =>
      (Subgroup.mem_centralizer_iff.mp (h₁ hb) a ha).symm
  exact fun a ha b hb => Subgroup.mem_centralizer_iff.mp (h₂ hb) a ha

theorem apply_mem_of_nonneg {A : Subgroup G} (hA : ∀ c, ∀ z ∈ A, T (unitVector c) z ∈ A)
    [Fintype ι] (γ : ι → ℤ) (hγ : ∀ c, 0 ≤ γ c) :
    ∀ z ∈ A, T (Multiplicative.ofAdd γ) z ∈ A := by
  have hsingle : ∀ c, ∀ n : ℕ, ∀ z ∈ A, T (Multiplicative.ofAdd (Pi.single c (n : ℤ))) z ∈ A := by
    intro c n
    induction n with
    | zero => simp
    | succ n ihn =>
      intro z hz
      have e : Multiplicative.ofAdd (Pi.single c ((n + 1 : ℕ) : ℤ)) =
          Multiplicative.ofAdd (Pi.single c (n : ℤ)) * unitVector c := by
        rw [unitVector, ← ofAdd_add, ← Pi.single_add]
        push_cast
        rfl
      rw [e, map_mul, MulAut.mul_apply]
      exact ihn _ (hA c z hz)
  suffices H : ∀ D : Finset ι, ∀ γ : ι → ℤ, (∀ c, 0 ≤ γ c) → (∀ c ∉ D, γ c = 0) →
      ∀ z ∈ A, T (Multiplicative.ofAdd γ) z ∈ A from
    H Finset.univ γ hγ fun c hc => absurd (Finset.mem_univ c) hc
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro γ _ h0 z hz
    have : γ = 0 := funext fun c => h0 c (by simp)
    rw [this, ofAdd_zero, map_one, MulAut.one_apply]
    exact hz
  | insert c D hcD ih =>
    intro γ hγ h0 z hz
    have e : γ = Function.update γ c 0 + Pi.single c ((γ c).toNat : ℤ) := by
      funext d
      by_cases hdc : d = c
      · subst hdc
        simp [Int.toNat_of_nonneg (hγ d)]
      · simp [Function.update_of_ne hdc, Pi.single_eq_of_ne hdc]
    rw [e, ofAdd_add, map_mul, MulAut.mul_apply]
    refine ih _ (fun d => ?_) (fun d hd => ?_) _ (hsingle c _ z hz)
    · by_cases hdc : d = c
      · subst hdc
        simp
      · rw [Function.update_of_ne hdc]
        exact hγ d
    · by_cases hdc : d = c
      · subst hdc
        simp
      · rw [Function.update_of_ne hdc]
        exact h0 d (by simp [hdc, hd])

theorem commute_apply [Fintype ι] (hST : ∀ g h, Commute (S g) (T h))
    (hX : ∀ x ∈ X, ∀ c, T (unitVector c) x = x * S (unitVector c) x ∨
      (S (unitVector c) x = x ∧ T (unitVector c) x = x))
    (hb : ∀ α : ι → ℤ, (∀ c, |α c| ≤ 1) →
      ∀ x ∈ X, ∀ y ∈ X, Commute (S (Multiplicative.ofAdd α) x) y)
    {x y : G} (hx : x ∈ X) (hy : y ∈ X) (g g' h h' : Multiplicative (ι → ℤ)) :
    Commute (T h (S g x)) (T h' (S g' y)) := by
  set Y : Set G := {z | ∃ g : Multiplicative (ι → ℤ), ∃ x ∈ X, z = S g x}
  have hY : ∀ a ∈ Y, ∀ b ∈ Y, Commute a b := by
    rintro _ ⟨g, x, hx, rfl⟩ _ ⟨g', y, hy, rfl⟩
    have k := commute_map (S g')
      (commute_all hST hX hb (Multiplicative.toAdd (g * g'⁻¹)) x hx y hy)
    rwa [ofAdd_toAdd, ← apply_mul, mul_comm, mul_assoc, inv_mul_cancel, mul_one] at k
  have hA := commute_of_closure hY
  have hT : ∀ c, ∀ z ∈ Subgroup.closure Y, T (unitVector c) z ∈ Subgroup.closure Y := by
    intro c z hz
    have hle : Subgroup.closure Y ≤ (Subgroup.closure Y).comap (T (unitVector c)).toMonoidHom := by
      refine Subgroup.closure_le _ |>.mpr ?_
      rintro _ ⟨g, x, hx, rfl⟩
      show T (unitVector c) (S g x) ∈ Subgroup.closure Y
      rw [← MulAut.mul_apply, ← (hST g (unitVector c)).eq, MulAut.mul_apply]
      rcases hX x hx c with hxT | ⟨-, hxT⟩
      · rw [hxT, map_mul, ← apply_mul]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨g, x, hx, rfl⟩)
          (Subgroup.subset_closure ⟨g * unitVector c, x, hx, rfl⟩)
      · rw [hxT]
        exact Subgroup.subset_closure ⟨g, x, hx, rfl⟩
    exact hle hz
  set δ : Multiplicative (ι → ℤ) := Multiplicative.ofAdd fun c =>
    |Multiplicative.toAdd h c| + |Multiplicative.toAdd h' c|
  have hδh : ∀ c, 0 ≤ Multiplicative.toAdd (δ * h) c := fun c => by
    show 0 ≤ |Multiplicative.toAdd h c| + |Multiplicative.toAdd h' c| + Multiplicative.toAdd h c
    have := abs_nonneg (Multiplicative.toAdd h' c)
    have := neg_abs_le (Multiplicative.toAdd h c)
    linarith
  have hδh' : ∀ c, 0 ≤ Multiplicative.toAdd (δ * h') c := fun c => by
    show 0 ≤ |Multiplicative.toAdd h c| + |Multiplicative.toAdd h' c| + Multiplicative.toAdd h' c
    have := abs_nonneg (Multiplicative.toAdd h c)
    have := neg_abs_le (Multiplicative.toAdd h' c)
    linarith
  have ha : S g x ∈ Subgroup.closure Y := Subgroup.subset_closure ⟨g, x, hx, rfl⟩
  have hb' : S g' y ∈ Subgroup.closure Y := Subgroup.subset_closure ⟨g', y, hy, rfl⟩
  have k := hA _ (apply_mem_of_nonneg hT _ hδh _ ha) _ (apply_mem_of_nonneg hT _ hδh' _ hb')
  rw [ofAdd_toAdd, ofAdd_toAdd] at k
  have k' := commute_map (T δ⁻¹) k
  rwa [apply_mul, apply_mul, apply_inv_apply, apply_inv_apply] at k'

end BaumslagRemeslennikov

end B0127.Groups
