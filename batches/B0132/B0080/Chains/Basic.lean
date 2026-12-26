module

public import B0080.Statements.Main
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

@[expose] public section

namespace B0080

open Filter

variable {G : Type*} [Group G]

theorem IsResidualChain.exists_notMem {c : ℕ → Subgroup G} (hc : IsResidualChain c) {g : G}
    (hg : g ≠ 1) : ∃ j, g ∉ c j := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hmem : g ∈ ⨅ j, c j := Subgroup.mem_iInf.mpr h
  rw [hc.2.2.2, Subgroup.mem_bot] at hmem
  exact hg hmem

theorem IsResidualChain.eventually_ne {c : ℕ → Subgroup G} (hc : IsResidualChain c) {a b : G}
    (hab : a ≠ b) : ∀ᶠ j in atTop, (a : G ⧸ c j) ≠ (b : G ⧸ c j) := by
  obtain ⟨j₀, hj₀⟩ := hc.exists_notMem (fun h : a⁻¹ * b = 1 => hab (inv_mul_eq_one.mp h))
  refine eventually_atTop.mpr ⟨j₀, fun j hj h => hj₀ (hc.2.2.1 hj ?_)⟩
  exact QuotientGroup.eq.mp h

theorem IsResidualChain.eventually_injOn {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    {s : Set G} (hs : s.Finite) :
    ∀ᶠ j in atTop, Set.InjOn (fun g : G => (g : G ⧸ c j)) s := by
  have h : ∀ x ∈ s ×ˢ s, ∀ᶠ j in atTop,
      x.1 ≠ x.2 → (x.1 : G ⧸ c j) ≠ (x.2 : G ⧸ c j) := by
    intro x _
    by_cases hx : x.1 = x.2
    · exact Eventually.of_forall fun _ h => absurd hx h
    · exact (hc.eventually_ne hx).mono fun _ h _ => h
  filter_upwards [(eventually_all_finite (hs.prod hs)).mpr h] with j hj
  intro a ha b hb hab
  by_contra hne
  exact hj (a, b) ⟨ha, hb⟩ hne hab

variable {P : Type*} [Group P]

theorem IsResidualChain.inf {c c' : ℕ → Subgroup G} (hc : IsResidualChain c)
    (hc' : IsResidualChain c') : IsResidualChain fun j => c j ⊓ c' j := by
  refine ⟨fun j => ?_, fun j => ?_, fun i j h => inf_le_inf (hc.2.2.1 h) (hc'.2.2.1 h), ?_⟩
  · have := hc.1 j
    have := hc'.1 j
    infer_instance
  · have := hc.2.1 j
    have := hc'.2.1 j
    infer_instance
  · exact le_bot_iff.mp ((iInf_mono fun j => inf_le_left).trans hc.2.2.2.le)

theorem IsResidualChain.prod_bot [Finite P] {c : ℕ → Subgroup G} (hc : IsResidualChain c)
    (j₀ : ℕ) : IsResidualChain fun j => (c (j + j₀)).prod (⊥ : Subgroup P) := by
  refine ⟨fun j => ?_, fun j => ⟨?_⟩, fun i j h => Subgroup.prod_mono (hc.2.2.1 (by omega))
    le_rfl, ?_⟩
  · have := hc.1 (j + j₀)
    infer_instance
  · have := hc.2.1 (j + j₀)
    rw [Subgroup.index_prod]
    exact mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero_of_finite
  · ext ⟨g, x⟩
    simp only [Subgroup.mem_iInf, Subgroup.mem_prod, Subgroup.mem_bot, Prod.mk_eq_one]
    constructor
    · intro h
      have hg : g ∈ ⨅ j, c j :=
        Subgroup.mem_iInf.mpr fun j => hc.2.2.1 (Nat.le_add_right j j₀) (h j).1
      rw [hc.2.2.2, Subgroup.mem_bot] at hg
      exact ⟨hg, (h 0).2⟩
    · rintro ⟨rfl, rfl⟩ j
      exact ⟨Subgroup.one_mem _, rfl⟩

theorem relIndex_prod_bot [Finite P] {A B : Subgroup G} (h : A ≤ B) [A.FiniteIndex] :
    (A.prod (⊥ : Subgroup P)).relIndex (B.prod ⊥) = A.relIndex B := by
  have h1 := Subgroup.relIndex_mul_index (Subgroup.prod_mono h (le_refl (⊥ : Subgroup P)))
  have h2 := Subgroup.relIndex_mul_index h
  rw [Subgroup.index_prod, Subgroup.index_prod] at h1
  have : B.FiniteIndex := Subgroup.finiteIndex_of_le h
  have hB : B.index * (⊥ : Subgroup P).index ≠ 0 :=
    mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hB)
  rw [h1, ← mul_assoc, h2]

theorem exists_index_inf {p : ℕ} (hp : p.Prime) {A B : Subgroup G} [A.Normal]
    (hA : ∃ e, A.index = p ^ e) (hB : ∃ e, B.index = p ^ e) : ∃ e, (A ⊓ B).index = p ^ e := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have h := Subgroup.relIndex_mul_index (inf_le_right : A ⊓ B ≤ B)
  rw [Subgroup.inf_relIndex_right] at h
  have hd : A.relIndex B ∣ p ^ a := ha ▸ Subgroup.relIndex_dvd_index_of_normal (H := A) (K := B)
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨c + b, by rw [← h, hc, hb, pow_add]⟩

theorem exists_relIndex_of_le {p : ℕ} (hp : p.Prime) {A B : Subgroup G} (h : A ≤ B)
    (hA : ∃ e, A.index = p ^ e) : ∃ e, A.relIndex B = p ^ e := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp (ha ▸ Subgroup.relIndex_dvd_index_of_le h)
  exact ⟨c, hc⟩

theorem wordBall_finite (S : Finset G) (r : ℕ) : (wordBall S r).Finite := by
  induction r with
  | zero =>
    refine (Set.finite_singleton (1 : G)).subset ?_
    rintro g ⟨l, hl, -, rfl⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
    rfl
  | succ r ih =>
    refine (ih.union (S.finite_toSet.mul ih)).subset ?_
    rintro g ⟨l, hl, hS, rfl⟩
    rcases l with _ | ⟨s, t⟩
    · exact Or.inl ⟨[], Nat.zero_le _, fun _ h => absurd h List.not_mem_nil, rfl⟩
    · refine Or.inr (Set.mul_mem_mul (hS s List.mem_cons_self) ⟨t, ?_, fun x hx => hS x
        (List.mem_cons_of_mem s hx), rfl⟩)
      simp only [List.length_cons] at hl
      omega

theorem exists_symmetric_generators [Group.FG G] (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (τ : ℕ → G) (hτ : Function.Injective τ) (hτ2 : ∀ m, τ m * τ m ≠ 1) :
    ∃ Λ : Finset G, Subgroup.closure (Λ : Set G) = ⊤ ∧ (∀ x ∈ Λ, x⁻¹ ∈ Λ) ∧ (1 : G) ∉ Λ ∧
      ((2 * Λ.card : ℕ) : ZMod p) ≠ 0 := by
  classical
  obtain ⟨_, T₀, -, hT₀⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  set Λ₀ := (T₀ ∪ T₀.image (·⁻¹)).erase 1
  have hgen : Subgroup.closure (Λ₀ : Set G) = ⊤ := by
    rw [eq_top_iff, ← hT₀, Subgroup.closure_le]
    intro s hs
    by_cases h1 : s = 1
    · rw [h1]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨h1, Finset.mem_union_left _ hs⟩)
  have hsymm : ∀ x ∈ Λ₀, x⁻¹ ∈ Λ₀ := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_erase.mpr ⟨inv_ne_one.mpr h1, ?_⟩
    rcases Finset.mem_union.mp h2 with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [inv_inv]
      exact Finset.mem_union_left _ hy
  have h1 : (1 : G) ∉ Λ₀ := Finset.notMem_erase 1 _
  by_cases hp0 : ((2 * Λ₀.card : ℕ) : ZMod p) = 0
  · obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective hτ).exists_notMem_finset Λ₀
    have hinv : (τ m)⁻¹ ∉ Λ₀ := fun h => hm (inv_inv (τ m) ▸ hsymm _ h)
    have hne : τ m ≠ (τ m)⁻¹ := fun h => hτ2 m (mul_eq_one_iff_eq_inv.mpr h)
    have hne1 : τ m ≠ 1 := fun h => hτ2 m (by rw [h, one_mul])
    refine ⟨insert (τ m) (insert (τ m)⁻¹ Λ₀), ?_, ?_, ?_, ?_⟩
    · rw [eq_top_iff, ← hgen]
      exact Subgroup.closure_mono fun x hx => by simp [Finset.mem_coe.mp hx]
    · intro x hx
      simp only [Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (inv_inv _)
      · exact Or.inr (Or.inr (hsymm x hx))
    · simp only [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hne1, fun h => hne1 (inv_eq_one.mp h.symm), h1⟩
    · rw [Finset.card_insert_of_notMem (by simp [hne, hm]), Finset.card_insert_of_notMem hinv]
      have e : ((2 * (Λ₀.card + 1 + 1) : ℕ) : ZMod p) = ((2 * Λ₀.card : ℕ) : ZMod p) +
          ((4 : ℕ) : ZMod p) := by
        push_cast
        ring
      rw [e, hp0, zero_add, Ne, CharP.cast_eq_zero_iff (ZMod p) p]
      intro h4
      have h2 : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (n := 2) (by norm_num; exact h4)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)
  · exact ⟨Λ₀, hgen, hsymm, h1, hp0⟩

end B0080
