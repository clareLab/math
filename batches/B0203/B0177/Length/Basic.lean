module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Card

@[expose] public section

namespace B0177

open LinearMap Submodule

variable {R : Type*} [Ring R] {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

theorem card_eq_card_inf_ker_mul_card_map [Finite V] (f : V →ₗ[R] W) (S : Submodule R V) :
    Nat.card S = Nat.card ↥(S ⊓ ker f) * Nat.card ↥(S.map f) := by
  have h1 : Nat.card ↥(ker (f.domRestrict S)) = Nat.card ↥(S ⊓ ker f) := Nat.card_congr
    { toFun := fun x => ⟨x.1.1, Submodule.mem_inf.2 ⟨x.1.2, mem_ker.2 (mem_ker.1 x.2)⟩⟩
      invFun := fun x => ⟨⟨x.1, (Submodule.mem_inf.1 x.2).1⟩,
        mem_ker.2 (mem_ker.1 (Submodule.mem_inf.1 x.2).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [(ker (f.domRestrict S)).card_eq_card_quotient_mul_card,
    Nat.card_congr (f.domRestrict S).quotKerEquivRange.toEquiv, h1, range_domRestrict]

theorem card_prod_eq (S : Submodule R V) (T : Submodule R W) :
    Nat.card ↥(S.prod T) = Nat.card S * Nat.card T := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x =>
        (⟨x.1.1, (Submodule.mem_prod.1 x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.1 x.2).2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), Submodule.mem_prod.2 ⟨x.1.2, x.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def logCard (p : ℕ) (S : Submodule R V) : ℕ := Nat.log p (Nat.card S)

variable {p : ℕ} [hp : Fact p.Prime]

theorem card_eq_pow_logCard [Finite V] (hV : ∃ k, Nat.card V = p ^ k) (S : Submodule R V) :
    Nat.card S = p ^ logCard p S := by
  obtain ⟨k, hk⟩ := hV
  have hd : Nat.card S ∣ p ^ k := hk ▸ AddSubgroup.card_addSubgroup_dvd_card S.toAddSubgroup
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 hd
  rw [logCard, hj, Nat.log_pow hp.out.one_lt]

omit [AddCommGroup V] hp in
theorem pow_card_prod {k : ℕ} (hk : Nat.card V = p ^ k) : ∃ j, Nat.card (V × V) = p ^ j :=
  ⟨k + k, by rw [Nat.card_prod, hk, pow_add]⟩

theorem logCard_eq_add [Finite V] [Finite W] (hV : ∃ k, Nat.card V = p ^ k)
    (hW : ∃ k, Nat.card W = p ^ k) (f : V →ₗ[R] W) (S : Submodule R V) :
    logCard p S = logCard p (S ⊓ ker f) + logCard p (S.map f) := by
  have h := card_eq_card_inf_ker_mul_card_map f S
  rw [card_eq_pow_logCard hV, card_eq_pow_logCard hV, card_eq_pow_logCard hW, ← pow_add] at h
  exact Nat.pow_right_injective hp.out.two_le h

theorem logCard_mono [Finite V] (hV : ∃ k, Nat.card V = p ^ k) {S T : Submodule R V}
    (h : S ≤ T) : logCard p S ≤ logCard p T := by
  have hc : Nat.card S ≤ Nat.card T :=
    Nat.card_le_card_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  rw [card_eq_pow_logCard hV, card_eq_pow_logCard hV] at hc
  exact (pow_le_pow_iff_right₀ hp.out.one_lt).1 hc

omit hp in
theorem logCard_bot : logCard p (⊥ : Submodule R V) = 0 := by
  rw [logCard, Nat.card_unique, Nat.log_one_right]

theorem eq_bot_of_logCard_eq_zero [Finite V] (hV : ∃ k, Nat.card V = p ^ k) {S : Submodule R V}
    (h : logCard p S = 0) : S = ⊥ := by
  have hc : Nat.card S = 1 := by rw [card_eq_pow_logCard hV, h, pow_zero]
  have : Subsingleton S := (Nat.card_eq_one_iff_unique.1 hc).1
  rw [Submodule.eq_bot_iff]
  intro x hx
  have := Subsingleton.elim (⟨x, hx⟩ : S) ⟨0, S.zero_mem⟩
  exact congrArg Subtype.val this

theorem logCard_prod [Finite V] [Finite W] (hV : ∃ k, Nat.card V = p ^ k)
    (hW : ∃ k, Nat.card W = p ^ k) (S : Submodule R V) (T : Submodule R W) :
    logCard p (S.prod T) = logCard p S + logCard p T := by
  have h := card_prod_eq S T
  obtain ⟨a, ha⟩ := hV
  obtain ⟨b, hb⟩ := hW
  have hVW : ∃ k, Nat.card (V × W) = p ^ k := ⟨a + b, by rw [Nat.card_prod, ha, hb, pow_add]⟩
  rw [card_eq_pow_logCard hVW, card_eq_pow_logCard ⟨a, ha⟩, card_eq_pow_logCard ⟨b, hb⟩,
    ← pow_add] at h
  exact Nat.pow_right_injective hp.out.two_le h

theorem eq_of_le_of_logCard_le [Finite V] (hV : ∃ k, Nat.card V = p ^ k) {S T : Submodule R V}
    (h : S ≤ T) (h' : logCard p T ≤ logCard p S) : S = T := by
  have hc : Nat.card T ≤ Nat.card S := by
    rw [card_eq_pow_logCard hV, card_eq_pow_logCard hV]
    exact Nat.pow_le_pow_right hp.out.pos h'
  apply SetLike.coe_injective
  exact Set.eq_of_subset_of_ncard_le h hc (Set.toFinite _)

theorem logCard_map_le [Finite V] [Finite W] (hV : ∃ k, Nat.card V = p ^ k)
    (hW : ∃ k, Nat.card W = p ^ k) (f : V →ₗ[R] W) (S : Submodule R V) :
    logCard p (S.map f) ≤ logCard p S := by
  rw [logCard_eq_add hV hW f S]
  exact Nat.le_add_left _ _

theorem logCard_map_eq [Finite V] [Finite W] (hV : ∃ k, Nat.card V = p ^ k)
    (hW : ∃ k, Nat.card W = p ^ k) (f : V →ₗ[R] W) {S : Submodule R V}
    (h : S ⊓ ker f = ⊥) : logCard p (S.map f) = logCard p S := by
  rw [logCard_eq_add hV hW f S, h, logCard_bot, zero_add]

omit hp in
theorem logCard_top [Finite V] : logCard p (⊤ : Submodule R V) = Nat.log p (Nat.card V) := by
  rw [logCard, Nat.card_congr Submodule.topEquiv.toEquiv]

theorem logCard_sup_of_inf_eq_bot [Finite V] (hV : ∃ k, Nat.card V = p ^ k)
    {S T : Submodule R V} (h : S ⊓ T = ⊥) :
    logCard p (S ⊔ T) = logCard p S + logCard p T := by
  obtain ⟨k, hk⟩ := hV
  have h2 := pow_card_prod hk
  have hmap : (S.prod T).map (LinearMap.coprod LinearMap.id LinearMap.id) = S ⊔ T := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_id]
  have hker : S.prod T ⊓ ker (LinearMap.coprod LinearMap.id LinearMap.id) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    obtain ⟨hp', hk'⟩ := Submodule.mem_inf.1 hxy
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.1 hp'
    have hsum : x + y = 0 := by simpa using hk'
    have hx' : x ∈ S ⊓ T := Submodule.mem_inf.2 ⟨hx, by
      rw [eq_neg_of_add_eq_zero_left hsum]; exact T.neg_mem hy⟩
    rw [h] at hx'
    have hx0 : x = 0 := (Submodule.mem_bot R).1 hx'
    subst hx0
    simp only [zero_add] at hsum
    simp [hsum]
  rw [← hmap, logCard_map_eq h2 ⟨k, hk⟩ _ hker, logCard_prod ⟨k, hk⟩ ⟨k, hk⟩]

end B0177
