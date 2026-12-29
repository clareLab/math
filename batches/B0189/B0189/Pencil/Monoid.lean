module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0189.Pencil

variable {M : Type*} [AddCommMonoid M]

omit [AddCommMonoid M] in
theorem rel_of_eq {R : M → M → Prop} {a b a' b' : M} (h : R a b) (ha : a = a') (hb : b = b') :
    R a' b' :=
  ha ▸ hb ▸ h

theorem nsmul_nsmul (n m : ℕ) (a : M) : n • m • a = (n * m) • a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, Nat.succ_mul, add_nsmul]

structure MonoidPreorder (R : M → M → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c
  add_right : ∀ {a b} c, R a b → R (a + c) (b + c)
  cancel : ∀ {a b} c, R (a + c) (b + c) → R a b
  zero_le : ∀ a, R 0 a

namespace MonoidPreorder

variable {R : M → M → Prop} (hR : MonoidPreorder R)
include hR

theorem add_left {a b : M} (c : M) (h : R a b) : R (c + a) (c + b) :=
  rel_of_eq (hR.add_right c h) (add_comm a c) (add_comm b c)

theorem add {a b c d : M} (h₁ : R a b) (h₂ : R c d) : R (a + c) (b + d) :=
  hR.trans (hR.add_right c h₁) (hR.add_left b h₂)

theorem nsmul {a b : M} (h : R a b) (n : ℕ) : R (n • a) (n • b) := by
  induction n with
  | zero => exact rel_of_eq (hR.refl 0) (zero_nsmul a).symm (zero_nsmul b).symm
  | succ n ih => exact rel_of_eq (hR.add ih h) (succ_nsmul a n).symm (succ_nsmul b n).symm

theorem le_add_right (a c : M) : R a (a + c) :=
  rel_of_eq (hR.add_left a (hR.zero_le c)) (add_zero a) rfl

theorem le_nsmul_of_pos (u : M) {n : ℕ} (hn : 0 < n) : R u (n • u) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact rel_of_eq (hR.le_add_right u (k • u)) rfl (succ_nsmul' u k).symm

theorem le_of_nsmul_le {u : M} (hu : ¬ R u 0) {m n : ℕ} (h : R (m • u) (n • u)) : m ≤ n := by
  by_contra hlt
  obtain ⟨k, hk⟩ : ∃ k, m = (k + 1) + n := ⟨m - n - 1, by omega⟩
  rw [hk, add_nsmul] at h
  have h' : R ((k + 1) • u) 0 := hR.cancel (n • u) (rel_of_eq h rfl (zero_add _).symm)
  exact hu (hR.trans (hR.le_nsmul_of_pos u (Nat.succ_pos k)) h')

end MonoidPreorder

def adjoin (R : M → M → Prop) (x y a b : M) : Prop :=
  ∃ k : ℕ, R (a + k • y) (b + k • x)

section Adjoin

variable {R : M → M → Prop} (hR : MonoidPreorder R)
include hR

theorem MonoidPreorder.adjoin_preorder (x y : M) : MonoidPreorder (adjoin R x y) where
  refl a := ⟨0, by simpa using hR.refl a⟩
  trans := by
    rintro a b c ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have h₁ := hR.add_right (l • y) hk
    have h₂ := hR.add_right (k • x) hl
    have h₃ := hR.trans h₁ (rel_of_eq h₂ (by abel) rfl)
    exact rel_of_eq h₃ (by rw [add_nsmul]; abel) (by rw [add_nsmul]; abel)
  add_right := by
    rintro a b c ⟨k, hk⟩
    exact ⟨k, rel_of_eq (hR.add_right c hk) (by abel) (by abel)⟩
  cancel := by
    rintro a b c ⟨k, hk⟩
    exact ⟨k, hR.cancel c (rel_of_eq hk (by abel) (by abel))⟩
  zero_le a := ⟨0, by simpa using hR.zero_le a⟩

omit hR in
theorem le_adjoin (x y : M) {a b : M} (h : R a b) : adjoin R x y a b :=
  ⟨0, by simpa using h⟩

theorem MonoidPreorder.adjoin_self (x y : M) : adjoin R x y x y :=
  ⟨1, rel_of_eq (hR.refl (x + y)) (by rw [one_nsmul]) (by rw [one_nsmul, add_comm])⟩

end Adjoin

def Admissible (R₀ : M → M → Prop) (u : M) (R : M → M → Prop) : Prop :=
  MonoidPreorder R ∧ (∀ a b, R₀ a b → R a b) ∧ ¬ R u 0

theorem admissible_chain {R₀ : M → M → Prop} {u : M} (c : Set (M → M → Prop))
    (hcs : c ⊆ {R | Admissible R₀ u R}) (hc : IsChain (· ≤ ·) c) {y : M → M → Prop}
    (hy : y ∈ c) : ∃ ub ∈ {R | Admissible R₀ u R}, ∀ z ∈ c, z ≤ ub := by
  refine ⟨fun a b => ∃ R ∈ c, R a b, ?_, fun z hz a b h => ⟨z, hz, h⟩⟩
  have hs : ∀ {R}, R ∈ c → Admissible R₀ u R := fun h => hcs h
  refine ⟨{ refl := fun a => ⟨y, hy, (hs hy).1.refl a⟩
            trans := ?_
            add_right := ?_
            cancel := ?_
            zero_le := fun a => ⟨y, hy, (hs hy).1.zero_le a⟩ },
    fun a b h => ⟨y, hy, (hs hy).2.1 a b h⟩, ?_⟩
  · rintro a b d ⟨R₁, h₁, r₁⟩ ⟨R₂, h₂, r₂⟩
    rcases hc.total h₁ h₂ with h₁₂ | h₂₁
    · exact ⟨R₂, h₂, (hs h₂).1.trans (h₁₂ _ _ r₁) r₂⟩
    · exact ⟨R₁, h₁, (hs h₁).1.trans r₁ (h₂₁ _ _ r₂)⟩
  · rintro a b d ⟨R, h, r⟩
    exact ⟨R, h, (hs h).1.add_right d r⟩
  · rintro a b d ⟨R, h, r⟩
    exact ⟨R, h, (hs h).1.cancel d r⟩
  · rintro ⟨R, h, r⟩
    exact (hs h).2.2 r

theorem exists_total_admissible {R₀ : M → M → Prop} {u : M} (h₀ : Admissible R₀ u R₀) :
    ∃ T, Admissible R₀ u T ∧ ∀ a b, T a b ∨ T b a := by
  obtain ⟨T, -, hT⟩ := zorn_le_nonempty₀ {R | Admissible R₀ u R}
    (fun c hcs hc y hy => admissible_chain c hcs hc hy) R₀ h₀
  refine ⟨T, hT.prop, fun a b => ?_⟩
  by_contra hab
  rw [not_or] at hab
  have hP := hT.prop.1
  have key : ∀ x y, ¬ T x y → ∃ k : ℕ, T (u + k • y) (0 + k • x) := by
    intro x y hxy
    by_contra hk
    have hE : Admissible R₀ u (adjoin T x y) :=
      ⟨hP.adjoin_preorder x y, fun a b h => le_adjoin x y (hT.prop.2.1 a b h), fun h => hk h⟩
    exact hxy (hT.2 hE (fun a b h => le_adjoin x y h) x y (hP.adjoin_self x y))
  obtain ⟨k, hk⟩ := key a b hab.1
  obtain ⟨l, hl⟩ := key b a hab.2
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hT.prop.2.2 (rel_of_eq hk (by simp) (by simp))
  have h₁ := hP.nsmul hk l
  have h₂ := hP.nsmul hl k
  have h₃ := hP.add h₁ h₂
  have h₄ : T ((l + k) • u) 0 := by
    refine hP.cancel ((k * l) • a + (k * l) • b) (rel_of_eq h₃ ?_ ?_)
    · simp only [nsmul_add, nsmul_nsmul, add_nsmul, mul_comm l k]
      abel
    · simp only [nsmul_nsmul, zero_add, mul_comm l k]
  exact hT.prop.2.2 (hP.trans (hP.le_nsmul_of_pos u (by omega)) h₄)

theorem cast_pred_le (m : ℕ) : (m : ℝ) - 1 ≤ ((m - 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with e | p
  · simp [e]
  · rw [Nat.cast_sub p, Nat.cast_one]

noncomputable def value (T : M → M → Prop) (u a : M) : ℝ :=
  sInf {r : ℝ | ∃ m b : ℕ, 0 < b ∧ T (b • a) (m • u) ∧ r = m / b}

section Value

variable {T : M → M → Prop} (hT : MonoidPreorder T) {u : M} (hu : ¬ T u 0)
  (hunit : ∀ a, ∃ n : ℕ, T a (n • u))

include hunit in
theorem value_set_nonempty (a : M) :
    {r : ℝ | ∃ m b : ℕ, 0 < b ∧ T (b • a) (m • u) ∧ r = m / b}.Nonempty := by
  obtain ⟨n, hn⟩ := hunit a
  exact ⟨_, n, 1, Nat.one_pos, rel_of_eq hn (one_nsmul a).symm rfl, rfl⟩

theorem value_set_bddBelow (T : M → M → Prop) (u a : M) :
    BddBelow {r : ℝ | ∃ m b : ℕ, 0 < b ∧ T (b • a) (m • u) ∧ r = m / b} := by
  refine ⟨0, ?_⟩
  rintro r ⟨m, b, -, -, rfl⟩
  positivity

theorem value_le (a : M) {m b : ℕ} (hb : 0 < b) (h : T (b • a) (m • u)) :
    value T u a ≤ m / b :=
  csInf_le (value_set_bddBelow T u a) ⟨m, b, hb, h, rfl⟩

include hT hu hunit in
theorem le_value (a : M) {m b : ℕ} (hb : 0 < b) (h : T (m • u) (b • a)) :
    (m : ℝ) / b ≤ value T u a := by
  refine le_csInf (value_set_nonempty hunit a) ?_
  rintro r ⟨m', b', hb', h', rfl⟩
  have h₁ := hT.nsmul h b'
  have h₂ := hT.nsmul h' b
  have h₃ : T ((b' * m) • u) ((b * m') • u) := by
    have k₁ : T ((b' * m) • u) ((b' * b) • a) :=
      rel_of_eq h₁ (nsmul_nsmul _ _ _) (nsmul_nsmul _ _ _)
    have k₂ : T ((b' * b) • a) ((b * m') • u) :=
      rel_of_eq h₂ (by rw [nsmul_nsmul, mul_comm]) (nsmul_nsmul _ _ _)
    exact hT.trans k₁ k₂
  have h₄ := hT.le_of_nsmul_le hu h₃
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hb')]
  have : ((b' * m : ℕ) : ℝ) ≤ ((b * m' : ℕ) : ℝ) := by exact_mod_cast h₄
  push_cast at this
  linarith

include hunit in
theorem value_nonneg (a : M) : 0 ≤ value T u a := by
  refine le_csInf (value_set_nonempty hunit a) ?_
  rintro r ⟨m, b, -, -, rfl⟩
  positivity

include hT hunit in
theorem value_mono {a a' : M} (h : T a a') : value T u a ≤ value T u a' := by
  refine le_csInf (value_set_nonempty hunit a') ?_
  rintro r ⟨m, b, hb, h', rfl⟩
  exact value_le a hb (hT.trans (hT.nsmul h b) h')

variable (htot : ∀ a b, T a b ∨ T b a)

include hT hu hunit htot in
theorem exists_approx (a : M) {b : ℕ} (hb : 0 < b) :
    ∃ m : ℕ, value T u a ≤ m / b ∧ (m : ℝ) / b ≤ value T u a + 1 / b ∧ T (b • a) (m • u) ∧
      (m = 0 ∨ T ((m - 1) • u) (b • a)) := by
  classical
  have hex : ∃ m : ℕ, T (b • a) (m • u) := hunit (b • a)
  refine ⟨Nat.find hex, value_le a hb (Nat.find_spec hex), ?_, Nat.find_spec hex, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      have := value_nonneg hunit (T := T) a
      have : (0 : ℝ) ≤ 1 / b := by positivity
      simp only [Nat.cast_zero, zero_div]
      linarith
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
      have hrev : T ((Nat.find hex - 1) • u) (b • a) := (htot _ _).resolve_right hmin
      have := le_value hT hu hunit a hb hrev
      have hcast : ((Nat.find hex - 1 : ℕ) : ℝ) = (Nat.find hex : ℝ) - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hcast, sub_div] at this
      linarith
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr ((htot _ _).resolve_right (Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)))

include hT hu hunit htot in
theorem value_add (a a' : M) : value T u (a + a') = value T u a + value T u a' := by
  have key : ∀ b : ℕ, 0 < b →
      |value T u (a + a') - (value T u a + value T u a')| ≤ 2 / b := by
    intro b hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    obtain ⟨m₁, h₁, h₁', t₁, l₁⟩ := exists_approx hT hu hunit htot a hb
    obtain ⟨m₂, h₂, h₂', t₂, l₂⟩ := exists_approx hT hu hunit htot a' hb
    have up : value T u (a + a') ≤ (m₁ + m₂ : ℕ) / b :=
      value_le (a + a') hb
        (rel_of_eq (hT.add t₁ t₂) (nsmul_add _ _ _).symm (add_nsmul _ _ _).symm)
    push_cast at up
    rw [add_div] at up
    have low : value T u a + value T u a' ≤ value T u (a + a') + 2 / b := by
      have h2 : (0 : ℝ) ≤ 2 / b := by positivity
      rcases l₁ with e₁ | lo₁
      · have hz : value T u a ≤ 0 := by simpa [e₁] using h₁
        have := value_mono hT hunit (u := u) (hT.add (hT.zero_le a) (hT.refl a'))
        rw [zero_add] at this
        linarith
      rcases l₂ with e₂ | lo₂
      · have hz : value T u a' ≤ 0 := by simpa [e₂] using h₂
        have := value_mono hT hunit (u := u) (hT.add (hT.refl a) (hT.zero_le a'))
        rw [add_zero] at this
        linarith
      have := le_value hT hu hunit (a + a') hb
        (rel_of_eq (hT.add lo₁ lo₂) (add_nsmul _ _ _).symm (nsmul_add _ _ _).symm)
      have c₁ := cast_pred_le m₁
      have c₂ := cast_pred_le m₂
      rw [Nat.cast_add, add_div] at this
      have e₁ : (m₁ : ℝ) / b - 1 / b ≤ ((m₁ - 1 : ℕ) : ℝ) / b := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right c₁ hb'.le
      have e₂ : (m₂ : ℝ) / b - 1 / b ≤ ((m₂ - 1 : ℕ) : ℝ) / b := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right c₂ hb'.le
      have : (2 : ℝ) / b = 1 / b + 1 / b := by ring
      linarith
    have h2b : (2 : ℝ) / b = 1 / b + 1 / b := by ring
    rw [abs_le]
    constructor <;> linarith
  by_contra hne
  have hpos : 0 < |value T u (a + a') - (value T u a + value T u a')| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨b, hb⟩ := exists_nat_gt (2 / |value T u (a + a') - (value T u a + value T u a')|)
  have hb0 : 0 < b := by
    have : (0 : ℝ) < b := lt_of_le_of_lt (by positivity) hb
    exact_mod_cast this
  have := key b hb0
  rw [div_lt_iff₀ hpos] at hb
  rw [le_div_iff₀ (by exact_mod_cast hb0)] at this
  linarith

include hT hu hunit in
theorem value_unit : value T u u = 1 := by
  apply le_antisymm
  · simpa using value_le (T := T) (u := u) u Nat.one_pos (hT.refl (1 • u))
  · simpa using le_value hT hu hunit u Nat.one_pos (hT.refl (1 • u))

end Value

theorem exists_monotone_hom {R : M → M → Prop} (hR : MonoidPreorder R) {u : M} (hu : ¬ R u 0)
    (hunit : ∀ a, ∃ n : ℕ, R a (n • u)) (q : M) (r : ℝ)
    (hr : ∀ m b : ℕ, 0 < b → R (b • q) (m • u) → r * b ≤ m) :
    ∃ f : M →+ ℝ, (∀ a b, R a b → f a ≤ f b) ∧ f u = 1 ∧ r ≤ f q := by
  let R₀ : M → M → Prop := fun a b => ∃ m c : ℕ, (m = 0 ∧ c = 0 ∨ 0 < c ∧ (m : ℝ) < r * c) ∧
    R (a + c • q) (b + m • u)
  have hR₀ : MonoidPreorder R₀ :=
    { refl := fun a => ⟨0, 0, Or.inl ⟨rfl, rfl⟩, by simpa using hR.refl a⟩
      trans := by
        rintro a b d ⟨m₁, c₁, g₁, h₁⟩ ⟨m₂, c₂, g₂, h₂⟩
        refine ⟨m₁ + m₂, c₁ + c₂, ?_, ?_⟩
        · rcases g₁ with ⟨rfl, rfl⟩ | ⟨p₁, l₁⟩ <;> rcases g₂ with ⟨rfl, rfl⟩ | ⟨p₂, l₂⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨by omega, by simpa using l₂⟩
          · exact Or.inr ⟨by omega, by simpa using l₁⟩
          · refine Or.inr ⟨by omega, ?_⟩
            push_cast
            linarith
        · have k₁ := hR.add_right (c₂ • q) h₁
          have k₂ := hR.add_right (m₁ • u) h₂
          refine hR.trans (rel_of_eq k₁ (by rw [add_nsmul]; abel) rfl)
            (hR.trans (rel_of_eq (hR.refl _) rfl (by abel)) (rel_of_eq k₂ rfl ?_))
          rw [add_nsmul]; abel
      add_right := by
        rintro a b d ⟨m, c, g, h⟩
        exact ⟨m, c, g, rel_of_eq (hR.add_right d h) (by abel) (by abel)⟩
      cancel := by
        rintro a b d ⟨m, c, g, h⟩
        exact ⟨m, c, g, hR.cancel d (rel_of_eq h (by abel) (by abel))⟩
      zero_le := fun a => ⟨0, 0, Or.inl ⟨rfl, rfl⟩, rel_of_eq (hR.zero_le a) (by simp) (by simp)⟩ }
  have hle : ∀ a b, R a b → R₀ a b := fun a b h =>
    ⟨0, 0, Or.inl ⟨rfl, rfl⟩, rel_of_eq h (by simp) (by simp)⟩
  have hu₀ : ¬ R₀ u 0 := by
    rintro ⟨m, c, g, h⟩
    rcases g with ⟨rfl, rfl⟩ | ⟨p, l⟩
    · exact hu (rel_of_eq h (by simp) (by simp))
    · have h' : R (c • q) (m • u) := by
        refine hR.trans (rel_of_eq (hR.le_add_right (c • q) u) rfl (add_comm _ _)) ?_
        exact rel_of_eq h rfl (zero_add _)
      have := hr m c p h'
      linarith
  obtain ⟨T, ⟨hT, hT₀, huT⟩, htot⟩ := exists_total_admissible (R₀ := R₀) (u := u)
    ⟨hR₀, fun a b h => h, hu₀⟩
  have hunitT : ∀ a, ∃ n : ℕ, T a (n • u) := fun a =>
    (hunit a).imp fun n h => hT₀ _ _ (hle _ _ h)
  let f : M →+ ℝ :=
    { toFun := value T u
      map_zero' := by
        apply le_antisymm
        · simpa using value_le (T := T) (u := u) (m := 0) (0 : M) Nat.one_pos
            (rel_of_eq (hT.refl 0) (by simp) (by simp))
        · exact value_nonneg hunitT 0
      map_add' := value_add hT huT hunitT htot }
  refine ⟨f, fun a b h => value_mono hT hunitT (hT₀ _ _ (hle _ _ h)), value_unit hT huT hunitT, ?_⟩
  show r ≤ value T u q
  refine le_csInf (value_set_nonempty hunitT q) ?_
  rintro s ⟨m', b', hb', h', rfl⟩
  by_contra hlt
  rw [not_le, div_lt_iff₀ (by exact_mod_cast hb')] at hlt
  have hgap : 0 < r * b' - m' := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r * b' - m'))
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN' : (N * m' + 1 : ℝ) < r * (N * b') := by
    rw [div_lt_iff₀ hgap] at hN
    nlinarith
  have hrel : T ((N * m' + 1) • u) ((N * b') • q) := by
    refine hT₀ _ _ ⟨N * m' + 1, N * b', Or.inr ⟨?_, by exact_mod_cast hN'⟩, ?_⟩
    · have : 0 < N := by exact_mod_cast hNpos
      positivity
    · exact rel_of_eq (hR.refl _) (add_comm _ _) rfl
  have h₂ := hT.nsmul h' N
  have h₃ : T ((N * m' + 1) • u) ((N * m') • u) :=
    hT.trans hrel (rel_of_eq h₂ (nsmul_nsmul _ _ _) (nsmul_nsmul _ _ _))
  have := hT.le_of_nsmul_le huT h₃
  omega

end B0189.Pencil
