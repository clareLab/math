module

public import B0017.CarryEquiv

@[expose] public section

namespace B0145.Fano

open B0017.Statements B0017.Z4Cube Finset

noncomputable section

abbrev Ambient (E : Type) := W × Fin 4 × E

abbrev Digits (E : Type) := (V × Fin 2 × Fin 2) × E

variable {E : Type} [AddCommGroup E]

def digitVec (u : V) (c : Fin 2) : Digits E := ((u, 0, c), 0)

theorem digitVec_add (u u' : V) (c c' : Fin 2) :
    (digitVec (u + u') (c + c') : Digits E) = digitVec u c + digitVec u' c' := by
  simp only [digitVec, Prod.mk_add_mk, add_zero]

theorem digitVec_zero : (digitVec 0 0 : Digits E) = 0 := rfl

theorem bits_two : ∀ a : Fin 2 × Fin 2, a + a = 0 := by decide

theorem digits_two (exp : ∀ t : E, t + t = 0) (κ : Digits E) : κ + κ = 0 :=
  Prod.ext (Prod.ext (twice κ.1.1) (bits_two κ.1.2)) (exp κ.2)

theorem pair_two (exp : ∀ t : E, t + t = 0) (p : V × Digits E) : p + p = 0 :=
  Prod.ext (twice p.1) (digits_two exp p.2)

theorem digits_injective : ∀ y y' : W, low y = low y' → high y = high y' → y = y' := by
  decide +kernel

theorem digits_surjective : ∀ u h : V, ∃ y : W, low y = u ∧ high y = h := by decide +kernel

theorem quarter_injective : ∀ z z' : Fin 4, lo z = lo z' → hi z = hi z' → z = z' := by decide

theorem quarter_surjective : ∀ a b : Fin 2, ∃ z : Fin 4, lo z = a ∧ hi z = b := by decide

theorem lo_add : ∀ a b : Fin 4, lo (a + b) = lo a + lo b := by decide

theorem hi_add : ∀ a b : Fin 4, hi (a + b) = hi a + hi b + lo a * lo b := by decide

theorem lo_double : ∀ a : Fin 4, lo (a + a) = 0 := by decide

theorem lo_two : lo 2 = 0 := by decide

def toDigits (g : Ambient E) : V × Digits E := (low g.1, ((high g.1, lo g.2.1, hi g.2.1), g.2.2))

omit [AddCommGroup E] in
theorem toDigits_bijective : Function.Bijective (toDigits (E := E)) := by
  constructor
  · rintro ⟨y, z, e⟩ ⟨y', z', e'⟩ h
    simp only [toDigits, Prod.mk.injEq] at h
    obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := h
    rw [digits_injective y y' h1 h2, quarter_injective z z' h3 h4, h5]
  · rintro ⟨u, ⟨h, a, b⟩, e⟩
    obtain ⟨y, hy1, hy2⟩ := digits_surjective u h
    obtain ⟨z, hz1, hz2⟩ := quarter_surjective a b
    exact ⟨(y, z, e), by simp only [toDigits, hy1, hy2, hz1, hz2]⟩

def digitsEquiv (E : Type) [AddCommGroup E] : Ambient E ≃ V × Digits E :=
  Equiv.ofBijective toDigits toDigits_bijective

theorem digitsEquiv_apply (g : Ambient E) : digitsEquiv E g = toDigits g := rfl

theorem digits_zero : ((high (0 : W), lo (0 : Fin 4), hi (0 : Fin 4)) : V × Fin 2 × Fin 2) = 0 := by
  decide

theorem digits_delta :
    ((high (0 : W), lo (2 : Fin 4), hi (2 : Fin 4)) : V × Fin 2 × Fin 2) = (0, 0, 1) := by
  decide

theorem digitsEquiv_zero : digitsEquiv E 0 = 0 :=
  Prod.ext rfl (Prod.ext digits_zero rfl)

theorem symm_zero : (digitsEquiv E).symm 0 = 0 := by
  rw [Equiv.symm_apply_eq, digitsEquiv_zero]

theorem low_symm (p : V × Digits E) : low ((digitsEquiv E).symm p).1 = p.1 :=
  congrArg Prod.fst ((digitsEquiv E).apply_symm_apply p)

theorem proj_symm (p : V × Digits E) : proj ((digitsEquiv E).symm p) = p.1 := low_symm p

theorem lo_symm (p : V × Digits E) : lo ((digitsEquiv E).symm p).2.1 = p.2.1.2.1 :=
  congrArg (fun q : V × Digits E => q.2.1.2.1) ((digitsEquiv E).apply_symm_apply p)

theorem digitsEquiv_add (g g' : Ambient E) :
    digitsEquiv E (g + g') = digitsEquiv E g + digitsEquiv E g' +
      (0, digitVec (carry (low g.1) (low g'.1)) (lo g.2.1 * lo g'.2.1)) := by
  simp only [digitsEquiv_apply, toDigits, digitVec, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
    low_add, high_add, lo_add, hi_add, add_zero]

theorem carry_zero : ∀ u : V, carry u 0 = 0 := by decide

theorem carry_self : ∀ u : V, carry u u = u := by decide

theorem mul_self_bit : ∀ a : Fin 2, a * a = a := by decide

theorem digitsEquiv_double (exp : ∀ t : E, t + t = 0) (g : Ambient E) :
    digitsEquiv E (g + g) = (0, digitVec (low g.1) (lo g.2.1)) := by
  rw [digitsEquiv_add, pair_two exp, zero_add, carry_self, mul_self_bit]

theorem digitsEquiv_delta : digitsEquiv E ((0 : W), (2 : Fin 4), (0 : E)) = (0, digitVec 0 1) :=
  Prod.ext rfl (Prod.ext digits_delta rfl)

def kerEquiv (E : Type) [AddCommGroup E] : ↥(proj (E := Fin 4 × E)).ker ≃ Digits E where
  toFun g := (digitsEquiv E g.1).2
  invFun κ := ⟨(digitsEquiv E).symm (0, κ), low_symm (0, κ)⟩
  left_inv g := by
    apply Subtype.ext
    apply (digitsEquiv E).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext g.2.symm rfl
  right_inv κ := by
    change ((digitsEquiv E) ((digitsEquiv E).symm (0, κ))).2 = κ
    rw [Equiv.apply_symm_apply]

theorem kerEquiv_add (g g' : ↥(proj (E := Fin 4 × E)).ker) :
    kerEquiv E (g + g') = kerEquiv E g + kerEquiv E g' + digitVec 0 (lo g.1.2.1 * lo g'.1.2.1) := by
  have h : low g.1.1 = 0 := g.2
  have h' : low g'.1.1 = 0 := g'.2
  change (digitsEquiv E (g.1 + g'.1)).2 = _
  rw [digitsEquiv_add, h, h', carry_zero]
  rfl

theorem bit_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide

theorem carryCompatible (exp : ∀ t : E, t + t = 0) : CarryCompatibleEquiv 2 (kerEquiv E) := by
  refine ⟨by norm_num, fun κ => by rw [two_nsmul]; exact digits_two exp κ, ?_, ?_⟩
  · change (digitsEquiv E 0).2 = 0
    rw [digitsEquiv_zero]
    rfl
  · intro x y
    refine ⟨(lo x.1.2.1 * lo y.1.2.1).val, 0, ?_⟩
    rcases bit_cases (lo x.1.2.1 * lo y.1.2.1) with c | c
    · rw [c]
      simp only [Fin.val_zero, zero_nsmul, add_zero, nsmul_zero]
      rw [kerEquiv_add, c, digitVec_zero, add_zero]
    · have hx : lo x.1.2.1 = 1 := (show ∀ a b : Fin 2, a * b = 1 → a = 1 by decide) _ _ c
      rw [c]
      simp only [Fin.val_one, one_nsmul, zero_nsmul, add_zero, two_nsmul]
      rw [kerEquiv_add, kerEquiv_add, kerEquiv_add, c, hx]
      have z : lo (x + y).1.2.1 * lo (x + x).1.2.1 = 0 := by
        change _ * lo (x.1.2.1 + x.1.2.1) = 0
        rw [lo_double, mul_zero]
      rw [z, digitVec_zero, add_zero, mul_self_bit]
      have key : ∀ a b c : Digits E, a + b + c + (a + a + c) = a + b := fun a b c => by
        rw [show a + b + c + (a + a + c) = a + b + (a + a) + (c + c) by abel, digits_two exp,
          digits_two exp, add_zero, add_zero]
      exact key _ _ _

variable (exp : ∀ t : E, t + t = 0)

def U (H : Label → AddSubgroup (Ambient E)) (x : Label) : AddSubgroup (Digits E) :=
  (carryCompatible exp).image (kerRestrict H x)

theorem mem_U {H : Label → AddSubgroup (Ambient E)} {x : Label} {κ : Digits E} :
    κ ∈ U exp H x ↔ (digitsEquiv E).symm (0, κ) ∈ H x := by
  change κ ∈ (kerEquiv E) '' (kerRestrict H x : Set _) ↔ _
  constructor
  · rintro ⟨g, hg, rfl⟩
    have e : (0, kerEquiv E g) = digitsEquiv E g.1 := Prod.ext g.2.symm rfl
    rw [e, Equiv.symm_apply_apply]
    exact hg
  · intro h
    exact ⟨(kerEquiv E).symm κ, h, (kerEquiv E).apply_symm_apply κ⟩

theorem card_split (H : Label → AddSubgroup (Ambient E)) (s : Finset Label) :
    Nat.card ↥(s.inf H) = Nat.card ↥(projImage (s.inf H)) * Nat.card ↥(s.inf (U exp H)) := by
  rw [kerRestrict_card]
  congr 1
  apply Nat.card_congr
  apply (kerEquiv E).subtypeEquiv
  intro g
  rw [mem_meet, mem_meet]
  exact forall_congr' fun i => forall_congr' fun _ => (kerEquiv E).injective.mem_set_image.symm

include exp in
theorem full_mixed [Finite E] {H : Label → AddSubgroup (Ambient E)} (al : Aligned H)
    (full : FullPairs H) : IsMixedRepresentable (logIndex 2 H) := by
  have bin := (carryCompatible exp).realize (kerRestrict H)
  rcases models (retained H) with ⟨v, ok⟩ | ⟨v, ok⟩
  · have eq := logIndex_split al full ok
    rw [Nat.card_eq_fintype_card, ZMod.card] at eq
    exact Or.inr ⟨_, _, bin, Or.inl (of_exponent _ (by
      intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul])), eq⟩
  · have eq := logIndex_split al full ok
    rw [Nat.card_eq_fintype_card, ZMod.card] at eq
    exact Or.inr ⟨_, _, bin, Or.inr (of_exponent _ (by
      intro x; rw [← Nat.cast_smul_eq_nsmul (ZMod 7), ZMod.natCast_self, zero_smul])), eq⟩

end

end B0145.Fano
