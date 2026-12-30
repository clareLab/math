module

public import B0192.Rational.ExpansionTree
public import B0192.SkewLaurent.Polynomial

@[expose] public section

namespace B0192

noncomputable section

open RationalTerm

section RingHom

variable {E E' : Type*} [DivisionRing E] [DivisionRing E'] (ρ : E →+* E')

theorem extendedAdd_map (x y : Option E) :
    (extendedAdd x y).map ρ = extendedAdd (x.map ρ) (y.map ρ) := by
  cases x <;> cases y <;> simp [map_add]

theorem extendedMul_map (x y : Option E) :
    (extendedMul x y).map ρ = extendedMul (x.map ρ) (y.map ρ) := by
  cases x <;> cases y <;> simp [map_mul]

theorem extendedInv_map (hρ : Function.Injective ρ) (x : Option E) :
    (extendedInv x).map ρ = extendedInv (x.map ρ) := by
  cases x with
  | none => rfl
  | some a =>
    by_cases ha : a = 0
    · rw [ha, extendedInv_some_zero, Option.map_some, map_zero, extendedInv_some_zero]
      rfl
    · have hρa : ρ a ≠ 0 := (map_ne_zero_iff ρ hρ).2 ha
      rw [extendedInv_some_of_ne ha, Option.map_some, Option.map_some, extendedInv_some_of_ne hρa,
        map_inv₀]

variable {U : Type*} [Group U] (φ : U →* Eˣ)

mutual

theorem RationalTerm.value_map_ringHom (hρ : Function.Injective ρ) :
    ∀ t : RationalTerm U, t.value ((Units.map ρ.toMonoidHom).comp φ) = (t.value φ).map ρ
  | .mono m => RationalMonomial.value_map_ringHom hρ m
  | .add m t => by
    rw [value_add, value_add, RationalMonomial.value_map_ringHom hρ m,
      RationalTerm.value_map_ringHom hρ t, extendedAdd_map]

theorem RationalMonomial.value_map_ringHom (hρ : Function.Injective ρ) :
    ∀ m : RationalMonomial U, m.value ((Units.map ρ.toMonoidHom).comp φ) = (m.value φ).map ρ
  | .unit u => by
    rw [RationalMonomial.value_unit, RationalMonomial.value_unit, Option.map_some]
    rfl
  | .atom f m => by
    rw [RationalMonomial.value_atom, RationalMonomial.value_atom,
      RationalTerm.value_map_ringHom hρ f, RationalMonomial.value_map_ringHom hρ m,
      extendedMul_map, extendedInv_map ρ hρ]

end

end RingHom

variable {V : Type*} [Group V] (γ : MulAut V) {E : Type*} [DivisionRing E] (σ : RingAut E)
  (φ : V →* Eˣ) (ν : V)

theorem value_mapUnits_zpow (hφ : ∀ (k : ℤ) (v : V), (φ ((γ ^ k) v) : E) = (σ ^ k) (φ v))
    (k : ℤ) (a : RationalTerm V) :
    (a.mapUnits (γ ^ k).toMonoidHom).value φ = (a.value φ).map (σ ^ k) := by
  rw [value_mapUnits]
  have h : φ.comp (γ ^ k).toMonoidHom =
      (Units.map ((σ ^ k : RingAut E) : E →+* E).toMonoidHom).comp φ :=
    MonoidHom.ext fun v => Units.ext (hφ k v)
  rw [h]
  exact value_map_ringHom _ φ (σ ^ k).injective a

theorem coeffValue_add (x y : Option (RationalTerm V)) :
    coeffValue φ (coeffAdd x y) = extendedAdd (coeffValue φ x) (coeffValue φ y) := by
  cases x with
  | none => exact (extendedAdd_zero_left _).symm
  | some a =>
    cases y with
    | none => exact (extendedAdd_zero_right _).symm
    | some b => exact value_append φ a b

theorem coeffValue_mul_of {x y : Option (RationalTerm V)} {a b : E}
    (hx : coeffValue φ x = some a) (hy : coeffValue φ y = some b) :
    coeffValue φ (coeffMul x y) = some (a * b) := by
  cases x with
  | none =>
    have ha : a = 0 := (Option.some.inj hx).symm
    rw [ha, zero_mul]
    rfl
  | some c =>
    cases y with
    | none =>
      have hb : b = 0 := (Option.some.inj hy).symm
      rw [hb, mul_zero, coeffMul_none_right]
      rfl
    | some e =>
      show (c.mul e).value φ = _
      rw [value_mul]
      exact (congrArg₂ extendedMul hx hy).trans (extendedMul_some a b)

theorem coeffValue_twist (hφ : ∀ (k : ℤ) (v : V), (φ ((γ ^ k) v) : E) = (σ ^ k) (φ v)) (k : ℤ)
    (x : Option (RationalTerm V)) :
    coeffValue φ (twistCoeff γ k x) = (coeffValue φ x).map (σ ^ k) := by
  cases x with
  | none => exact congrArg some (map_zero _).symm
  | some a => exact value_mapUnits_zpow γ σ φ hφ k a

theorem coeffValue_map_mulLeft (hν : (φ ν : E) = -1) (x : Option (RationalTerm V)) :
    coeffValue φ (x.map (RationalTerm.mulLeft ν)) = (coeffValue φ x).map (fun e => -e) := by
  cases x with
  | none => exact congrArg some neg_zero.symm
  | some a =>
    show (a.mulLeft ν).value φ = (a.value φ).map _
    rw [value_mulLeft, hν]
    cases a.value φ with
    | none => rfl
    | some e => exact congrArg some (neg_one_mul e)

theorem coeffValue_sumRange_of {F : ℕ → Option (RationalTerm V)} {g : ℕ → E} :
    ∀ n, (∀ l < n, coeffValue φ (F l) = some (g l)) →
      coeffValue φ (coeffSumRange F n) = some (∑ l ∈ Finset.range n, g l)
  | 0, _ => rfl
  | n + 1, h => by
    rw [coeffSumRange, coeffValue_add, coeffValue_sumRange_of n fun l hl => h l (by omega),
      h n (by omega), extendedAdd_some, Finset.sum_range_succ]

theorem coeffValue_sumRange_eq_none {F : ℕ → Option (RationalTerm V)} :
    ∀ n, (∃ l < n, coeffValue φ (F l) = none) → coeffValue φ (coeffSumRange F n) = none
  | 0, ⟨_, hl, _⟩ => absurd hl (Nat.not_lt_zero _)
  | n + 1, ⟨l, hl, hF⟩ => by
    rw [coeffSumRange, coeffValue_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hlt | rfl
    · rw [coeffValue_sumRange_eq_none n ⟨l, hlt, hF⟩, extendedAdd_none_left]
    · rw [hF, extendedAdd_none_right]

theorem eq_some_getD_of_ne_none {x : Option E} (h : x ≠ none) : x = some (x.getD 0) := by
  cases x with
  | none => exact absurd rfl h
  | some _ => rfl

open Classical in
def seriesValue (S : RationalLaurentSeries V) : Option (SkewLaurentSeries E σ) :=
  if ∀ n, coeffValue φ (S.coeff n) ≠ none then
    some (SkewLaurentSeries.mk (fun n => (coeffValue φ (S.coeff n)).getD 0) ⟨S.order, fun n hn =>
      le_of_not_gt fun hlt => hn (by
        show (coeffValue φ (S.coeff n)).getD 0 = 0
        rw [S.coeff_of_lt n hlt]
        rfl)⟩)
  else none

theorem seriesValue_eq_some {S : RationalLaurentSeries V} {c : ℤ → E}
    (hc : ∀ n, coeffValue φ (S.coeff n) = some (c n)) :
    ∃ X : SkewLaurentSeries E σ, seriesValue σ φ S = some X ∧ ∀ n, X.coeff n = c n := by
  classical
  refine ⟨_, ite_eq_left fun n => by rw [hc n]; exact Option.some_ne_none _, fun n => ?_⟩
  refine (SkewLaurentSeries.coeff_mk _ _ n).trans ?_
  show (coeffValue φ (S.coeff n)).getD 0 = c n
  rw [hc n]
  rfl

theorem seriesValue_eq_none {S : RationalLaurentSeries V}
    (h : ∃ n, coeffValue φ (S.coeff n) = none) : seriesValue σ φ S = none := by
  classical
  obtain ⟨n, hn⟩ := h
  exact ite_eq_right fun h' => h' n hn

omit [Group V] in
theorem coeffSumRange_eq_of_lt {F : ℕ → Option (RationalTerm V)} {l₀ : ℕ} :
    ∀ k, l₀ < k → (∀ l < k, l ≠ l₀ → F l = none) → coeffSumRange F k = F l₀
  | 0, h0, _ => absurd h0 (Nat.not_lt_zero _)
  | k + 1, hk, h => by
    rw [coeffSumRange]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | heq
    · rw [coeffSumRange_eq_of_lt k hlt fun l hl hl' => h l (by omega) hl',
        h k (by omega) (by omega), coeffAdd_none_right]
    · rw [coeffSumRange_eq_none k fun l hl => h l (by omega) (by omega), coeffAdd_none_left, heq]

def RationalLaurentSeries.IsNonzero (S : RationalLaurentSeries V) : Prop :=
  ∃ n, S.coeff n ≠ none

omit [Group V] in
theorem RationalLaurentSeries.exists_least_ne_none {S : RationalLaurentSeries V}
    (h : S.IsNonzero) : ∃ a, S.coeff a ≠ none ∧ ∀ n < a, S.coeff n = none := by
  obtain ⟨a, ha, hmin⟩ := Int.exists_least_of_bdd ⟨S.order, fun n hn =>
    le_of_not_gt fun hlt => hn (S.coeff_of_lt n hlt)⟩ h
  exact ⟨a, ha, fun n hn => not_not.1 fun h' => absurd (hmin n h') (not_le.2 hn)⟩

omit [Group V] in
theorem RationalLaurentSeries.order_le_of_ne_none {S : RationalLaurentSeries V} {n : ℤ}
    (h : S.coeff n ≠ none) : S.order ≤ n :=
  le_of_not_gt fun hlt => h (S.coeff_of_lt n hlt)

omit [Group V] in
theorem isNonzero_single (a : RationalTerm V) (k : ℤ) :
    (RationalLaurentSeries.single a k).IsNonzero :=
  ⟨k, by
    show (if k = k then some a else none) ≠ none
    rw [ite_eq_left rfl]
    exact Option.some_ne_none a⟩

omit [Group V] in
theorem isNonzero_add {S : RationalLaurentSeries V} (T : RationalLaurentSeries V)
    (h : S.IsNonzero) : (S.add T).IsNonzero := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  show coeffAdd (S.coeff n) (T.coeff n) ≠ none
  cases hS : S.coeff n with
  | none => exact absurd hS hn
  | some a => cases T.coeff n <;> exact Option.some_ne_none _

theorem isNonzero_mul {S T : RationalLaurentSeries V} (hS : S.IsNonzero) (hT : T.IsNonzero) :
    (S.mul γ T).IsNonzero := by
  obtain ⟨a, ha, hamin⟩ := RationalLaurentSeries.exists_least_ne_none hS
  obtain ⟨b, hb, hbmin⟩ := RationalLaurentSeries.exists_least_ne_none hT
  have hoa := RationalLaurentSeries.order_le_of_ne_none ha
  have hob := RationalLaurentSeries.order_le_of_ne_none hb
  refine ⟨a + b, ?_⟩
  have hn : ¬a + b < S.order + T.order := by omega
  show (if a + b < S.order + T.order then none else
    S.mulCoeff γ T (a + b - S.order - T.order).toNat) ≠ none
  rw [ite_eq_right hn, RationalLaurentSeries.mulCoeff,
    coeffSumRange_eq_of_lt (l₀ := (a - S.order).toNat) _ (by omega) fun l hl hl' => ?_]
  · obtain ⟨sa, hsa⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨tb, htb⟩ := Option.ne_none_iff_exists'.1 hb
    rw [show S.order + ((a - S.order).toNat : ℤ) = a by omega,
      show T.order + (((a + b - S.order - T.order).toNat - (a - S.order).toNat : ℕ) : ℤ) = b by
        omega, hsa, htb]
    exact Option.some_ne_none _
  · rcases Nat.lt_or_gt_of_ne hl' with hlt | hgt
    · rw [hamin _ (by omega)]
      rfl
    · rw [hbmin _ (by omega)]
      exact coeffMul_none_right _

theorem isNonzero_starSeries (S : RationalLaurentSeries V) (N : ℤ) (d : RationalTerm V) :
    (RationalLaurentSeries.starSeries γ ν S N d).IsNonzero :=
  ⟨-N, by
    show (if -N < -N then none else _) ≠ none
    rw [ite_eq_right (lt_irrefl _), show (-N + N).toNat = 0 by omega,
      RationalLaurentSeries.inverseCoeff]
    exact Option.some_ne_none _⟩

theorem isNonzero_of_seriesStar {S A : RationalLaurentSeries V} (h : seriesStar φ γ ν S = some A) :
    A.IsNonzero := by
  unfold seriesStar at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact isNonzero_starSeries γ ν _ _ _

mutual

theorem RationalTerm.expansion_isNonzero :
    ∀ (f : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ))
      (S : RationalLaurentSeries V), f.expansion φ γ ν = some S → S.IsNonzero
  | .mono m, S, h => RationalMonomial.expansion_isNonzero m S h
  | .add m t, S, h => by
    change optionAdd (RationalMonomial.expansion φ γ ν m) (RationalTerm.expansion φ γ ν t) =
      some S at h
    cases hm : RationalMonomial.expansion φ γ ν m with
    | none =>
      rw [hm] at h
      exact absurd h (by simp [optionAdd])
    | some Sm =>
      cases ht : RationalTerm.expansion φ γ ν t with
      | none =>
        rw [hm, ht] at h
        exact absurd h (by simp [optionAdd])
      | some St =>
        rw [hm, ht] at h
        obtain rfl := Option.some.inj h
        exact isNonzero_add St (RationalMonomial.expansion_isNonzero m Sm hm)

theorem RationalMonomial.expansion_isNonzero :
    ∀ (m : RationalMonomial (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ))
      (S : RationalLaurentSeries V), m.expansion φ γ ν = some S → S.IsNonzero
  | .unit u, S, h => by
    change some (RationalLaurentSeries.single (ofUnit u.left) u.right.toAdd) = some S at h
    obtain rfl := Option.some.inj h
    exact isNonzero_single _ _
  | .atom f m, S, h => by
    change optionMul γ (optionStar φ γ ν (RationalTerm.expansion φ γ ν f))
      (RationalMonomial.expansion φ γ ν m) = some S at h
    cases hf : RationalTerm.expansion φ γ ν f with
    | none =>
      rw [hf] at h
      exact absurd h (by simp [optionStar, optionMul])
    | some Sf =>
      cases hA : seriesStar φ γ ν Sf with
      | none =>
        rw [hf] at h
        change optionMul γ (seriesStar φ γ ν Sf) _ = _ at h
        rw [hA] at h
        exact absurd h (by simp [optionMul])
      | some A =>
        cases hB : RationalMonomial.expansion φ γ ν m with
        | none =>
          rw [hf, hB] at h
          exact absurd h (by simp [optionMul])
        | some B =>
          rw [hf, hB] at h
          change optionMul γ (seriesStar φ γ ν Sf) (some B) = _ at h
          rw [hA] at h
          obtain rfl := Option.some.inj h
          exact isNonzero_mul γ (isNonzero_of_seriesStar γ φ ν hA)
            (RationalMonomial.expansion_isNonzero m B hB)

end


section Main

variable (hφ : ∀ (k : ℤ) (v : V), (φ ((γ ^ k) v) : E) = (σ ^ k) (φ v))

theorem single_ne_zero {a : E} (ha : a ≠ 0) (k : ℤ) :
    (SkewLaurentSeries.single a k : SkewLaurentSeries E σ) ≠ 0 := fun h => ha (by
  have h1 := congrArg (fun f : SkewLaurentSeries E σ => f.coeff k) h
  simpa [SkewLaurentSeries.coeff_single, SkewLaurentSeries.coeff_zero] using h1)

def seriesUnitHom :
    (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ) →* (SkewLaurentSeries E σ)ˣ where
  toFun u := Units.mk0 (SkewLaurentSeries.single (φ u.left : E) u.right.toAdd)
    (single_ne_zero σ (φ u.left).ne_zero _)
  map_one' := Units.ext (by
    show SkewLaurentSeries.single (φ (1 : V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ).left : E)
      (1 : V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ).right.toAdd = 1
    rw [SemidirectProduct.one_left, SemidirectProduct.one_right, map_one, Units.val_one,
      toAdd_one, SkewLaurentSeries.single_zero_one])
  map_mul' u w := Units.ext (by
    show SkewLaurentSeries.single (φ (u * w).left : E) (u * w).right.toAdd =
      SkewLaurentSeries.single (φ u.left : E) u.right.toAdd *
        SkewLaurentSeries.single (φ w.left : E) w.right.toAdd
    rw [SkewLaurentSeries.single_mul_single, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, map_mul, Units.val_mul, zpowersHom_apply, hφ, toAdd_mul])

def optionSeriesValue : Option (RationalLaurentSeries V) → Option (SkewLaurentSeries E σ)
  | some S => seriesValue σ φ S
  | none => none

theorem seriesValue_single (v : V) (k : ℤ) :
    seriesValue σ φ (RationalLaurentSeries.single (ofUnit v) k) =
      some (SkewLaurentSeries.single (φ v : E) k) := by
  obtain ⟨X, hX, hXc⟩ := seriesValue_eq_some σ φ (S := RationalLaurentSeries.single (ofUnit v) k)
    (c := fun n => if n = k then (φ v : E) else 0) fun n => by
      show coeffValue φ (if n = k then some (ofUnit v) else none) =
        some (if n = k then (φ v : E) else 0)
      by_cases h : n = k
      · rw [ite_eq_left h, ite_eq_left h]
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
        rfl
  rw [hX]
  exact congrArg some (SkewLaurentSeries.ext fun n =>
    (hXc n).trans (SkewLaurentSeries.coeff_single _ _ _).symm)

theorem optionSeriesValue_add (X Y : Option (RationalLaurentSeries V)) :
    optionSeriesValue σ φ (optionAdd X Y) =
      extendedAdd (optionSeriesValue σ φ X) (optionSeriesValue σ φ Y) := by
  classical
  cases X with
  | none => rfl
  | some S =>
    cases Y with
    | none => exact (extendedAdd_none_right _).symm
    | some T =>
      show seriesValue σ φ (S.add T) = extendedAdd (seriesValue σ φ S) (seriesValue σ φ T)
      by_cases hS : ∀ n, coeffValue φ (S.coeff n) ≠ none
      · by_cases hT : ∀ n, coeffValue φ (T.coeff n) ≠ none
        · have hcS := fun n => eq_some_getD_of_ne_none (hS n)
          have hcT := fun n => eq_some_getD_of_ne_none (hT n)
          obtain ⟨X, hX, hXc⟩ := seriesValue_eq_some σ φ hcS
          obtain ⟨Y, hY, hYc⟩ := seriesValue_eq_some σ φ hcT
          obtain ⟨Z, hZ, hZc⟩ := seriesValue_eq_some σ φ (S := S.add T) fun n => by
            show coeffValue φ (coeffAdd (S.coeff n) (T.coeff n)) = _
            rw [coeffValue_add, hcS n, hcT n, extendedAdd_some]
          rw [hX, hY, hZ, extendedAdd_some]
          exact congrArg some (SkewLaurentSeries.ext fun n => by
            rw [hZc, SkewLaurentSeries.coeff_add, hXc, hYc])
        · push Not at hT
          obtain ⟨n, hn⟩ := hT
          rw [seriesValue_eq_none σ φ ⟨n, hn⟩, extendedAdd_none_right,
            seriesValue_eq_none σ φ ⟨n, by
              show coeffValue φ (coeffAdd (S.coeff n) (T.coeff n)) = none
              rw [coeffValue_add, hn, extendedAdd_none_right]⟩]
      · push Not at hS
        obtain ⟨n, hn⟩ := hS
        rw [seriesValue_eq_none σ φ ⟨n, hn⟩, extendedAdd_none_left,
          seriesValue_eq_none σ φ ⟨n, by
            show coeffValue φ (coeffAdd (S.coeff n) (T.coeff n)) = none
            rw [coeffValue_add, hn, extendedAdd_none_left]⟩]

theorem coeffValue_eq_none_iff {x : Option (RationalTerm V)} :
    coeffValue φ x = none ↔ ∃ a, x = some a ∧ a.value φ = none := by
  cases x with
  | none => exact ⟨fun h => absurd h (Option.some_ne_none _),
      fun ⟨_, h, _⟩ => absurd h (Option.some_ne_none _).symm⟩
  | some a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨b, hb, h⟩ => (Option.some.inj hb) ▸ h⟩

theorem mulCoeff_eq_of_index (S T : RationalLaurentSeries V) {a b : ℤ}
    (ha : S.order ≤ a) (hb : T.order ≤ b) :
    ∃ F : ℕ → Option (RationalTerm V), (S.mul γ T).coeff (a + b) =
      coeffSumRange F ((a + b - S.order - T.order).toNat + 1) ∧
      F (a - S.order).toNat = coeffMul (S.coeff a) (twistCoeff γ (S.order + (a - S.order).toNat)
        (T.coeff b)) := by
  refine ⟨fun l => coeffMul (S.coeff (S.order + l)) (twistCoeff γ (S.order + l)
    (T.coeff (T.order + ((a + b - S.order - T.order).toNat - l : ℕ)))), ite_eq_right (by omega), ?_⟩
  show coeffMul (S.coeff (S.order + ((a - S.order).toNat : ℤ))) (twistCoeff γ _
    (T.coeff (T.order + (((a + b - S.order - T.order).toNat - (a - S.order).toNat : ℕ) : ℤ)))) = _
  rw [show S.order + ((a - S.order).toNat : ℤ) = a by omega,
    show T.order + (((a + b - S.order - T.order).toNat - (a - S.order).toNat : ℕ) : ℤ) = b by
      omega]

include hφ in
theorem seriesValue_mul {S T : RationalLaurentSeries V} (hS0 : S.IsNonzero) (hT0 : T.IsNonzero) :
    seriesValue σ φ (S.mul γ T) = extendedMul (seriesValue σ φ S) (seriesValue σ φ T) := by
  classical
  by_cases hS : ∀ n, coeffValue φ (S.coeff n) ≠ none
  · by_cases hT : ∀ n, coeffValue φ (T.coeff n) ≠ none
    · have hcS := fun n => eq_some_getD_of_ne_none (hS n)
      have hcT := fun n => eq_some_getD_of_ne_none (hT n)
      obtain ⟨X, hX, hXc⟩ := seriesValue_eq_some σ φ hcS
      obtain ⟨Y, hY, hYc⟩ := seriesValue_eq_some σ φ hcT
      have hXlow : ∀ i < S.order, X.coeff i = 0 := fun i hi => by
        rw [hXc, S.coeff_of_lt i hi]
        rfl
      have hYlow : ∀ j < T.order, Y.coeff j = 0 := fun j hj => by
        rw [hYc, T.coeff_of_lt j hj]
        rfl
      obtain ⟨Z, hZ, hZc⟩ := seriesValue_eq_some σ φ (S := S.mul γ T) (c := (X * Y).coeff)
        fun n => by
          by_cases hn : n < S.order + T.order
          · rw [(S.mul γ T).coeff_of_lt n hn,
              SkewLaurentSeries.coeff_mul_eq_zero_of_lt X Y hXlow hYlow hn]
            rfl
          · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = S.order + T.order + k :=
              ⟨(n - S.order - T.order).toNat, by omega⟩
            rw [SkewLaurentSeries.coeff_mul_eq_sum_range X Y hXlow hYlow k]
            show coeffValue φ (if S.order + T.order + (k : ℤ) < S.order + T.order then none else
              S.mulCoeff γ T (S.order + T.order + (k : ℤ) - S.order - T.order).toNat) = _
            rw [ite_eq_right hn, show (S.order + T.order + (k : ℤ) - S.order - T.order).toNat = k by
              omega, RationalLaurentSeries.mulCoeff]
            refine coeffValue_sumRange_of φ _ fun l _ => ?_
            show coeffValue φ (coeffMul (S.coeff (S.order + l)) (twistCoeff γ (S.order + l)
              (T.coeff (T.order + (k - l : ℕ))))) = _
            rw [coeffValue_mul_of φ (hcS _) (by rw [coeffValue_twist γ σ φ hφ, hcT]; rfl), hXc, hYc]
      rw [hZ, hX, hY, extendedMul_some]
      exact congrArg some (SkewLaurentSeries.ext fun n => hZc n)
    · push Not at hT
      obtain ⟨b, hb⟩ := hT
      obtain ⟨tb, htb, htbv⟩ := (coeffValue_eq_none_iff φ).1 hb
      obtain ⟨a, ha⟩ := hS0
      obtain ⟨sa, hsa⟩ := Option.ne_none_iff_exists'.1 ha
      have hoa := RationalLaurentSeries.order_le_of_ne_none ha
      have hob := RationalLaurentSeries.order_le_of_ne_none (show T.coeff b ≠ none by
        rw [htb]; exact Option.some_ne_none _)
      obtain ⟨F, hF, hFl⟩ := mulCoeff_eq_of_index γ S T hoa hob
      rw [seriesValue_eq_none σ φ ⟨b, hb⟩, extendedMul_none_right,
        seriesValue_eq_none σ φ (S := S.mul γ T) ⟨a + b, by
          rw [hF]
          refine coeffValue_sumRange_eq_none φ _ ⟨(a - S.order).toNat, by omega, ?_⟩
          rw [hFl, hsa, htb]
          show ((sa.mul _).value φ) = none
          rw [value_mul, value_mapUnits_zpow γ σ φ hφ, htbv]
          exact extendedMul_none_right _⟩]
  · push Not at hS
    obtain ⟨a, ha⟩ := hS
    obtain ⟨sa, hsa, hsav⟩ := (coeffValue_eq_none_iff φ).1 ha
    obtain ⟨b, hb⟩ := hT0
    obtain ⟨tb, htb⟩ := Option.ne_none_iff_exists'.1 hb
    have hoa := RationalLaurentSeries.order_le_of_ne_none (show S.coeff a ≠ none by
      rw [hsa]; exact Option.some_ne_none _)
    have hob := RationalLaurentSeries.order_le_of_ne_none hb
    obtain ⟨F, hF, hFl⟩ := mulCoeff_eq_of_index γ S T hoa hob
    rw [seriesValue_eq_none σ φ ⟨a, ha⟩, extendedMul_none_left,
      seriesValue_eq_none σ φ (S := S.mul γ T) ⟨a + b, by
        rw [hF]
        refine coeffValue_sumRange_eq_none φ _ ⟨(a - S.order).toNat, by omega, ?_⟩
        rw [hFl, hsa, htb]
        show ((sa.mul _).value φ) = none
        rw [value_mul, hsav]
        rfl⟩]

variable (hν : (φ ν : E) = -1)

include hφ hν in
theorem coeffValue_inverseCoeff_succ (S : RationalLaurentSeries V) (N : ℤ) (d : RationalTerm V)
    {x : E} (hx : x ≠ 0) (hd : d.value φ = some x) (cS : ℤ → E)
    (hcS : ∀ n, coeffValue φ (S.coeff n) = some (cS n)) (y : ℕ → E) (j : ℕ)
    (hy : ∀ i < j + 1,
      coeffValue φ (RationalLaurentSeries.inverseCoeff γ ν S N d i) = some (y i)) :
    coeffValue φ (RationalLaurentSeries.inverseCoeff γ ν S N d (j + 1)) =
      some ((∑ i ∈ Finset.range (j + 1),
        y i * (σ ^ ((i : ℤ) - N)) (-cS (N + ((j + 1 - i : ℕ) : ℤ)))) *
          (σ ^ (((j + 1 : ℕ) : ℤ) - N)) x⁻¹) := by
  rw [RationalLaurentSeries.inverseCoeff]
  refine coeffValue_mul_of φ (coeffValue_sumRange_of φ _ fun i hi => ?_) ?_
  · rw [dite_eq_left hi]
    refine coeffValue_mul_of φ (hy i hi) ?_
    rw [coeffValue_twist γ σ φ hφ, coeffValue_map_mulLeft φ ν hν, hcS]
    rfl
  · show (d.star.mapUnits _).value φ = _
    rw [value_mapUnits_zpow γ σ φ hφ, value_star, hd, extendedInv_some_of_ne hx]
    rfl

include hφ hν in
theorem seriesValue_starSeries (S : RationalLaurentSeries V) (N : ℤ) (d : RationalTerm V)
    (hd : S.coeff N = some d) (cS : ℤ → E) (hcS : ∀ n, coeffValue φ (S.coeff n) = some (cS n))
    (hx : cS N ≠ 0) (hlow : ∀ n < N, cS n = 0) (X : SkewLaurentSeries E σ)
    (hXc : ∀ n, X.coeff n = cS n) :
    seriesValue σ φ (RationalLaurentSeries.starSeries γ ν S N d) = some X⁻¹ := by
  classical
  have hdv : d.value φ = some (cS N) := by
    have h0 := hcS N
    rwa [hd] at h0
  set y : ℕ → E := fun j =>
    (coeffValue φ (RationalLaurentSeries.inverseCoeff γ ν S N d j)).getD 0 with hydef
  have h0 : coeffValue φ (RationalLaurentSeries.inverseCoeff γ ν S N d 0) =
      some ((σ ^ (-N)) (cS N)⁻¹) := by
    rw [RationalLaurentSeries.inverseCoeff]
    show (d.star.mapUnits _).value φ = _
    rw [value_mapUnits_zpow γ σ φ hφ, value_star, hdv, extendedInv_some_of_ne hx]
    rfl
  have key : ∀ j, coeffValue φ (RationalLaurentSeries.inverseCoeff γ ν S N d j) = some (y j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    refine eq_some_getD_of_ne_none ?_
    cases j with
    | zero =>
      rw [h0]
      exact Option.some_ne_none _
    | succ j =>
      rw [coeffValue_inverseCoeff_succ γ σ φ ν hφ hν S N d hx hdv cS hcS y j
        fun i hi => ih i hi]
      exact Option.some_ne_none _
  have hy0 : y 0 = (σ ^ (-N)) (cS N)⁻¹ := by
    show (coeffValue φ _).getD 0 = _
    rw [h0]
    rfl
  have hys : ∀ j, y (j + 1) = (∑ i ∈ Finset.range (j + 1),
      y i * (σ ^ ((i : ℤ) - N)) (-cS (N + ((j + 1 - i : ℕ) : ℤ)))) *
        (σ ^ (((j + 1 : ℕ) : ℤ) - N)) (cS N)⁻¹ := fun j => by
    show (coeffValue φ _).getD 0 = _
    rw [coeffValue_inverseCoeff_succ γ σ φ ν hφ hν S N d hx hdv cS hcS y j fun i _ => key i]
    rfl
  obtain ⟨Y, hY, hYc⟩ := seriesValue_eq_some σ φ
    (S := RationalLaurentSeries.starSeries γ ν S N d)
    (c := fun n => if n < -N then 0 else y (n + N).toNat) fun n => by
      show coeffValue φ (if n < -N then none else _) =
        some (if n < -N then 0 else y (n + N).toNat)
      split_ifs
      · rfl
      · exact key _
  rw [hY]
  refine congrArg some (eq_inv_of_mul_eq_one_left (SkewLaurentSeries.ext fun n => ?_))
  have hYlow : ∀ i < -N, Y.coeff i = 0 := fun i hi => by
    rw [hYc]
    exact ite_eq_left hi
  have hXlow : ∀ i < N, X.coeff i = 0 := fun i hi => by rw [hXc, hlow i hi]
  rw [SkewLaurentSeries.coeff_one]
  by_cases hn : n < 0
  · rw [SkewLaurentSeries.coeff_mul_eq_zero_of_lt Y X hYlow hXlow (by omega),
      ite_eq_right (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -N + N + k := ⟨n.toNat, by omega⟩
  rw [SkewLaurentSeries.coeff_mul_eq_sum_range Y X hYlow hXlow k]
  have hYl : ∀ l : ℕ, Y.coeff (-N + l) = y l := fun l => by
    rw [hYc]
    show (if -N + (l : ℤ) < -N then 0 else y (-N + (l : ℤ) + N).toNat) = y l
    rw [ite_eq_right (by omega), show (-N + (l : ℤ) + N).toNat = l by omega]
  have hY0 : Y.coeff (-N) = y 0 := by simpa using hYl 0
  cases k with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.sub_self, Nat.cast_zero, add_zero]
    rw [hY0, hXc, hy0, ← map_mul, inv_mul_cancel₀ hx, map_one, ite_eq_left (by omega)]
  | succ j =>
    rw [ite_eq_right (by omega), Finset.sum_range_succ]
    have hfirst : ∑ l ∈ Finset.range (j + 1), Y.coeff (-N + l) *
        (σ ^ (-N + (l : ℤ))) (X.coeff (N + ((j + 1 - l : ℕ) : ℤ))) =
        ∑ l ∈ Finset.range (j + 1), y l * (σ ^ ((l : ℤ) - N)) (cS (N + ((j + 1 - l : ℕ) : ℤ))) :=
      Finset.sum_congr rfl fun l _ => by rw [hYl, hXc, show -N + (l : ℤ) = (l : ℤ) - N by ring]
    have hlast : Y.coeff (-N + ((j + 1 : ℕ) : ℤ)) * (σ ^ (-N + ((j + 1 : ℕ) : ℤ)))
        (X.coeff (N + ((j + 1 - (j + 1) : ℕ) : ℤ))) =
        -∑ l ∈ Finset.range (j + 1),
          y l * (σ ^ ((l : ℤ) - N)) (cS (N + ((j + 1 - l : ℕ) : ℤ))) := by
      rw [hYl, hXc, Nat.sub_self, Nat.cast_zero, add_zero, hys, mul_assoc,
        show -N + ((j + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) - N by ring, ← map_mul, inv_mul_cancel₀ hx,
        map_one, mul_one, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [map_neg, mul_neg]
    rw [hfirst, hlast, add_neg_cancel]

include hφ hν in
theorem optionSeriesValue_star (X : Option (RationalLaurentSeries V)) :
    optionSeriesValue σ φ (optionStar φ γ ν X) = extendedInv (optionSeriesValue σ φ X) := by
  classical
  cases X with
  | none => rfl
  | some S =>
    show optionSeriesValue σ φ (seriesStar φ γ ν S) = extendedInv (seriesValue σ φ S)
    unfold seriesStar
    split_ifs with hcond
    · show seriesValue σ φ _ = _
      have hcS := fun n => eq_some_getD_of_ne_none (hcond.1 n)
      obtain ⟨X, hX, hXc⟩ := seriesValue_eq_some σ φ hcS
      have hspec := leadIndex_spec φ S hcond.2
      have hx : (coeffValue φ (S.coeff (leadIndex φ S hcond.2))).getD 0 ≠ 0 := fun h =>
        hspec.1 (by rw [hcS (leadIndex φ S hcond.2), h])
      have hlow : ∀ n < leadIndex φ S hcond.2, (coeffValue φ (S.coeff n)).getD 0 = 0 :=
        fun n hn => by rw [hspec.2 n hn]; rfl
      have hX0 : X ≠ 0 := fun h => hx (by rw [← hXc, h, SkewLaurentSeries.coeff_zero])
      rw [hX, extendedInv_some_of_ne hX0]
      exact seriesValue_starSeries γ σ φ ν hφ hν S _ _ (Option.some_get _).symm _ hcS hx hlow X
        hXc
    · show none = _
      by_cases hS : ∀ n, coeffValue φ (S.coeff n) ≠ none
      · have h0 : ∀ n, coeffValue φ (S.coeff n) = some 0 := fun n =>
          not_not.1 fun h => hcond ⟨hS, n, h⟩
        obtain ⟨X, hX, hXc⟩ := seriesValue_eq_some σ φ h0
        have hX0 : X = 0 := SkewLaurentSeries.ext fun n => by
          rw [hXc, SkewLaurentSeries.coeff_zero]
        rw [hX, hX0, extendedInv_some_zero]
      · push Not at hS
        rw [seriesValue_eq_none σ φ hS]
        rfl

include hφ in
theorem optionSeriesValue_mul (A B : Option (RationalLaurentSeries V))
    (hA : ∀ S, A = some S → S.IsNonzero) (hB : ∀ S, B = some S → S.IsNonzero) :
    optionSeriesValue σ φ (optionMul γ A B) =
      extendedMul (optionSeriesValue σ φ A) (optionSeriesValue σ φ B) := by
  cases A with
  | none => rfl
  | some S =>
    cases B with
    | none => exact (extendedMul_none_right _).symm
    | some T => exact seriesValue_mul γ σ φ hφ (hA S rfl) (hB T rfl)

mutual

theorem RationalTerm.expansion_value (hν : (φ ν : E) = -1) :
    ∀ f : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ),
      optionSeriesValue σ φ (f.expansion φ γ ν) = f.value (seriesUnitHom γ σ φ hφ)
  | .mono m => RationalMonomial.expansion_value hν m
  | .add m t => by
    change optionSeriesValue σ φ (optionAdd (RationalMonomial.expansion φ γ ν m)
      (RationalTerm.expansion φ γ ν t)) = extendedAdd (m.value _) (t.value _)
    rw [optionSeriesValue_add, RationalMonomial.expansion_value hν m,
      RationalTerm.expansion_value hν t]

theorem RationalMonomial.expansion_value (hν : (φ ν : E) = -1) :
    ∀ m : RationalMonomial (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ),
      optionSeriesValue σ φ (m.expansion φ γ ν) = m.value (seriesUnitHom γ σ φ hφ)
  | .unit u => seriesValue_single σ φ u.left u.right.toAdd
  | .atom f m => by
    change optionSeriesValue σ φ (optionMul γ (optionStar φ γ ν (RationalTerm.expansion φ γ ν f))
      (RationalMonomial.expansion φ γ ν m)) = extendedMul (extendedInv (f.value _)) (m.value _)
    rw [optionSeriesValue_mul γ σ φ hφ _ _ (fun S hS => ?_)
      (fun S hS => RationalMonomial.expansion_isNonzero γ φ ν m S hS),
      optionSeriesValue_star γ σ φ ν hφ hν, RationalTerm.expansion_value hν f,
      RationalMonomial.expansion_value hν m]
    cases hf : RationalTerm.expansion φ γ ν f with
    | none =>
      rw [hf] at hS
      exact absurd hS (by simp [optionStar])
    | some Sf =>
      rw [hf] at hS
      exact isNonzero_of_seriesStar γ φ ν hS

end

end Main

end

end B0192
