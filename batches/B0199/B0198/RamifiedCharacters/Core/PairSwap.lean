module

public import B0198.RamifiedCharacters.Core.PairTransport

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

theorem isFirstPair_congr_equiv {β : Type} {P₁ P₂ : Finset β} (φ : ↥P₁ ≃ ↥P₂) {key : β → ℝ}
    {Bad₁ Bad₂ : β → β → Prop} (h₁ : ∀ i j, Bad₁ i j → i ∈ P₁ ∧ j ∈ P₁)
    (h₂ : ∀ i j, Bad₂ i j → i ∈ P₂ ∧ j ∈ P₂)
    (hBad : ∀ x y : ↥P₁, Bad₁ x.1 y.1 ↔ Bad₂ (φ x).1 (φ y).1)
    (hkey : ∀ x : ↥P₁, key (φ x).1 = key x.1) (x y : ↥P₁) :
    IsFirstPair key Bad₁ x.1 y.1 ↔ IsFirstPair key Bad₂ (φ x).1 (φ y).1 := by
  constructor
  · rintro ⟨hlt, hb, hmin⟩
    refine ⟨by rwa [hkey, hkey], (hBad x y).1 hb, fun i j hij hbij => ?_⟩
    obtain ⟨hi, hj⟩ := h₂ i j hbij
    have hi' : φ (φ.symm ⟨i, hi⟩) = ⟨i, hi⟩ := φ.apply_symm_apply _
    have hj' : φ (φ.symm ⟨j, hj⟩) = ⟨j, hj⟩ := φ.apply_symm_apply _
    have hki : key (φ.symm ⟨i, hi⟩).1 = key i := by rw [← hkey, hi']
    have hkj : key (φ.symm ⟨j, hj⟩).1 = key j := by rw [← hkey, hj']
    have hb' : Bad₁ (φ.symm ⟨i, hi⟩).1 (φ.symm ⟨j, hj⟩).1 := by
      rw [hBad, hi', hj']
      exact hbij
    have h := hmin _ _ (by rw [hki, hkj]; exact hij) hb'
    rw [hki, hkj] at h
    rwa [hkey, hkey]
  · rintro ⟨hlt, hb, hmin⟩
    refine ⟨by rwa [hkey, hkey] at hlt, (hBad x y).2 hb, fun i j hij hbij => ?_⟩
    obtain ⟨hi, hj⟩ := h₁ i j hbij
    have hb' : Bad₂ (φ ⟨i, hi⟩).1 (φ ⟨j, hj⟩).1 := (hBad ⟨i, hi⟩ ⟨j, hj⟩).1 hbij
    have h := hmin _ _ (by rw [hkey, hkey]; exact hij) hb'
    rw [hkey, hkey, hkey, hkey] at h
    exact h

section Swap

variable {β : Type} [DecidableEq β]

def pairSwapMap (p q p₀ q₀ x : β) : β :=
  if x = p then p₀ else if x = q then q₀ else x

theorem pairSwapMap_mem (U : Finset β) {p q p₀ q₀ x : β} (hx : x ∈ insert p (insert q U)) :
    pairSwapMap p q p₀ q₀ x ∈ insert p₀ (insert q₀ U) := by
  unfold pairSwapMap
  by_cases h1 : x = p
  · rw [ite_eq_left h1]
    exact Finset.mem_insert_self _ _
  · rw [ite_eq_right h1]
    by_cases h2 : x = q
    · rw [ite_eq_left h2]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [ite_eq_right h2]
      exact mem_insert_insert_of_mem (mem_of_mem_insert_insert hx h1 h2)

theorem pairSwapMap_left_inv (U : Finset β) {p q p₀ q₀ x : β} (hp₀ : p₀ ∉ U) (hq₀ : q₀ ∉ U)
    (hpq₀ : p₀ ≠ q₀) (hx : x ∈ insert p (insert q U)) :
    pairSwapMap p₀ q₀ p q (pairSwapMap p q p₀ q₀ x) = x := by
  unfold pairSwapMap
  by_cases h1 : x = p
  · rw [ite_eq_left h1, ite_eq_left rfl, h1]
  · rw [ite_eq_right h1]
    by_cases h2 : x = q
    · rw [ite_eq_left h2, ite_eq_right (Ne.symm hpq₀), ite_eq_left rfl, h2]
    · have hxU := mem_of_mem_insert_insert hx h1 h2
      rw [ite_eq_right h2, ite_eq_right fun e : x = p₀ => hp₀ (e ▸ hxU),
        ite_eq_right fun e : x = q₀ => hq₀ (e ▸ hxU)]

def pairSwap (U : Finset β) {p q p₀ q₀ : β} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    (hp₀ : p₀ ∉ U) (hq₀ : q₀ ∉ U) (hpq₀ : p₀ ≠ q₀) :
    ↥(insert p (insert q U)) ≃ ↥(insert p₀ (insert q₀ U)) where
  toFun x := ⟨pairSwapMap p q p₀ q₀ x.1, pairSwapMap_mem U x.2⟩
  invFun y := ⟨pairSwapMap p₀ q₀ p q y.1, pairSwapMap_mem U y.2⟩
  left_inv x := Subtype.ext (pairSwapMap_left_inv U hp₀ hq₀ hpq₀ x.2)
  right_inv y := Subtype.ext (pairSwapMap_left_inv U hp hq hpq y.2)

theorem pairSwapMap_left {p q p₀ q₀ : β} : pairSwapMap p q p₀ q₀ p = p₀ :=
  ite_eq_left rfl

theorem pairSwapMap_right {p q p₀ q₀ : β} (hpq : p ≠ q) : pairSwapMap p q p₀ q₀ q = q₀ :=
  (ite_eq_right (Ne.symm hpq)).trans (ite_eq_left rfl)

theorem pairSwapMap_of_mem (U : Finset β) {p q p₀ q₀ x : β} (hp : p ∉ U) (hq : q ∉ U)
    (hx : x ∈ U) : pairSwapMap p q p₀ q₀ x = x :=
  (ite_eq_right fun e : x = p => hp (e ▸ hx)).trans
    (ite_eq_right fun e : x = q => hq (e ▸ hx))

theorem insertPairEquiv_symm_pairSwap {α : Type} (U : Finset β) {p q p₀ q₀ : β} (hp : p ∉ U)
    (hq : q ∉ U) (hpq : p ≠ q) (hp₀ : p₀ ∉ U) (hq₀ : q₀ ∉ U) (hpq₀ : p₀ ≠ q₀)
    (t : (↥U → α) × α × α) (x : ↥(insert p (insert q U))) :
    (insertPairEquiv U hp₀ hq₀ hpq₀).symm t (pairSwap U hp hq hpq hp₀ hq₀ hpq₀ x) =
      (insertPairEquiv U hp hq hpq).symm t x := by
  obtain ⟨y, hy⟩ := x
  by_cases h1 : y = p
  · subst h1
    have e : pairSwap U hp hq hpq hp₀ hq₀ hpq₀ ⟨y, hy⟩ = ⟨p₀, Finset.mem_insert_self _ _⟩ :=
      Subtype.ext (pairSwapMap_left (q := q) (q₀ := q₀))
    rw [e, insertPairEquiv_symm_apply_left, insertPairEquiv_symm_apply_left]
  · by_cases h2 : y = q
    · subst h2
      have e : pairSwap U hp hq hpq hp₀ hq₀ hpq₀ ⟨y, hy⟩ =
          ⟨q₀, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ :=
        Subtype.ext (pairSwapMap_right hpq)
      rw [e, insertPairEquiv_symm_apply_right, insertPairEquiv_symm_apply_right]
    · have hyU := mem_of_mem_insert_insert hy h1 h2
      have e : pairSwap U hp hq hpq hp₀ hq₀ hpq₀ ⟨y, hy⟩ =
          ⟨y, mem_insert_insert_of_mem hyU⟩ :=
        Subtype.ext (pairSwapMap_of_mem U hp hq hyU)
      rw [e, insertPairEquiv_symm_apply_of_mem U hp₀ hq₀ hpq₀ t ⟨y, hyU⟩,
        ← insertPairEquiv_symm_apply_of_mem U hp hq hpq t ⟨y, hyU⟩]

end Swap

variable {D : Datum}

theorem offendingOn_congr_equiv {d : LowDatum D} {X : ℕ} {P₁ P₂ : Finset (PrimeIdeal D.F)}
    {Q₁ Q₂ : Set (PrimeIdeal D.F)} {Dstar : ℝ} (φ : ↥P₁ ≃ ↥P₂)
    {m₁ : P₁ → Residue D d.lattice 1 × ZMod 2} {m₂ : P₂ → Residue D d.lattice 1 × ZMod 2}
    {l₁ : P₁ → (Residue D d.lattice 1 →+ ZMod 2)} {l₂ : P₂ → (Residue D d.lattice 1 →+ ZMod 2)}
    (hQ : ∀ x : ↥P₁, x.1 ∈ Q₁ ↔ (φ x).1 ∈ Q₂)
    (hkey : ∀ x : ↥P₁, cellLogLog X (φ x).1 = cellLogLog X x.1)
    (hm : ∀ x, m₂ (φ x) = m₁ x) (hl : ∀ x, l₂ (φ x) = l₁ x) (x y : ↥P₁) :
    OffendingOn d X P₁ Q₁ Dstar m₁ l₁ x.1 y.1 ↔
      OffendingOn d X P₂ Q₂ Dstar m₂ l₂ (φ x).1 (φ y).1 := by
  constructor
  · rintro ⟨_hx, _hy, hxQ, hyQ, hf, σ, hσ⟩
    refine ⟨(φ x).2, (φ y).2, (hQ x).1 hxQ, (hQ y).1 hyQ, ?_, σ, ?_⟩
    · unfold IsFar at hf ⊢
      rwa [hkey, hkey]
    · show dualLift d (m₂ (φ y)).1 (l₂ (φ y)) (extendedAction d σ (m₂ (φ x))) +
        dualLift d (m₂ (φ x)).1 (l₂ (φ x)) (extendedAction d σ⁻¹ (m₂ (φ y))) ≠ 0
      rw [hm, hm, hl, hl]
      exact hσ
  · rintro ⟨_hx, _hy, hxQ, hyQ, hf, σ, hσ⟩
    refine ⟨x.2, y.2, (hQ x).2 hxQ, (hQ y).2 hyQ, ?_, σ, ?_⟩
    · unfold IsFar at hf ⊢
      rwa [hkey, hkey] at hf
    · show dualLift d (m₁ y).1 (l₁ y) (extendedAction d σ (m₁ x)) +
        dualLift d (m₁ x).1 (l₁ x) (extendedAction d σ⁻¹ (m₁ y)) ≠ 0
      rw [← hm, ← hm, ← hl, ← hl]
      exact hσ

theorem isFirstPair_offendingOn_congr {d : LowDatum D} {X : ℕ}
    {P₁ P₂ : Finset (PrimeIdeal D.F)} {Q₁ Q₂ : Set (PrimeIdeal D.F)} {Dstar : ℝ}
    (φ : ↥P₁ ≃ ↥P₂) {m₁ : P₁ → Residue D d.lattice 1 × ZMod 2}
    {m₂ : P₂ → Residue D d.lattice 1 × ZMod 2} {l₁ : P₁ → (Residue D d.lattice 1 →+ ZMod 2)}
    {l₂ : P₂ → (Residue D d.lattice 1 →+ ZMod 2)} (hQ : ∀ x : ↥P₁, x.1 ∈ Q₁ ↔ (φ x).1 ∈ Q₂)
    (hkey : ∀ x : ↥P₁, cellLogLog X (φ x).1 = cellLogLog X x.1)
    (hm : ∀ x, m₂ (φ x) = m₁ x) (hl : ∀ x, l₂ (φ x) = l₁ x) (x y : ↥P₁) :
    IsFirstPair (cellLogLog X) (OffendingOn d X P₁ Q₁ Dstar m₁ l₁) x.1 y.1 ↔
      IsFirstPair (cellLogLog X) (OffendingOn d X P₂ Q₂ Dstar m₂ l₂) (φ x).1 (φ y).1 :=
  isFirstPair_congr_equiv φ (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => ⟨h.1, h.2.1⟩)
    (offendingOn_congr_equiv φ hQ hkey hm hl) hkey x y

end B0198.Moment
