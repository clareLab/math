module

public import B0181.Configuration.Gates
public import B0181.Representation.AffinePlanes

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Submodule GatePoint

variable {D : Type} [DivisionRing D]

theorem vec_mem_span_singleton_iff (a b c d : D) :
    ![a, b] ∈ span D {![c, d]} ↔ ∃ t : D, a = t * c ∧ b = t * d := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨t, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨t, h0.symm, h1.symm⟩
  · rintro ⟨t, ha, hb⟩
    refine ⟨t, funext fun i => ?_⟩
    fin_cases i <;> simp [ha, hb]

theorem one_vec_mem_span_one_vec_iff (a b : D) : ![1, a] ∈ span D {![1, b]} ↔ a = b := by
  rw [vec_mem_span_singleton_iff]
  constructor
  · rintro ⟨t, h1, h2⟩
    rw [mul_one] at h1
    rw [h2, ← h1, one_mul]
  · rintro rfl
    exact ⟨1, (mul_one 1).symm, (one_mul a).symm⟩

theorem zero_one_notMem_span_one_vec (b : D) : ![0, 1] ∉ span D {![1, b]} := by
  rw [vec_mem_span_singleton_iff]
  rintro ⟨t, h1, h2⟩
  rw [mul_one] at h1
  rw [← h1, zero_mul] at h2
  exact one_ne_zero h2

theorem one_vec_notMem_span_zero_one (a : D) : ![1, a] ∉ span D {![0, 1]} := by
  rw [vec_mem_span_singleton_iff]
  rintro ⟨t, h1, -⟩
  rw [mul_zero] at h1
  exact one_ne_zero h1

def additionCoordinates (x z : D) : Fin 4 → Fin 2 → D :=
  ![![0, 0], ![1, x], ![1, z], ![0, x]]

def multiplicationCoordinates (x y : D) : Fin 5 → Fin 2 → D :=
  ![![0, 0], ![1, 0], ![x⁻¹, 0], ![0, -1], ![0, -y]]

theorem additionCoordinates_injective {x z : D} (hx : x ≠ 0) (hxz : x ≠ z) :
    Function.Injective (additionCoordinates x z) := by
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;>
    simp_all [additionCoordinates, Ne.symm hx, Ne.symm hxz]

theorem multiplicationCoordinates_injective {x y : D} (hx : x ≠ 0) (hx1 : x ≠ 1) (hy : y ≠ 0)
    (hy1 : y ≠ 1) : Function.Injective (multiplicationCoordinates x y) := by
  have hx' : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hx1' : x⁻¹ ≠ 1 := fun h => hx1 (inv_eq_one.1 h)
  intro i j h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;>
    simp_all [multiplicationCoordinates, Ne.symm hx', Ne.symm hx1', Ne.symm hy1]

variable {Λ A M : Type}

def lineDirection (val : Λ → D) : GatePoint Λ A M → Fin 2 → D
  | .zero => ![1, 0]
  | .infinity => ![0, 1]
  | .name s => ![1, val s]
  | .addition _ _ => 0
  | .multiplication _ _ => 0

theorem lineDirection_notMem_span {val : Λ → D} (hinj : Function.Injective val)
    (hne : ∀ s, val s ≠ 0) {a b : GatePoint Λ A M} (ha : IsLinePoint a) (hb : IsLinePoint b)
    (hab : a ≠ b) : lineDirection val a ∉ span D {lineDirection val b} := by
  cases a with
  | zero =>
    cases b with
    | zero => exact absurd rfl hab
    | infinity => exact one_vec_notMem_span_zero_one (D := D) 0
    | name t =>
      show ![1, 0] ∉ span D {![1, val t]}
      rw [one_vec_mem_span_one_vec_iff]
      exact (hne t).symm
    | addition _ _ => exact False.elim hb
    | multiplication _ _ => exact False.elim hb
  | infinity =>
    cases b with
    | zero => exact zero_one_notMem_span_one_vec (D := D) 0
    | infinity => exact absurd rfl hab
    | name t => exact zero_one_notMem_span_one_vec (val t)
    | addition _ _ => exact False.elim hb
    | multiplication _ _ => exact False.elim hb
  | name s =>
    cases b with
    | zero =>
      show ![1, val s] ∉ span D {![1, 0]}
      rw [one_vec_mem_span_one_vec_iff]
      exact hne s
    | infinity => exact one_vec_notMem_span_zero_one (val s)
    | name t =>
      show ![1, val s] ∉ span D {![1, val t]}
      rw [one_vec_mem_span_one_vec_iff]
      exact fun h => hab (congrArg name (hinj h))
    | addition _ _ => exact False.elim hb
    | multiplication _ _ => exact False.elim hb
  | addition _ _ => exact False.elim ha
  | multiplication _ _ => exact False.elim ha

theorem lineDirection_ne_zero (val : Λ → D) {a : GatePoint Λ A M} (ha : IsLinePoint a) :
    lineDirection val a ≠ 0 := by
  cases a with
  | zero => exact fun h => by simpa [lineDirection] using congrFun h 0
  | infinity => exact fun h => by simpa [lineDirection] using congrFun h 1
  | name s => exact fun h => by simpa [lineDirection] using congrFun h 0
  | addition _ _ => exact False.elim ha
  | multiplication _ _ => exact False.elim ha

variable [DecidableEq A] [DecidableEq M]

def gateVector (S : GateSystem Λ A M) (val : Λ → D) :
    GatePoint Λ A M → Fin 2 ⊕ (A ⊕ M) → D
  | .zero => lineVector _ ![1, 0]
  | .infinity => lineVector _ ![0, 1]
  | .name s => lineVector _ ![1, val s]
  | addition g i =>
    affineVector (Sum.inl g) (additionCoordinates (val (S.summand₁ g)) (val (S.sum g)) i)
  | multiplication g i =>
    affineVector (Sum.inr g)
      (multiplicationCoordinates (val (S.factor₁ g)) (val (S.factor₂ g)) i)

structure IsGateValuation (S : GateSystem Λ A M) (val : Λ → D) : Prop where
  injective : Function.Injective val
  ne_zero : ∀ s, val s ≠ 0
  one : val S.one = 1
  sum : ∀ g, val (S.sum g) = val (S.summand₁ g) + val (S.summand₂ g)
  product : ∀ g, val (S.product g) = val (S.factor₁ g) * val (S.factor₂ g)

variable {S : GateSystem Λ A M} {val : Λ → D}

theorem gateVector_of_isLinePoint {a : GatePoint Λ A M} (ha : IsLinePoint a) :
    gateVector S val a = lineVector _ (lineDirection val a) := by
  cases a with
  | zero => rfl
  | infinity => rfl
  | name s => rfl
  | addition _ _ => exact False.elim ha
  | multiplication _ _ => exact False.elim ha

def gatePlane : GatePoint Λ A M → Option (A ⊕ M)
  | addition g _ => some (Sum.inl g)
  | multiplication g _ => some (Sum.inr g)
  | _ => none

theorem gateVector_apply_inr_of_ne {a : GatePoint Λ A M} {p : A ⊕ M} (h : gatePlane a ≠ some p) :
    gateVector S val a (Sum.inr p) = 0 := by
  cases a with
  | zero => rfl
  | infinity => rfl
  | name s => rfl
  | addition g i =>
    exact affineVector_apply_inr_of_ne (g := Sum.inl g) (g' := p)
      (fun hp => h (by rw [hp]; rfl)) _
  | multiplication g i =>
    exact affineVector_apply_inr_of_ne (g := Sum.inr g) (g' := p)
      (fun hp => h (by rw [hp]; rfl)) _

theorem gateVector_apply_inr_self {a : GatePoint Λ A M} {p : A ⊕ M} (h : gatePlane a = some p) :
    gateVector S val a (Sum.inr p) = 1 := by
  cases a with
  | zero => cases h
  | infinity => cases h
  | name s => cases h
  | addition g i =>
    cases h
    exact affineVector_apply_inr_self (Sum.inl g) _
  | multiplication g i =>
    cases h
    exact affineVector_apply_inr_self (Sum.inr g) _

omit [DecidableEq A] [DecidableEq M] in
theorem isLinePoint_iff_gatePlane {a : GatePoint Λ A M} : IsLinePoint a ↔ gatePlane a = none := by
  cases a <;> simp [IsLinePoint, gatePlane]

theorem gateVector_notMem_span_pair_of_gatePlane {a b c : GatePoint Λ A M} {p : A ⊕ M}
    (ha : gatePlane a = some p) (hb : gatePlane b ≠ some p) (hc : gatePlane c ≠ some p) :
    gateVector S val a ∉ span D {gateVector S val b, gateVector S val c} := by
  refine notMem_span_of_apply_inr (g := p) ?_ ?_
  · rw [gateVector_apply_inr_self ha]
    exact one_ne_zero
  · intro y hy
    rcases hy with rfl | hy
    · exact gateVector_apply_inr_of_ne hb
    · rw [Set.mem_singleton_iff.1 hy]
      exact gateVector_apply_inr_of_ne hc

theorem gateVector_notMem_span_singleton_of_gatePlane {a b : GatePoint Λ A M} {p : A ⊕ M}
    (ha : gatePlane a = some p) (hb : gatePlane b ≠ some p) :
    gateVector S val a ∉ span D {gateVector S val b} := by
  refine notMem_span_of_apply_inr (g := p) ?_ ?_
  · rw [gateVector_apply_inr_self ha]
    exact one_ne_zero
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact gateVector_apply_inr_of_ne hb

theorem gateVector_ne_zero (a : GatePoint Λ A M) : gateVector S val a ≠ 0 := by
  by_cases ha : IsLinePoint a
  · rw [gateVector_of_isLinePoint ha]
    exact lineVector_ne_zero (lineDirection_ne_zero val ha)
  · cases a with
    | zero => exact (ha trivial).elim
    | infinity => exact (ha trivial).elim
    | name s => exact (ha trivial).elim
    | addition g i => exact affineVector_ne_zero _ _
    | multiplication g i => exact affineVector_ne_zero _ _

omit [DecidableEq A] [DecidableEq M] in
theorem IsGateValuation.summand₁_ne_sum (hval : IsGateValuation S val) (g : A) :
    val (S.summand₁ g) ≠ val (S.sum g) := by
  rw [hval.sum]
  intro h
  exact hval.ne_zero (S.summand₂ g) (by simpa using h.symm)

omit [DecidableEq A] [DecidableEq M] in
theorem IsGateValuation.factor₁_ne_one (hval : IsGateValuation S val) (g : M)
    (h : S.factor₁ g ≠ S.one) : val (S.factor₁ g) ≠ 1 := by
  rw [← hval.one]
  exact fun h' => h (hval.injective h')

theorem gateVector_notMem_span_singleton (hval : IsGateValuation S val)
    (hS : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one) {a b : GatePoint Λ A M}
    (hab : a ≠ b) : gateVector S val a ∉ span D {gateVector S val b} := by
  by_cases ha : IsLinePoint a
  · by_cases hb : IsLinePoint b
    · rw [gateVector_of_isLinePoint ha, gateVector_of_isLinePoint hb, ← Set.image_singleton,
        lineVector_mem_span_lineVector_iff]
      exact lineDirection_notMem_span hval.injective hval.ne_zero ha hb hab
    · rw [gateVector_of_isLinePoint ha]
      cases b with
      | zero => exact (hb trivial).elim
      | infinity => exact (hb trivial).elim
      | name s => exact (hb trivial).elim
      | addition g i =>
        exact fun h => lineDirection_ne_zero val ha
          ((lineVector_mem_span_affineVector_iff _ _ _).1 h)
      | multiplication g i =>
        exact fun h => lineDirection_ne_zero val ha
          ((lineVector_mem_span_affineVector_iff _ _ _).1 h)
  · obtain ⟨p, hp⟩ : ∃ p, gatePlane a = some p :=
      Option.ne_none_iff_exists'.1 fun h => ha (isLinePoint_iff_gatePlane.2 h)
    by_cases hbp : gatePlane b = some p
    · cases a with
      | zero => cases hp
      | infinity => cases hp
      | name s => cases hp
      | addition g i =>
        cases b with
        | zero => cases hbp
        | infinity => cases hbp
        | name s => cases hbp
        | multiplication g' j => exact absurd (hbp.trans hp.symm) (by simp [gatePlane])
        | addition g' j =>
          have hg : g = g' := by
            have h1 : some (Sum.inl g') = some p := hbp
            have h2 : some (Sum.inl g) = some p := hp
            rw [← h2] at h1
            simpa using h1.symm
          subst hg
          intro h
          rw [gateVector, gateVector, affineVector_mem_span_singleton_iff] at h
          have hij := additionCoordinates_injective (hval.ne_zero _) (hval.summand₁_ne_sum g) h
          exact hab (by rw [hij])
      | multiplication g i =>
        cases b with
        | zero => cases hbp
        | infinity => cases hbp
        | name s => cases hbp
        | addition g' j => exact absurd (hbp.trans hp.symm) (by simp [gatePlane])
        | multiplication g' j =>
          have hg : g = g' := by
            have h1 : some (Sum.inr g') = some p := hbp
            have h2 : some (Sum.inr g) = some p := hp
            rw [← h2] at h1
            simpa using h1.symm
          subst hg
          intro h
          rw [gateVector, gateVector, affineVector_mem_span_singleton_iff] at h
          have hij := multiplicationCoordinates_injective (hval.ne_zero _)
            (hval.factor₁_ne_one g (hS g).1) (hval.ne_zero _)
            (by rw [← hval.one]; exact fun h' => (hS g).2 (hval.injective h')) h
          exact hab (by rw [hij])
    · exact gateVector_notMem_span_singleton_of_gatePlane hp hbp

theorem linearIndepOn_gateVector_pair (hval : IsGateValuation S val)
    (hS : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one) {a b : GatePoint Λ A M}
    (hab : a ≠ b) : LinearIndepOn D (gateVector S val) {a, b} :=
  (linearIndepOn_pair_iff' _ hab).2
    ⟨gateVector_notMem_span_singleton hval hS hab, gateVector_ne_zero b⟩

end B0181
