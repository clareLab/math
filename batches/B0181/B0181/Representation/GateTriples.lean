module

public import B0181.Representation.GateRows
public import B0181.Representation.LinesTruncation

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Submodule GatePoint

variable {D : Type} [DivisionRing D]

theorem mem_span_smul_singleton_iff {V : Type} [AddCommGroup V] [Module D V] {x d : V} {t : D}
    (ht : t ≠ 0) : x ∈ span D {t • d} ↔ x ∈ span D {d} := by
  simp only [mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * t, mul_smul a t d⟩
  · rintro ⟨a, rfl⟩
    refine ⟨a * t⁻¹, ?_⟩
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]

theorem smul_mem_span_iff_of_ne_zero {V : Type} [AddCommGroup V] [Module D V] {x : V}
    {s : Set V} {t : D} (ht : t ≠ 0) : t • x ∈ span D s ↔ x ∈ span D s := by
  constructor
  · intro h
    have h' := smul_mem (span D s) t⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at h'
  · exact fun h => smul_mem _ t h

theorem sub_mem_span_of_lt {n : ℕ} {co : Fin n → Fin 2 → D} {I : Fin 6 → Finset (Fin n)}
    {d : Fin 6 → Fin 2 → D}
    (h : ∀ k i j, i ∈ I k → j ∈ I k → i < j → co j - co i ∈ span D {d k}) :
    ∀ k i j, i ∈ I k → j ∈ I k → co j - co i ∈ span D {d k} := by
  intro k i j hi hj
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h k i j hi hj hij
  · rw [sub_self]
    exact zero_mem _
  · rw [← neg_sub]
    exact neg_mem (h k j i hj hi hij)

variable {Λ A M : Type}

theorem lineDirection_mem_span_iff {val : Λ → D} (hinj : Function.Injective val)
    (hne : ∀ s, val s ≠ 0) {c e : GatePoint Λ A M} (hc : IsLinePoint c) (he : IsLinePoint e) :
    lineDirection val c ∈ span D {lineDirection val e} ↔ c = e := by
  constructor
  · intro h
    by_contra hce
    exact lineDirection_notMem_span hinj hne hc he hce h
  · rintro rfl
    exact mem_span_singleton_self _

theorem mem_span_lineDirection_name {val : Λ → D} (s : Λ) {w : Fin 2 → D}
    (h : w 1 = w 0 * val s) : w ∈ span D {lineDirection (A := A) (M := M) val (name s)} := by
  rw [mem_span_singleton]
  refine ⟨w 0, funext fun i => ?_⟩
  fin_cases i <;> simp [lineDirection, h]

theorem mem_span_lineDirection_zero {val : Λ → D} {w : Fin 2 → D} (h : w 1 = 0) :
    w ∈ span D {lineDirection (A := A) (M := M) val zero} := by
  rw [mem_span_singleton]
  refine ⟨w 0, funext fun i => ?_⟩
  fin_cases i <;> simp [lineDirection, h]

theorem mem_span_lineDirection_infinity {val : Λ → D} {w : Fin 2 → D} (h : w 0 = 0) :
    w ∈ span D {lineDirection (A := A) (M := M) val infinity} := by
  rw [mem_span_singleton]
  refine ⟨w 1, funext fun i => ?_⟩
  fin_cases i <;> simp [lineDirection, h]

theorem not_linearIndepOn_of_isLinePoint {S : GateSystem Λ A M} [DecidableEq A] [DecidableEq M]
    {val : Λ → D} {a b c : GatePoint Λ A M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsLinePoint a) (hb : IsLinePoint b) (hc : IsLinePoint c) :
    ¬ LinearIndepOn D (gateVector S val) {a, b, c} := by
  intro hli
  have h1 : LinearIndepOn D (lineMap D (A ⊕ M) ∘ lineDirection val) {a, b, c} := by
    refine hli.congr fun x hx => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact gateVector_of_isLinePoint ha
    · exact gateVector_of_isLinePoint hb
    · exact gateVector_of_isLinePoint hc
  have h2 := LinearIndepOn.of_comp (lineMap D (A ⊕ M)) h1
  have hfin : ({a, b, c} : Set (GatePoint Λ A M)).Finite := Set.toFinite _
  have : Fintype ↥({a, b, c} : Set (GatePoint Λ A M)) := hfin.fintype
  have h' := LinearIndependent.fintype_card_le_finrank h2
  rw [Module.finrank_fin_fun] at h'
  have h3 : ({a, b, c} : Set (GatePoint Λ A M)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h3
  omega

namespace GatePoint

def toSum : GatePoint Λ A M → Option (Option (Λ ⊕ (A × Fin 4) ⊕ (M × Fin 5)))
  | zero => none
  | infinity => some none
  | name s => some (some (Sum.inl s))
  | addition g i => some (some (Sum.inr (Sum.inl (g, i))))
  | multiplication g i => some (some (Sum.inr (Sum.inr (g, i))))

theorem toSum_injective : Function.Injective (toSum : GatePoint Λ A M → _) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSum]

instance [Finite Λ] [Finite A] [Finite M] : Finite (GatePoint Λ A M) :=
  Finite.of_injective _ toSum_injective

end GatePoint

variable [DecidableEq A] [DecidableEq M]

structure IsGateCoordinates (S : GateSystem Λ A M) (val : Λ → D) {n : ℕ}
    (pt : Fin n → GatePoint Λ A M) (p : A ⊕ M) (co : Fin n → Fin 2 → D)
    (I : Fin 6 → Finset (Fin n)) (e : Fin 6 → GatePoint Λ A M) : Prop where
  injective : Function.Injective pt
  coordinates_injective : Function.Injective co
  gatePlane_eq : ∀ i, gatePlane (pt i) = some p
  exists_eq : ∀ a, gatePlane a = some p → ∃ i, a = pt i
  gateVector_eq : ∀ i, gateVector S val (pt i) = affineVector p (co i)
  isLinePoint_end : ∀ k, IsLinePoint (e k)
  eq_of_pair : ∀ k k' i j, i ≠ j → i ∈ I k → j ∈ I k → i ∈ I k' → j ∈ I k' → k = k'
  eq_of_end : ∀ k k' i, i ∈ I k → i ∈ I k' → e k = e k' → k = k'
  exists_mem : ∀ i j, i ≠ j → ∃ k, i ∈ I k ∧ j ∈ I k
  sub_mem_span : ∀ k i j, i ∈ I k → j ∈ I k → co j - co i ∈ span D {lineDirection val (e k)}
  line_mem : ∀ k, insert (e k) (pt '' ↑(I k)) ∈ S.lines
  eq_line : ∀ ℓ ∈ S.lines, ∀ i, pt i ∈ ℓ → ∃ k, ℓ = insert (e k) (pt '' ↑(I k))

namespace IsGateCoordinates

variable {S : GateSystem Λ A M} {val : Λ → D} {n : ℕ} {pt : Fin n → GatePoint Λ A M}
  {p : A ⊕ M} {co : Fin n → Fin 2 → D} {I : Fin 6 → Finset (Fin n)}
  {e : Fin 6 → GatePoint Λ A M}

theorem not_isLinePoint (h : IsGateCoordinates S val pt p co I e) (i : Fin n) :
    ¬ IsLinePoint (pt i) := by
  rw [isLinePoint_iff_gatePlane, h.gatePlane_eq i]
  exact Option.some_ne_none p

theorem mem_line_iff (h : IsGateCoordinates S val pt p co I e) (k : Fin 6) (i : Fin n) :
    pt i ∈ insert (e k) (pt '' ↑(I k)) ↔ i ∈ I k := by
  simp only [Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro (h' | ⟨j, hj, hji⟩)
    · exact (h.not_isLinePoint i (by rw [h']; exact h.isLinePoint_end k)).elim
    · rwa [← h.injective hji]
  · exact fun hi => Or.inr ⟨i, hi, rfl⟩

theorem mem_line_iff_of_isLinePoint (h : IsGateCoordinates S val pt p co I e)
    {c : GatePoint Λ A M} (hc : IsLinePoint c) (k : Fin 6) :
    c ∈ insert (e k) (pt '' ↑(I k)) ↔ c = e k := by
  simp only [Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro (h' | ⟨j, -, hj⟩)
    · exact h'
    · exact (h.not_isLinePoint j (by rw [hj]; exact hc)).elim
  · exact Or.inl

theorem exists_smul_of_ne (h : IsGateCoordinates S val pt p co I e) {k : Fin 6} {i j : Fin n}
    (hi : i ∈ I k) (hj : j ∈ I k) (hij : i ≠ j) :
    ∃ t : D, t ≠ 0 ∧ co j - co i = t • lineDirection val (e k) := by
  obtain ⟨t, ht⟩ := mem_span_singleton.1 (h.sub_mem_span k i j hi hj)
  refine ⟨t, ?_, ht.symm⟩
  rintro rfl
  rw [zero_smul, eq_comm, sub_eq_zero] at ht
  exact hij (h.coordinates_injective ht).symm

theorem linearIndepOn_iff_ne_end (h : IsGateCoordinates S val pt p co I e)
    (hval : IsGateValuation S val) (hS : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one)
    {c : GatePoint Λ A M} (hc : IsLinePoint c) {k : Fin 6} {i j : Fin n} (hi : i ∈ I k)
    (hj : j ∈ I k) (hij : i ≠ j) :
    LinearIndepOn D (gateVector S val) {c, pt i, pt j} ↔ c ≠ e k := by
  have hpij : pt i ≠ pt j := fun h' => hij (h.injective h')
  have hci : c ≠ pt i := fun h' => h.not_isLinePoint i (by rw [← h']; exact hc)
  have hcj : c ≠ pt j := fun h' => h.not_isLinePoint j (by rw [← h']; exact hc)
  have hpair := (linearIndepOn_pair_iff' (D := D) (gateVector S val) hpij).1
    (linearIndepOn_gateVector_pair hval hS hpij)
  rw [linearIndepOn_triple_iff _ hci hcj hpij]
  have key : gateVector S val c ∈ span D {gateVector S val (pt i), gateVector S val (pt j)} ↔
      c = e k := by
    rw [gateVector_of_isLinePoint hc, h.gateVector_eq i, h.gateVector_eq j,
      lineVector_mem_span_affineVector_pair_iff]
    obtain ⟨t, ht, hsub⟩ := h.exists_smul_of_ne hi hj hij
    rw [hsub, mem_span_smul_singleton_iff ht]
    exact lineDirection_mem_span_iff hval.injective hval.ne_zero hc (h.isLinePoint_end k)
  rw [key]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', hpair⟩⟩

theorem linearIndepOn_iff_end_ne (h : IsGateCoordinates S val pt p co I e)
    (hval : IsGateValuation S val) (hS : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one)
    {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {k k' : Fin 6}
    (hk : j ∈ I k ∧ i ∈ I k) (hk' : j ∈ I k' ∧ l ∈ I k') :
    LinearIndepOn D (gateVector S val) {pt i, pt j, pt l} ↔ e k ≠ e k' := by
  have hpij : pt i ≠ pt j := fun h' => hij (h.injective h')
  have hpil : pt i ≠ pt l := fun h' => hil (h.injective h')
  have hpjl : pt j ≠ pt l := fun h' => hjl (h.injective h')
  have hpair := (linearIndepOn_pair_iff' (D := D) (gateVector S val) hpjl).1
    (linearIndepOn_gateVector_pair hval hS hpjl)
  rw [linearIndepOn_triple_iff _ hpij hpil hpjl]
  have key : gateVector S val (pt i) ∈
      span D {gateVector S val (pt j), gateVector S val (pt l)} ↔ e k = e k' := by
    rw [h.gateVector_eq i, h.gateVector_eq j, h.gateVector_eq l, affineVector_mem_span_pair_iff]
    obtain ⟨t, ht, hsub⟩ := h.exists_smul_of_ne hk.1 hk.2 (Ne.symm hij)
    obtain ⟨t', ht', hsub'⟩ := h.exists_smul_of_ne hk'.1 hk'.2 hjl
    rw [hsub, hsub', mem_span_smul_singleton_iff ht', smul_mem_span_iff_of_ne_zero ht]
    exact lineDirection_mem_span_iff hval.injective hval.ne_zero (h.isLinePoint_end k)
      (h.isLinePoint_end k')
  rw [key]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', hpair⟩⟩

theorem exists_line_iff_end (h : IsGateCoordinates S val pt p co I e) {c : GatePoint Λ A M}
    (hc : IsLinePoint c) {k : Fin 6} {i j : Fin n} (hi : i ∈ I k) (hj : j ∈ I k) (hij : i ≠ j) :
    (∃ ℓ ∈ S.lines, {c, pt i, pt j} ⊆ ℓ) ↔ c = e k := by
  constructor
  · rintro ⟨ℓ, hℓ, hsub⟩
    obtain ⟨k', rfl⟩ := h.eq_line ℓ hℓ i (hsub (by simp))
    have hi' := (h.mem_line_iff k' i).1 (hsub (by simp))
    have hj' := (h.mem_line_iff k' j).1 (hsub (by simp))
    have hc' := (h.mem_line_iff_of_isLinePoint hc k').1 (hsub (by simp))
    rw [h.eq_of_pair k k' i j hij hi hj hi' hj']
    exact hc'
  · rintro rfl
    refine ⟨_, h.line_mem k, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact (h.mem_line_iff k i).2 hi
    · exact (h.mem_line_iff k j).2 hj

theorem exists_line_iff_mem (h : IsGateCoordinates S val pt p co I e) {i j l : Fin n} :
    (∃ ℓ ∈ S.lines, {pt i, pt j, pt l} ⊆ ℓ) ↔ ∃ k, i ∈ I k ∧ j ∈ I k ∧ l ∈ I k := by
  constructor
  · rintro ⟨ℓ, hℓ, hsub⟩
    obtain ⟨k, rfl⟩ := h.eq_line ℓ hℓ i (hsub (by simp))
    exact ⟨k, (h.mem_line_iff k i).1 (hsub (by simp)), (h.mem_line_iff k j).1 (hsub (by simp)),
      (h.mem_line_iff k l).1 (hsub (by simp))⟩
  · rintro ⟨k, hi, hj, hl⟩
    refine ⟨_, h.line_mem k, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact (h.mem_line_iff k i).2 hi
    · exact (h.mem_line_iff k j).2 hj
    · exact (h.mem_line_iff k l).2 hl

theorem linearIndepOn_line_iff (h : IsGateCoordinates S val pt p co I e)
    (hval : IsGateValuation S val) (hS : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one)
    {c : GatePoint Λ A M} (hc : IsLinePoint c) {i j : Fin n} (hij : i ≠ j) :
    LinearIndepOn D (gateVector S val) {c, pt i, pt j} ↔
      ∀ ℓ ∈ S.lines, ¬ {c, pt i, pt j} ⊆ ℓ := by
  obtain ⟨k, hi, hj⟩ := h.exists_mem i j hij
  rw [h.linearIndepOn_iff_ne_end hval hS hc hi hj hij]
  have hiff := h.exists_line_iff_end hc hi hj hij
  constructor
  · intro hne ℓ hℓ hsub
    exact hne (hiff.1 ⟨ℓ, hℓ, hsub⟩)
  · intro hno heq
    obtain ⟨ℓ, hℓ, hsub⟩ := hiff.2 heq
    exact hno ℓ hℓ hsub

theorem linearIndepOn_three_iff (h : IsGateCoordinates S val pt p co I e)
    (hval : IsGateValuation S val) (hS : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one)
    {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    LinearIndepOn D (gateVector S val) {pt i, pt j, pt l} ↔
      ∀ ℓ ∈ S.lines, ¬ {pt i, pt j, pt l} ⊆ ℓ := by
  obtain ⟨k, hk⟩ := h.exists_mem j i (Ne.symm hij)
  obtain ⟨k', hk'⟩ := h.exists_mem j l hjl
  rw [h.linearIndepOn_iff_end_ne hval hS hij hil hjl hk hk']
  have hiff : e k = e k' ↔ ∃ ℓ ∈ S.lines, {pt i, pt j, pt l} ⊆ ℓ := by
    rw [h.exists_line_iff_mem]
    constructor
    · intro heq
      have hkk := h.eq_of_end k k' j hk.1 hk'.1 heq
      refine ⟨k, hk.2, hk.1, ?_⟩
      rw [hkk]
      exact hk'.2
    · rintro ⟨k'', hi, hj, hl⟩
      have h1 := h.eq_of_pair k k'' j i (Ne.symm hij) hk.1 hk.2 hj hi
      have h2 := h.eq_of_pair k' k'' j l hjl hk'.1 hk'.2 hj hl
      rw [h1, h2]
  constructor
  · intro hne ℓ hℓ hsub
    exact hne (hiff.2 ⟨ℓ, hℓ, hsub⟩)
  · intro hno heq
    obtain ⟨ℓ, hℓ, hsub⟩ := hiff.1 heq
    exact hno ℓ hℓ hsub

theorem not_subset_of_gatePlane_ne (h : IsGateCoordinates S val pt p co I e) (i : Fin n)
    {b c : GatePoint Λ A M} (hbc : b ≠ c) (hb : gatePlane b ≠ some p)
    (hc : gatePlane c ≠ some p) : ∀ ℓ ∈ S.lines, ¬ {pt i, b, c} ⊆ ℓ := by
  intro ℓ hℓ hsub
  obtain ⟨k, rfl⟩ := h.eq_line ℓ hℓ i (hsub (by simp))
  have hb' := hsub (show b ∈ ({pt i, b, c} : Set (GatePoint Λ A M)) by simp)
  have hc' := hsub (show c ∈ ({pt i, b, c} : Set (GatePoint Λ A M)) by simp)
  simp only [Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at hb' hc'
  rcases hb' with hb' | ⟨j, -, rfl⟩
  · rcases hc' with hc' | ⟨j', -, rfl⟩
    · exact hbc (hb'.trans hc'.symm)
    · exact hc (h.gatePlane_eq j')
  · exact hb (h.gatePlane_eq j)

end IsGateCoordinates

variable {S : GateSystem Λ A M} {val : Λ → D}

omit [DecidableEq A] [DecidableEq M] in
theorem mem_span_lineDirection_of_eq {s t : GatePoint Λ A M} {w : Fin 2 → D} (h : t = s)
    (hw : w ∈ span D {lineDirection val s}) : w ∈ span D {lineDirection val t} := h ▸ hw

omit [DecidableEq A] [DecidableEq M] in
theorem additionCoordinates_sub_mem_span (hval : IsGateValuation S val) (g : A) :
    ∀ k i j, i ∈ additionIndices k → j ∈ additionIndices k → i < j →
      additionCoordinates (val (S.summand₁ g)) (val (S.sum g)) j -
          additionCoordinates (val (S.summand₁ g)) (val (S.sum g)) i ∈
        span D {(lineDirection (A := A) (M := M) val
          (additionEnd (S.summand₁ g) (S.summand₂ g) (S.sum g) k))} := by
  have hz := hval.sum g
  intro k i j hi hj hij
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [additionIndices] at hi hj hij
  all_goals first
    | exact mem_span_lineDirection_of_eq (s := zero) rfl
        (mem_span_lineDirection_zero (by simp [additionCoordinates, hz]))
    | exact mem_span_lineDirection_of_eq (s := infinity) rfl
        (mem_span_lineDirection_infinity (by simp [additionCoordinates, hz]))
    | exact mem_span_lineDirection_of_eq (s := name _) rfl
        (mem_span_lineDirection_name _ (by simp [additionCoordinates, hz]))

omit [DecidableEq A] [DecidableEq M] in
theorem multiplicationCoordinates_sub_mem_span (hval : IsGateValuation S val) (g : M)
    (hx : val (S.factor₁ g) ≠ 0) :
    ∀ k i j, i ∈ multiplicationIndices k → j ∈ multiplicationIndices k → i < j →
      multiplicationCoordinates (val (S.factor₁ g)) (val (S.factor₂ g)) j -
          multiplicationCoordinates (val (S.factor₁ g)) (val (S.factor₂ g)) i ∈
        span D {(lineDirection (A := A) (M := M) val
          (multiplicationEnd S.one (S.factor₁ g) (S.factor₂ g) (S.product g) k))} := by
  have hz := hval.product g
  have h1 := hval.one
  intro k i j hi hj hij
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [multiplicationIndices] at hi hj hij
  all_goals first
    | exact mem_span_lineDirection_of_eq (s := zero) rfl
        (mem_span_lineDirection_zero (by simp [multiplicationCoordinates]))
    | exact mem_span_lineDirection_of_eq (s := infinity) rfl
        (mem_span_lineDirection_infinity (by simp [multiplicationCoordinates]))
    | exact mem_span_lineDirection_of_eq (s := name _) rfl (mem_span_lineDirection_name _
        (by simp [multiplicationCoordinates, hz, h1, hx]))

theorem isGateCoordinates_addition (hS : S.IsAdmissible) (hval : IsGateValuation S val)
    (g : A) :
    IsGateCoordinates S val (fun i => addition g i) (Sum.inl g)
      (additionCoordinates (val (S.summand₁ g)) (val (S.sum g))) additionIndices
      (additionEnd (S.summand₁ g) (S.summand₂ g) (S.sum g)) where
  injective i j h := (GatePoint.addition.inj h).2
  coordinates_injective :=
    additionCoordinates_injective (hval.ne_zero _) (hval.summand₁_ne_sum g)
  gatePlane_eq _ := rfl
  exists_eq a ha := by
    cases a <;> simp [gatePlane] at ha
    case addition g' i => exact ⟨i, by rw [ha]⟩
  gateVector_eq _ := rfl
  isLinePoint_end := isLinePoint_additionEnd _ _ _
  eq_of_pair := additionIndices_pair
  eq_of_end := additionEnd_injOn (hS.1 g).1 (hS.1 g).2
  exists_mem := by decide
  sub_mem_span := sub_mem_span_of_lt (additionCoordinates_sub_mem_span hval g)
  line_mem k := Or.inr (Or.inl ⟨g, k, rfl⟩)
  eq_line ℓ hℓ i hi := by
    rcases hℓ with rfl | ⟨g', k, rfl⟩ | ⟨g', k, rfl⟩
    · exact (not_isLinePoint_addition (Λ := Λ) (M := M) g i hi).elim
    · rcases mem_additionLine.1 hi with h' | ⟨j, -, h'⟩
      · exact (not_isLinePoint_addition g i
          (by rw [h']; exact isLinePoint_additionEnd _ _ _ k)).elim
      · cases h'
        exact ⟨k, rfl⟩
    · rcases mem_multiplicationLine.1 hi with h' | ⟨j, -, h'⟩
      · exact (not_isLinePoint_addition g i
          (by rw [h']; exact isLinePoint_multiplicationEnd _ _ _ _ k)).elim
      · cases h'

theorem isGateCoordinates_multiplication (hS : S.IsAdmissible) (hval : IsGateValuation S val)
    (g : M) :
    IsGateCoordinates S val (fun i => multiplication g i) (Sum.inr g)
      (multiplicationCoordinates (val (S.factor₁ g)) (val (S.factor₂ g))) multiplicationIndices
      (multiplicationEnd S.one (S.factor₁ g) (S.factor₂ g) (S.product g)) where
  injective i j h := (GatePoint.multiplication.inj h).2
  coordinates_injective :=
    multiplicationCoordinates_injective (hval.ne_zero _) (hval.factor₁_ne_one g (hS.2 g).1)
      (hval.ne_zero _) (by rw [← hval.one]; exact fun h' => (hS.2 g).2.1 (hval.injective h'))
  gatePlane_eq _ := rfl
  exists_eq a ha := by
    cases a <;> simp [gatePlane] at ha
    case multiplication g' i => exact ⟨i, by rw [ha]⟩
  gateVector_eq _ := rfl
  isLinePoint_end := isLinePoint_multiplicationEnd _ _ _ _
  eq_of_pair := multiplicationIndices_pair
  eq_of_end := multiplicationEnd_injOn (hS.2 g).1 (hS.2 g).2.1 (hS.2 g).2.2.1 (hS.2 g).2.2.2
  exists_mem := by decide
  sub_mem_span :=
    sub_mem_span_of_lt (multiplicationCoordinates_sub_mem_span hval g (hval.ne_zero _))
  line_mem k := Or.inr (Or.inr ⟨g, k, rfl⟩)
  eq_line ℓ hℓ i hi := by
    rcases hℓ with rfl | ⟨g', k, rfl⟩ | ⟨g', k, rfl⟩
    · exact (not_isLinePoint_multiplication (Λ := Λ) (A := A) g i hi).elim
    · rcases mem_additionLine.1 hi with h' | ⟨j, -, h'⟩
      · exact (not_isLinePoint_multiplication g i
          (by rw [h']; exact isLinePoint_additionEnd _ _ _ k)).elim
      · cases h'
    · rcases mem_multiplicationLine.1 hi with h' | ⟨j, -, h'⟩
      · exact (not_isLinePoint_multiplication g i
          (by rw [h']; exact isLinePoint_multiplicationEnd _ _ _ _ k)).elim
      · cases h'
        exact ⟨k, rfl⟩

theorem exists_isGateCoordinates (hS : S.IsAdmissible) (hval : IsGateValuation S val)
    {a : GatePoint Λ A M} (ha : ¬ IsLinePoint a) :
    ∃ (n : ℕ) (pt : Fin n → GatePoint Λ A M) (p : A ⊕ M) (co : Fin n → Fin 2 → D)
      (I : Fin 6 → Finset (Fin n)) (e : Fin 6 → GatePoint Λ A M),
      IsGateCoordinates S val pt p co I e ∧ ∃ i, a = pt i := by
  cases a with
  | zero => exact (ha trivial).elim
  | infinity => exact (ha trivial).elim
  | name s => exact (ha trivial).elim
  | addition g i => exact ⟨4, _, _, _, _, _, isGateCoordinates_addition hS hval g, i, rfl⟩
  | multiplication g i =>
    exact ⟨5, _, _, _, _, _, isGateCoordinates_multiplication hS hval g, i, rfl⟩

theorem linearIndepOn_triple_iff_of_gatePlane (hS : S.IsAdmissible)
    (hval : IsGateValuation S val) {a b c : GatePoint Λ A M} {q : A ⊕ M}
    (ha : gatePlane a = some q) (hb : gatePlane b ≠ some q) (hc : gatePlane c ≠ some q)
    (hbc : b ≠ c) :
    LinearIndepOn D (gateVector S val) {a, b, c} ↔ ∀ ℓ ∈ S.lines, ¬ {a, b, c} ⊆ ℓ := by
  have hS' : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one := fun g =>
    ⟨(hS.2 g).1, (hS.2 g).2.1⟩
  have hal : ¬ IsLinePoint a := by
    rw [isLinePoint_iff_gatePlane, ha]
    exact Option.some_ne_none q
  obtain ⟨n, pt, p, co, I, e, h, i, rfl⟩ := exists_isGateCoordinates hS hval hal
  have hpq : p = q := Option.some_injective _ ((h.gatePlane_eq i).symm.trans ha)
  subst hpq
  have hab : pt i ≠ b := fun h' => hb (h' ▸ ha)
  have hac : pt i ≠ c := fun h' => hc (h' ▸ ha)
  refine iff_of_true ?_ (h.not_subset_of_gatePlane_ne i hbc hb hc)
  rw [linearIndepOn_insert (s := {b, c}) (a := pt i) (by simp [hab, hac]), Set.image_pair]
  exact ⟨linearIndepOn_gateVector_pair hval hS' hbc,
    gateVector_notMem_span_pair_of_gatePlane ha hb hc⟩

theorem linearIndepOn_triple_iff_of_pair (hS : S.IsAdmissible) (hval : IsGateValuation S val)
    {n : ℕ} {pt : Fin n → GatePoint Λ A M} {p : A ⊕ M} {co : Fin n → Fin 2 → D}
    {I : Fin 6 → Finset (Fin n)} {e : Fin 6 → GatePoint Λ A M}
    (h : IsGateCoordinates S val pt p co I e) {i j : Fin n} (hij : i ≠ j)
    {c : GatePoint Λ A M} (hc : gatePlane c ≠ some p) :
    LinearIndepOn D (gateVector S val) {pt i, pt j, c} ↔
      ∀ ℓ ∈ S.lines, ¬ {pt i, pt j, c} ⊆ ℓ := by
  have hS' : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one := fun g =>
    ⟨(hS.2 g).1, (hS.2 g).2.1⟩
  have hset : ({pt i, pt j, c} : Set (GatePoint Λ A M)) = {c, pt i, pt j} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset]
  by_cases hcl : IsLinePoint c
  · exact h.linearIndepOn_line_iff hval hS' hcl hij
  · obtain ⟨q, hq⟩ : ∃ q, gatePlane c = some q :=
      Option.ne_none_iff_exists'.1 fun h' => hcl (isLinePoint_iff_gatePlane.2 h')
    have hqp : q ≠ p := fun h' => hc (h' ▸ hq)
    have hiq : gatePlane (pt i) ≠ some q := by
      rw [h.gatePlane_eq i]
      exact fun h' => hqp (Option.some_injective _ h').symm
    have hjq : gatePlane (pt j) ≠ some q := by
      rw [h.gatePlane_eq j]
      exact fun h' => hqp (Option.some_injective _ h').symm
    exact linearIndepOn_triple_iff_of_gatePlane hS hval hq hiq hjq
      (fun h' => hij (h.injective h'))

theorem linearIndepOn_triple_iff_of_gate (hS : S.IsAdmissible) (hval : IsGateValuation S val)
    {n : ℕ} {pt : Fin n → GatePoint Λ A M} {p : A ⊕ M} {co : Fin n → Fin 2 → D}
    {I : Fin 6 → Finset (Fin n)} {e : Fin 6 → GatePoint Λ A M}
    (h : IsGateCoordinates S val pt p co I e) (i : Fin n) {b c : GatePoint Λ A M}
    (hab : pt i ≠ b) (hac : pt i ≠ c) (hbc : b ≠ c) :
    LinearIndepOn D (gateVector S val) {pt i, b, c} ↔ ∀ ℓ ∈ S.lines, ¬ {pt i, b, c} ⊆ ℓ := by
  have hS' : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one := fun g =>
    ⟨(hS.2 g).1, (hS.2 g).2.1⟩
  by_cases hb : gatePlane b = some p
  · obtain ⟨j, rfl⟩ := h.exists_eq b hb
    have hij : i ≠ j := fun h' => hab (by rw [h'])
    by_cases hc : gatePlane c = some p
    · obtain ⟨l, rfl⟩ := h.exists_eq c hc
      exact h.linearIndepOn_three_iff hval hS' hij (fun h' => hac (by rw [h']))
        (fun h' => hbc (by rw [h']))
    · exact linearIndepOn_triple_iff_of_pair hS hval h hij hc
  · by_cases hc : gatePlane c = some p
    · obtain ⟨l, rfl⟩ := h.exists_eq c hc
      have hil : i ≠ l := fun h' => hac (by rw [h'])
      have hset : ({pt i, b, pt l} : Set (GatePoint Λ A M)) = {pt i, pt l, b} := by
        rw [Set.pair_comm]
      rw [hset]
      exact linearIndepOn_triple_iff_of_pair hS hval h hil hb
    · exact linearIndepOn_triple_iff_of_gatePlane hS hval (h.gatePlane_eq i) hb hc hbc

theorem linearIndepOn_triple_gateVector_iff (hS : S.IsAdmissible)
    (hval : IsGateValuation S val) {a b c : GatePoint Λ A M} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    LinearIndepOn D (gateVector S val) {a, b, c} ↔ ∀ ℓ ∈ S.lines, ¬ {a, b, c} ⊆ ℓ := by
  by_cases ha : IsLinePoint a
  · by_cases hb : IsLinePoint b
    · by_cases hc : IsLinePoint c
      · refine iff_of_false (not_linearIndepOn_of_isLinePoint hab hac hbc ha hb hc) ?_
        intro h
        refine h commonLine (Or.inl rfl) ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      · obtain ⟨n, pt, p, co, I, e, h, i, rfl⟩ := exists_isGateCoordinates hS hval hc
        have hset : ({a, b, pt i} : Set (GatePoint Λ A M)) = {pt i, a, b} := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [hset]
        exact linearIndepOn_triple_iff_of_gate hS hval h i (Ne.symm hac) (Ne.symm hbc) hab
    · obtain ⟨n, pt, p, co, I, e, h, i, rfl⟩ := exists_isGateCoordinates hS hval hb
      rw [Set.insert_comm]
      exact linearIndepOn_triple_iff_of_gate hS hval h i (Ne.symm hab) hbc hac
  · obtain ⟨n, pt, p, co, I, e, h, i, rfl⟩ := exists_isGateCoordinates hS hval ha
    exact linearIndepOn_triple_iff_of_gate hS hval h i hab hac hbc

theorem isIndepOfLines_iff_linearIndepOn (hS : S.IsAdmissible) (hval : IsGateValuation S val)
    (T : Set (GatePoint Λ A M)) (hT : T.ncard ≤ 3) (hfin : T.Finite) :
    IsIndepOfLines S.lines T ↔ LinearIndepOn D (gateVector S val) T := by
  have hS' : ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one := fun g =>
    ⟨(hS.2 g).1, (hS.2 g).2.1⟩
  obtain ⟨m, hm⟩ : ∃ m, T.ncard = m := ⟨_, rfl⟩
  have hm3 : m ≤ 3 := hm ▸ hT
  interval_cases m
  · have hT0 : T = ∅ := (Set.ncard_eq_zero hfin).1 hm
    subst hT0
    exact iff_of_true (Or.inl (by omega)) (linearIndepOn_empty D _)
  · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.1 hm
    exact iff_of_true (Or.inl (by omega))
      ((linearIndepOn_singleton_iff D).2 (gateVector_ne_zero a))
  · obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 hm
    exact iff_of_true (Or.inl (by omega)) (linearIndepOn_gateVector_pair hval hS' hab)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.1 hm
    unfold IsIndepOfLines
    rw [hm, linearIndepOn_triple_gateVector_iff hS hval hab hac hbc]
    constructor
    · rintro (h | h)
      · omega
      · exact h.2
    · exact fun h => Or.inr ⟨rfl, h⟩

theorem exists_rows_gateSystem [Finite Λ] [Finite A] [Finite M] [Infinite D]
    (hS : S.IsAdmissible) (hval : IsGateValuation S val) :
    ∃ w : GatePoint Λ A M → Fin 3 → D, ∀ I : Set (GatePoint Λ A M),
      (matroidOfLines S.lines (GateSystem.isPartialLinearSpace_lines hS)).Indep I ↔
        LinearIndependent D (fun i : I => w i) := by
  have : Fintype (A ⊕ M) := Fintype.ofFinite _
  exact exists_rows_matroidOfLines (GateSystem.isPartialLinearSpace_lines hS) (gateVector S val)
    fun T hT => isIndepOfLines_iff_linearIndepOn hS hval T hT (Set.toFinite T)

end B0181
