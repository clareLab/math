module

public import B0199.Moment.Means.PaddedAssembly
public import B0198.Moment.Means.CubeVertices

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums Finset
open B0198.Moment.Means (vertex flips box_derivative_eq corners_iff faces_iff)
open B0199.Moment.Algebra (Cube cornerSet)
open scoped ComplexConjugate

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem toComplex_eq_base : B0199.Moment.toComplex = B0198.Moment.toComplex := rfl

theorem vertex_false (l : List Axis) (x y : Points l) : vertex l (fun _ => false) x y = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change (if false = true then b else a, vertex l (fun _ => false) x y) = (a, x)
    rw [ih]
    rfl

theorem vertex_true (l : List Axis) (x y : Points l) : vertex l (fun _ => true) x y = y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change (if true = true then b else a, vertex l (fun _ => true) x y) = (b, y)
    rw [ih]
    rfl

theorem pointValue_vertex (n : ℕ) (ax : Fin n → Axis) (ε : Fin (axisList n ax).length → Bool)
    (x y : Points (axisList n ax)) (i : Fin n) :
    pointValue n ax (vertex (axisList n ax) ε x y) i =
      if ε (Fin.cast (length_axisList n ax).symm i) then pointValue n ax y i
      else pointValue n ax x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    refine Fin.cases ?_ (fun j => ?_) i
    · change (if ε ⟨0, Nat.succ_pos _⟩ then b else a) =
        if ε (Fin.cast (length_axisList (n + 1) ax).symm 0) then b else a
      rfl
    · change pointValue n (fun i => ax i.succ)
          (vertex (axisList n fun i => ax i.succ) (fun i => ε i.succ) x y) j =
        if ε (Fin.cast (length_axisList (n + 1) ax).symm j.succ) then
          pointValue n (fun i => ax i.succ) y j else pointValue n (fun i => ax i.succ) x j
      rw [ih]
      rfl

theorem apart_axisList_iff (n : ℕ) (ax : Fin n → Axis) (x y : Points (axisList n ax)) :
    apart (axisList n ax) x y ↔ ∀ i, pointValue n ax x i ≠ pointValue n ax y i := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ n ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change a ≠ b ∧ apart (axisList n fun i => ax i.succ) x y ↔ _
    rw [ih, Fin.forall_fin_succ]
    exact Iff.rfl

theorem length_prefixAxes (fr : Shape D d m) : fr.prefixAxes.length = m - 2 :=
  length_axisList _ _

def prefixFlip (fr : Shape D d m) (ε : Fin fr.prefixAxes.length → Bool) : Fin (m - 2) → Bool :=
  fun i => ε (Fin.cast (length_prefixAxes fr).symm i)

theorem flips_cast {k n : ℕ} (h : k = n) (ε : Fin k → Bool) :
    flips (fun i : Fin n => ε (Fin.cast h.symm i)) = flips ε := by
  subst h
  rfl

theorem sum_prefixFlip {M : Type} [AddCommMonoid M] (fr : Shape D d m)
    (g : (Fin (m - 2) → Bool) → M) :
    ∑ ε : Fin fr.prefixAxes.length → Bool, g (prefixFlip fr ε) = ∑ e, g e :=
  Fintype.sum_equiv (Equiv.arrowCongr (finCongr (length_prefixAxes fr)) (Equiv.refl Bool)) _ _
    fun _ => rfl

theorem prefixFlip_surjective (fr : Shape D d m) (e : Fin (m - 2) → Bool) :
    prefixFlip fr (fun j => e (Fin.cast (length_prefixAxes fr) j)) = e := by
  funext i
  rfl

def corner (e : Fin (m - 2) → Bool) (α β : Bool) : Cube (Position m)
  | .inl i => e i
  | .inr j => if j = 0 then α else β

theorem corner_posA (e : Fin (m - 2) → Bool) (α β : Bool) : corner e α β (posA m) = α := by
  simp [corner, posA]

theorem corner_posB (e : Fin (m - 2) → Bool) (α β : Bool) : corner e α β (posB m) = β := by
  simp [corner, posB]

def cornerEquiv (m : ℕ) : (Fin (m - 2) → Bool) × Bool × Bool ≃ Cube (Position m) where
  toFun x := corner x.1 x.2.1 x.2.2
  invFun E := (fun i => E (.inl i), E (posA m), E (posB m))
  left_inv x := by
    obtain ⟨e, α, β⟩ := x
    simp only [corner_posA, corner_posB]
    rfl
  right_inv E := by
    funext s
    rcases s with i | j
    · rfl
    · fin_cases j <;> rfl

theorem sum_corner {M : Type} [AddCommMonoid M] (f : Cube (Position m) → M) :
    ∑ E, f E = ∑ e : Fin (m - 2) → Bool, ∑ α : Bool, ∑ β : Bool, f (corner e α β) := by
  rw [← Fintype.sum_equiv (cornerEquiv m) (fun x => f (corner x.1 x.2.1 x.2.2)) f
    fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]

theorem neg_one_pow_card_cornerSet {S : Type} [Fintype S] (E : Cube S) :
    (-1 : ℤ) ^ (cornerSet E).card = ∏ s, if E s = true then -1 else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

theorem neg_one_pow_card_corner (e : Fin (m - 2) → Bool) (α β : Bool) :
    (-1 : ℤ) ^ (cornerSet (corner e α β)).card =
      (-1) ^ flips e * (if α then -1 else 1) * (if β then -1 else 1) := by
  rw [neg_one_pow_card_cornerSet, Fintype.prod_sum_type, Fin.prod_univ_two]
  have h : (-1 : ℤ) ^ flips e =
      ∏ i : Fin (m - 2), if corner e α β (.inl i) = true then -1 else 1 :=
    neg_one_pow_card_cornerSet e
  rw [h, mul_assoc]
  congr 2

theorem neg_one_pow_mul_sub {k n : ℕ} (h : k ≤ n) :
    (-1 : ℤ) ^ n * (-1) ^ (n - k) = (-1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, mul_one]

theorem card_cornerSet_le (hm : 2 ≤ m) (E : Cube (Position m)) : (cornerSet E).card ≤ m := by
  have h := Finset.card_le_univ (cornerSet E)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

theorem signed_sum (hm : 2 ≤ m) {M : Type} [AddCommGroup M] (ψ : Cube (Position m) → M) :
    ∑ e : Fin (m - 2) → Bool, ((-1 : ℤ) ^ flips e) • (ψ (corner e false false) -
      ψ (corner e true false) - ψ (corner e false true) + ψ (corner e true true)) =
      ((-1 : ℤ) ^ m) • ∑ E, cornerSign m E • ψ E := by
  rw [Finset.smul_sum]
  have h : ∀ E : Cube (Position m), ((-1 : ℤ) ^ m) • cornerSign m E • ψ E =
      ((-1 : ℤ) ^ (cornerSet E).card) • ψ E := by
    intro E
    rw [smul_smul, cornerSign, neg_one_pow_mul_sub (card_cornerSet_le hm E)]
  rw [Finset.sum_congr rfl fun E _ => h E, sum_corner]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [neg_one_pow_card_corner, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_neg,
    mul_one, neg_neg, neg_smul, smul_add, smul_sub]
  abel

theorem prefixEntry_vertex (fr : Shape D d m) (ε : Fin fr.prefixAxes.length → Bool)
    (x y : Points fr.prefixAxes) (i : Fin (m - 2)) :
    fr.prefixEntry (vertex fr.prefixAxes ε x y) i =
      if prefixFlip fr ε i then fr.prefixEntry y i else fr.prefixEntry x i :=
  (congrArg (padding D m fr.H (fr.prefixRecords i))
    (pointValue_vertex (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1) ε x y i)).trans
    (apply_ite (padding D m fr.H (fr.prefixRecords i)) _ _ _)

theorem tupleAt_vertex (fr : Shape D d m) {x y : Points fr.prefixAxes}
    {a r : fr.axisA.carrier} {b s : fr.axisB.carrier} {t₀ t₁ : ActiveTuple m D.F}
    (h₀ : fr.tupleAt x a b = some t₀) (h₁ : fr.tupleAt y r s = some t₁)
    (ε : Fin fr.prefixAxes.length → Bool) (α β : Bool) :
    fr.tupleAt (vertex fr.prefixAxes ε x y) (if α then r else a) (if β then s else b) =
      some (cubeCorner t₀ t₁ (corner (prefixFlip fr ε) α β)) := by
  rw [tupleAt_eq_some_iff] at h₀ h₁ ⊢
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [prefixEntry_vertex]
    by_cases hc : prefixFlip fr ε i = true
    · simp only [hc, ↓reduceIte, cubeCorner, corner]
      exact h₁.1 i
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, cubeCorner, corner]
      exact h₀.1 i
  · simp only [cubeCorner, corner_posA]
    cases α
    · exact h₀.2.1
    · exact h₁.2.1
  · simp only [cubeCorner, corner_posB]
    cases β
    · exact h₀.2.2
    · exact h₁.2.2

theorem box_specifiedPhase (hm : 2 ≤ m) (fr : Shape D d m) (spec : fr.Specification)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier}
    {b s : fr.axisB.carrier} {t₀ t₁ : ActiveTuple m D.F}
    (h₀ : fr.tupleAt x a b = some t₀) (h₁ : fr.tupleAt y r s = some t₁)
    (hall : ∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) :
    box (derivative fr.prefixAxes (specifiedPhase fr spec F₀ c) x y) a r b s =
      toComplex ((c.val : ℤ) • ((-1 : ℤ) ^ m • ∑ E, cornerSign m E •
        phaseValueP d (fr.twistAt (cubeCorner t₀ t₁ E)) m F₀
          (fr.labelledRep (cubeCorner t₀ t₁ E) 2 spec.column))) := by
  set ψ : Cube (Position m) → B0198.Cohomology.Circle := fun E =>
    phaseValueP d (fr.twistAt (cubeCorner t₀ t₁ E)) m F₀
      (fr.labelledRep (cubeCorner t₀ t₁ E) 2 spec.column) with hψ
  have key := box_derivative_eq fr.prefixAxes (specifiedPhase fr spec F₀ c) x y a r b s
    (fun ε α β => (c.val : ℤ) • ψ (corner (prefixFlip fr ε) α β)) fun ε α β => by
      rw [← toComplex_eq_base]
      unfold specifiedPhase
      rw [tupleAt_vertex fr h₀ h₁ ε α β]
      simp only [hall, ↓reduceIte, hψ, natCast_zsmul]
  rw [key, toComplex_eq_base]
  congr 1
  have hs : ∀ ε : Fin fr.prefixAxes.length → Bool,
      ((-1 : ℤ) ^ flips ε) • ((c.val : ℤ) • ψ (corner (prefixFlip fr ε) false false) -
        (c.val : ℤ) • ψ (corner (prefixFlip fr ε) true false) -
        (c.val : ℤ) • ψ (corner (prefixFlip fr ε) false true) +
        (c.val : ℤ) • ψ (corner (prefixFlip fr ε) true true)) =
      (fun e => (c.val : ℤ) • (((-1 : ℤ) ^ flips e) • (ψ (corner e false false) -
        ψ (corner e true false) - ψ (corner e false true) + ψ (corner e true true))))
        (prefixFlip fr ε) := by
    intro ε
    have hf : flips (prefixFlip fr ε) = flips ε := flips_cast (length_prefixAxes fr) ε
    beta_reduce
    rw [hf, ← smul_sub, ← smul_sub, ← smul_add, smul_smul, smul_smul, mul_comm]
  refine (Finset.sum_congr rfl fun ε _ => hs ε).trans ((sum_prefixFlip fr (fun e =>
    (c.val : ℤ) • (((-1 : ℤ) ^ flips e) • (ψ (corner e false false) -
      ψ (corner e true false) - ψ (corner e false true) + ψ (corner e true true))))).trans ?_)
  rw [← Finset.smul_sum, signed_sum hm]

theorem specified_vertices (fr : Shape D d m) (spec : fr.Specification)
    {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier} {b s : fr.axisB.carrier}
    (hbd : boundary fr.prefixAxes (fr.specifiedFixed spec) x y a r b s)
    (hP : fr.specifiedFixed spec x a b) (ε : Fin fr.prefixAxes.length → Bool) (α β : Bool) :
    fr.specifiedFixed spec (vertex fr.prefixAxes ε x y) (if α then r else a)
      (if β then s else b) := by
  obtain ⟨hf, hc⟩ := hbd
  rw [B0198.Moment.Means.faces_iff] at hf
  rw [B0198.Moment.Means.corners_iff] at hc
  cases α <;> cases β <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hε : ∃ i, ε i = true
    · exact hf ε hε
    · have hε' : ε = fun _ => false :=
        funext fun i => Bool.eq_false_iff.mpr fun h => hε ⟨i, h⟩
      rw [hε', vertex_false]
      exact hP
  · exact (hc ε).2.1
  · exact (hc ε).1
  · exact (hc ε).2.2

theorem specified_cube (fr : Shape D d m) (spec : fr.Specification)
    {x y : Points fr.prefixAxes} {a r : fr.axisA.carrier} {b s : fr.axisB.carrier}
    (hxy : apart fr.prefixAxes x y) (har : a ≠ r) (hbs : b ≠ s)
    (hbd : boundary fr.prefixAxes (fr.specifiedFixed spec) x y a r b s)
    (hP : fr.specifiedFixed spec x a b) :
    ∃ t₀ t₁ : ActiveTuple m D.F, fr.tupleAt x a b = some t₀ ∧ fr.tupleAt y r s = some t₁ ∧
      (∀ E, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ E)) ∧ ∀ u, t₀ u ≠ t₁ u := by
  have hall := specified_vertices fr spec hbd hP
  obtain ⟨t₀, ht₀, -⟩ := hP
  have h1 := hall (fun _ => true) true true
  simp only [↓reduceIte, vertex_true] at h1
  obtain ⟨t₁, ht₁, -⟩ := h1
  refine ⟨t₀, t₁, ht₀, ht₁, ?_, ?_⟩
  · intro E
    obtain ⟨t, ht, hsat⟩ := hall (fun j => E (.inl (Fin.cast (length_prefixAxes fr) j)))
      (E (posA m)) (E (posB m))
    rw [tupleAt_vertex fr ht₀ ht₁] at ht
    have hE : corner (prefixFlip fr fun j => E (.inl (Fin.cast (length_prefixAxes fr) j)))
        (E (posA m)) (E (posB m)) = E := (cornerEquiv m).right_inv E
    rw [hE] at ht
    rw [Option.some_injective _ ht]
    exact hsat
  rw [tupleAt_eq_some_iff] at ht₀ ht₁
  intro u heq
  rcases u with i | j
  · have h0 := ht₀.1 i
    rw [heq] at h0
    exact (apart_axisList_iff (m - 2) (fun i => paddedAxis D fr.H (fr.prefixRecords i).1) x
      y).mp hxy i (padding_injective h0 (ht₁.1 i))
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have h0 := ht₀.2.1
      have e : t₀ (posA m) = t₁ (posA m) := heq
      rw [e] at h0
      exact har (padding_injective h0 ht₁.2.1)
    · have h0 := ht₀.2.2
      have e : t₀ (posB m) = t₁ (posB m) := heq
      rw [e] at h0
      exact hbs (padding_injective h0 ht₁.2.2)

end B0199.Moment.Means
