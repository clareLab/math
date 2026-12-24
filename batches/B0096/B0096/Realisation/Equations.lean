module

public import B0096.Realisation.Complex
public import Lueck.Nullity.Basic

@[expose] public section

namespace B0096

noncomputable section

open Module Lueck

section Chain

variable {R : Type*} [CommRing R] {n : ℕ}

def chainTerm (m : Fin (n + 2)) : Fin 3 → (Fin (n + 3) ⊕ Unit) ⊕ Fin (n + 1) :=
  ![Fin.cases (.inl (.inl 0)) (fun k => .inr k) m,
    Fin.lastCases (.inl (.inr ())) (fun k => .inr k) m, .inl (.inl m.succ)]

theorem sum_chainTerm (Ψ : (Fin (n + 3) ⊕ Unit) ⊕ Fin (n + 1) → R) :
    ∑ m : Fin (n + 2), ∑ i : Fin 3, (-1) ^ i.val * Ψ (chainTerm m i) =
      ∑ a, Ψ (.inl (.inl a)) - Ψ (.inl (.inr ())) := by
  have first : ∑ m : Fin (n + 2), Ψ (chainTerm m 0) = Ψ (.inl (.inl 0)) + ∑ k, Ψ (.inr k) := by
    rw [Fin.sum_univ_succ]; simp [chainTerm]
  have second : ∑ m : Fin (n + 2), Ψ (chainTerm m 1) = ∑ k, Ψ (.inr k) + Ψ (.inl (.inr ())) := by
    rw [Fin.sum_univ_castSucc]; simp [chainTerm]
  have third : ∑ a : Fin (n + 3), Ψ (.inl (.inl a)) =
      Ψ (.inl (.inl 0)) + ∑ m : Fin (n + 2), Ψ (chainTerm m 2) := by
    rw [Fin.sum_univ_succ]; simp [chainTerm]
  have each (m : Fin (n + 2)) : ∑ i : Fin 3, (-1) ^ i.val * Ψ (chainTerm m i) =
      Ψ (chainTerm m 0) - Ψ (chainTerm m 1) + Ψ (chainTerm m 2) := by
    rw [Fin.sum_univ_three]; norm_num; ring
  simp only [each, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [first, second, third]
  ring

theorem sum_chainTerm_mid (w : Fin (n + 2) → R) (k : Fin (n + 1)) :
    ∑ m, w m * ∑ i : Fin 3, (-1) ^ i.val * (if chainTerm m i = .inr k then 1 else 0) =
      w k.succ - w k.castSucc := by
  have zero (m : Fin (n + 2)) : chainTerm m 0 = .inr k ↔ m = k.succ := by
    refine Fin.cases ?_ (fun l => ?_) m
    · simp [chainTerm, (Fin.succ_ne_zero k).symm]
    · simp [chainTerm]
  have one (m : Fin (n + 2)) : chainTerm m 1 = .inr k ↔ m = k.castSucc := by
    refine Fin.lastCases ?_ (fun l => ?_) m
    · simp [chainTerm, (Fin.castSucc_lt_last k).ne']
    · simp [chainTerm]
  have two (m : Fin (n + 2)) : ¬chainTerm m 2 = .inr k := by simp [chainTerm]
  have inner (m : Fin (n + 2)) :
      ∑ i : Fin 3, (-1 : R) ^ i.val * (if chainTerm m i = .inr k then 1 else 0) =
        (if m = k.succ then 1 else 0) - (if m = k.castSucc then 1 else 0) := by
    rw [Fin.sum_univ_three]
    simp only [zero, one, two, ite_false]
    split_ifs <;> simp
  simp only [inner]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end Chain

namespace MatrixSystem

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Type} [Group Γ] [DecidableEq Γ] {I J : Type} [Fintype I]
  [Fintype J]
  [DecidableEq I] [DecidableEq J] (M : Matrix I J (MonoidAlgebra (ZMod p) Γ))

def support : Finset Γ := Finset.univ.biUnion fun z : I × J => (M z.1 z.2).coeff.support

abbrev Letter : Type := {x : Γ // x ∈ support M}

def letterHom : FreeGroup (Letter M) →* Γ := FreeGroup.lift fun a => (a.1)⁻¹

def multiplicity (j : J) (z : I × Letter M) : ℕ := ((M z.1 j).coeff z.2.1).val

abbrev PositiveIndex (j : J) : Type := (Σ z : I × Letter M, Fin (multiplicity M j z)) ⊕ Fin p ⊕ Unit

def chainLength (j : J) : ℕ := (∑ z, multiplicity M j z) + p - 2

omit [Group Γ] [DecidableEq I] [DecidableEq J] in
theorem card_positiveIndex (j : J) :
    Fintype.card (PositiveIndex M j) = chainLength M j + 3 := by
  have := hp.out.two_le
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit,
    chainLength]
  omega

def positiveEquiv (j : J) : PositiveIndex M j ≃ Fin (chainLength M j + 3) :=
  Fintype.equivFinOfCardEq (card_positiveIndex M j)

abbrev Name : Type := I ⊕ J ⊕ J ⊕ (Σ j : J, Fin (chainLength M j + 1))

def positiveTerm (j : J) : PositiveIndex M j → Name M × Option (Letter M)
  | .inl ⟨z, _⟩ => (.inl z.1, some z.2)
  | .inr (.inl _) => (.inr (.inl j), none)
  | .inr (.inr _) => (.inr (.inr (.inl j)), none)

def chainValue (j : J) :
    (Fin (chainLength M j + 3) ⊕ Unit) ⊕ Fin (chainLength M j + 1) → Name M × Option (Letter M)
  | .inl (.inl a) => positiveTerm M j ((positiveEquiv M j).symm a)
  | .inl (.inr _) => (.inr (.inr (.inl j)), none)
  | .inr k => (.inr (.inr (.inr ⟨j, k⟩)), none)

abbrev system : System (Letter M) where
  Name := Name M
  Equation := Σ j : J, Fin (chainLength M j + 2)
  name e i := (chainValue M e.1 (chainTerm e.2 i)).1
  letter e i := (chainValue M e.1 (chainTerm e.2 i)).2

variable {M} {Q : Type} [Group Q] [Fintype Q] (φ : FreeGroup (Letter M) →* Q)

def placeValue (q : Q) (j : J)
    (c : (Fin (chainLength M j + 3) ⊕ Unit) ⊕ Fin (chainLength M j + 1)) : Q × Name M :=
  (q * φ (word (chainValue M j c).2), (chainValue M j c).1)

omit [Group Γ] [DecidableEq I] [DecidableEq J] [Fintype Q] in
theorem terms_eq (q : Q) (e : (system M).Equation) (i : Fin 3) :
    (system M).terms φ (q, e) i = placeValue φ q e.1 (chainTerm e.2 i) := rfl

omit [Group Γ] [DecidableEq I] [DecidableEq J] in
theorem sum_coboundary (y : Q × (system M).Equation → ZMod p) (Φ : Q × Name M → ZMod p) :
    ∑ x, y x * coboundary (ZMod p) ((system M).terms φ) Φ x =
      ∑ q, ∑ j, ∑ m : Fin (chainLength M j + 2), y (q, ⟨j, m⟩) *
        ∑ i : Fin 3, (-1) ^ i.val * Φ (placeValue φ q j (chainTerm m i)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_sigma]
  rfl

omit [Group Γ] [DecidableEq I] [DecidableEq J] [Fintype Q] in
theorem sum_positive (q : Q) (j : J) (Φ : Q × Name M → ZMod p) :
    ∑ a, Φ (placeValue φ q j (.inl (.inl a))) =
      ∑ z : I × Letter M, (M z.1 j).coeff z.2.1 * Φ (q * φ (.of z.2), .inl z.1) +
        Φ (q, .inr (.inr (.inl j))) := by
  rw [← (positiveEquiv M j).sum_comp]
  simp only [placeValue, chainValue, Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [positiveTerm, word, map_one, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_unit, one_smul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    zero_add]
  have h (z : I × Letter M) : ((multiplicity M j z : ℕ) : ZMod p) = (M z.1 j).coeff z.2.1 := by
    simp [multiplicity]
  simp only [← h]

omit [Group Γ] [DecidableEq I] [DecidableEq J] in
theorem sum_coboundary_of_const (Y : Q → J → ZMod p) (Φ : Q × Name M → ZMod p) :
    ∑ x : Q × (system M).Equation, Y x.1 x.2.1 * coboundary (ZMod p) ((system M).terms φ) Φ x =
      ∑ q, ∑ j, ∑ z : I × Letter M,
        Y q j * ((M z.1 j).coeff z.2.1 * Φ (q * φ (.of z.2), .inl z.1)) := by
  rw [sum_coboundary φ (fun x => Y x.1 x.2.1)]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [← Finset.mul_sum, sum_chainTerm (fun c => Φ (placeValue φ q j c)), sum_positive,
    ← Finset.mul_sum]
  simp [placeValue, chainValue]

omit [Group Γ] in
theorem eq_of_mem_cyclesOf {y : Q × (system M).Equation → ZMod p}
    (hy : y ∈ cyclesOf (ZMod p) ((system M).terms φ)) (q : Q) (e : (system M).Equation) :
    y (q, e) = y (q, ⟨e.1, 0⟩) := by
  classical
  obtain ⟨j, m⟩ := e
  have step (k : Fin (chainLength M j + 1)) : y (q, ⟨j, k.succ⟩) = y (q, ⟨j, k.castSucc⟩) := by
    have h := mem_cyclesOf.1 hy (Pi.single (q, .inr (.inr (.inr ⟨j, k⟩))) 1)
    rw [sum_coboundary, Finset.sum_eq_single q, Finset.sum_eq_single j] at h
    · have hmid : ∑ m, y (q, ⟨j, m⟩) * ∑ i : Fin 3, (-1 : ZMod p) ^ i.val *
          (if chainTerm m i = .inr k then 1 else 0) =
          y (q, ⟨j, k.succ⟩) - y (q, ⟨j, k.castSucc⟩) := sum_chainTerm_mid _ k
      rw [← sub_eq_zero, ← h, ← hmid]
      refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      congr 1
      rcases h' : chainTerm m i with (a | _) | l
      · simp [placeValue, chainValue, Pi.single_apply]
        rcases ((positiveEquiv M j).symm a) with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> simp [positiveTerm]
      · simp [placeValue, chainValue]
      · simp [placeValue, chainValue, Pi.single_apply]
    · intro j' _ hj
      refine Finset.sum_eq_zero fun m _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      refine mul_eq_zero_of_right _ ?_
      rcases chainTerm m i with (a | _) | l
      · simp only [placeValue, chainValue, Pi.single_apply]
        rcases ((positiveEquiv M j').symm a) with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> simp [positiveTerm]
      · simp [placeValue, chainValue]
      · simp [placeValue, chainValue, hj]
    · simp
    · intro q' _ hq
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun m _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_)
      rcases chainTerm m i with (a | _) | l
      · simp only [placeValue, chainValue, Pi.single_apply]
        rcases ((positiveEquiv M j').symm a) with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> simp [positiveTerm]
      · simp [placeValue, chainValue]
      · simp [placeValue, chainValue, hq]
    · simp
  induction m using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [step k]
    exact ih

variable (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]

def quotientHom : FreeGroup (Letter M) →* Γ ⧸ N := (QuotientGroup.mk' N).comp (letterHom M)

omit [DecidableEq I] [DecidableEq J] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] in
theorem quotientHom_of (a : Letter M) : quotientHom N (.of a) = ((a.1 : Γ ⧸ N))⁻¹ := by
  simp [quotientHom, letterHom]

theorem sum_single (f : J → Γ ⧸ N → ZMod p) (g : Γ ⧸ N) (i : I) :
    ∑ q, ∑ j, ∑ z : I × Letter M, f j q * ((M z.1 j).coeff z.2.1 *
      Pi.single (M := fun _ => ZMod p) (g, (.inl i : Name M)) 1
        (q * quotientHom N (.of z.2), .inl z.1)) = inducedMap M N f i g := by
  classical
  simp only [Pi.single_apply, Prod.mk.injEq, Sum.inl.injEq, quotientHom_of, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · change _ = pair (M i j) fun γ => f j (g * γ)
    rw [pair_eq_sum (s := support M) (fun γ h =>
      Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, h⟩), ← Finset.sum_coe_sort (support M)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (g * (a.1 : Γ ⧸ N))]
    · simp [mul_comm]
    · intro q _ hq
      rw [ite_eq_right]
      rintro ⟨rfl, -⟩
      exact hq (by group)
    · simp
  · intro i' _ hi
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ => by simp [hi]
  · simp

theorem sum_single_other (f : J → Γ ⧸ N → ZMod p) (g : Γ ⧸ N) (w : J ⊕ J ⊕ _) :
    ∑ q, ∑ j, ∑ z : I × Letter M, f j q * ((M z.1 j).coeff z.2.1 *
      Pi.single (M := fun _ => ZMod p) (g, (.inr w : Name M)) 1
        (q * quotientHom N (.of z.2), .inl z.1)) = 0 := by
  classical
  simp

def relation (f : J → Γ ⧸ N → ZMod p) : (Γ ⧸ N) × (system M).Equation → ZMod p :=
  fun x => f x.2.1 x.1

theorem relation_mem_iff (f : J → Γ ⧸ N → ZMod p) :
    relation N f ∈ cyclesOf (ZMod p) ((system M).terms (quotientHom N)) ↔ f ∈ kernel M N := by
  classical
  rw [mem_cyclesOf, mem_kernel]
  have key (Φ : (Γ ⧸ N) × Name M → ZMod p) :
      ∑ x, relation N f x * coboundary (ZMod p) ((system M).terms (quotientHom N)) Φ x =
        ∑ y : (Γ ⧸ N) × Name M, Φ y * ∑ q : Γ ⧸ N, ∑ j : J, ∑ z : I × Letter M,
          f j q * ((M z.1 j).coeff z.2.1 * Pi.single (M := fun _ => ZMod p) y 1
            (q * quotientHom N (.of z.2), (.inl z.1 : Name M))) := by
    refine (sum_coboundary_of_const (M := M) (quotientHom N) (fun q j => f j q) Φ).trans ?_
    symm
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (q * quotientHom N (.of z.2), (.inl z.1 : Name M))]
    · simp only [Pi.single_eq_same, mul_one]
      ring
    · intro y _ hy
      rw [Pi.single_eq_of_ne (Ne.symm hy), mul_zero, mul_zero, mul_zero]
    · simp
  constructor
  · intro h i g
    have := h (Pi.single (g, .inl i) 1)
    rw [key, Finset.sum_eq_single (g, .inl i)] at this
    · simp only [Pi.single_eq_same, one_mul, sum_single] at this
      exact this
    · intro y _ hy
      simp [Pi.single_apply, hy]
    · simp
  · intro h Φ
    rw [key]
    refine Finset.sum_eq_zero fun ⟨g, w⟩ _ => ?_
    rcases w with i | w
    · rw [sum_single]
      exact mul_eq_zero_of_right _ (h i g)
    · rw [sum_single_other, mul_zero]

theorem finrank_cyclesOf :
    finrank (ZMod p) (cyclesOf (ZMod p) ((system M).terms (quotientHom N))) = nullity M N := by
  classical
  let e : kernel M N ≃ₗ[ZMod p] cyclesOf (ZMod p) ((system M).terms (quotientHom N)) :=
    { toFun f := ⟨relation N f.1, (relation_mem_iff N f.1).2 f.2⟩
      invFun y := ⟨fun j q => y.1 (q, ⟨j, 0⟩), (relation_mem_iff N _).1 (by
        convert y.2 using 1
        funext x
        exact (eq_of_mem_cyclesOf (quotientHom N) y.2 x.1 x.2).symm)⟩
      left_inv f := rfl
      right_inv y := Subtype.ext (funext fun x =>
        (eq_of_mem_cyclesOf (quotientHom N) y.2 x.1 x.2).symm)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact e.finrank_eq.symm

end MatrixSystem

end

end B0096

