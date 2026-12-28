module

public import B0175.Entropy.MarkerRandom

@[expose] public section

namespace B0175

section Orbits

variable {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal] [Fintype (Γ ⧸ N)]
  [DecidableEq (Γ ⧸ N)] {Lk : Subgroup Γ} {B : Type*} [AddCommGroup B]

open Classical in
noncomputable def orbitsIn (S : Finset (Γ ⧸ N)) :
    Finset (MulAction.orbitRel.Quotient Lk (Γ ⧸ N)) :=
  letI : Finite (MulAction.orbitRel.Quotient Lk (Γ ⧸ N)) := Quotient.finite _
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient Lk (Γ ⧸ N))
  Finset.univ.filter fun O => O.out ∈ S

omit [N.Normal] in
theorem mem_orbitsIn {S : Finset (Γ ⧸ N)} {O : MulAction.orbitRel.Quotient Lk (Γ ⧸ N)} :
    O ∈ orbitsIn S ↔ O.out ∈ S := by
  classical
  have : Finite (MulAction.orbitRel.Quotient Lk (Γ ⧸ N)) := Quotient.finite _
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient Lk (Γ ⧸ N))
  unfold orbitsIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [N.Normal] [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] in
theorem mem_of_mem_orbit {S : Finset (Γ ⧸ N)} (hS : ∀ u ∈ S, ∀ l : Lk, (l : Γ) • u ∈ S)
    {u u' : Γ ⧸ N} (h : Quotient.mk (MulAction.orbitRel Lk (Γ ⧸ N)) u =
      Quotient.mk (MulAction.orbitRel Lk (Γ ⧸ N)) u') (hu : u' ∈ S) : u ∈ S := by
  obtain ⟨l, hl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  rw [← hl]
  exact hS u' hu l

theorem card_orbitsIn_mul_index (S : Finset (Γ ⧸ N))
    (hS : ∀ u ∈ S, ∀ l : Lk, (l : Γ) • u ∈ S) :
    (orbitsIn (Lk := Lk) S).card * (N.subgroupOf Lk).index = S.card := by
  classical
  have : Finite (MulAction.orbitRel.Quotient Lk (Γ ⧸ N)) := Quotient.finite _
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient Lk (Γ ⧸ N))
  let q : Γ ⧸ N → MulAction.orbitRel.Quotient Lk (Γ ⧸ N) := fun u => Quotient.mk _ u
  rw [Finset.card_eq_sum_card_fiberwise (f := q) (t := orbitsIn S) fun u hu => by
    refine mem_orbitsIn.mpr (mem_of_mem_orbit hS (Quotient.out_eq _) hu)]
  rw [Finset.card_eq_sum_ones (orbitsIn S), Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun O hO => ?_
  have hOS := mem_orbitsIn.mp hO
  have e : (S.filter fun u => q u = O) = (MulAction.orbit Lk O.out).toFinset := by
    ext u
    simp only [Finset.mem_filter, Set.mem_toFinset]
    constructor
    · rintro ⟨-, hu⟩
      have : q u = q O.out := hu.trans (Quotient.out_eq O).symm
      exact MulAction.orbitRel_apply.mp (Quotient.exact this)
    · intro hu
      refine ⟨?_, ?_⟩
      · obtain ⟨l, rfl⟩ := hu
        exact hS _ hOS l
      · exact (Quotient.sound (MulAction.orbitRel_apply.mpr hu)).trans (Quotient.out_eq O)
  rw [e, Set.toFinset_card, ← Nat.card_eq_fintype_card, card_orbit_eq_index]

theorem pow_le_natCard_range_restrict [Finite B] {Ck : AddSubgroup (Lk → B)}
    (hCinv : ∀ l₀ : Lk, ∀ y ∈ Ck, (fun l => y (l₀ * l)) ∈ Ck)
    (hCper : ∀ y ∈ Ck, ∀ m : Lk, (m : Γ) ∈ N → ∀ l, y (m * l) = y l)
    (S : Finset (Γ ⧸ N)) (hS : ∀ u ∈ S, ∀ l : Lk, (l : Γ) • u ∈ S) :
    Nat.card Ck ^ (orbitsIn (Lk := Lk) S).card ≤
      Nat.card (Set.range fun y : exactSubgroup N Lk Ck => fun u : S => (y : Γ ⧸ N → B) u) := by
  classical
  have hu : ∀ (O O' : orbitsIn (Lk := Lk) S) (l : Lk),
      (l : Γ) • (O : MulAction.orbitRel.Quotient Lk (Γ ⧸ N)).out =
        (O' : MulAction.orbitRel.Quotient Lk (Γ ⧸ N)).out → O = O' := by
    intro O O' l hl
    apply Subtype.ext
    have h : Quotient.mk (MulAction.orbitRel Lk (Γ ⧸ N))
        ((O : MulAction.orbitRel.Quotient Lk (Γ ⧸ N)).out) =
        Quotient.mk (MulAction.orbitRel Lk (Γ ⧸ N))
          ((O' : MulAction.orbitRel.Quotient Lk (Γ ⧸ N)).out) := by
      rw [← hl]
      exact (orbitRel_mk_smul l _).symm
    rwa [Quotient.out_eq, Quotient.out_eq] at h
  have hex : ∀ n : orbitsIn (Lk := Lk) S → Ck,
      ∃ φ ∈ exactMicrostates N (coinduced Lk (Ck : Set _)),
      ∀ O : orbitsIn (Lk := Lk) S,
        orbitName Lk φ ((O : MulAction.orbitRel.Quotient Lk (Γ ⧸ N)).out) = (n O : Lk → B) :=
    fun n => exists_orbitName_eq Ck hCinv hCper
      (fun O : orbitsIn (Lk := Lk) S => (O : MulAction.orbitRel.Quotient Lk (Γ ⧸ N)).out) hu
      (fun O => (n O : Lk → B)) fun O => (n O).2
  choose φ hφ hφn using hex
  let g : (orbitsIn (Lk := Lk) S → Ck) →
      Set.range fun y : exactSubgroup N Lk Ck => fun u : S => (y : Γ ⧸ N → B) u :=
    fun n => ⟨fun u : S => φ n u, ⟨⟨φ n, hφ n⟩, rfl⟩⟩
  have hg : Function.Injective g := by
    intro n n' h
    funext O
    apply Subtype.ext
    funext l
    have hmem : ((l : Γ)⁻¹ • (O : MulAction.orbitRel.Quotient Lk (Γ ⧸ N)).out) ∈ S := by
      rw [← InvMemClass.coe_inv]
      exact hS _ (mem_orbitsIn.mp O.2) l⁻¹
    have h1 := congrFun (congrArg Subtype.val h) ⟨_, hmem⟩
    have e1 := congrFun (hφn n O) l
    have e2 := congrFun (hφn n' O) l
    simp only [orbitName] at e1 e2
    rw [← e1, ← e2]
    exact h1
  have hfin : Finite (Set.range fun y : exactSubgroup N Lk Ck => fun u : S =>
      (y : Γ ⧸ N → B) u) := Subtype.finite
  calc Nat.card Ck ^ (orbitsIn (Lk := Lk) S).card = Nat.card (orbitsIn (Lk := Lk) S → Ck) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card (α := orbitsIn (Lk := Lk) S),
          Fintype.card_coe]
    _ ≤ _ := Nat.card_le_card_of_injective g hg

end Orbits

end B0175
