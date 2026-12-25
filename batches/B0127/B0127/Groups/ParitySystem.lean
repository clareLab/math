module

public import B0127.Separation.Realization

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements

def parityScope {W : Type} (T : List (W × W × W × Bool)) (γ : Fin T.length) : Fin 3 → W :=
  ![(T.get γ).1, (T.get γ).2.1, (T.get γ).2.2.1]

def paritySystem (W : Type) [Fintype W] (T : List (W × W × W × Bool)) : ConstraintSystem where
  V := W
  D := fun _ => Bool
  Con := Fin T.length
  arity := fun _ => 3
  scope := parityScope T
  allowed := fun γ => Finset.univ.filter fun t => (t 0 ^^ t 1 ^^ t 2) = (T.get γ).2.2.2

def sgnOf {R : Type*} [Ring R] (b : Bool) : R := if b then -1 else 1

section Solutions

variable {W : Type} [Fintype W] {T : List (W × W × W × Bool)} {𝒜 : Type*} [Ring 𝒜]
  [StarRing 𝒜] {q : (w : (paritySystem W T).V) → (paritySystem W T).D w → 𝒜}

def parityReflection (q : (w : (paritySystem W T).V) → (paritySystem W T).D w → 𝒜) (w : W) : 𝒜 :=
  q w false - q w true

theorem paritySystem_sum (hq : IsSolution (paritySystem W T) q) (w : W) :
    q w false + q w true = 1 := by
  have h := hq.2.1 w
  rw [add_comm]
  exact (Fintype.sum_bool (q w)).symm.trans h

theorem parityReflection_sq (hq : IsSolution (paritySystem W T) q) (w : W) :
    parityReflection q w * parityReflection q w = 1 :=
  sub_mul_sub_of_add_eq_one (hq.1 w false).isIdempotentElem.eq (paritySystem_sum hq w)

theorem parityReflection_sa (hq : IsSolution (paritySystem W T) q) (w : W) :
    IsSelfAdjoint (parityReflection q w) := by
  show star (q w false - q w true) = q w false - q w true
  rw [star_sub, (hq.1 w false).isSelfAdjoint.star_eq, (hq.1 w true).isSelfAdjoint.star_eq]

theorem commutingTriple_of_isSolution (hq : IsSolution (paritySystem W T) q) {t : W × W × W × Bool}
    (ht : t ∈ T) : CommutingTriple (parityReflection q t.1) (parityReflection q t.2.1)
      (parityReflection q t.2.2.1) (sgnOf t.2.2.2) := by
  obtain ⟨γ, rfl⟩ := List.mem_iff_get.mp ht
  have hc : ∀ i j : Fin 3, Commute (parityReflection q (parityScope T γ i))
      (parityReflection q (parityScope T γ j)) := fun i j => by
    have h := hq.2.2.1 γ i j
    exact ((h false false).sub_right (h false true)).sub_left
      ((h true false).sub_right (h true true))
  have hf : ∀ a b d : Bool, (a ^^ b ^^ d) ≠ (T.get γ).2.2.2 →
      q (parityScope T γ 0) a * (q (parityScope T γ 1) b *
        q (parityScope T γ 2) d) = 0 := by
    intro a b d hn
    have h := hq.2.2.2 γ ![a, b, d] fun hm => hn (Finset.mem_filter.mp hm).2
    change (List.ofFn (n := 3) fun i => q (parityScope T γ i) (![a, b, d] i)).prod = 0
      at h
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at h
    exact h
  have hp := prod_sub_of_parity (fun k b => q (parityScope T γ k) b)
    (fun _ => paritySystem_sum hq _) (T.get γ).2.2.2 hf
  exact ⟨hc 0 1, hc 0 2, hc 1 2, hp⟩

end Solutions

section Realization

variable {W : Type} [Fintype W] {T : List (W × W × W × Bool)} {R : Type*} [Ring R] [StarRing R]
  [Algebra ℂ R] [StarModule ℂ R]

theorem isSolution_of_commutingTriple (Y : W → R) (hsa : ∀ w, IsSelfAdjoint (Y w))
    (hsq : ∀ w, Y w * Y w = 1)
    (ht : ∀ t ∈ T, CommutingTriple (Y t.1) (Y t.2.1) (Y t.2.2.1) (sgnOf t.2.2.2)) :
    IsSolution (paritySystem W T) fun w b => halfProj (Y w) b := by
  have htr : ∀ γ : Fin T.length, CommutingTriple (Y (parityScope T γ 0))
      (Y (parityScope T γ 1)) (Y (parityScope T γ 2))
      (if (T.get γ).2.2.2 then -1 else 1) := fun γ => ht _ (List.get_mem T γ)
  have hcomm : ∀ (γ : Fin T.length) (i j : Fin 3),
      Commute (Y (parityScope T γ i)) (Y (parityScope T γ j)) := by
    intro γ i j
    have t := htr γ
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Commute.refl _ | exact t.ab | exact t.ac | exact t.bc
      | exact t.ab.symm | exact t.ac.symm | exact t.bc.symm
  have key : ∀ (γ : Fin T.length) (t : Fin 3 → Bool), t ∉ (paritySystem W T).allowed γ →
      (List.ofFn (n := 3) fun i => halfProj (Y (parityScope T γ i)) (t i)).prod = 0 := by
    intro γ t ht
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    exact halfProj_prod_eq_zero (fun k => Y (parityScope T γ k))
      (fun k l => hcomm γ k l) (fun _ => hsq _) (T.get γ).2.2.2 (htr γ).prod (t 0) (t 1) (t 2)
      fun hx => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  refine ⟨fun w b => halfProj_proj (hsa w) (hsq w) b, fun w => ?_,
    fun γ i j a b => halfProj_commute_halfProj (hcomm γ i j) a b, fun γ t ht => key γ t ht⟩
  show ∑ b : Bool, halfProj (Y w) b = 1
  rw [Fintype.sum_bool, add_comm, halfProj_add]

end Realization

end B0127.Groups
