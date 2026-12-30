module

public import B0192.Criteria.CommutingSquares.Conjugation
public import B0192.GraphRing.VirtualCharacter
public import Mathlib.GroupTheory.FiniteAbelian.Basic

public section

namespace B0192.CommutingSquares

universe u

variable {G : Type u} [Group G]

theorem comm_of_sq (h : ∀ a : G, a * a = 1) (a b : G) : a * b = b * a := by
  have he (x : G) : x = x⁻¹ := eq_inv_of_mul_eq_one_left (h x)
  exact (he (a * b)).trans (by rw [mul_inv_rev, ← he b, ← he a])

theorem finite_of_sq [IsMulFG G] (h : ∀ a : G, a * a = 1) : Finite G := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := comm_of_sq h }
  obtain ⟨ι, J, _, _, p, hp, n, ⟨e⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have hn : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hj : IsEmpty J := by
    constructor
    intro j
    let x := e.symm (fun _ => Multiplicative.ofAdd 1, 1)
    have hx : (e x).1 j = Multiplicative.ofAdd 1 := by unfold x; rw [e.apply_symm_apply]
    have hh := congrArg (fun y : G => ((e y).1 j).toAdd) (h x)
    change ((e (x * x)).1 j).toAdd = ((e 1).1 j).toAdd at hh
    rw [map_mul, map_one] at hh
    change ((e x).1 j * (e x).1 j).toAdd = 0 at hh
    rw [hx, toAdd_mul, toAdd_ofAdd] at hh
    omega
  exact Finite.of_injective e e.injective

theorem exists_abelian_subgroup [IsMulFG G]
    (h : ∀ a b : G, a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      (∀ a b : N, a * b = b * a) ∧ ∀ x : G, x ^ 2 ∈ N := by
  let S := Set.range fun g : G => g ^ 2
  let N := Subgroup.normalClosure S
  have hs (g : G) : g ^ 2 ∈ N := Subgroup.subset_normalClosure ⟨g, rfl⟩
  have he (x : G ⧸ N) : x * x = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk' N g * QuotientGroup.mk' N g = 1
    rw [← map_mul, ← pow_two]
    exact (QuotientGroup.eq_one_iff _).mpr (hs g)
  have hf : N.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr (finite_of_sq he)
  have hl : N ≤ Subgroup.closure S := by
    rw [show N = Subgroup.closure (Group.conjugatesOfSet S) from rfl, Subgroup.closure_le]
    intro x hx
    obtain ⟨a, ⟨b, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hc
    exact Subgroup.subset_closure ⟨MulAut.conj g b, (map_pow (MulAut.conj g) b 2).symm⟩
  have hc (x : G) (hx : ∀ a : G, Commute (a ^ 2) x) (y : G)
      (hy : y ∈ Subgroup.closure S) : Commute y x := by
    induction hy using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨b, rfl⟩ := ha
      exact hx b
    | one => exact Commute.one_left _
    | mul a b _ _ ha hb => exact ha.mul_left hb
    | inv a _ ha => exact ha.inv_left
  refine ⟨N, inferInstance, hf, fun a b => Subtype.ext ?_, hs⟩
  exact hc b.val (fun x => (hc (x ^ 2) (fun y => h y x) b.val (hl b.2)).symm) a.val (hl a.2)

theorem exists_character [IsMulFG G] (ht : IsTorsionFreeGroup G)
    (hc : ∀ a b : G, a * b = b * a) (x : G) (hx : x ≠ 1) :
    ∃ χ : Character G, (χ x).toAdd ≠ 0 := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hc }
  obtain ⟨ι, J, _, _, p, hp, n, ⟨e⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have hn : ∀ i, NeZero (p i ^ n i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  by_contra! h
  have he : (e x).1 = 1 := by
    funext j
    let χ : Character G := MonoidHom.mk' (fun g => (e g).1 j)
      (fun a b => by rw [map_mul]; rfl)
    exact congrArg Multiplicative.ofAdd (h χ)
  apply hx
  apply ht
  refine isOfFinOrder_iff_pow_eq_one.mpr
    ⟨orderOf (e x).2, orderOf_pos _, e.injective ?_⟩
  rw [map_pow, map_one]
  exact Prod.ext (by simp [he])
    (by simp [pow_orderOf_eq_one])

theorem locallyIndicable [IsMulFG G] (ht : IsTorsionFreeGroup G)
    (hc : ∀ a b : G, a * b = b * a) : IsLocallyIndicable G := by
  intro H hh _
  have hn := (Subgroup.nontrivial_iff_ne_bot H).mpr hh
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  obtain ⟨χ, hχ⟩ := exists_character ht hc x.val (fun h => hx (Subtype.ext h))
  obtain ⟨ψ, hp, _⟩ := exists_surjective_same_kernel (χ.comp H.subtype) x
    (fun h => hχ (congrArg Multiplicative.toAdd h))
  exact ⟨ψ, hp⟩

end B0192.CommutingSquares
