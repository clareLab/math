module

public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

namespace B0139

open Finset

theorem exists_addMonoidHom_finite_ne_zero {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    (E : Finset A) (hE : ∀ x ∈ E, x ≠ 0) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q) (f : A →+ Q), ∀ x ∈ E, f x ≠ 0 := by
  classical
  obtain ⟨r, ι, _, p, hp, e, ⟨g⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  set N : ℕ := 1 + ∑ x ∈ E, ∑ i, ((g x).1 i).natAbs with hN
  have : NeZero N := ⟨by omega⟩
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let red : (Fin r →₀ ℤ) →+ (Fin r → ZMod N) :=
    { toFun := fun a i => (a i : ZMod N)
      map_zero' := by
        funext i
        simp
      map_add' := fun a b => by
        funext i
        simp }
  have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  refine ⟨(Fin r → ZMod N) × DirectSum ι (fun i => ZMod (p i ^ e i)), inferInstance,
    inferInstance, (red.prodMap (AddMonoidHom.id _)).comp g.toAddMonoidHom, fun x hx => ?_⟩
  intro h0
  have hgx : g x ≠ 0 := fun h => hE x hx (g.injective (h.trans (map_zero g).symm))
  have h1 : red (g x).1 = 0 := congrArg Prod.fst h0
  have h2 : (g x).2 = 0 := congrArg Prod.snd h0
  have h3 : (g x).1 ≠ 0 := fun h => hgx (Prod.ext h h2)
  obtain ⟨i, hi⟩ : ∃ i, (g x).1 i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h3 (Finsupp.ext hc)
  have h4 : ((g x).1 i : ZMod N) = 0 := congrFun h1 i
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
  have h5 : ((g x).1 i).natAbs ≤ ∑ x ∈ E, ∑ i, ((g x).1 i).natAbs :=
    (single_le_sum (f := fun i => ((g x).1 i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans
      (single_le_sum (f := fun x => ∑ i, ((g x).1 i).natAbs) (fun _ _ => Nat.zero_le _) hx)
  have h6 : ((g x).1 i).natAbs < (N : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    omega
  exact hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h4 h6)

theorem exists_map_finite_ne_zero {M : Type*} [CommGroup M] (W E : Finset M)
    (hE : ∀ x ∈ E, x ∈ Subgroup.closure (W : Set M) ∧ x ≠ 1) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (φ : M → Q),
      (∀ x ∈ Subgroup.closure (W : Set M), ∀ y ∈ Subgroup.closure (W : Set M),
        φ (x * y) = φ x + φ y) ∧ ∀ x ∈ E, φ x ≠ 0 := by
  classical
  set Λ := Subgroup.closure (W : Set M) with hΛ
  have : IsMulFG Λ := Subgroup.isMulFG_iff.mpr ⟨W, rfl⟩
  set E' : Finset (Additive Λ) := (E.subtype (· ∈ Λ)).image Additive.ofMul
  have hE' : ∀ a ∈ E', a ≠ 0 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [mem_subtype] at hb
    intro h
    have h1 : (b : M) = 1 := by
      have : b = 1 := by simpa using h
      rw [this, OneMemClass.coe_one]
    exact (hE _ hb).2 h1
  obtain ⟨Q, _, _, f, hf⟩ := exists_addMonoidHom_finite_ne_zero E' hE'
  refine ⟨Q, inferInstance, Fintype.ofFinite Q,
    fun x => if h : x ∈ Λ then f (Additive.ofMul ⟨x, h⟩) else 0, ?_, ?_⟩
  · intro x hx y hy
    dsimp only
    rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left (Λ.mul_mem hx hy), ← map_add,
      ← ofMul_mul]
    rfl
  · intro x hx
    dsimp only
    rw [dite_eq_left (hE x hx).1]
    exact hf _ (mem_image.mpr ⟨⟨x, (hE x hx).1⟩, by rw [mem_subtype]; exact hx, rfl⟩)

end B0139
