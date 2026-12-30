module

public import B0192.CrossedProduct.InducedNorm

public section

namespace B0192

universe u

variable {G : Type u} [Group G] (H C : Subgroup G) [H.Normal]

theorem rightTranslate_eq (c : G) (x : G ⧸ H) :
    rightTranslate H c x = (x⁻¹ * (c : G ⧸ H))⁻¹ := by
  unfold rightTranslate rightRepresentative
  rw [QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq']

theorem bijective_rightTranslate (h : ∀ c ∈ C, c ∈ H → c = 1) :
    let π := QuotientGroup.mk' H
    Function.Bijective fun y : ((G ⧸ H) ⧸ C.map π) × C =>
      rightTranslate H y.2 y.1.out⁻¹ := by
  intro π
  let L := C.map π
  constructor
  · rintro ⟨x, c⟩ ⟨y, d⟩ he
    simp only [rightTranslate_eq, inv_inv, inv_inj] at he
    have hc : (π c) ∈ L := ⟨c, c.2, rfl⟩
    have hd : (π d) ∈ L := ⟨d, d.2, rfl⟩
    have he' : x.out * π c = y.out * π d := he
    have hxy : x = y := by
      calc
        x = (↑(x.out * π c) : (G ⧸ H) ⧸ L) :=
          ((QuotientGroup.mk_mul_of_mem _ hc).trans (QuotientGroup.out_eq' x)).symm
        _ = y := by rw [he', QuotientGroup.mk_mul_of_mem _ hd, QuotientGroup.out_eq']
    subst y
    have hh : c.val * d.val⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        mul_inv_eq_one]
      exact mul_left_cancel he'
    exact Prod.ext rfl (Subtype.ext (mul_inv_eq_one.mp
      (h _ (C.mul_mem c.2 (C.inv_mem d.2)) hh)))
  · intro x
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (s := L) x⁻¹
    obtain ⟨c, hc, he⟩ := z.2
    refine ⟨(↑(x⁻¹), ⟨c⁻¹, C.inv_mem hc⟩), ?_⟩
    change rightTranslate H c⁻¹ (↑(x⁻¹) : (G ⧸ H) ⧸ L).out⁻¹ = _
    rw [rightTranslate_eq, inv_inv, hz]
    change (x⁻¹ * z.val * π (c⁻¹))⁻¹ = x
    rw [map_inv, he, mul_inv_cancel_right, inv_inv]

variable {k : Type u} [Field k] {Q I ι V : Type*} [Group Q] [AddCommGroup V] [Module k V]

theorem linearIndependent_norm_boundary [Fintype C] (h : ∀ c ∈ C, c ∈ H → c = 1)
    {E : DivRep ((groupAlgebra k H).sub ⊤)} (he : (groupAlgebra k H).IsHughesFree ⊤ E)
    (ρ : H →* Module.End k V) (v : Module.Basis ι k V)
    (π : G →* Q) (hq : IsLocallyIndicable Q) (S : Finset I) (hs : S.Nonempty)
    (g : I → G) (hg : Set.InjOn (π ∘ g) S) (a : I → k) (ha : ∀ i ∈ S, a i ≠ 0) :
    let T := Finsupp.linearCombination E.D fun j =>
      ∑ i ∈ S, inducedTranslation H E ρ v (g i) (a i) j
    let L := C.map (QuotientGroup.mk' H)
    let x := fun y : (G ⧸ H) ⧸ L => y.out⁻¹
    LinearIndependent E.D (fun j : ((G ⧸ H) ⧸ L) × ι =>
      T (∑ c : C, inducedTranslation H E ρ v c 1 (x j.1, j.2))) := by
  intro T L x
  have hx : Function.Injective fun y : ((G ⧸ H) ⧸ L) × C =>
      rightTranslate H y.2 (x y.1) := (bijective_rightTranslate H C h).1
  exact linearIndependent_induced_boundary H C E ρ v x hx he π hq S hs g hg a ha

end B0192
