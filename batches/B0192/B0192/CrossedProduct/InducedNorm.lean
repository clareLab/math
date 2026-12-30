module

public import B0192.CrossedProduct.InducedTranslation

public section

namespace B0192

universe u

theorem linearIndependent_sum_fibers {D W α β : Type*} [DivisionRing D]
    [AddCommGroup W] [Module D W] [Fintype β] [Nonempty β]
    {f : α × β → W} (h : LinearIndependent D f) :
    LinearIndependent D (fun a => ∑ b, f (a, b)) := by
  classical
  rw [linearIndependent_iff']
  intro s w hw a ha
  obtain ⟨b⟩ := ‹Nonempty β›
  refine linearIndependent_iff'.mp h (s ×ˢ Finset.univ) (fun x => w x.1) ?_ (a, b)
    (Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩)
  simpa only [Finset.sum_product, Finset.smul_sum] using hw

theorem linearIndependent_sum_coset_rows {K D α β γ ι : Type*}
    [DivisionRing K] [DivisionRing D] [Fintype γ] [Nonempty γ]
    (p : α × γ → β) (hp : Function.Injective p)
    (A : α × γ → ι → ι →₀ K) (ha : ∀ x, LinearIndependent K (A x))
    (f : K →+* D) (u : α × γ → Dˣ) :
    LinearIndependent D (fun j : α × ι => ∑ c : γ,
      (u (j.1, c) : D) • ((A (j.1, c) j.2).embDomain
        (fiberInclusion (p (j.1, c)))).mapRange f (map_zero f)) := by
  let e (y : (α × ι) × γ) : (α × γ) × ι := ((y.1.1, y.2), y.1.2)
  have hi : Function.Injective e := by
    rintro ⟨⟨a, i⟩, c⟩ ⟨⟨b, j⟩, c'⟩ h
    simp only [e, Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  have he := linearIndependent_mul_mapRange (linearIndependent_coset_rows p hp A ha)
    f (fun j => u j.1)
  let w (a : (α × ι) × γ) :=
    (u (a.1.1, a.2) : D) • ((A (a.1.1, a.2) a.1.2).embDomain
      (fiberInclusion (p (a.1.1, a.2)))).mapRange f (map_zero f)
  have hw : LinearIndependent D w := he.comp e hi
  exact linearIndependent_sum_fibers (f := w) hw

variable {G k : Type u} [Group G] [Field k] (H C : Subgroup G) [Fintype C]
  {Q I α ι V : Type*} [Group Q] [AddCommGroup V] [Module k V]
  (E : DivRep ((groupAlgebra k H).sub ⊤)) (ρ : H →* Module.End k V)
  (v : Module.Basis ι k V) (x : α → G ⧸ H)
  (hx : Function.Injective fun y : α × C => rightTranslate H y.2 (x y.1))

include hx in
theorem linearIndependent_induced_norm :
    LinearIndependent E.D (fun j : α × ι => ∑ c : C,
      inducedTranslation H E ρ v c 1 (x j.1, j.2)) := by
  let X := groupAlgebra k H
  let p (y : α × C) := rightTranslate H y.2 (x y.1)
  let d (y : α × C) := schreierGenerator H y.2 (x y.1)
  let A (y : α × C) (i : ι) := v.repr ((1 : k) • ρ (d y)⁻¹ (v i))
  have ha (y : α × C) : LinearIndependent k (A y) := by
    have ht : Function.Injective (ρ (d y)⁻¹) := by
      intro a b h
      have hh : (ρ (d y) * ρ (d y)⁻¹) a = (ρ (d y) * ρ (d y)⁻¹) b :=
        congrArg (ρ (d y)) h
      rw [← map_mul, mul_inv_cancel, map_one] at hh
      exact hh
    simp only [A, one_smul]
    let l := v.repr.toLinearMap.comp (ρ (d y)⁻¹)
    exact v.linearIndependent.map' l (LinearMap.ker_eq_bot.mpr (v.repr.injective.comp ht))
  exact linearIndependent_sum_coset_rows p hx A ha ((X.totalMap E).comp X.coeff)
    (fun j => Units.map (X.totalMap E).toMonoidHom (X.unit (d j)))

include hx in
theorem linearIndependent_induced_boundary (he : (groupAlgebra k H).IsHughesFree ⊤ E)
    (π : G →* Q) (hq : IsLocallyIndicable Q) (S : Finset I) (hs : S.Nonempty)
    (g : I → G) (hg : Set.InjOn (π ∘ g) S) (a : I → k) (ha : ∀ i ∈ S, a i ≠ 0) :
    let T := Finsupp.linearCombination E.D fun j =>
      ∑ i ∈ S, inducedTranslation H E ρ v (g i) (a i) j
    LinearIndependent E.D (fun j : α × ι =>
      T (∑ c : C, inducedTranslation H E ρ v c 1 (x j.1, j.2))) := by
  intro T
  have ht := injective_sum_inducedTranslation H he ρ v π hq S hs g hg a ha
  exact (linearIndependent_induced_norm H C E ρ v x hx).map' T (LinearMap.ker_eq_bot.mpr ht)

end B0192
