module

public import B0192.LocallyIndicable.FiniteRelations
public import Mathlib.Order.Filter.Ultrafilter.Defs

public section

namespace B0192

open Filter

universe u v

variable {P G I : Type u} [Group P] [Group G] {Q : Type v} [Group Q] [Finite Q]
    (l : Ultrafilter I) (p : P →* G) (hp : Function.Surjective p)

include hp in
theorem exists_limit_hom (d : I → P →* Q)
    (hd : ∀ x ∈ p.ker, ∀ᶠ i in l, d i x = 1) :
    ∃ a : G →* Q, ∀ x, ∀ᶠ i in l, d i x = a (p x) := by
  have he (x : P) : ∃ y, ∀ᶠ i in l, d i x = y := by
    by_contra h
    have hh : ∀ᶠ i in l, ∀ y, d i x ≠ y :=
      eventually_all.mpr fun y => Ultrafilter.eventually_not.mpr fun hy => h ⟨y, hy⟩
    obtain ⟨i, hi⟩ := hh.exists
    exact hi _ rfl
  choose b hb using he
  have ho : b 1 = 1 := by
    obtain ⟨i, hi⟩ := (hb 1).exists
    exact hi.symm.trans (map_one _)
  have hm (x y) : b (x * y) = b x * b y := by
    obtain ⟨i, hxy, hx, hy⟩ := ((hb (x * y)).and ((hb x).and (hb y))).exists
    rw [← hxy, map_mul, hx, hy]
  let f : P →* Q := { toFun := b, map_one' := ho, map_mul' := hm }
  have hk : p.ker ≤ f.ker := by
    intro x hx
    obtain ⟨i, hi, hh⟩ := ((hb x).and (hd x hx)).exists
    exact hi.symm.trans hh
  let c : {f : P →* Q // p.ker ≤ f.ker} := ⟨f, hk⟩
  refine ⟨p.liftOfSurjective hp c, fun x => ?_⟩
  have hx : p.liftOfSurjective hp c (p x) = b x :=
    p.liftOfRightInverse_comp_apply _ _ c x
  rw [hx]
  exact hb x

variable {H : I → Type u} [∀ i, Group (H i)] (q : ∀ i, P →* H i)
    (r : ∀ i, H i →* G) (hr : ∀ x, ∀ᶠ i in l, r i (q i x) = p x)
    (hk : ∀ x ∈ p.ker, ∀ᶠ i in l, q i x = 1)

include hp hr hk in
theorem locallyIndicable_of_eventually (N : ∀ i, Subgroup (H i))
    (hn : ∀ i, IsLocallyIndicable (N i)) (M : Subgroup G)
    (hm : ∀ x, p x ∈ M → ∀ᶠ i in l, q i x ∈ N i) :
    IsLocallyIndicable M := by
  let A := M.comap p
  let f : A →* M := (p.comp A.subtype).codRestrict M fun x => x.2
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨⟨x, hy⟩, rfl⟩
  apply (isLocallyIndicable_iff_finite_relations f hf (f.ker : Set A)
    (le_antisymm Subgroup.subset_closure ((Subgroup.closure_le _).mpr le_rfl))).mpr
  intro T ht ht' F hF _
  have h₁ : ∀ᶠ i in l, ∀ x : F, q i x.val.val = 1 := by
    refine eventually_all.mpr fun x => hk _ ?_
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp (hF x.2))
  have h₂ : ∀ᶠ i in l, T ≤ (N i).comap ((q i).comp A.subtype) := by
    obtain ⟨S, he, hs⟩ := (Subgroup.fg_iff T).mp ht
    let _ := hs.fintype
    have hh : ∀ᶠ i in l, ∀ x : S, q i x.val.val ∈ N i :=
      eventually_all.mpr fun x => hm x.val.val x.val.2
    rw [← he]
    exact hh.mono fun i hi => (Subgroup.closure_le _).mpr fun x hx => hi ⟨x, hx⟩
  have hnz : ∃ x ∈ T, p x.val ≠ 1 := by
    by_contra! h
    exact ht' fun x hx => MonoidHom.mem_ker.mpr (Subtype.ext (h x hx))
  obtain ⟨x, hx, hnz⟩ := hnz
  obtain ⟨i, hi, hh, he⟩ := (h₁.and (h₂.and (hr x.val))).exists
  let g : T →* N i := ((q i).comp (A.subtype.comp T.subtype)).codRestrict (N i)
    fun x => hh x.2
  have hg : g.range ≠ ⊥ := by
    intro h
    have hx' : g ⟨x, hx⟩ ∈ g.range := ⟨_, rfl⟩
    rw [h, Subgroup.mem_bot] at hx'
    have hz : q i x.val = 1 := congrArg Subtype.val hx'
    exact hnz (by rw [← he, hz, map_one])
  let _ : IsMulFG T := ht
  obtain ⟨χ, hχ⟩ := hn i g.range hg
    (IsMulFG.of_surjective g.rangeRestrict g.rangeRestrict_surjective)
  refine ⟨χ.comp g.rangeRestrict, hχ.comp g.rangeRestrict_surjective, fun x hx => ?_⟩
  have hz : g.rangeRestrict x = 1 := Subtype.ext (Subtype.ext (hi ⟨x.val, hx⟩))
  rw [MonoidHom.comp_apply, hz, map_one]

include hp hr hk in
theorem exists_locallyIndicable_kernel (d : ∀ i, H i →* Q)
    (hd : ∀ i, IsLocallyIndicable (d i).ker) :
    ∃ a : G →* Q, IsLocallyIndicable a.ker := by
  obtain ⟨a, ha⟩ := exists_limit_hom l p hp (fun i => (d i).comp (q i))
    (fun x hx => (hk x hx).mono fun i hi => by rw [MonoidHom.comp_apply, hi, map_one])
  refine ⟨a, locallyIndicable_of_eventually l p hp q r hr hk _ hd a.ker ?_⟩
  intro x hx
  exact (ha x).mono fun i hi => hi.trans (MonoidHom.mem_ker.mp hx)

end B0192
