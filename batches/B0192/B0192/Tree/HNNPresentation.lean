module

public import B0192.Tree.HNN
public import B0192.Tree.TwoSyllables
public import Mathlib.GroupTheory.HNNExtension

@[expose] public section

namespace B0192

universe u

variable {A G P : Type u} [Group A] [Group G] [Group P]
  {l : A →* G} {t : G} {i : A →* P} {s : P} {a b : A}

def conjugacyRelator (i : A →* P) (s : P) (a b : A) : P :=
  i a * s * (i b)⁻¹ * s⁻¹

theorem conjugacyRelator_eq_one (i : A →* P) (s : P) (a b : A) :
    conjugacyRelator i s a b = 1 ↔ i a * s = s * i b := by
  rw [conjugacyRelator, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

theorem map_conjugacyRelator (q : P →* G) (i : A →* P) (s : P) (a b : A) :
    q (conjugacyRelator i s a b) = conjugacyRelator (q.comp i) (q s) a b := by
  simp only [conjugacyRelator, map_mul, map_inv, MonoidHom.comp_apply]

theorem IsHNN.quotient (h : IsHNN i s (fun _ _ => False)) (a b : A) :
    let q := QuotientGroup.mk' (Subgroup.normalClosure {conjugacyRelator i s a b})
    IsHNN (q.comp i) (q s) (fun x y => x = a ∧ y = b) := by
  intro q
  constructor
  · rintro _ _ ⟨rfl, rfl⟩
    rw [← conjugacyRelator_eq_one, ← map_conjugacyRelator]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  · intro S h1 hl ht hi g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    change S (q x)
    induction x using h.induction with
    | _h1 => rwa [map_one]
    | _hl x a ih => rw [map_mul]; exact hl _ _ ih
    | _ht x ih => rw [map_mul]; exact ht _ ih
    | _hi x ih => rw [map_mul, map_inv]; exact hi _ ih
  intro H _ p r he
  obtain ⟨f, hf, hs⟩ := h.lift H p r (by simp)
  have hk : Subgroup.normalClosure {conjugacyRelator i s a b} ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_conjugacyRelator,
      conjugacyRelator_eq_one, MonoidHom.comp_apply, MonoidHom.comp_apply, hf, hf, hs]
    exact he _ _ ⟨rfl, rfl⟩
  exact ⟨QuotientGroup.lift _ f hk, hf, hs⟩

theorem exists_equiv_zpowers (ha : Function.Injective (zpowersHom A a))
    (hb : Function.Injective (zpowersHom A b)) :
    ∃ e : Subgroup.zpowers b ≃* Subgroup.zpowers a,
      (e ⟨b, Subgroup.mem_zpowers _⟩).val = a := by
  have he (x : A) (hx : Function.Injective (zpowersHom A x)) :
      ∃ e : Multiplicative ℤ ≃* Subgroup.zpowers x,
        e (Multiplicative.ofAdd 1) = ⟨x, Subgroup.mem_zpowers _⟩ := by
    let f := (zpowersHom A x).codRestrict (Subgroup.zpowers x)
      (fun z => Subgroup.zpow_mem_zpowers _ _)
    have hi : Function.Injective f := fun _ _ h => hx (congrArg Subtype.val h)
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp y.2
      exact ⟨Multiplicative.ofAdd n, Subtype.ext hn⟩
    exact ⟨MulEquiv.ofBijective f ⟨hi, hs⟩, Subtype.ext (zpow_one x)⟩
  obtain ⟨e, he'⟩ := he a ha
  obtain ⟨d, hd⟩ := he b hb
  refine ⟨d.symm.trans e, ?_⟩
  rw [MulEquiv.trans_apply, ← hd, d.symm_apply_apply, he']

theorem IsHNN.injective (h : IsHNN l t (fun x y => x = a ∧ y = b))
    (hA : IsLocallyIndicable A) (ha : a ≠ 1) (hb : b ≠ 1) : Function.Injective l := by
  obtain ⟨e, he⟩ := exists_equiv_zpowers (injective_zpowersHom_of_locallyIndicable hA ha)
    (injective_zpowersHom_of_locallyIndicable hA hb)
  let H := HNNExtension A (Subgroup.zpowers b) (Subgroup.zpowers a) e
  let f : A →* H := HNNExtension.of
  let u : H := HNNExtension.t
  have he' : f a * u = u * f b := by
    have hh := HNNExtension.t_mul_of (φ := e) (⟨b, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers b)
    rw [he] at hh
    exact hh.symm
  obtain ⟨p, hp, _⟩ := h.lift H f u (by rintro _ _ ⟨rfl, rfl⟩; exact he')
  have hf : Function.Injective f := HNNExtension.of_injective e
  exact fun x y h => hf ((hp x).symm.trans ((congrArg p h).trans (hp y)))

end B0192
