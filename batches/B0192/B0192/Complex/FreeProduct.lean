module

public import B0192.GraphRing.Relators.Theorems
public import B0192.Tree.EdgeOrbitGenerator
public import B0192.Tree.RelatorEquiv

public section

namespace B0192.IsHNN

open Monoid.Coprod

universe u

variable {G : Type u} [Group G] {A : Subgroup G} {t : G}
  (h : IsHNN A.subtype t (fun _ _ => False))

include h

theorem isAmalgam_zpowers :
    IsAmalgam A.subtype (Subgroup.zpowers t).subtype 1 1 := by
  let B := Subgroup.zpowers t
  let b : B := ⟨t, Subgroup.mem_zpowers t⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro P hl hr hm
    exact h.induction P (hl 1) (fun _ a hg => hm _ _ hg (hl a))
      (fun _ hg => hm _ _ hg (hr b)) (fun _ hg => hm _ _ hg (hr b⁻¹))
  intro H _ p q _
  obtain ⟨f, hf, he⟩ := h.lift H p (q b) (by simp)
  refine ⟨f, hf, fun y => ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp y.2
  have hy : y = b ^ n := Subtype.ext hn.symm
  rw [hy, map_zpow, map_zpow, map_zpow]
  exact congrArg (fun z => z ^ n) he

theorem quotient_of_conjugate_generator (hg : IsHereditarilyHughesFreeEmbeddable G)
    {w : G} (ht : t ∈ Subgroup.normalClosure {w})
    (hw : w ∈ Subgroup.normalClosure {t}) :
    IsHereditarilyHughesFreeEmbeddable (G ⧸ Subgroup.normalClosure {w}) := by
  let N := Subgroup.normalClosure {w}
  let q := QuotientGroup.mk' N
  obtain ⟨r, hr, he⟩ := h.lift G A.subtype 1 (by simp)
  have hk : Subgroup.normalClosure {t} ≤ r.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr he)
  have hm : N ≤ r.ker := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (hk hw))
  let s := QuotientGroup.lift N r hm
  have ht' : q t = 1 := (QuotientGroup.eq_one_iff _).mpr ht
  have hs : Function.LeftInverse q s := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    change q (r y) = q y
    induction y using h.induction with
    | _h1 => rw [map_one]
    | _hl g a ih => rw [map_mul, hr, map_mul, ih, map_mul]
    | _ht g ih => rw [map_mul, he, mul_one, ih, map_mul, ht', mul_one]
    | _hi g ih => rw [map_mul, map_inv, he, inv_one, mul_one, ih, map_mul, map_inv, ht',
        inv_one, mul_one]
  exact isHereditarilyHughesFreeEmbeddable_of_injective s hs.injective hg

theorem quotient_of_nonpower (hg : IsHereditarilyHughesFreeEmbeddable G)
    {w : G} (ha : ∀ a : A, ¬ IsConj w a.val)
    (hp : ∀ z : G, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n) :
    IsHereditarilyHughesFreeEmbeddable (G ⧸ Subgroup.normalClosure {w}) := by
  let B := Subgroup.zpowers t
  by_cases hb : ∃ b : B, IsConj w b.val
  · obtain ⟨b, hb⟩ := hb
    have hu := nonpower_of_isConj hb hp
    have hn : b.val ≠ 1 := fun he => hu 1 2 le_rfl (he.trans (one_pow _).symm)
    have he := normalClosure_eq_of_isConj hb
    have hm : b.val ∈ Subgroup.normalClosure {w} := by
      rw [he]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    have ht : t ∈ Subgroup.normalClosure {w} := by
      rcases TreeAction.generator_of_nonpower hn hu b.2 with hh | hh
      · rwa [hh] at hm
      rwa [hh, inv_mem_iff] at hm
    have hbt : B ≤ Subgroup.normalClosure {t} :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_normalClosure (Set.mem_singleton t))
    have hw : Subgroup.normalClosure {w} ≤ Subgroup.normalClosure {t} := by
      rw [he]
      exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (hbt b.2))
    exact h.quotient_of_conjugate_generator hg ht
      (hw (Subgroup.subset_normalClosure (Set.mem_singleton w)))
  obtain ⟨φ, hl, hr, _⟩ := h.isAmalgam_zpowers.exists_coprod_equiv
  let v := φ.symm w
  have he : φ v = w := φ.apply_symm_apply w
  have hh := oneRelatorProductHereditary A B v
    (isHereditarilyHughesFreeEmbeddable_of_injective A.subtype A.subtype_injective hg)
    (isHereditarilyHughesFreeEmbeddable_of_injective B.subtype B.subtype_injective hg)
  have hl' (a : A) (hv : IsConj v (inl a)) : False := by
    have hc : IsConj (φ v) (φ (inl a)) := φ.toMonoidHom.map_isConj hv
    rw [he, hl] at hc
    exact ha a hc
  have hr' (b : B) (hv : IsConj v (inr b)) : False := by
    have hc : IsConj (φ v) (φ (inr b)) := φ.toMonoidHom.map_isConj hv
    rw [he, hr] at hc
    exact hb ⟨b, hc⟩
  have hq := hh hl' hr' (fun z n hn heq => hp (φ z) n hn (by rw [← map_pow, ← heq, he]))
  obtain ⟨d, _⟩ := exists_equiv_relator φ v
  rw [← he]
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv d hq

end B0192.IsHNN
