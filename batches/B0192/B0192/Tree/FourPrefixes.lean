module

public import B0192.GraphRing.FourSyllables
public import B0192.Tree.RelatorEquiv

public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B P G : Type u} [Group A] [Group B] [Group P] [Group G]
  {l : A →* P} {r : B →* P}

theorem IsAmalgam.two_syllables_ne_one (h : IsAmalgam l r 1 1)
    (q : P →* G) (hl : Function.Injective (q.comp l)) (hr : Function.Injective (q.comp r))
    (hA : IsLocallyIndicable A) {a c : A} (ha : a ≠ 1) (hc : c ≠ 1) (b d : B)
    (hk : q.ker = Subgroup.normalClosure {l a * r b * (l c * r d)}) :
    q (l a) * q (r b) ≠ 1 := by
  obtain ⟨e, he, hf, _⟩ := h.exists_coprod_equiv
  let w := fourSyllables a c b d
  let p := relatorProjection w
  have hn : (Subgroup.normalClosure {w}).map e.toMonoidHom = q.ker := by
    rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton, hk]
    simp only [w, fourSyllables, MulEquiv.coe_toMonoidHom, map_mul, he, hf]
  have hm (x) : p x = 1 ↔ q (e x) = 1 := by
    rw [← MonoidHom.mem_ker, ← MonoidHom.mem_ker, ← hn]
    change x ∈ (QuotientGroup.mk' _).ker ↔ _
    rw [QuotientGroup.ker_mk']
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hy'⟩ => e.injective hy' ▸ hy⟩
  have hi : HasFactorInjections w := by
    constructor
    · intro x y heq
      have hh := (hm (inl x * (inl y)⁻¹)).mp (by
        rw [map_mul, map_inv, mul_inv_eq_one]
        exact heq)
      rw [map_mul, he, map_inv, he, map_mul, map_inv, mul_inv_eq_one] at hh
      exact hl hh
    intro x y heq
    have hh := (hm (inr x * (inr y)⁻¹)).mp (by
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact heq)
    rw [map_mul, hf, map_inv, hf, map_mul, map_inv, mul_inv_eq_one] at hh
    exact hr hh
  intro hx
  apply two_syllables_ne_one_of_four hA ha hc b d hi
  apply (hm _).mpr
  rw [map_mul, he, hf, map_mul, hx]

theorem IsAmalgam.four_prefixes (h : IsAmalgam l r 1 1)
    (q : P →* G) (hl : Function.Injective (q.comp l)) (hr : Function.Injective (q.comp r))
    (hA : IsLocallyIndicable A) (hB : IsLocallyIndicable B)
    {a c : A} {b d : B} (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hd : d ≠ 1)
    (hk : q.ker = Subgroup.normalClosure {l a * r b * (l c * r d)})
    (g : ℕ × Bool → G) (h₁ : g (0, false) = q (l a)) (h₂ : g (0, true) = q (l a) * q (r b))
    (h₃ : g (1, false) = q (l a) * q (r b) * q (l c)) (h₄ : g (1, true) = 1) :
    Set.InjOn g ↑(Finset.range 2 ×ˢ (Finset.univ : Finset Bool)) := by
  have hn := h.two_syllables_ne_one q hl hr hA ha hc b d hk
  have h' : IsAmalgam r l 1 1 := by
    refine ⟨h.eq.symm, fun S hr hl => h.induction S hl hr, ?_⟩
    intro H _ i j he
    obtain ⟨t, ht, hu⟩ := h.lift H j i he.symm
    exact ⟨t, hu, ht⟩
  have hk' : q.ker = Subgroup.normalClosure {r b * l c * (r d * l a)} := by
    rw [hk]
    apply normalClosure_eq_of_isConj
    exact isConj_iff.mpr ⟨(l a)⁻¹, by simp [mul_assoc]⟩
  have ho := h'.two_syllables_ne_one q hr hl hB hb hd c a hk'
  have hx : q (l a) ≠ 1 := fun e => ha (hl (e.trans (map_one (q.comp l)).symm))
  have hy : q (l a) * q (r b) ≠ q (l a) :=
    fun e => hb (hr ((mul_eq_left.mp e).trans (map_one (q.comp r)).symm))
  have hz : q (l a) * q (r b) * q (l c) ≠ q (l a) * q (r b) :=
    fun e => hc (hl ((mul_eq_left.mp e).trans (map_one (q.comp l)).symm))
  have hu : q (l a) * q (r b) * q (l c) ≠ q (l a) := by
    rw [mul_assoc]
    exact fun e => ho (mul_eq_left.mp e)
  have hv : q (l a) * q (r b) * q (l c) ≠ 1 := by
    have hw : q (l a * r b * (l c * r d)) = 1 := by
      rw [← MonoidHom.mem_ker, hk]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    intro e
    rw [map_mul, map_mul, map_mul, ← mul_assoc, e, one_mul] at hw
    exact hd (hr (hw.trans (map_one (q.comp r)).symm))
  rintro ⟨i, u⟩ hi ⟨j, v⟩ hj huv
  have hi' : i < 2 := Finset.mem_range.mp (Finset.mem_product.mp hi).1
  have hj' : j < 2 := Finset.mem_range.mp (Finset.mem_product.mp hj).1
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    cases u <;> cases v <;>
    simp only [h₁, h₂, h₃, h₄] at huv <;> first | rfl | exact False.elim (by
      first | exact hx huv | exact hx huv.symm | exact hy huv | exact hy huv.symm
            | exact hz huv | exact hz huv.symm | exact hu huv | exact hu huv.symm
            | exact hv huv | exact hv huv.symm | exact hn huv | exact hn huv.symm)

end B0192
