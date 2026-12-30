module

public import B0192.Tree.EdgeSegment
public import B0192.Tree.StaggeredRelators
public import B0192.LocallyIndicable.TranslatedExtrema
public import B0192.GraphRing.AlternatingProduct

public section

namespace B0192.TreeAction.EdgeEmbedding

open SimpleGraph

universe u

variable {P : Type u} [Group P] {T : TreeAction P} {e : T.EdgeEmbedding}
  {w : P} {S A : Finset P} {H : Subgroup P} {d : P → ℕ}

theorem IsPeriod.staggered (h : e.IsPeriod w S) (hs : S.Nonempty)
    (hp : ∀ b : P, ∀ k : ℕ, 2 ≤ k → w ≠ b ^ k)
    (hd : StrictlyOrderedTranslates H A S d) (ha : ∀ a ∈ A, a * w * a⁻¹ ∈ H) :
    ∃ (R : ℕ → Set H) (D : ℕ → SimpleGraph T.V) (n : ℕ),
      (T.compHom H.subtype).IsStaggered R D n ∧
      e.complement ≤ D n ∧
      (∀ a ∈ A, ∀ k : H, k.val = a * w * a⁻¹ → k ∈ relatorsBefore R n) ∧
      ∀ k ∈ relatorsBefore R n, IsConj w k.val := by
  obtain ⟨l, u, n, hb, ho⟩ := hd.exists_bounds hs
  obtain ⟨f, hf, he⟩ := hd.exists_invariant
  let R (i : ℕ) := {k : H | ∃ a : P, ∃ h : a ∈ A,
    l a = i ∧ IsConj (⟨a * w * a⁻¹, ha a h⟩ : H) k}
  have hc (i) (k) (hk : k ∈ R i) : IsConj w k.val := by
    obtain ⟨a, h', _, hm⟩ := hk
    have hw : IsConj w (a * w * a⁻¹) := isConj_iff.mpr ⟨a, rfl⟩
    exact hw.trans (H.subtype.map_isConj hm)
  refine ⟨R, e.filtration f, n, ?_, e.complement_le_filtration f n, ?_, ?_⟩
  · refine ⟨fun i _ => e.filtration_le f i,
      fun i _ g => e.filtration_invariant i g.val (hf _ g.2),
      fun i _ => e.filtration_antitone f i, ?_, ?_, ?_, ?_⟩
    · rintro i _ k ⟨a, h₁, hl, hk⟩ z ⟨b, h₂, hl', hz⟩
      have hh := (ho a h₁ b h₂).1 (hl.trans hl'.symm)
      subst b
      exact hk.symm.trans hz
    · rintro i _ k ⟨a, h₁, hl, hk⟩ z hz
      exact ⟨a, h₁, hl, hk.trans hz⟩
    · intro i _ k hk b m hm hh
      exact nonpower_of_isConj (hc i k hk) hp b.val m hm (by rw [hh, Subgroup.coe_pow])
    rintro i _ k ⟨a, h₁, rfl, hk⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp hk
    have hm : k.val = g.val * a * w * (g.val * a)⁻¹ := by
      rw [← hg]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
    obtain ⟨_, ⟨s, hs', hmin⟩, ⟨t, ht, hmax⟩, hu⟩ := hb a h₁
    obtain ⟨x, y, hxy, hx, hz⟩ := h (g.val * a) t ht
    have hval (z) (hz : z ∈ S) (j : ℤ) :
        f (g.val * a * w ^ j * z) = d (a * z) :=
      (periodic_weight hf (ha a h₁) g j z).trans (he a h₁ z hz)
    have hh := (hz _ (e.filtration_le f (l a)) (e.complement_le_filtration _ _)).1 fun z hz j =>
      (e.filtration_adj _ _ _).mpr (by rw [hval z hz j]; exact (hu z hz).1)
    have hn := (hz _ (e.filtration_le f (l a + 1))
      (e.complement_le_filtration _ _)).2 ⟨s, hs', fun j => by
      rw [e.filtration_adj, hval s hs' j, hmin]
      exact Nat.not_succ_le_self _⟩
    rw [← hm] at hh hn
    refine ⟨x, y, hxy, fun b h' h'' => Subtype.ext (e.free hx b.val h' h''), hh.1, hh.2,
      hn, ?_⟩
    rintro z ⟨j, hj, b, h₂, rfl, h'⟩
    obtain ⟨p, hp⟩ := isConj_iff.mp h'
    have hz' : z.val = p.val * b * w * (p.val * b)⁻¹ := by
      rw [← hp]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
    refine IsPeriod.earlier hf h ht hx (ha b h₂) p z hz' ?_
    intro v hv
    rw [he b h₂ v hv, mul_assoc, hf _ g.2, he a h₁ t ht, hmax]
    exact ((hb b h₂).2.2.2 v hv).2.trans_lt ((ho b h₂ a h₁).2 hj)
  · intro a h₁ k hk
    have hh : (⟨_, ha a h₁⟩ : H) = k := Subtype.ext hk.symm
    exact ⟨l a, (hb a h₁).1, a, h₁, rfl, by rw [hh]⟩
  rintro k ⟨i, _, hk⟩
  exact hc i k hk

end B0192.TreeAction.EdgeEmbedding
