module

public import B0192.CrossedProduct.PrimePowerDescent
public import B0192.Descent.FreeProduct
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Minimal

public section

namespace B0192

universe u

variable {G Q K : Type u} [Group G] [Group Q] [DivisionRing K]

theorem exists_normal_prime_index_preimage [Finite Q] (q : G →* Q)
    (hs : Function.Surjective q) (P : Subgroup Q) {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p P) (hP : P ≠ ⊥) :
    ∃ (A : Subgroup Q) (_ : A < P) (M : Subgroup (P.comap q)), M.Normal ∧ M.index.Prime ∧
      Nonempty (A.comap q ≃* M) := by
  let _ := hp.isNilpotent
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd
    (Subgroup.one_lt_card_iff_ne_bot P |>.mpr hP).ne'
  obtain ⟨D, he, hn⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hd
  let A := D.map P.subtype
  have ha : A < P := by
    refine lt_of_le_of_ne (by rintro _ ⟨a, _, rfl⟩; exact a.2) ?_
    intro h
    have hh : D = ⊤ := by
      apply top_unique
      intro a _
      have hm : a.val ∈ A := h.symm ▸ a.2
      obtain ⟨b, hb, he'⟩ := hm
      exact (P.subtype_injective he') ▸ hb
    exact hr.ne_one (he.symm.trans (Subgroup.index_eq_one.mpr hh))
  let L := P.comap q
  let f : L →* P := (q.comp L.subtype).codRestrict P (fun g => g.2)
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨g, hg⟩ := hs a.val
    exact ⟨⟨g, show q g ∈ P by rw [hg]; exact a.2⟩, Subtype.ext hg⟩
  let M := D.comap f
  have hM : M.index = r := (D.index_comap_of_surjective hf).trans he
  have hm : M.map L.subtype = A.comap q := by
    ext x
    constructor
    · rintro ⟨a, h, rfl⟩
      exact ⟨f a, h, rfl⟩
    rintro ⟨b, hb, h⟩
    let a : L := ⟨x, show q x ∈ P by rw [← h]; exact b.2⟩
    have hh : f a = b := Subtype.ext h.symm
    exact ⟨a, show f a ∈ D by rw [hh]; exact hb, rfl⟩
  refine ⟨A, ha, M, inferInstance, hM.symm ▸ hr, ?_⟩
  exact ⟨(MulEquiv.subgroupCongr hm.symm).trans
    (M.equivMapOfInjective L.subtype L.subtype_injective).symm⟩

theorem exists_prime_index_of_not_linnell (K : Type u) [DivisionRing K]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hn : IsHughesFreeEmbeddable N)
    (hx : ¬ HasLinnellDivisionRings K G) :
    ∃ L : Subgroup G, L.FiniteIndex ∧ N ≤ L ∧ ¬ HasLinnellDivisionRings K L ∧
      ∃ M : Subgroup L, M.Normal ∧ M.index.Prime ∧ HasLinnellDivisionRings K M := by
  classical
  let q := QuotientGroup.mk' N
  let bad (A : Subgroup (G ⧸ N)) := ¬ HasLinnellDivisionRings K (A.comap q)
  have hbot : ¬ bad ⊥ := by
    have he : (⊥ : Subgroup (G ⧸ N)).comap q = N := QuotientGroup.ker_mk' N
    exact fun h => h (he.symm ▸ (virtualIndicability_and_linnell_of_hughesFree K hn).2)
  have hb : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (G ⧸ N) ∧
      ∀ P : Sylow p (G ⧸ N), bad P := by
    by_contra! h
    apply hx
    intro X
    apply X.hasUniqueLinnell_of_sylow_preimages
      (X.hasHughesFree_of_restrict N (hn.2 _ _))
    intro p hp hd
    obtain ⟨P, hP⟩ := h p hp hd
    let L := (P : Subgroup (G ⧸ N)).comap q
    have hgood : HasLinnellDivisionRings K L := not_not.mp hP
    obtain ⟨i, hi, _⟩ := hgood (X.restrict L)
    exact ⟨P, _, X.isLinnell_of_restrict L hi⟩
  obtain ⟨p, hp, _, h⟩ := hb
  let _ : Fact p.Prime := ⟨hp⟩
  let S : Sylow p (G ⧸ N) := Classical.arbitrary _
  obtain ⟨P, hP, hbad⟩ := exists_minimal_le_of_wellFoundedLT bad _ (h S)
  obtain ⟨A, ha, M, hm, hi, ⟨e⟩⟩ := exists_normal_prime_index_preimage q
    (QuotientGroup.mk'_surjective N) P (S.isPGroup.to_le hP)
    (fun he => hbot (he ▸ hbad.1))
  have hg : HasLinnellDivisionRings K (A.comap q) := by
    by_contra h'
    exact ha.not_ge (hbad.2 h' ha.le)
  refine ⟨P.comap q, inferInstance, ?_, hbad.1, M, hm, hi, hg.of_equiv e⟩
  intro g hg'
  change (↑g : G ⧸ N) ∈ P
  rw [(QuotientGroup.eq_one_iff _).mpr hg']
  exact P.one_mem

end B0192
