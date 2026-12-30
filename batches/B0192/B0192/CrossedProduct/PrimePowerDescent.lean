module

public import B0192.CrossedProduct.QuotientSubgroup
public import B0192.CrossedProduct.SylowDivision

public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
    {N : Subgroup G} [N.Normal] [N.FiniteIndex] {B : DivRep (X.sub N)}

theorem noZeroDivisors_of_linnell_preimage (hb : X.IsHughesFree N B)
    {s : G ⧸ N → G} (hs : ∀ a, (s a : G ⧸ N) = a)
    {Y : CrossedProduct B.D (G ⧸ N)} (q : X.R →+* Y.R)
    (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a) (P : Subgroup (G ⧸ N))
    {i : DivRep (X.sub (P.comap (QuotientGroup.mk' N)))}
    (hi : X.IsLinnell _ i) : NoZeroDivisors (Y.sub P) := by
  let L := P.comap (QuotientGroup.mk' N)
  have h : N ≤ L := by
    intro g hg
    change (↑g : G ⧸ N) ∈ P
    rw [(QuotientGroup.eq_one_iff _).mpr hg]
    exact P.one_mem
  let r (a : P) : L := ⟨s a, show (↑(s a) : G ⧸ N) ∈ P by rw [hs]; exact a.2⟩
  have hd (a b : P) (hab : (r a : G) * (r b : G)⁻¹ ∈ N) : a = b := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hab
    exact Subtype.ext ((hs a).symm.trans ((mul_inv_eq_one.mp hab).trans (hs b)))
  have hl := X.linearIndependent_transversal h hi hd
  let F := X.coefficientField i N
  let A := X.coefficientRep i h
  have ha : X.IsHughesFree N A :=
    X.isHughesFree_of_isLinnell hb.1 (X.isLinnell_coefficientRep h hi)
  obtain ⟨e, he, _⟩ := X.exists_unique_ringEquiv_of_isHughesFree hb ha
  let p := F.subtype.comp e.toRingHom
  have hp (x : X.sub N) : i.map (Subring.inclusion (X.sub_mono h) x) = p (B.map x) :=
    congrArg F.subtype (he x).symm
  obtain ⟨j, hj⟩ := X.quotient_subgroup_lift hb hs q hq hu h r (fun _ => rfl) (i := i) p hp
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).mpr fun x hx => ?_
    obtain ⟨z, rfl⟩ := (Y.restrict P).bijective.2 x
    change j (z.sum fun g a => Y.restrictCoeff P a * Y.restrictUnit P g) = 0 at hx
    change z.sum (fun g a => Y.restrictCoeff P a * Y.restrictUnit P g) = 0
    rw [map_finsuppSum] at hx
    have hh := linearIndependent_iff'.mp hl z.support (fun a => e (z a)) (by
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hx
      exact (hj a (z a)).symm)
    apply Finset.sum_eq_zero
    intro a h'
    have hz : z a = 0 := e.injective ((hh a h').trans (map_zero e).symm)
    simp [hz]
  constructor
  intro x y heq
  have hz : j x * j y = 0 := by rw [← map_mul, heq, map_zero]
  exact (mul_eq_zero.mp hz).imp (map_eq_zero_iff j hinj).mp (map_eq_zero_iff j hinj).mp

theorem hasUniqueLinnell_of_sylow_preimages (hn : X.HasHughesFree N)
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card (G ⧸ N) →
      ∃ (P : Sylow p (G ⧸ N))
        (i : DivRep (X.sub ((P : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)))),
          X.IsLinnell _ i) : X.HasUniqueLinnell := by
  obtain ⟨B, hb⟩ := hn
  choose s hs using fun a : G ⧸ N => QuotientGroup.mk_surjective a
  obtain ⟨Y, q, hq, hu⟩ := X.exists_quotient_representation hs hb
  apply X.hasUniqueLinnell_of_quotient_sylow hb hs q hq hu
  intro p hp hd
  obtain ⟨P, i, hi⟩ := h p hp hd
  exact ⟨P, X.noZeroDivisors_of_linnell_preimage hb hs q hq hu P hi⟩


end B0192.CrossedProduct
