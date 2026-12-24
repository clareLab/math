module

public import B0092.Sofic.Monomial
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

namespace B0092

open Finset

theorem exists_hom_finite_separating {W : Type*} [CommGroup W] [Group.FG W] (T : Finset W)
    (hT : ∀ t ∈ T, t ≠ 1) :
    ∃ (Q : Type) (_ : CommGroup Q) (_ : Finite Q) (q : W →* Q), ∀ t ∈ T, q t ≠ 1 := by
  obtain ⟨a, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Additive W)
  set N : ℕ := 1 + ∑ t ∈ T, ∑ i : Fin a, ((f (Additive.ofMul t)).1 i).natAbs with hN
  have : NeZero N := ⟨by omega⟩
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let r : (Fin a →₀ ℤ) × (DirectSum ι fun i => ZMod (p i ^ e i)) →+
      (Fin a → ZMod N) × (∀ i, ZMod (p i ^ e i)) :=
    AddMonoidHom.prodMap
      (AddMonoidHom.pi fun i => (Int.castAddHom (ZMod N)).comp (Finsupp.applyAddHom i))
      DFinsupp.coeFnAddMonoidHom
  let q : W →* Multiplicative ((Fin a → ZMod N) × (∀ i, ZMod (p i ^ e i))) :=
    { toFun := fun w => Multiplicative.ofAdd (r (f (Additive.ofMul w)))
      map_one' := by simp
      map_mul' := fun x y => by simp }
  refine ⟨Multiplicative ((Fin a → ZMod N) × (∀ i, ZMod (p i ^ e i))), inferInstance,
    inferInstance, q, ?_⟩
  intro t ht h1
  have h2 : r (f (Additive.ofMul t)) = 0 := congrArg Multiplicative.toAdd h1
  obtain ⟨x, hx⟩ : ∃ x, x = f (Additive.ofMul t) := ⟨_, rfl⟩
  rw [← hx] at h2
  have hx0 : x ≠ 0 := by
    rw [hx]
    intro h
    apply hT t ht
    have h3 : Additive.ofMul t = 0 := by
      have := congrArg f.symm h
      simpa using this
    exact h3
  apply hx0
  have hr1 : ∀ i, ((x.1 i : ℤ) : ZMod N) = 0 := fun i => congrFun (congrArg Prod.fst h2) i
  have hr2 : (⇑x.2 : ∀ i, ZMod (p i ^ e i)) = 0 := congrArg Prod.snd h2
  refine Prod.ext (Finsupp.ext fun i => ?_) (DFinsupp.ext fun i => congrFun hr2 i)
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hr1 i)
  refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
  have hle : (x.1 i).natAbs ≤ ∑ t' ∈ T, ∑ i' : Fin a, ((f (Additive.ofMul t')).1 i').natAbs := by
    rw [hx]
    exact (Finset.single_le_sum (f := fun i' => ((f (Additive.ofMul t)).1 i').natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Finset.single_le_sum
        (f := fun t' => ∑ i' : Fin a, ((f (Additive.ofMul t')).1 i').natAbs)
        (fun _ _ => Nat.zero_le _) ht)
  have hlt : (x.1 i).natAbs < N := by omega
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hlt

theorem exists_perm_model {G : Type*} [Group G] {k : Type*} [Field k] [DecidableEq k] {n : ℕ}
    (hn : 0 < n) (S : Finset G) (τ : G → Equiv.Perm (Fin n)) (c : G → Fin n → k)
    (hc : ∀ x j, c x j ≠ 0) (hτ1 : τ 1 = 1) (hc1 : ∀ j, c 1 j = 1) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (φ : G → Equiv.Perm X),
      0 < Fintype.card X ∧ φ 1 = 1 ∧
      (∀ g ∈ S, ∀ h ∈ S, ((univ.filter fun x => φ (g * h) x ≠ φ g (φ h x)).card : ℝ) ≤
        ((differingColumns (monomialMatrix (τ (g * h)) (c (g * h)))
          (monomialMatrix (τ g) (c g) * monomialMatrix (τ h) (c h))).card : ℝ) / n *
            Fintype.card X) ∧
      ∀ g ∈ S, ((differingColumns (monomialMatrix (τ g) (c g))
        (1 : Matrix (Fin n) (Fin n) k)).card : ℝ) / n * Fintype.card X ≤
          (univ.filter fun x => φ g x ≠ x).card := by
  classical
  set S2 : Finset G := S ∪ S.biUnion fun g => S.image fun h => g * h with hS2
  set V : Finset kˣ := S2.biUnion fun x => univ.image fun l => Units.mk0 (c x l) (hc x l)
    with hV
  set W : Subgroup kˣ := Subgroup.closure (V : Set kˣ) with hW
  have hVW : ∀ x ∈ S2, ∀ l, Units.mk0 (c x l) (hc x l) ∈ W := fun x hx l =>
    Subgroup.subset_closure
      (mem_coe.mpr (mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨l, mem_univ l, rfl⟩⟩))
  have hSS2 : ∀ g ∈ S, g ∈ S2 := fun g hg => mem_union_left _ hg
  have : Group.FG W := by
    rw [hW]
    infer_instance
  set T : Finset W := (V.filter fun u => u ≠ 1).subtype (· ∈ W) with hT
  obtain ⟨Q, _, _, q, hq⟩ := exists_hom_finite_separating T (fun t ht h1 => by
    rw [hT, mem_subtype, mem_filter] at ht
    exact ht.2 (by rw [h1]; rfl))
  let _ : Fintype Q := Fintype.ofFinite Q
  set qt : kˣ → Q := fun u => if h : u ∈ W then q ⟨u, h⟩ else 1 with hqt
  have hqtW : ∀ u (hu : u ∈ W), qt u = q ⟨u, hu⟩ := fun u hu =>
    dite_eq_left_of_eq_true (eq_true hu)
  have hqt_mul : ∀ u ∈ W, ∀ v ∈ W, qt (u * v) = qt u * qt v := by
    intro u hu v hv
    rw [hqtW _ hu, hqtW _ hv, hqtW _ (W.mul_mem hu hv), ← map_mul]
    rfl
  have hinj : ∀ x : G, Function.Injective fun p : Q × Fin n =>
      (qt (Units.mk0 (c x p.2) (hc x p.2)) * p.1, τ x p.2) := by
    rintro x ⟨z, l⟩ ⟨z', l'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hl := (τ x).injective h2
    subst hl
    rw [mul_left_cancel h1]
  set f : G → Equiv.Perm (Q × Fin n) := fun x =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj x)) with hf
  have hfapply : ∀ x p, f x p = (qt (Units.mk0 (c x p.2) (hc x p.2)) * p.1, τ x p.2) :=
    fun _ _ => rfl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hident : ∀ D : ℕ, (D : ℝ) / n * ((Fintype.card Q * n : ℕ) : ℝ) =
      ((Fintype.card Q * D : ℕ) : ℝ) := by
    intro D
    push_cast
    rw [div_mul_eq_mul_div, div_eq_iff hn'.ne']
    ring
  refine ⟨Q × Fin n, inferInstance, inferInstance, f, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos Fintype.card_pos hn
  · refine Equiv.ext fun p => ?_
    rw [hfapply, hτ1, show Units.mk0 (c 1 p.2) (hc 1 p.2) = 1 from Units.ext (hc1 p.2),
      hqtW 1 W.one_mem]
    change (q 1 * p.1, (1 : Equiv.Perm (Fin n)) p.2) = p
    simp
  · intro g hg h hh
    set D := univ.filter fun l : Fin n => ¬ (τ (g * h) l = (τ g * τ h) l ∧
      c (g * h) l = c g (τ h l) * c h l) with hD
    have hham : (differingColumns (monomialMatrix (τ (g * h)) (c (g * h)))
        (monomialMatrix (τ g) (c g) * monomialMatrix (τ h) (c h))).card = D.card := by
      rw [monomialMatrix_mul]
      congr 1
      ext l
      rw [mem_differingColumns_monomialMatrix (hc _ l), hD, mem_filter]
      simp only [mem_univ, true_and]
    have hsub : (univ.filter fun p : Q × Fin n => f (g * h) p ≠ f g (f h p)) ⊆
        univ ×ˢ D := by
      rintro ⟨z, l⟩ hp
      rw [mem_filter] at hp
      rw [mem_product, hD, mem_filter]
      refine ⟨mem_univ z, mem_univ l, fun hl => hp.2 ?_⟩
      obtain ⟨h1, h2⟩ := hl
      rw [Equiv.Perm.mul_apply] at h1
      have hm : Units.mk0 (c (g * h) l) (hc _ l) =
          Units.mk0 (c g (τ h l)) (hc _ _) * Units.mk0 (c h l) (hc h l) :=
        Units.ext (by simp [h2])
      simp only [hfapply]
      rw [h1, hm, hqt_mul _ (hVW g (hSS2 g hg) _) _ (hVW h (hSS2 h hh) l), mul_assoc]
    have hcard := card_le_card hsub
    rw [card_product, card_univ] at hcard
    rw [hham, Fintype.card_prod, Fintype.card_fin, hident]
    exact_mod_cast hcard
  · intro g hg
    set D := univ.filter fun l : Fin n =>
      ¬ (τ g l = (1 : Equiv.Perm (Fin n)) l ∧ c g l = 1) with hD
    have hham : (differingColumns (monomialMatrix (τ g) (c g))
        (1 : Matrix (Fin n) (Fin n) k)).card = D.card := by
      rw [← monomialMatrix_one]
      congr 1
      ext l
      rw [mem_differingColumns_monomialMatrix (hc _ l), hD, mem_filter]
      simp only [mem_univ, true_and]
    have hsub : univ ×ˢ D ⊆ univ.filter fun p : Q × Fin n => f g p ≠ p := by
      rintro ⟨z, l⟩ hp
      rw [mem_product, hD, mem_filter] at hp
      rw [mem_filter]
      refine ⟨mem_univ _, fun heq => hp.2.2 ?_⟩
      rw [hfapply] at heq
      have h2 : τ g l = l := congrArg Prod.snd heq
      refine ⟨h2, ?_⟩
      by_contra hne
      have hu : Units.mk0 (c g l) (hc g l) ≠ 1 := fun h =>
        hne (by simpa using congrArg Units.val h)
      have hmem : Units.mk0 (c g l) (hc g l) ∈ W := hVW g (hSS2 g hg) l
      have hT' : (⟨Units.mk0 (c g l) (hc g l), hmem⟩ : W) ∈ T := by
        rw [hT, mem_subtype, mem_filter]
        exact ⟨mem_biUnion.mpr ⟨g, hSS2 g hg, mem_image.mpr ⟨l, mem_univ l, rfl⟩⟩, hu⟩
      have h1 : qt (Units.mk0 (c g l) (hc g l)) * z = z := congrArg Prod.fst heq
      rw [hqtW _ hmem] at h1
      exact hq _ hT' (mul_right_cancel (h1.trans (one_mul z).symm))
    have hcard := card_le_card hsub
    rw [card_product, card_univ] at hcard
    rw [hham, Fintype.card_prod, Fintype.card_fin, hident]
    exact_mod_cast hcard

end B0092
