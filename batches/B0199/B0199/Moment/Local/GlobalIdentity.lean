module

public import B0199.Moment.Local.CubeCochains
public import B0199.Moment.Local.LocalReciprocity
public import Mathlib.Tactic.LinearCombination

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

section Sums

variable {T : Set (SpaceP D.p D.n)} (hOC : Algebra.OperatorCoefficients)
  (hT : IsStableLatticeP D.p D.ρ D.Z T)
include hOC hT

theorem evaluation_sum (hm : 3 ≤ m) (R R' : Finset (Cube.Position m) → Residue D T 1) :
    ∑ J, (-1) ^ (univ \ J).card * Cube.residueForm D T (Algebra.highPart (m - 1) R J)
      (R' (univ \ J)) =
    Cube.residueForm D T (R univ) (R' ∅) -
      Cube.residueForm D T (R (univ.erase (Cube.posA m))) (R' {Cube.posA m}) -
      Cube.residueForm D T (R (univ.erase (Cube.posB m))) (R' {Cube.posB m}) -
      ∑ i, Cube.residueForm D T (R (univ.erase (Sum.inl i))) (R' {Sum.inl i}) := by
  have hcard := card_position hm
  rw [sum_high]
  · have h1 : Algebra.highPart (m - 1) R univ = R univ := by
      unfold Algebra.highPart
      rw [card_univ, hcard]
      split_ifs with h
      · rfl
      · omega
    have h2 : ∀ s, Algebra.highPart (m - 1) R (univ.erase s) = R (univ.erase s) := by
      intro s
      unfold Algebra.highPart
      rw [card_erase_of_mem (mem_univ s), card_univ, hcard]
      split_ifs with h
      · rfl
      · exact absurd le_rfl h
    have h3 : ∀ s : Cube.Position m, univ \ univ.erase s = {s} := by
      intro s
      ext x
      by_cases hx : x = s <;> simp [hx]
    rw [h1, Finset.sdiff_self, card_empty, pow_zero, one_mul]
    simp only [h2, h3, card_singleton, pow_one, neg_one_mul]
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, sum_neg_distrib]
    simp only [Cube.posA, Cube.posB]
    ring
  · intro J hJ
    rw [hcard] at hJ
    have h0 : Algebra.highPart (m - 1) R J = 0 := by
      unfold Algebra.highPart
      split_ifs with h
      · omega
      · rfl
    rw [h0, rf_zero_left hOC hT, mul_zero]

theorem prefix_sum {t : ℕ} (X Y : PrefixRingP D T t)
    (hX : ∀ J : Finset (Fin t), J.card + 1 < t → X J = 0) :
    Cube.prefixForm D T t X Y = Cube.residueForm D T (X univ) (Y ∅) -
      ∑ i, Cube.residueForm D T (X (univ.erase i)) (Y {i}) := by
  unfold Cube.prefixForm
  rw [sum_high]
  · have h3 : ∀ s : Fin t, univ \ univ.erase s = {s} := by
      intro s
      ext x
      by_cases hx : x = s <;> simp [hx]
    rw [Finset.sdiff_self, card_empty, pow_zero, one_mul]
    simp only [h3, card_singleton, pow_one, neg_one_mul, sum_neg_distrib]
    ring
  · intro J hJ
    rw [Fintype.card_fin] at hJ
    rw [hX J hJ, rf_zero_left hOC hT, mul_zero]

end Sums

section Prefix

variable (Q : Cube.CubeData D d m) (K : Cube.ControlData D d m)

theorem prefixAct_eq (g : Gal(D.L/D.F)) (f : PrefixRingP D d.lattice (m - 2)) :
    Q.prefixAct g f = sqActRes d.lattice g (fun i => Q.η (Sum.inl i) g) f := rfl

theorem prefixAct_sqAct (g : Gal(D.L/D.F)) (f : PrefixRingP D d.lattice (m - 2)) :
    Q.prefixAct g f = Algebra.sqActLinear (residueActLin g) (fun i => Q.η (Sum.inl i) g) f := by
  rw [prefixAct_eq, sqActRes_eq_sqAct]
  rfl

theorem prefixAct_mul (g h : Gal(D.L/D.F)) (f : PrefixRingP D d.lattice (m - 2)) :
    Q.prefixAct (g * h) f = Q.prefixAct g (Q.prefixAct h f) := by
  have hρ : residueActLin (T := d.lattice) (g * h) = residueActLin g ∘ₗ residueActLin h :=
    LinearMap.ext fun x => residueAct_mul' g h x
  have hη : (fun i => Q.η (Sum.inl i) (g * h)) =
      (fun i => Q.η (Sum.inl i) g) + (fun i => Q.η (Sum.inl i) h) :=
    funext fun i => eta_add Q _ g h
  rw [prefixAct_eq, prefixAct_eq, prefixAct_eq, sqActRes_eq_sqAct, sqActRes_eq_sqAct,
    sqActRes_eq_sqAct, sqAct_comp, hρ, hη]

theorem prefixAct_add (g : Gal(D.L/D.F)) (f f' : PrefixRingP D d.lattice (m - 2)) :
    Q.prefixAct g (f + f') = Q.prefixAct g f + Q.prefixAct g f' := by
  simp only [prefixAct_sqAct, map_add]

theorem prefixAct_sub (g : Gal(D.L/D.F)) (f f' : PrefixRingP D d.lattice (m - 2)) :
    Q.prefixAct g (f - f') = Q.prefixAct g f - Q.prefixAct g f' := by
  simp only [prefixAct_sqAct, map_sub]

theorem prefixAct_smul (g : Gal(D.L/D.F)) (a : ZMod D.p) (f : PrefixRingP D d.lattice (m - 2)) :
    Q.prefixAct g (a • f) = a • Q.prefixAct g f := by
  simp only [prefixAct_sqAct, map_smul]

theorem zmod_smul_prefix {t : ℕ} (a : ZMod D.p) (f : PrefixRingP D d.lattice t) :
    a • f = a.val • f := by
  funext J
  rw [Pi.smul_apply, Pi.smul_apply, zmod_smul_residue]

end Prefix

section Cochain

variable (hOC : Algebra.OperatorCoefficients) (Q : Cube.CubeData D d m)
  (K : Cube.ControlData D d m)

@[expose] noncomputable def prefixPair :
    PrefixRingP D d.lattice (m - 2) →ₗ[ZMod D.p] PrefixRingP D d.lattice (m - 2) →ₗ[ZMod D.p]
      ZMod D.p :=
  Algebra.restrictedPair (rfBilin hOC (lattice_stable d)) univ

theorem prefixPair_eq (X Y : PrefixRingP D d.lattice (m - 2)) :
    prefixPair hOC X Y = Cube.prefixForm D d.lattice (m - 2) X Y :=
  (prefixForm_eq hOC (lattice_stable d) X Y).symm

theorem prefixPair_act (g : Gal(D.L/D.F)) (X Y : PrefixRingP D d.lattice (m - 2)) :
    prefixPair hOC (Q.prefixAct g X) (Q.prefixAct g Y) =
      cyclotomicModP D g * prefixPair hOC X Y := by
  rw [prefixPair_eq, prefixPair_eq, prefixAct_eq, prefixAct_eq]
  exact prefixForm_sqActRes hOC (lattice_stable d) g _ X Y

include Q in
theorem prefixPair_symm (X Y : PrefixRingP D d.lattice (m - 2)) :
    prefixPair hOC X Y = prefixPair hOC Y X := by
  rw [prefixPair_eq, prefixPair_eq, prefixForm_symm hOC (lattice_stable d) X Y]
  have hm := Q.three_le
  have hs : ((levelSign D d.lattice : ℤ) : ZMod D.p) = (-1) ^ m := by
    rw [← Q.parity]
    push_cast
    rfl
  rw [hs, ← pow_add, show m + (m - 2) = 2 * (m - 1) by omega, pow_mul, neg_one_sq, one_pow,
    one_mul]

@[expose] def datum (g : Gal(D.L/D.F)) :
    Algebra.CochainDatum (ZMod D.p) (PrefixRingP D d.lattice (m - 2)) :=
  ⟨K.F g, K.Y g, K.Z g, K.α g, K.u g, K.v' g⟩

@[expose] noncomputable def transported (g h : Gal(D.L/D.F)) :
    Algebra.CochainDatum (ZMod D.p) (PrefixRingP D d.lattice (m - 2)) :=
  ⟨Q.prefixAct g (K.F h), Q.prefixAct g (K.Y h), Q.prefixAct g (K.Z h),
    cyclotomicModP D g * K.α h, K.u h, K.v' h⟩

@[expose] noncomputable def Hval (g h : Gal(D.L/D.F)) : ZMod D.p :=
  Cube.c₁ D * (Cube.cochainH Q K g h +
    Cube.prefixForm D d.lattice (m - 2) (K.mixed g) (Q.prefixAct g (K.F h)))

@[expose] noncomputable def mixedDefect (g h : Gal(D.L/D.F)) : PrefixRingP D d.lattice (m - 2) :=
  K.mixed g + Q.prefixAct g (K.mixed h) - K.mixed (g * h) + K.u g • Q.prefixAct g (K.Z h) +
    K.v' g • Q.prefixAct g (K.Y h) + (K.u g * K.v' g) • Q.prefixAct g (K.F h)

theorem cochainH_eq (g h : Gal(D.L/D.F)) :
    Cube.cochainH Q K g h = Algebra.H₀ (prefixPair hOC) (datum K g) (transported Q K g h) := by
  unfold Cube.cochainH Cube.cochainValue Algebra.H₀
  simp only [prefixPair_eq, datum, transported]

noncomputable instance invTwo : Invertible (2 : ZMod D.p) :=
  invertibleOfNonzero (two_ne_zero_of_odd D.odd)

variable {Q K} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem merge_datum (hRH : Cube.ValueHyp Q C K) (g h : Gal(D.L/D.F)) :
    Algebra.merge (prefixPair hOC) (datum K g) (transported Q K g h) = datum K (g * h) := by
  obtain ⟨hu, hv, hY, hZ, hα, -⟩ := hRH.2.2.1 g h
  unfold Algebra.merge datum transported
  simp only [Algebra.CochainDatum.mk.injEq]
  refine ⟨(hRH.2.1 g h).symm, ?_, ?_, ?_, hu.symm, hv.symm⟩
  · rw [hY, zmod_smul_prefix]
  · rw [hZ, zmod_smul_prefix]
  · rw [hα, prefixPair_eq, prefixPair_eq, zmod_smul_prefix, invOf_eq_inv]

theorem merge_transported (hRH : Cube.ValueHyp Q C K) (g h k : Gal(D.L/D.F)) :
    Algebra.merge (prefixPair hOC) (transported Q K g h) (transported Q K (g * h) k) =
      transported Q K g (h * k) := by
  obtain ⟨hu, hv, hY, hZ, hα, -⟩ := hRH.2.2.1 h k
  unfold Algebra.merge transported
  simp only [Algebra.CochainDatum.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, hu.symm, hv.symm⟩
  · rw [hRH.2.1 h k, prefixAct_add, prefixAct_mul]
  · rw [hY, ← zmod_smul_prefix, prefixAct_add, prefixAct_add, prefixAct_smul, prefixAct_mul,
      prefixAct_mul]
  · rw [hZ, ← zmod_smul_prefix, prefixAct_add, prefixAct_add, prefixAct_smul, prefixAct_mul,
      prefixAct_mul]
  · rw [hα, cyclotomicModP_mul, invOf_eq_inv]
    have e1 := prefixPair_act hOC Q g (K.F h)
      (Q.prefixAct h (K.Y k) - (K.u k).val • Q.prefixAct h (K.F k))
    have e2 := prefixPair_act hOC Q g (K.F h) (K.F h)
    rw [← zmod_smul_prefix, prefixAct_sub, prefixAct_smul, ← prefixAct_mul, ← prefixAct_mul] at e1
    rw [← prefixPair_eq hOC, ← prefixPair_eq hOC, ← zmod_smul_prefix]
    rw [e1, e2]
    ring

theorem H₀_transported (g h k : Gal(D.L/D.F)) :
    Algebra.H₀ (prefixPair hOC) (transported Q K g h) (transported Q K (g * h) k) =
      cyclotomicModP D g * Algebra.H₀ (prefixPair hOC) (datum K h) (transported Q K h k) := by
  unfold Algebra.H₀ transported datum
  simp only [prefixAct_mul, prefixPair_act hOC Q]
  ring

variable (hCI : Algebra.CochainIdentity)

include hOC hCI in
theorem dH_eq (hRH : Cube.ValueHyp Q C K) (g h k : Gal(D.L/D.F)) :
    cyclotomicModP D g * Hval Q K h k - Hval Q K (g * h) k + Hval Q K g (h * k) - Hval Q K g h =
      Cube.prefixForm D d.lattice (m - 2) (mixedDefect Q K g h) (Q.prefixAct (g * h) (K.F k)) := by
  have key := hCI (ZMod D.p) (PrefixRingP D d.lattice (m - 2)) (prefixPair hOC)
    (fun X Y => prefixPair_symm hOC Q X Y)
    ![K.F g, Q.prefixAct g (K.F h), Q.prefixAct (g * h) (K.F k)]
    ![K.Y g, Q.prefixAct g (K.Y h), Q.prefixAct (g * h) (K.Y k)]
    ![K.Z g, Q.prefixAct g (K.Z h), Q.prefixAct (g * h) (K.Z k)]
    ![K.α g, cyclotomicModP D g * K.α h, cyclotomicModP D (g * h) * K.α k]
    ![K.u g, K.u h, K.u k] ![K.v' g, K.v' h, K.v' k]
  change Algebra.H₀ (prefixPair hOC) (transported Q K g h) (transported Q K (g * h) k) -
      Algebra.H₀ (prefixPair hOC) (Algebra.merge (prefixPair hOC) (datum K g)
        (transported Q K g h)) (transported Q K (g * h) k) +
      Algebra.H₀ (prefixPair hOC) (datum K g) (Algebra.merge (prefixPair hOC)
        (transported Q K g h) (transported Q K (g * h) k)) -
      Algebra.H₀ (prefixPair hOC) (datum K g) (transported Q K g h) =
      prefixPair hOC (K.u g • Q.prefixAct g (K.Z h) + K.v' g • Q.prefixAct g (K.Y h) +
        (K.u g * K.v' g) • Q.prefixAct g (K.F h)) (Q.prefixAct (g * h) (K.F k)) at key
  rw [H₀_transported, merge_datum hOC hRH, merge_transported hOC hRH] at key
  have hD1 := prefixPair_act hOC Q g (K.mixed h) (Q.prefixAct h (K.F k))
  rw [← prefixAct_mul] at hD1
  have hF : Q.prefixAct g (K.F (h * k)) = Q.prefixAct g (K.F h) + Q.prefixAct (g * h) (K.F k) := by
    rw [hRH.2.1 h k, prefixAct_add, prefixAct_mul]
  unfold Hval
  rw [cochainH_eq hOC, cochainH_eq hOC, cochainH_eq hOC, cochainH_eq hOC, hF,
    show Cube.c₁ D = 1 from rfl]
  simp only [← prefixPair_eq hOC, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mixedDefect, one_mul] at key hD1 ⊢
  linear_combination key - hD1

end Cochain

end B0199.Moment.Local
