module

public import B0199.Moment.Means.ControlConfig
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {T : Set (SpaceP D.p D.n)} {t : ℕ}

def xiWeight (k : ℕ) (X : Xi D T t) : Prop :=
  (1 ≤ k → X.2.2 = 0) ∧ (∀ J : Finset (Fin t), J.card + 1 < k → X.2.1 J = 0) ∧
    (t + 3 ≤ k → X.1 = 0)

theorem xiWeight_zero (X : Xi D T t) : xiWeight 0 X :=
  ⟨fun h => absurd h (by omega), fun J h => absurd h (by omega), fun h => absurd h (by omega)⟩

theorem card_le_of_fin (J : Finset (Fin t)) : J.card ≤ t := by
  have h := Finset.card_le_univ J
  rwa [Fintype.card_fin] at h

theorem xiWeight_mono {k k' : ℕ} {X : Xi D T t} (h : xiWeight k X) (hk : k' ≤ k) :
    xiWeight k' X :=
  ⟨fun h1 => h.1 (by omega), fun J hJ => h.2.1 J (by omega), fun h3 => h.2.2 (by omega)⟩

theorem eq_zero_of_xiWeight {X : Xi D T t} (h : xiWeight (t + 3) X) : X = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext (h3 le_rfl) (Prod.ext (funext fun J => ?_) (h1 (by omega)))
  exact h2 J (by have := card_le_of_fin J; omega)

variable (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec) (hls : Main.LevelSignSpec)
  (hT : T ∈ lowLattices D)
include hfs hll hls hT

theorem prefixForm_zero_right' (X : PrefixRingP D T t) : prefixForm D T t X 0 = 0 := by
  have h := prefixForm_add_right' hfs hll hls hT X 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem xiWeight_step {η : Fin t → Gal(D.L/D.F) → ZMod D.p}
    {F : Gal(D.L/D.F) → PrefixRingP D T t} {g : Gal(D.L/D.F)} (hκ : cyclotomicModP D g = 1)
    (hres : ∀ x, residueAct D T 1 g x = x) {k : ℕ} {X : Xi D T t} (hX : xiWeight k X) :
    xiWeight (k + 1) (xiAct η F g X - X) := by
  have : Fact (1 < D.p) := ⟨D.prime.out.one_lt⟩
  refine ⟨fun _ => ?_, fun J hJ => ?_, fun hk => ?_⟩
  · simp only [xiAct, Prod.snd_sub, sub_self]
  · simp only [xiAct, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.add_apply]
    have hc : (X.2.2.val • F g) J = 0 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        omega
      · rw [hX.1 hk, ZMod.val_zero, zero_smul, Pi.zero_apply]
    rw [hc, add_zero]
    unfold prefixActionP
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset J), Finset.prod_empty,
      sdiff_empty, hres, ZMod.val_one, one_smul]
    have hz : ∑ I ∈ J.powerset.erase ∅,
        (∏ i ∈ I, η i g).val • residueAct D T 1 g (X.2.1 (J \ I)) = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      have hIne : I ≠ ∅ := (Finset.mem_erase.mp hI).1
      have hIJ : I ⊆ J := Finset.mem_powerset.mp (Finset.mem_erase.mp hI).2
      have hlt : (J \ I).card < J.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hIJ (Finset.nonempty_iff_ne_empty.mpr hIne))
      rw [hres, hX.2.1 _ (by omega), smul_zero]
    rw [hz, add_zero, sub_self]
  · have hc : X.2.2 = 0 := hX.1 (by omega)
    have hy : X.2.1 = 0 := funext fun J => hX.2.1 J (by have := card_le_of_fin J; omega)
    have h0 : prefixActionP D T η g X.2.1 = 0 := by
      rw [hy]
      funext J
      unfold prefixActionP
      simp only [Pi.zero_apply, hres, smul_zero, Finset.sum_const_zero]
    simp only [xiAct, Prod.fst_sub, hκ, one_mul, h0, prefixForm_zero_right' hfs hll hls hT, hc,
      mul_zero, zero_mul, sub_zero, sub_self]

theorem xiAct_sub_iterate {η : Fin t → Gal(D.L/D.F) → ZMod D.p}
    {F : Gal(D.L/D.F) → PrefixRingP D T t} {g : Gal(D.L/D.F)} (hκ : cyclotomicModP D g = 1)
    (hres : ∀ x, residueAct D T 1 g x = x) (k : ℕ) (X : Xi D T t) :
    xiWeight k ((fun Y => xiAct η F g Y - Y)^[k] X) := by
  induction k with
  | zero => exact xiWeight_zero X
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact xiWeight_step hfs hll hls hT hκ hres ih

theorem xiAct_pow_eq {η : Fin t → Gal(D.L/D.F) → ZMod D.p}
    {F : Gal(D.L/D.F) → PrefixRingP D T t} (hact : IsDistribAction (xiAct η F))
    {g : Gal(D.L/D.F)} (hκ : cyclotomicModP D g = 1) (hres : ∀ x, residueAct D T 1 g x = x)
    (X : Xi D T t) : xiAct η F (g ^ (D.p ^ (t + 3))) X = X := by
  let e : AddMonoid.End (Xi D T t) :=
    { toFun := xiAct η F g
      map_zero' := act_zero hact g
      map_add' := hact.2.2 g }
  let N : AddMonoid.End (Xi D T t) := e - 1
  have hN : ∀ k (Y : Xi D T t), (N ^ k) Y = (fun Y => xiAct η F g Y - Y)^[k] Y := by
    intro k Y
    rw [AddMonoid.End.coe_pow]
    rfl
  have hpow : ∀ n (Y : Xi D T t), xiAct η F (g ^ n) Y = (e ^ n) Y := by
    intro n
    induction n with
    | zero => intro Y; rw [pow_zero, pow_zero, hact.1]; rfl
    | succ n ih =>
      intro Y
      rw [pow_succ, hact.2.1, ih, AddMonoid.End.coe_pow, AddMonoid.End.coe_pow,
        Function.iterate_succ_apply]
      rfl
  set n := D.p ^ (t + 3) with hn
  have hnlt : t + 3 ≤ n := (Nat.lt_pow_self D.prime.out.one_lt).le
  have he : e = 1 + N := by rw [add_sub_cancel]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → AddMonoid.End (Xi D T t)) (Y : Xi D T t),
      (∑ i ∈ s, f i) Y = ∑ i ∈ s, f i Y := by
    intro s f Y
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  rw [hpow, he, (Commute.one_left N).add_pow, hsum, Finset.sum_eq_single n]
  · rw [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rfl
  · intro j hj hjn
    rw [one_pow, one_mul, AddMonoid.End.coe_mul, Function.comp_apply,
      AddMonoid.End.natCast_apply, map_nsmul]
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [Nat.sub_zero, hN, eq_zero_of_xiWeight (xiWeight_mono
        (xiAct_sub_iterate hfs hll hls hT hκ hres n X) hnlt), nsmul_zero]
    · have hdvd : D.p ∣ n.choose j := D.prime.out.dvd_choose_pow (by omega) hjn
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, mul_smul, xi_torsion]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

end B0199.Moment.Means
