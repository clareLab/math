module

public import B0199.Moment.Local.SectionTransfer
public import B0199.Moment.Local.Radicals
public import B0199.Moment.Local.TameQuotient
public import B0198.Moment.Local.InertiaTransfer

@[expose] public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField IsDedekindDomain
open scoped Pointwise

section Kummer

variable {L : Type} [Field L] (p : ℕ) [Fact p.Prime]

noncomputable def kummerLog (ζ w y : L) : ZMod p :=
  Classical.epsilon fun e : ZMod p => y = ζ ^ e.val * w

variable {p}

theorem kummerLog_spec {ζ w y : L} (hζ : IsPrimitiveRoot ζ p) (hw : w ≠ 0)
    (hy : y ^ p = w ^ p) : y = ζ ^ (kummerLog p ζ w y).val * w := by
  have h1 : (y / w) ^ p = 1 := by rw [div_pow, hy, div_self (pow_ne_zero p hw)]
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one h1
  apply Classical.epsilon_spec (p := fun e : ZMod p => y = ζ ^ e.val * w)
  refine ⟨(i : ZMod p), ?_⟩
  rw [ZMod.val_natCast_of_lt hi, e, div_mul_cancel₀ y hw]

theorem kummerLog_eq {ζ w y : L} (hζ : IsPrimitiveRoot ζ p) (hw : w ≠ 0) {e : ZMod p}
    (h : y = ζ ^ e.val * w) : kummerLog p ζ w y = e := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hy : y ^ p = w ^ p := by
    rw [h, mul_pow, ← pow_mul, mul_comm e.val p, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have s := kummerLog_spec hζ hw hy
  have e1 : ζ ^ (kummerLog p ζ w y).val = ζ ^ e.val := mul_right_cancel₀ hw (s.symm.trans h)
  exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e1)

theorem kummerLog_self {ζ w : L} (hζ : IsPrimitiveRoot ζ p) (hw : w ≠ 0) :
    kummerLog p ζ w w = 0 :=
  kummerLog_eq hζ hw (by rw [ZMod.val_zero, pow_zero, one_mul])

theorem pow_val_add {ζ : L} (hζ : IsPrimitiveRoot ζ p) (a b : ZMod p) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) p, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
    mul_one]

omit [Fact p.Prime] in
theorem nsmul_mod_eq {U : Type} [AddCommGroup U] (hU : ∀ x : U, p • x = 0) (n : ℕ) (t : U) :
    (n % p) • t = n • t := by
  have h0 (k : ℕ) : (p * k) • t = 0 := by
    induction k with
    | zero => rw [mul_zero, zero_nsmul]
    | succ k ih => rw [Nat.mul_succ, add_nsmul, ih, hU, add_zero]
  conv_rhs => rw [← Nat.mod_add_div n p, add_nsmul, h0, add_zero]

theorem val_nsmul_add {U : Type} [AddCommGroup U] (hU : ∀ x : U, p • x = 0) (a b : ZMod p)
    (t : U) : (a + b).val • t = a.val • t + b.val • t := by
  rw [ZMod.val_add, nsmul_mod_eq hU, add_nsmul]

end Kummer

section Galois

variable {F L : Type} [Field F] [Field L] [Algebra F L] (p : ℕ) [Fact p.Prime]

noncomputable def kummerCochain (K : IntermediateField F L) (ζ w : L) (c : ZMod p) {U : Type}
    [AddCommGroup U] (t : U) (g : Gal(L/F)) : U := by
  classical
  exact if g ∈ K.fixingSubgroup then (kummerLog p ζ w (g w) * c).val • t else 0

noncomputable def kummerSection (K : IntermediateField F L) [Finite (Gal(L/F) ⧸ K.fixingSubgroup)]
    (ζ w : L) (c : ZMod p) {U : Type} [AddCommGroup U] [DistribMulAction Gal(L/F) U] (t : U) :
    Gal(L/F) → U :=
  sectionTransfer K.fixingSubgroup (kummerCochain p K ζ w c t)

variable {p}

theorem kummerCochain_of_mem (K : IntermediateField F L) (ζ w : L) (c : ZMod p) {U : Type}
    [AddCommGroup U] (t : U) {g : Gal(L/F)} (hg : g ∈ K.fixingSubgroup) :
    kummerCochain p K ζ w c t g = (kummerLog p ζ w (g w) * c).val • t := by
  unfold kummerCochain
  exact ite_eq_left hg

theorem kummerCochain_map (K : IntermediateField F L) (ζ w : L) (c : ZMod p) {U U' : Type}
    [AddCommGroup U] [AddCommGroup U'] (f : U →+ U') (t : U) (g : Gal(L/F)) :
    f (kummerCochain p K ζ w c t g) = kummerCochain p K ζ w c (f t) g := by
  unfold kummerCochain
  split_ifs
  · exact map_nsmul f _ t
  · exact map_zero f

theorem kummerCochain_add (K : IntermediateField F L) (ζ w : L) (c : ZMod p) {U : Type}
    [AddCommGroup U] (t t' : U) (g : Gal(L/F)) :
    kummerCochain p K ζ w c (t + t') g =
      kummerCochain p K ζ w c t g + kummerCochain p K ζ w c t' g := by
  unfold kummerCochain
  split_ifs
  · exact nsmul_add _ _ _
  · exact (add_zero 0).symm

theorem kummerSection_add (K : IntermediateField F L) [Finite (Gal(L/F) ⧸ K.fixingSubgroup)]
    (ζ w : L) (c : ZMod p) {U : Type} [AddCommGroup U] [DistribMulAction Gal(L/F) U] (t t' : U)
    (g : Gal(L/F)) :
    kummerSection p K ζ w c (t + t') g =
      kummerSection p K ζ w c t g + kummerSection p K ζ w c t' g := by
  unfold kummerSection
  rw [← sectionTransfer_add]
  congr 1
  funext h
  exact kummerCochain_add K ζ w c t t' h

theorem kummerSection_map (K : IntermediateField F L) [Finite (Gal(L/F) ⧸ K.fixingSubgroup)]
    (ζ w : L) (c : ZMod p) {U U' : Type} [AddCommGroup U] [DistribMulAction Gal(L/F) U]
    [AddCommGroup U'] [DistribMulAction Gal(L/F) U'] (f : U →+ U')
    (hf : ∀ (g : Gal(L/F)) (x : U), f (g • x) = g • f x) (t : U) (g : Gal(L/F)) :
    f (kummerSection p K ζ w c t g) = kummerSection p K ζ w c (f t) g := by
  unfold kummerSection
  rw [sectionTransfer_map _ f hf]
  congr 1
  funext h
  exact kummerCochain_map K ζ w c f t h

theorem kummer_apply (K : IntermediateField F L) {ζ w : L} (hζ : IsPrimitiveRoot ζ p)
    (hw0 : w ≠ 0) (a : K) (hw : w ^ p = algebraMap K L a) {g : Gal(L/F)}
    (hg : g ∈ K.fixingSubgroup) : g w = ζ ^ (kummerLog p ζ w (g w)).val * w := by
  apply kummerLog_spec hζ hw0
  rw [← map_pow, hw]
  exact (IntermediateField.mem_fixingSubgroup_iff K g).mp hg _ a.2

theorem kummerLog_mul (K : IntermediateField F L) {ζ w : L} (hζ : IsPrimitiveRoot ζ p)
    (hζK : ∀ g ∈ K.fixingSubgroup, g ζ = ζ) (hw0 : w ≠ 0) (a : K)
    (hw : w ^ p = algebraMap K L a) {g h : Gal(L/F)} (hg : g ∈ K.fixingSubgroup)
    (hh : h ∈ K.fixingSubgroup) :
    kummerLog p ζ w ((g * h) w) = kummerLog p ζ w (g w) + kummerLog p ζ w (h w) := by
  have hg' := kummer_apply K hζ hw0 a hw hg
  have hh' := kummer_apply K hζ hw0 a hw hh
  apply kummerLog_eq hζ hw0
  rw [AlgEquiv.mul_apply, pow_val_add hζ]
  generalize kummerLog p ζ w (g w) = eg at hg' ⊢
  generalize kummerLog p ζ w (h w) = eh at hh' ⊢
  rw [hh', map_mul, map_pow, hζK g hg, hg']
  ring

theorem kummerSection_spec [NumberField F] [IsAlgClosure F L] (K : IntermediateField F L)
    [FiniteDimensional F K] [NumberField K] [Finite (Gal(L/F) ⧸ K.fixingSubgroup)]
    (S : Finset (PrimeIdeal F)) (hpS : ∀ r : PrimeIdeal F, (p : 𝓞 F) ∈ r.asIdeal → r ∈ S)
    (q : PrimeIdeal F) (P : Ideal (𝓞 L)) (prime : P.IsPrime) (lies : P.LiesOver q.asIdeal)
    (out : q ∉ S) (hD : MulAction.stabilizer Gal(L/F) P ≤ K.fixingSubgroup)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (hζK : ∀ g ∈ K.fixingSubgroup, g ζ = ζ)
    (a : Kˣ) (ha : ∀ r : PrimeIdeal K, (∀ s ∈ S, r.asIdeal.under (𝓞 F) ≠ s.asIdeal) →
      ord r a = if r.asIdeal = P.under (𝓞 K) then 1 else 0)
    {w : L} (hw0 : w ≠ 0) (hw : w ^ p = algebraMap K L a.val) (c : ZMod p)
    {U : Type} [AddCommGroup U] [DistribMulAction Gal(L/F) U] (hU : ∀ x : U, p • x = 0)
    (t : U) (fixed : ∀ g ∈ K.fixingSubgroup, g • t = t) :
    IsLocallyConstant (kummerSection p K ζ w c t) ∧
      (∀ g h, kummerSection p K ζ w c t (g * h) =
        kummerSection p K ζ w c t g + g • kummerSection p K ζ w c t h) ∧
      (∀ τ ∈ P.inertia Gal(L/F), (∀ x : U, τ • x = x) →
        kummerSection p K ζ w c t τ = (kummerLog p ζ w (τ w) * c).val • t) ∧
      (∀ r : PrimeIdeal F, r ∉ S → r ≠ q → ∀ Q : Ideal (𝓞 L), Q.IsPrime →
        Q.LiesOver r.asIdeal → ∃ b : U, ∀ g ∈ Q.inertia Gal(L/F),
          kummerSection p K ζ w c t g = g • b - b) ∧
      ∀ V : Subgroup Gal(L/F), (∀ u ∈ V, ∀ g : Gal(L/F), g⁻¹ * u * g ∈ K.fixingSubgroup →
        (g⁻¹ * u * g) w = w) → ∃ b : U, ∀ u ∈ V, kummerSection p K ζ w c t u = u • b - b := by
  classical
  let : TopologicalSpace U := ⊥
  have : DiscreteTopology U := ⟨rfl⟩
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  set H := K.fixingSubgroup with hH
  set z := kummerCochain p K ζ w c t with hz
  have ze (g : Gal(L/F)) (h : g ∈ H) : z g = (kummerLog p ζ w (g w) * c).val • t :=
    kummerCochain_of_mem K ζ w c t h
  have hloc : IsLocallyConstant (fun g : Gal(L/F) => (kummerLog p ζ w (g w) * c).val • t) :=
    (apply_locallyConstant (K := F) w).comp fun y => (kummerLog p ζ w y * c).val • t
  have cz : Continuous (fun g : H => z g) := by
    have e : (fun g : H => z g) = fun g : H => (kummerLog p ζ w ((g : Gal(L/F)) w) * c).val • t :=
      funext fun g => ze g g.2
    rw [e]
    exact (hloc.comp_continuous continuous_subtype_val).continuous
  have mul (g) (hg : g ∈ H) (h) (hh : h ∈ H) : z (g * h) = z g + g • z h := by
    rw [ze _ (H.mul_mem hg hh), ze g hg, ze h hh,
      kummerLog_mul K hζ hζK hw0 a hw hg hh, add_mul, val_nsmul_add hU]
    congr 1
    rw [smul_comm g _ t, fixed g hg]
  obtain ⟨cc, mc, atH, rest⟩ := sectionTransfer_spec H z K.fixingSubgroup_isOpen cz mul
  let qK : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
  have hq : P.LiesOver qK.asIdeal := ⟨rfl⟩
  have qp : qK.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.tower_bot P qK.asIdeal _
  have support (r : PrimeIdeal F) (nr : r ∉ S)
      (Q : Ideal (𝓞 L)) (pr : Q.IsPrime) (over : Q.LiesOver r.asIdeal)
      (u : Gal(L/F)) (hu : u ∈ Q.inertia Gal(L/F)) (g : Gal(L/F))
      (mem : g⁻¹ * u * g ∈ H) (nz : z (g⁻¹ * u * g) ≠ 0) :
      r = q ∧ (g⁻¹ • Q).LiesOver qK.asIdeal := by
    let W := g⁻¹ • Q
    have hw' : W.IsPrime := pr.smul _
    have wo : W.LiesOver r.asIdeal := by
      constructor
      ext x
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      have fix : g • algebraMap (𝓞 F) (𝓞 L) x = algebraMap (𝓞 F) (𝓞 L) x :=
        RingOfIntegers.ext (g.commutes x.val)
      rw [fix]
      exact Ideal.mem_of_liesOver Q r.asIdeal x
    let s : PrimeIdeal K := ⟨W.under (𝓞 K), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot r.ne_bot _⟩
    have hs : s.asIdeal.LiesOver r.asIdeal := Ideal.LiesOver.tower_bot W s.asIdeal _
    have ps : ((p : ℕ) : 𝓞 K) ∉ s.asIdeal := by
      intro h
      apply nr
      apply hpS
      rw [Ideal.mem_of_liesOver s.asIdeal r.asIdeal, map_natCast]
      exact h
    have hi : g⁻¹ * u * g ∈ W.inertia Gal(L/F) := by
      unfold W
      rw [Ideal.inertia_smul]
      exact ⟨u, hu, by simp⟩
    have eq : s.asIdeal = P.under (𝓞 K) := by
      by_contra ne
      apply nz
      have o := ha s (B0198.Moment.Local.under_ne_of_liesOver S s r hs nr)
      rw [ite_eq_right ne] at o
      have fz := unramified_radical s W hw' ⟨rfl⟩ ps a (by rw [o]; exact dvd_zero _) w hw
        (K.fixingSubgroupEquiv ⟨_, mem⟩) hi
      have fz' : (g⁻¹ * u * g) w = w := fz
      rw [ze _ mem, fz', kummerLog_self hζ hw0, zero_mul, ZMod.val_zero, zero_nsmul]
    have e : qK.asIdeal = s.asIdeal := eq.symm
    have hqr : qK.asIdeal.LiesOver r.asIdeal := by
      rw [e]
      exact hs
    refine ⟨HeightOneSpectrum.ext (hqr.over.trans qp.over.symm), ?_⟩
    rw [e]
    exact ⟨rfl⟩
  refine ⟨(IsLocallyConstant.iff_continuous _).mpr cc, mc, ?_, ?_, ?_⟩
  · intro τ hτ triv
    let I := P.inertia Gal(L/F)
    have sub : I ≤ H := fun g hg => hD (Ideal.inertia_le_stabilizer P hg)
    have vanish (u) (hu : u ∈ I) (g) (ng : g ∉ H) (mem : g⁻¹ * u * g ∈ H) :
        z (g⁻¹ * u * g) = 0 := by
      by_contra nz
      exact ng (B0198.Moment.Local.mem_fixingSubgroup_of_liesOver K P prime qK hq hD g
        (support q out P prime lies u hu g mem nz).2)
    obtain ⟨b, hb⟩ := atH I sub vanish
    change sectionTransfer H z τ = _
    rw [hb _ hτ, triv b, sub_self, add_zero, ze _ (sub hτ)]
  · intro r nr ne Q pr over
    apply rest
    intro u hu g mem
    by_contra nz
    exact ne (support r nr Q pr over u hu g mem nz).1
  · intro V hV
    apply rest
    intro u hu g mem
    rw [ze _ mem, hV u hu g mem, kummerLog_self hζ hw0, zero_mul, ZMod.val_zero, zero_nsmul]

end Galois

end B0199.Moment.Local
