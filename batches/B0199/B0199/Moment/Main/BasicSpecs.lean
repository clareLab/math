module

public import B0199.Moment.Main.TameGenerator
public import B0199.Moment.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField WithZero
  IsDedekindDomain.HeightOneSpectrum

variable (D : Datum)

theorem uniformiserAt_spec (q : PrimeIdeal D.F) : ord q (uniformiserAt D q) = 1 := by
  obtain ⟨π, hπ⟩ := q.valuation_exists_uniformizer D.F
  have nπ : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact exp_ne_zero hπ.symm
  refine Classical.epsilon_spec (p := fun π : D.Fˣ => ord q π = 1) ⟨Units.mk0 π nπ, ?_⟩
  have e := ord_valuation q (Units.mk0 π nπ)
  change q.valuation D.F π = _ at e
  rwa [hπ, exp_inj, neg_inj, eq_comm] at e

def zetaRoot : rootsOfUnity D.p D.L :=
  ⟨zetaL D, (mem_rootsOfUnity _ _).mpr (zetaL_spec D).pow_eq_one⟩

theorem zetaRoot_pow_p : zetaRoot D ^ D.p = 1 :=
  Subtype.ext (by simpa [zetaRoot] using (zetaL_spec D).pow_eq_one)

def zetaPowHom : ZMod D.p →+ Additive (rootsOfUnity D.p D.L) :=
  AddMonoidHom.mk' (fun i => Additive.ofMul (zetaRoot D ^ i.val)) fun i j => by
    change Additive.ofMul (zetaRoot D ^ (i + j).val) =
      Additive.ofMul (zetaRoot D ^ i.val * zetaRoot D ^ j.val)
    congr 1
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) D.p, pow_add, pow_mul, zetaRoot_pow_p,
      one_pow, mul_one]

theorem zetaPowHom_bijective : Function.Bijective (zetaPowHom D) := by
  have hζ : IsPrimitiveRoot (zetaRoot D) D.p :=
    (IsPrimitiveRoot.coe_submonoidClass_iff).mp (zetaL_spec D)
  constructor
  · intro i j h
    have h' : zetaRoot D ^ i.val = zetaRoot D ^ j.val := congrArg Additive.toMul h
    exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h')
  · intro a
    have hζL : IsPrimitiveRoot (zetaL D : D.L) D.p :=
      IsPrimitiveRoot.coe_units_iff.mpr (zetaL_spec D)
    have ha : (((Additive.toMul a : rootsOfUnity D.p D.L) : D.Lˣ) : D.L) ^ D.p = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp (Additive.toMul a).2,
        Units.val_one]
    obtain ⟨i, hi, e⟩ := hζL.eq_pow_of_pow_eq_one ha
    refine ⟨(i : ZMod D.p), ?_⟩
    change Additive.ofMul (zetaRoot D ^ (i : ZMod D.p).val) = a
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    apply Additive.toMul.injective
    exact Subtype.ext (Units.ext (by simpa [zetaRoot] using e))

theorem muLog_spec (a : Additive (rootsOfUnity D.p D.L)) :
    zetaL D ^ (muLog D a).val = ((Additive.toMul a : rootsOfUnity D.p D.L) : D.Lˣ) := by
  let f := (AddEquiv.ofBijective (zetaPowHom D) (zetaPowHom_bijective D)).symm.toAddMonoidHom
  have hf : ∀ b, zetaL D ^ (f b).val = ((Additive.toMul b : rootsOfUnity D.p D.L) : D.Lˣ) := by
    intro b
    have e := (AddEquiv.ofBijective (zetaPowHom D) (zetaPowHom_bijective D)).apply_symm_apply b
    have e' : zetaRoot D ^ (f b).val = Additive.toMul b := congrArg Additive.toMul e
    exact congrArg Subtype.val e'
  exact Classical.epsilon_spec (p := fun f : Additive (rootsOfUnity D.p D.L) →+ ZMod D.p =>
    ∀ a, zetaL D ^ (f a).val = ((Additive.toMul a : rootsOfUnity D.p D.L) : D.Lˣ)) ⟨f, hf⟩ a

theorem isPrimitiveRoot_of_pow {x : D.Lˣ} {m : ℕ} (hm : 1 ≤ m)
    (h : IsPrimitiveRoot (x ^ D.p) (D.p ^ m)) : IsPrimitiveRoot x (D.p ^ (m + 1)) := by
  have hp : D.p.Prime := Fact.out
  rw [IsPrimitiveRoot.iff_orderOf]
  have hdvd : orderOf x ∣ D.p ^ (m + 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ', pow_mul, h.pow_eq_one]
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  rcases Nat.lt_or_ge i (m + 1) with hlt | hge
  · exfalso
    have hx : x ^ (D.p ^ m) = 1 := by
      have : orderOf x ∣ D.p ^ m := e ▸ pow_dvd_pow D.p (Nat.lt_succ_iff.mp hlt)
      exact orderOf_dvd_iff_pow_eq_one.mp this
    have hk : (x ^ D.p) ^ (D.p ^ (m - 1)) = 1 := by
      rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hm, hx]
    have hlt' := h.pow_eq_one_iff_dvd (D.p ^ (m - 1)) |>.mp hk
    have := Nat.le_of_dvd (pow_pos hp.pos _) hlt'
    have h2 : D.p ^ (m - 1) < D.p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  · rw [e, le_antisymm hi hge]

def rootSequence : ℕ → D.Lˣ
  | 0 => 1
  | 1 => zetaL D
  | k + 2 => Classical.epsilon fun y : D.Lˣ => y ^ D.p = rootSequence (k + 1)

theorem rootSequence_succ_pow (k : ℕ) : rootSequence D (k + 1) ^ D.p = rootSequence D k := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hp : D.p.Prime := Fact.out
  match k with
  | 0 => simpa [rootSequence] using (zetaL_spec D).pow_eq_one
  | k + 1 =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((rootSequence D (k + 1) : D.Lˣ) : D.L)
      hp.pos
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hy
      exact (rootSequence D (k + 1)).ne_zero hy.symm
    exact Classical.epsilon_spec (p := fun y : D.Lˣ => y ^ D.p = rootSequence D (k + 1))
      ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩

theorem rootSequence_primitive (k : ℕ) : IsPrimitiveRoot (rootSequence D k) (D.p ^ k) := by
  induction k with
  | zero => simp [rootSequence]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [rootSequence] using zetaL_spec D
    · exact isPrimitiveRoot_of_pow D hk (by rw [rootSequence_succ_pow]; exact ih)

theorem rootSystemP_spec : rootSystemP D 1 = zetaL D ∧
    ∀ k, IsPrimitiveRoot (rootSystemP D k) (D.p ^ k) ∧
      rootSystemP D (k + 1) ^ D.p = rootSystemP D k :=
  Classical.epsilon_spec (p := fun ζ : ℕ → D.Lˣ => ζ 1 = zetaL D ∧
    ∀ k, IsPrimitiveRoot (ζ k) (D.p ^ k) ∧ ζ (k + 1) ^ D.p = ζ k)
    ⟨rootSequence D, rfl, fun k => ⟨rootSequence_primitive D k, rootSequence_succ_pow D k⟩⟩

end B0199.Moment
