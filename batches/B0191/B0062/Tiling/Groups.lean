module

public import B0062.Tiling.Base
public import B0062.Group.Ambient
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace B0062

open Statements Multiplicative

noncomputable section

abbrev QD : Type := Multiplicative (D ⧸ AddSubgroup.zmultiples (1 : D))

noncomputable instance : DecidableEq (D ⧸ AddSubgroup.zmultiples (1 : D)) := Classical.decEq _

theorem half_pow_eq (k K : ℕ) (h : k ≤ K) : half ^ k = (2 : D) ^ (K - k) * half ^ K := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_left_comm, ← mul_pow, two_mul_half, one_pow, mul_one]

theorem exists_mem_zpowers (x : QD) : ∃ k : ℕ, ∀ K, k ≤ K →
    x ∈ Subgroup.zpowers (ofAdd ((half ^ K : D) : D ⧸ AddSubgroup.zmultiples (1 : D))) := by
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (toAdd x)
  obtain ⟨k, m, rfl⟩ := exists_eq_intCast_mul_half_pow d
  refine ⟨k, fun K hK => Subgroup.mem_zpowers_iff.mpr ⟨m * 2 ^ (K - k), ?_⟩⟩
  apply toAdd.injective
  rw [toAdd_zpow, toAdd_ofAdd, ← hd, ← QuotientAddGroup.mk_zsmul, half_pow_eq k K hK]
  refine congrArg _ ?_
  rw [zsmul_eq_mul]
  push_cast
  ring

theorem locallyFinite_dyadicModInt (E : Finset QD) :
    ∃ H : Subgroup QD, (E : Set QD) ⊆ (H : Set QD) ∧ Finite H := by
  choose k hk using exists_mem_zpowers
  refine ⟨Subgroup.zpowers (ofAdd ((half ^ (E.sup k) : D) :
    D ⧸ AddSubgroup.zmultiples (1 : D))), fun x hx => hk x _ (Finset.le_sup hx), ?_⟩
  rw [finite_zpowers, isOfFinOrder_iff_pow_eq_one]
  refine ⟨2 ^ E.sup k, by positivity, ?_⟩
  apply toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, toAdd_one, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, two_mul_half, one_pow]
  exact AddSubgroup.mem_zmultiples 1

def intToD : Multiplicative ℤ →* Multiplicative D where
  toFun n := ofAdd ((toAdd n : ℤ) : D)
  map_one' := by simp
  map_mul' _ _ := by simp

def dToQD : Multiplicative D →* QD where
  toFun d := ofAdd ((toAdd d : D) : D ⧸ AddSubgroup.zmultiples (1 : D))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem hasFolnerTilings_D : HasFolnerTilings (Multiplicative D) := by
  refine hasFolnerTilings_of_extension intToD dToQD ?_ ?_ ?_ hasFolnerTilings_int
    (hasFolnerTilings_of_locallyFinite locallyFinite_dyadicModInt)
  · intro a b h
    have h1 : (((toAdd a : ℤ) : D) : ℚ) = (((toAdd b : ℤ) : D) : ℚ) :=
      congrArg (fun x : Multiplicative D => ((toAdd x : D) : ℚ)) h
    rw [Subring.coe_intCast, Subring.coe_intCast] at h1
    exact toAdd.injective (Int.cast_injective h1)
  · intro q
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (toAdd q)
    exact ⟨ofAdd d, toAdd.injective hd⟩
  · intro x
    constructor
    · intro h
      have h1 : ((toAdd x : D) : D ⧸ AddSubgroup.zmultiples (1 : D)) = 0 := congrArg toAdd h
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h1
      obtain ⟨n, hn⟩ := h1
      refine ⟨ofAdd n, toAdd.injective ?_⟩
      show ((n : ℤ) : D) = toAdd x
      rw [← hn, zsmul_one]
    · rintro ⟨n, rfl⟩
      apply toAdd.injective
      show (((toAdd n : ℤ) : D) : D ⧸ AddSubgroup.zmultiples (1 : D)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨toAdd n, zsmul_one _⟩

def splitD3 :
    Multiplicative (Fin 3 → D) ≃* Multiplicative D × (Multiplicative D × Multiplicative D) where
  toFun v := (ofAdd (toAdd v 0), ofAdd (toAdd v 1), ofAdd (toAdd v 2))
  invFun p := ofAdd ![toAdd p.1, toAdd p.2.1, toAdd p.2.2]
  left_inv v := by
    apply toAdd.injective
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem hasFolnerTilings_D3 : HasFolnerTilings (Multiplicative (Fin 3 → D)) :=
  HasFolnerTilings.of_mulEquiv splitD3.symm
    (hasFolnerTilings_prod hasFolnerTilings_D (hasFolnerTilings_prod hasFolnerTilings_D
      hasFolnerTilings_D))

def lineHom : D →+ Z :=
  AddMonoidHom.mk' (fun d => ((Pi.single 0 d : Fin 3 → D) : Z)) fun a b => by
    show ((Pi.single 0 (a + b) : Fin 3 → D) : Z) =
      ((Pi.single 0 a : Fin 3 → D) : Z) + ((Pi.single 0 b : Fin 3 → D) : Z)
    rw [← QuotientAddGroup.mk_add, Pi.single_add]

theorem lineHom_le : AddSubgroup.zmultiples (1 : D) ≤ lineHom.ker := by
  rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
  show ((Pi.single 0 1 : Fin 3 → D) : Z) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples e₀

def zIncl : QD →* Multiplicative Z :=
  AddMonoidHom.toMultiplicative (QuotientAddGroup.lift _ lineHom lineHom_le)

def coordHom (i : Fin 3) (hi : i ≠ 0) : Z →+ D :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk' (fun w : Fin 3 → D => w i) fun _ _ => rfl) (by
    rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker]
    show e₀ i = 0
    rw [e₀, Pi.single_eq_of_ne hi])

def zProj : Multiplicative Z →* Multiplicative D × Multiplicative D :=
  (AddMonoidHom.toMultiplicative (coordHom 1 (by decide))).prod
    (AddMonoidHom.toMultiplicative (coordHom 2 (by decide)))

theorem zIncl_mk (d : D) :
    zIncl (ofAdd (d : D ⧸ AddSubgroup.zmultiples (1 : D))) =
      ofAdd ((Pi.single 0 d : Fin 3 → D) : Z) :=
  rfl

theorem zProj_mk (w : Fin 3 → D) : zProj (ofAdd (w : Z)) = (ofAdd (w 1), ofAdd (w 2)) :=
  rfl

theorem hasFolnerTilings_Z : HasFolnerTilings (Multiplicative Z) := by
  refine hasFolnerTilings_of_extension zIncl zProj ?_ ?_ ?_
    (hasFolnerTilings_of_locallyFinite locallyFinite_dyadicModInt)
    (hasFolnerTilings_prod hasFolnerTilings_D hasFolnerTilings_D)
  · rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (toAdd a)
    have ha' : a = ofAdd (d : D ⧸ AddSubgroup.zmultiples (1 : D)) := by
      rw [hd, ofAdd_toAdd]
    rw [ha', zIncl_mk] at ha
    have h1 : ((Pi.single 0 d : Fin 3 → D) : Z) = 0 := congrArg toAdd ha
    rw [mk_eq_zero_iff] at h1
    obtain ⟨-, -, n, hn⟩ := h1
    rw [Pi.single_eq_same] at hn
    rw [ha']
    apply toAdd.injective
    show (d : D ⧸ AddSubgroup.zmultiples (1 : D)) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨n, ?_⟩
    rw [zsmul_one]
    exact Subtype.ext (by rw [Subring.coe_intCast, hn])
  · rintro ⟨p, q⟩
    refine ⟨ofAdd ((Pi.single 1 (toAdd p) + Pi.single 2 (toAdd q) : Fin 3 → D) : Z), ?_⟩
    rw [zProj_mk]
    simp
  · intro z
    constructor
    · intro h
      obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (toAdd z)
      have hz : z = ofAdd (w : Z) := by rw [hw, ofAdd_toAdd]
      rw [hz, zProj_mk] at h
      have h1 : w 1 = 0 :=
        congrArg (fun p : Multiplicative D × Multiplicative D => toAdd p.1) h
      have h2 : w 2 = 0 :=
        congrArg (fun p : Multiplicative D × Multiplicative D => toAdd p.2) h
      have hw' : (Pi.single 0 (w 0) : Fin 3 → D) = w := by
        funext i
        fin_cases i
        · simp
        · simp [h1]
        · simp [h2]
      exact ⟨ofAdd ((w 0 : D) : D ⧸ AddSubgroup.zmultiples (1 : D)), by rw [zIncl_mk, hw', hz]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (toAdd a)
      have ha' : a = ofAdd (d : D ⧸ AddSubgroup.zmultiples (1 : D)) := by
        rw [hd, ofAdd_toAdd]
      rw [ha', zIncl_mk, zProj_mk]
      simp

def heisProj : Heis →* Multiplicative (Fin 3 → D) × Multiplicative D where
  toFun x := (ofAdd x.v, ofAdd x.t)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem hasFolnerTilings_Heis : HasFolnerTilings Heis := by
  refine hasFolnerTilings_of_extension zeta heisProj zeta_injective ?_ ?_ hasFolnerTilings_Z
    (hasFolnerTilings_prod hasFolnerTilings_D3 hasFolnerTilings_D)
  · rintro ⟨p, q⟩
    exact ⟨⟨toAdd p, toAdd q, 0⟩, rfl⟩
  · intro x
    constructor
    · intro h
      have h1 : x.v = 0 :=
        congrArg (fun p : Multiplicative (Fin 3 → D) × Multiplicative D => toAdd p.1) h
      have h2 : x.t = 0 :=
        congrArg (fun p : Multiplicative (Fin 3 → D) × Multiplicative D => toAdd p.2) h
      exact ⟨ofAdd x.z, Heis.ext h1.symm h2.symm rfl⟩
    · rintro ⟨z, rfl⟩
      rfl

theorem hasFolnerTilings_U : HasFolnerTilings U := by
  refine hasFolnerTilings_of_extension SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.inl_injective SemidirectProduct.rightHom_surjective ?_ hasFolnerTilings_Heis
    hasFolnerTilings_int
  intro g
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]

end

end B0062
