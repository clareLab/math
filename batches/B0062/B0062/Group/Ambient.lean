module

public import B0062.Group.Heis
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0062

open Statements Multiplicative

noncomputable section

abbrev ι₀ : Heis →* U := SemidirectProduct.inl

def sgen : U := SemidirectProduct.inr (ofAdd 1)

def zU (z : Z) : U := ι₀ (zeta (ofAdd z))

abbrev ιV : U →* V := SemidirectProduct.inl

def yhat (i : Fin 4) : V := SemidirectProduct.inr (FreeGroup.of i)

theorem conj_pow_eq {G H : Type*} [Group G] [Group H] (s : G) (ι : H →* G) (f : MulAut H)
    (h : ∀ x, s * ι x * s⁻¹ = ι (f x)) (k : ℕ) (x : H) :
    s ^ k * ι x * (s ^ k)⁻¹ = ι ((f ^ k) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_inv_rev, pow_succ', MulAut.mul_apply, ← h, ← ih]
    simp only [mul_assoc]

theorem sgen_conj (x : Heis) : sgen * ι₀ x * sgen⁻¹ = ι₀ (dilation x) := by
  have h :=
    (SemidirectProduct.inl_aut (φ := zpowersHom (MulAut Heis) dilation) (ofAdd (1 : ℤ)) x).symm
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, map_inv] at h
  exact h

theorem sgen_inv_conj (x : Heis) : sgen⁻¹ * ι₀ x * sgen⁻¹⁻¹ = ι₀ (dilation⁻¹ x) := by
  have h := sgen_conj (dilation⁻¹ x)
  rw [MulAut.inv_apply, MulEquiv.apply_symm_apply] at h
  rw [MulAut.inv_apply, ← h]
  group

theorem sgen_pow_conj (k : ℕ) (x : Heis) :
    sgen ^ k * ι₀ x * (sgen ^ k)⁻¹ = ι₀ ((dilation ^ k) x) :=
  conj_pow_eq sgen ι₀ dilation sgen_conj k x

theorem sgen_inv_pow_conj (k : ℕ) (x : Heis) :
    sgen⁻¹ ^ k * ι₀ x * (sgen⁻¹ ^ k)⁻¹ = ι₀ ((dilation⁻¹ ^ k) x) :=
  conj_pow_eq sgen⁻¹ ι₀ dilation⁻¹ sgen_inv_conj k x

theorem inr_conj_zU (g : Multiplicative ℤ) (z : Z) :
    (SemidirectProduct.inr g : U) * zU z * (SemidirectProduct.inr g)⁻¹ = zU z := by
  have h := (SemidirectProduct.inl_aut (φ := zpowersHom (MulAut Heis) dilation) g
    (zeta (ofAdd z))).symm
  rw [zpowersHom_apply, dilation_zpow_zeta, map_inv] at h
  exact h

theorem zU_central (z : Z) (u : U) : Commute (zU z) u := by
  rw [← SemidirectProduct.inl_left_mul_inr_right u]
  refine Commute.mul_right ((zeta_comm _ _).map ι₀) ?_
  have h := inr_conj_zU u.right z
  rw [mul_inv_eq_iff_eq_mul] at h
  exact h.symm

theorem zU_add (z z' : Z) : zU (z + z') = zU z * zU z' := by
  simp only [zU, ofAdd_add, map_mul]

theorem zU_zero : zU 0 = 1 := by
  simp only [zU, ofAdd_zero, map_one]

theorem zU_injective : Function.Injective zU := fun _ _ h =>
  ofAdd.injective (zeta_injective (SemidirectProduct.inl_injective h))

theorem actU_ι₀ (i : Fin 4) (x : Heis) : actU i (ι₀ x) = ι₀ (act i x) := rfl

theorem actU_zU (i : Fin 4) (z : Z) : actU i (zU z) = zU (zmap (mA i) (mA_e₀ i) z) := by
  rw [zU, zU, actU_ι₀, act_zeta]

theorem yhat_conj (i : Fin 4) (u : U) : yhat i * ιV u * (yhat i)⁻¹ = ιV (actU i u) := by
  have h := (SemidirectProduct.inl_aut (φ := FreeGroup.lift actU) (FreeGroup.of i) u).symm
  rw [FreeGroup.lift_apply_of, map_inv] at h
  exact h

end

end B0062
