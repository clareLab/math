module

public import B0040.Statements.Lin
public import B0040.CubeSystem.Injective

@[expose] public section

namespace B0040

open scoped commutatorElement

def tauF (z : ℤ × ℤ) : ℤ × ℤ :=
  (3 * (z.1 / 2) + (2 * z.2 + z.1 % 2) % 3, (2 * z.2 + z.1 % 2) / 3)

def tauI (z : ℤ × ℤ) : ℤ × ℤ :=
  (2 * (z.1 / 3) + (3 * z.2 + z.1 % 3) % 2, (3 * z.2 + z.1 % 3) / 2)

def tauE : Equiv.Perm (ℤ × ℤ) where
  toFun := tauF
  invFun := tauI
  left_inv z := by
    obtain ⟨x, y⟩ := z
    simp only [tauF, tauI, Prod.mk.injEq]
    omega
  right_inv z := by
    obtain ⟨x, y⟩ := z
    simp only [tauF, tauI, Prod.mk.injEq]
    omega

def alphaE : Equiv.Perm (ℤ × ℤ) where
  toFun z := (z.1 + 1, z.2)
  invFun z := (z.1 - 1, z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem tau_alpha : tauE * (alphaE * alphaE) = alphaE * alphaE * alphaE * tauE := by
  ext z <;> obtain ⟨x, y⟩ := z <;>
    simp only [Equiv.Perm.mul_apply, tauE, alphaE, Equiv.coe_fn_mk, tauF] <;> omega

def bsGen : Fin 2 → Equiv.Perm (ℤ × ℤ) := ![alphaE, tauE]

theorem presented_lift {α F : Type*} [Group F] {rels : Set (FreeGroup α)}
    (ψ : PresentedGroup rels →* F) (x : FreeGroup α) :
    ψ (PresentedGroup.mk rels x) = FreeGroup.lift (fun a => ψ (PresentedGroup.of a)) x := by
  have e : ψ.comp (PresentedGroup.mk rels) = FreeGroup.lift (fun a => ψ (PresentedGroup.of a)) :=
    FreeGroup.ext_hom _ _ fun a => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      rfl
  exact DFunLike.congr_fun e x

def bsRel : Word 2 :=
  [(1, true), (0, true), (0, true), (1, false), (0, false), (0, false), (0, false)]

theorem bs_rels : ∀ r ∈ bs.relSet, FreeGroup.lift bsGen r = 1 := by
  rintro _ ⟨u, hu, rfl⟩
  obtain rfl : u = bsRel := List.mem_singleton.mp hu
  have h := tau_alpha
  change tauE * (alphaE * (alphaE * (tauE⁻¹ * (alphaE⁻¹ * (alphaE⁻¹ * (alphaE⁻¹ * 1)))))) = 1
  calc tauE * (alphaE * (alphaE * (tauE⁻¹ * (alphaE⁻¹ * (alphaE⁻¹ * (alphaE⁻¹ * 1))))))
      = tauE * (alphaE * alphaE) * tauE⁻¹ * (alphaE * alphaE * alphaE)⁻¹ := by group
    _ = 1 := by rw [h]; group

noncomputable def bsAct : bs.Grp →* Equiv.Perm (ℤ × ℤ) := PresentedGroup.toGroup bs_rels

theorem bs_word_ne_one : bs.word bsWord ≠ 1 := by
  intro h
  have h1 : bsAct (bs.word bsWord) = 1 := by rw [h, map_one]
  simp only [bsAct, FinPres.word] at h1
  have h2 := congrArg (fun σ : Equiv.Perm (ℤ × ℤ) => σ (0, 0)) h1
  revert h2
  decide

theorem bs_word_eq_one_of_relator {F : Type*} [Group F] [Finite F] (A T : F)
    (hrel : T * (A * (A * (T⁻¹ * (A⁻¹ * (A⁻¹ * (A⁻¹ * 1)))))) = 1) :
    T * (A * (T⁻¹ * (A * (T * (A⁻¹ * (T⁻¹ * (A⁻¹ * 1))))))) = 1 := by
  rw [mul_one] at hrel
  rw [mul_one]
  have hconj0 : T * (A * A) * T⁻¹ = A * (A * A) := by
    calc T * (A * A) * T⁻¹ = (T * (A * (A * (T⁻¹ * (A⁻¹ * (A⁻¹ * A⁻¹)))))) * (A * (A * A)) := by
          group
      _ = A * (A * A) := by rw [hrel, one_mul]
  have hconj : T * A ^ 2 * T⁻¹ = A ^ 3 := by
    rw [sq, pow_three]
    exact hconj0
  have ho : 0 < orderOf A := orderOf_pos A
  have h23 : orderOf (A ^ 2) = orderOf (A ^ 3) := by
    rw [← hconj]
    have := orderOf_injective (MulAut.conj T).toMonoidHom (MulAut.conj T).injective (A ^ 2)
    rw [← this]
    rfl
  rw [orderOf_pow' A two_ne_zero, orderOf_pow' A three_ne_zero] at h23
  have hodd : ¬ 2 ∣ orderOf A := by
    intro h2
    have hg2 : (orderOf A).gcd 2 = 2 := Nat.gcd_eq_right h2
    rw [hg2] at h23
    rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right (orderOf A) 3) with h | h
    · rw [h, Nat.div_one] at h23
      omega
    · have h3 : 3 ∣ orderOf A := h ▸ Nat.gcd_dvd_left _ _
      rw [h] at h23
      obtain ⟨a, ha⟩ := h2
      obtain ⟨b, hb⟩ := h3
      omega
  obtain ⟨k, hk⟩ : ∃ k, orderOf A = 2 * k + 1 := ⟨orderOf A / 2, by omega⟩
  have hA2 : A ^ (2 * (k + 1)) = A := by
    rw [show 2 * (k + 1) = orderOf A + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  have hc : Commute (T * A * T⁻¹) A := by
    have e : T * A * T⁻¹ = (A ^ 3) ^ (k + 1) := by
      rw [← hconj, conj_pow, ← pow_mul, hA2]
    rw [e]
    exact ((Commute.refl A).pow_left 3).pow_left _
  calc T * (A * (T⁻¹ * (A * (T * (A⁻¹ * (T⁻¹ * A⁻¹))))))
      = (T * A * T⁻¹) * A * (T * A * T⁻¹)⁻¹ * A⁻¹ := by group
    _ = 1 := by rw [hc.eq]; group

theorem bs_finite (F : Type*) [Group F] [Finite F] (ψ : bs.Grp →* F) :
    ψ (bs.word bsWord) = 1 := by
  have hrel := congrArg ψ (PresentedGroup.one_of_mem (rels := bs.relSet)
    ⟨bsRel, List.mem_singleton_self _, rfl⟩)
  rw [map_one, presented_lift] at hrel
  show ψ (PresentedGroup.mk _ (FreeGroup.mk bsWord)) = 1
  rw [presented_lift]
  exact bs_word_eq_one_of_relator (ψ (PresentedGroup.of (0 : Fin 2)))
    (ψ (PresentedGroup.of (1 : Fin 2))) hrel

theorem bs_not_survives : ¬ NontrivialInFiniteQuotient (bs.word bsWord) := by
  rintro ⟨F, _, _, φ, hφ⟩
  exact hφ (bs_finite F φ)

end B0040
