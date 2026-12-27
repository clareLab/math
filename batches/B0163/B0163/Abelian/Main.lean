module

public import B0163.Abelian.Core
public import B0163.Abelian.Normalisation
public import B0163.Statements.Main
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace B0163

open Matrix

universe u v

theorem exists_hom_near_on_finset_of_equiv {k : Type*} [Field k] {d : ℕ} {Γ Γ' : Type*}
    [AddCommGroup Γ] [AddCommGroup Γ'] [DecidableEq Γ'] (ψ : Γ ≃+ Γ') (C : ℕ)
    (hcore : ∀ (H : ℕ) (g : Γ' → GL (Fin d) k), g 0 = 1 →
      (∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H) →
      ∀ S : Finset Γ', ∃ ρ : Multiplicative Γ' →* GL (Fin d) k,
        ∀ x ∈ S, ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤ C * H)
    (H : ℕ) (g : Γ → GL (Fin d) k) (hg0 : g 0 = 1)
    (hg : ∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H)
    (S : Finset Γ) : ∃ ρ : Multiplicative Γ →* GL (Fin d) k,
      ∀ x ∈ S, ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤ C * H := by
  obtain ⟨ρ', hρ'⟩ := hcore H (fun u => g (ψ.symm u)) (by rw [map_zero, hg0])
    (fun x y => by rw [map_add]; exact hg _ _) (S.image ψ)
  refine ⟨ρ'.comp (AddMonoidHom.toMultiplicative ψ.toAddMonoidHom), fun x hx => ?_⟩
  have := hρ' (ψ x) (Finset.mem_image_of_mem _ hx)
  rw [AddEquiv.symm_apply_apply] at this
  exact this

theorem card_dvd_card_torsion {Γ F : Type*} [AddCommGroup Γ] [AddCommGroup F] [Finite F]
    {T : Type*} [AddCommGroup T] (ψ : Γ ≃+ T × F) :
    Nat.card F ∣ Nat.card (AddCommGroup.torsion Γ) := by
  let j : F →+ AddCommGroup.torsion Γ :=
    { toFun := fun x => ⟨ψ.symm (0, x),
        (ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inr T F)).isOfFinAddOrder
          (isOfFinAddOrder_of_finite x)⟩
      map_zero' := by
        ext
        simp
      map_add' := fun x y => by
        ext
        simp only [AddSubgroup.coe_add]
        rw [← map_add, Prod.mk_add_mk, add_zero] }
  have hj : Function.Injective j := fun x y h => by
    have := ψ.symm.injective (congrArg Subtype.val h)
    exact (Prod.ext_iff.1 this).2
  rw [Nat.card_congr (AddMonoidHom.ofInjective hj).toEquiv]
  exact AddSubgroup.card_addSubgroup_dvd_card _

theorem fg_abelian_exists_hom_rank_sub_le (k : Type*) [Field k] [IsAlgClosed k] (Γ : Type*)
    [AddCommGroup Γ] [AddGroup.FG Γ] (hT : (Nat.card (AddCommGroup.torsion Γ) : k) ≠ 0)
    (d r : ℕ) (f : Γ → GL (Fin d) k)
    (hf : ∀ x y, ((f (x + y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) :
    ∃ ρ : Multiplicative Γ →* GL (Fin d) k,
      ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤ 49538 * r := by
  classical
  obtain ⟨n, ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := Γ)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_injective (fun x : DirectSum ι fun i => ZMod (p i ^ e i) =>
      (x : ∀ i, ZMod (p i ^ e i))) DFunLike.coe_injective
  let : Fintype (DirectSum ι fun i => ZMod (p i ^ e i)) := Fintype.ofFinite _
  let ψ : Γ ≃+ (Fin n → ℤ) × DirectSum ι fun i => ZMod (p i ^ e i) :=
    φ.trans (AddEquiv.prodCongr (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv
      (AddEquiv.refl _))
  have hF : (Fintype.card (DirectSum ι fun i => ZMod (p i ^ e i)) : k) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := card_dvd_card_torsion ψ
    apply hT
    rw [ht, Nat.cast_mul, Nat.card_eq_fintype_card, h0, zero_mul]
  have hcore := exists_hom_near_on_finset_of_equiv (d := d) ψ 24769
    (fun H g hg0 hg S => exists_hom_near_on_finset hF g hg0 H hg S)
  obtain ⟨ρ, hρ⟩ := exists_hom_of_normalised 24769 (by norm_num) hcore r f hf
  exact ⟨ρ, fun x => (hρ x).trans (by omega)⟩

end B0163
