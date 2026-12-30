module

public import B0193.Algebra.LatticeSpecialization
public import B0193.Algebra.ScalarImages
public import B0193.Algebra.ScalarLifting
public import B0193.Algebra.CokernelRepresentatives

public section

namespace B0193

open Submodule
open scoped MvPowerSeries.WithPiTopology

private theorem invariant_quotient {R M Y ι : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup Y] (r : ι → R) (f : M →+ Y)
    (hf : ∀ i x, f (r i • x) = f x) :
    let N := Ideal.span (Set.range fun i => r i - 1) • (⊤ : Submodule R M)
    ∃ g : (M ⧸ N) →+ Y, ∀ x, g (N.mkQ x) = f x := by
  intro N
  have hk : N.toAddSubgroup ≤ f.ker := by
    intro z hz
    change z ∈ N at hz
    change f z = 0
    refine smul_induction_on hz ?_ ?_
    · intro t ht x hx
      clear hx
      change t ∈ span R (Set.range fun i => r i - 1) at ht
      induction ht using Submodule.span_induction generalizing x with
      | mem t ht =>
        obtain ⟨i, rfl⟩ := ht
        rw [sub_smul, one_smul, map_sub, hf, sub_self]
      | zero => rw [zero_smul, map_zero]
      | add a b _ _ ha hb => rw [add_smul, map_add, ha, hb, add_zero]
      | smul a b _ hb =>
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact hb _
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  exact ⟨QuotientAddGroup.lift N.toAddSubgroup f hk, fun _ => rfl⟩

theorem uniform_lattice_growth : Statements.UniformLatticeGrowth := by
  intro p d hp M _ _ _ _ _ _ _ _ _ ρ hc he S hs hdim
  have H := lattice_specialization p d M ρ hc he S hs hdim
  constructor
  · intro hx
    obtain ⟨v, r, h, hv, hr, hh, hf⟩ := H.mp hx
    refine ⟨v, r, h, hv, hr, hh, hf, ?_⟩
    obtain ⟨_, _, _, _, _, _, hu⟩ := hv
    let R := Series p (d + 2)
    let N := Ideal.span (Set.range fun i => r i - 1) • (⊤ : Submodule R M)
    let : CompactSpace R :=
      inferInstanceAs (CompactSpace ((Fin (d + 2) →₀ ℕ) → PadicInt p))
    obtain ⟨s, _, h₀⟩ := lattice_scalars p (d + 2) M ρ hc he (v 0)
    intro a l
    obtain ⟨b, B, hb⟩ := hu a l
    refine ⟨max l b, B, le_max_left _ _, ?_⟩
    intro m Y _ _ _ _ _ _ f cf fi fm fc hq J hj hn n hne t A
    obtain ⟨g, hg⟩ := invariant_quotient r f (fun i x => by rw [← hr, fi])
    have hz (x : M ⧸ N) : g ((h ^ (p ^ m) - 1) • x) = 0 := by
      obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      rw [← map_smul, hg, sub_smul, one_smul, map_sub,
        ← scalar_action_power ρ (v 1) h hh, fm, sub_self]
    have lift : ∀ u : Series p 1, ∃ w : R, ∀ x, f (w • x) = u • f x := by
      refine scalar_lifting p 1 R M Y f cf fun i => ⟨s - 1, fun x => ?_⟩
      rw [Subsingleton.elim i (0 : Fin 1), sub_smul, one_smul, map_sub, ← h₀,
        fc, add_smul, one_smul, add_sub_cancel_left]
    have lift' (u : Series p 1) : ∃ w : R, ∀ x, g (w • x) = u • g x := by
      obtain ⟨w, hw⟩ := lift u
      refine ⟨w, fun x => ?_⟩
      obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      rw [← map_smul, hg, hg, hw]
    obtain ⟨q, sq⟩ := hq
    obtain ⟨z, hrep⟩ := cokernel_representatives p a M Y f q sq
    have cover (y : Y) : ∃ i x u, y = z i + g x + p • u := by
      obtain ⟨i, x, u, hy⟩ := hrep y
      exact ⟨i, N.mkQ x, u, by rw [hg, ← hy]⟩
    have step := hb m Y g hz lift' ⟨z, cover⟩ J hj hn
    obtain ⟨h₁, h₂, h₃⟩ := step n (by omega)
    let I := Ideal.span {(p : Series p 1)}
    have : Finite (Y ⧸ J n) := hj n (by omega)
    have : Finite (Y ⧸ J (n + 1)) := hj _ (by omega)
    have : Finite (Y ⧸ J (n + 2)) := hj _ (by omega)
    have : Finite (Y ⧸ (I • J n)) := by rwa [← h₁]
    obtain ⟨hfin, hcard⟩ := card_quotient_smul (J n) I
    have : Finite (J n ⧸ (⊥ ⊔ multiples p (Series p 1) (J n))) := by
      rw [bot_sup_eq]
      exact hfin
    have hrank : Nat.card (J n ⧸ (I • (⊤ : Submodule (Series p 1) (J n)))) = p ^ t := by
      have h := card_reduction p (⊥ : Submodule (Series p 1) (J n))
      rw [bot_sup_eq] at h
      exact h
    have hratio : A (n + 1) = p ^ t * A n := by
      unfold A
      rw [h₁, ← hrank]
      exact hcard.symm
    have ht : t ≤ B := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
      (Nat.le_of_mul_le_mul_right (hratio.ge.trans h₂) Nat.card_pos)
    obtain ⟨w, sw⟩ := surjection_of_scalar_image _ _ _ h₁
    exact ⟨h₁, ht, hratio, scalar_quotient_card I _ _ _ h₁
      (step (n + 1) (by omega)).1 w sw, fun k u hk ho hs' => (h₃ k u hk ho hs').1⟩
  · rintro ⟨v, r, h, hv, hr, hh, hf, _⟩
    exact H.mpr ⟨v, r, h, hv, hr, hh, hf⟩

end B0193
