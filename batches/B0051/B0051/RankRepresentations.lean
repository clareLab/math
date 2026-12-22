module

public import B0051.BinaryModels
public import B0051.Collineations
public import B0051.Uniform
public import B0051.TwoLines
public import B0051.PencilComplement
public import B0051.TriangleComplement

@[expose] public section

namespace B0051
open B0017.Statements B0017.Z4Cube
open Finset

variable {q : ℕ} [Fact q.Prime]

theorem representable_of_certificates (hq : q ≠ 2) (Y : Label → Fin 2 → Fin 6 → ℤ)
    (t : Label → Bool) (P D : Fin 128 → Fin 6 → Fin 6 → ℤ)
    (C : Fin 128 → Label → Fin 2 → Fin 6 → ℤ) (p : Fin 128 → ℕ)
    (cert : ∀ s : Finset Label, s.card ≤ 3 → IsRankCertificate Y t s (P (subsetIndex s))
      (D (subsetIndex s)) (C (subsetIndex s)) (p (subsetIndex s))) :
    IsRepresentable q (fun s => (rankSum t s : ℝ)) := by
  have card (s : Finset Label) : Fintype.card (kernelSet q Y s) = q ^ (6 - rankSum t s) := by
    by_cases small : s.card ≤ 3
    · exact card_of_certificate hq (cert s small)
    obtain ⟨s', sub, three, no⟩ := triangle_inside s (by omega)
    have full : rankSum t s = 6 := by
      unfold rankSum
      rw [fanoRank_large _ (by omega), fanoRank_large _ (by omega)]
    have full' : rankSum t s' = 6 := by
      unfold rankSum
      rw [fanoRank_triangle _ three no, fanoRank_triangle _ three no]
    have one := card_of_certificate hq (cert s' (by omega))
    rw [full', Nat.sub_self, pow_zero] at one
    rw [full, Nat.sub_self, pow_zero]
    apply le_antisymm
    · rw [← one]
      refine Fintype.card_le_of_injective (fun m => ⟨m.val, fun j hj => m.property j ?_⟩)
        (fun a b h => Subtype.ext (Subtype.mk.inj h))
      rw [mem_product] at hj ⊢
      exact ⟨sub hj.1, hj.2⟩
    · exact Fintype.card_pos_iff.mpr ⟨⟨0, fun j _ => by simp⟩⟩
  let U (x : Label) : Submodule (ZMod q) (Fin 6 → ZMod q) :=
    { carrier := {m | ∀ c : Fin 2, ∑ k, m k * (Y x c k : ZMod q) = 0}
      add_mem' := fun {a b} ha hb c => by
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
        rw [ha c, hb c, add_zero]
      zero_mem' := fun c => by simp
      smul_mem' := fun a m hm c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
        rw [hm c, mul_zero] }
  refine ⟨Fin 6 → ZMod q, inferInstance, inferInstance, inferInstance, U, ?_⟩
  funext s
  refine (logIndex_of_card q 6 _ (Fact.out : q.Prime).one_lt _ s ?_ ?_ (rankSum_le t s)).symm
  · rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · rw [← card s, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro m
    rw [mem_meet]
    constructor
    · intro h j hj
      rw [mem_product] at hj
      exact h j.1 hj.1 j.2
    · intro h x hx c
      exact h (x, c) (mem_product.mpr ⟨hx, mem_univ c⟩)

theorem bitsOf_surjective (t : Label → Bool) : ∃ m, bitsOf m = t := by
  let pack (u : Label → Bool) := ∑ i, (u i).toNat * 2 ^ i.val
  have eq : ∀ m : Fin 128, pack (bitsOf m) = m.val := by
    unfold pack
    decide +kernel
  have inj : Function.Injective bitsOf := by
    intro x y he
    exact Fin.ext ((eq x).symm.trans ((congrArg pack he).trans (eq y)))
  have bij : Function.Bijective bitsOf := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [Label]⟩
  exact bij.2 t

theorem rankSum_map (g : Fin 52) (t : Label → Bool) (s : Finset Label) :
    rankSum t (s.map ⟨pointMap g, fun i j h => pointMap_injective g i j h⟩) =
      rankSum (t ∘ lineMap g) s := by
  have lines (a : Label) : (line a).map ⟨pointMap g, fun i j h => pointMap_injective g i j h⟩ =
      line (lineMap g a) := by
    rw [map_eq_image]
    exact image_line g a
  have onto : Function.Surjective (lineMap g) := lineMap_surjective g
  unfold rankSum
  rw [fanoRank_map _ _ onto lines, fanoRank_map _ _ onto lines]
  rfl

theorem orbit_representable (hq : q ≠ 2) (ρ : Fin 8) :
    IsRepresentable 2 (fun s => (rankSum (orbitRepresentative ρ) s : ℝ)) ∨
      IsRepresentable q (fun s => (rankSum (orbitRepresentative ρ) s : ℝ)) := by
  fin_cases ρ
  · exact Or.inr (representable_of_certificates hq _ _ _ _ _ _ Uniform.certificates)
  · exact Or.inr (representable_of_certificates hq _ _ _ _ _ _ TwoLines.certificates)
  · exact Or.inr (representable_of_certificates hq _ _ _ _ _ _ PencilComplement.certificates)
  · exact Or.inr (representable_of_certificates hq _ _ _ _ _ _ TriangleComplement.certificates)
  · exact Or.inl (binary_representable 0)
  · exact Or.inl (binary_representable 1)
  · exact Or.inl (binary_representable 2)
  · exact Or.inl (binary_representable 3)

theorem rankSum_representable (hq : q ≠ 2) (t : Label → Bool)
    (two : 2 ≤ (univ.filter fun a => t a = false).card) :
    IsRepresentable 2 (fun s => (rankSum t s : ℝ)) ∨
      IsRepresentable q (fun s => (rankSum t s : ℝ)) := by
  obtain ⟨m, rfl⟩ := bitsOf_surjective t
  have eq : bitsOf m = orbitRepresentative (representative m) ∘ lineMap (collineation m) :=
    funext (orbit_cover m two)
  let σ : Label ↪ Label :=
    ⟨pointMap (collineation m), fun i j h => pointMap_injective (collineation m) i j h⟩
  have fn : (fun s => (rankSum (bitsOf m) s : ℝ)) =
      fun s => (rankSum (orbitRepresentative (representative m)) (s.map σ) : ℝ) := by
    funext s
    rw [rankSum_map, eq]
  rw [fn]
  exact (orbit_representable hq (representative m)).imp (fun h => linear_pull h σ)
    (fun h => linear_pull h σ)

end B0051
