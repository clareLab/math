module

public import B0194.Rank.CyclicGraph
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E D : Type*} [Group G] [DivisionRing E] [DivisionRing D]
  (φ : MonoidAlgebra E G →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)

theorem exists_cyclic_separation (S : Finset ℤ) :
    ∃ (C : Type) (_ : Group C) (_ : Fintype C) (b : Multiplicative ℤ →* C),
      Set.InjOn (fun z : ℤ => b (Multiplicative.ofAdd z)) S := by
  let m := (S ×ˢ S).sup fun p => (p.2 - p.1).natAbs
  let b := (Int.castRingHom (ZMod (m + 1))).toAddMonoidHom.toMultiplicative
  refine ⟨_, inferInstance, inferInstance, b, ?_⟩
  intro x hx y hy he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (m + 1)).mp he
  have hl : (y - x).natAbs ≤ m :=
    Finset.le_sup (f := fun p : ℤ × ℤ => (p.2 - p.1).natAbs)
      (show (x, y) ∈ S ×ˢ S from Finset.mem_product.mpr ⟨hx, hy⟩)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by omega))).symm

theorem CyclicInvariant.independent {r : SylvesterRank (MonoidAlgebra E G)}
    (hr : ∀ i j (X : Mat (MonoidAlgebra E G) i j), r.rank X = rowRank (X.map φ))
    (h : CyclicInvariant r χ) (t : H) (ht : χ t = Multiplicative.ofAdd 1)
    (S : Finset ℤ) (c : ℤ → D) (hc : ∀ z ∈ S, c z ∈ kernelDivisionRing φ χ)
    (he : ∑ z ∈ S, c z * characterPower φ t z = 0) : ∀ z ∈ S, c z = 0 := by
  obtain ⟨C, _, _, b, hb⟩ := exists_cyclic_separation S
  let F := fun z : ℤ => cyclicRepresentation φ χ b (single (t ^ z) 1)
  let Y := fun z : ℤ => Matrix.scalar C (c z) * F z
  have hm : (0, ∑ z ∈ S, Y z) ∈ cyclicGraph φ χ b := by
    have hh : (∑ z ∈ S, (c z * characterPower φ t z, Y z)) ∈ cyclicGraph φ χ b := by
      refine (cyclicGraph φ χ b).sum_mem fun z hz => ?_
      exact (cyclicGraph φ χ b).mul_mem (scalar_mem_cyclicGraph φ χ b (hc z hz))
        (mem_cyclicGraph φ χ b (t ^ z) 1)
    rw [← he]
    convert hh using 1
    let p := fun z => (c z * characterPower φ t z, Y z)
    exact Prod.ext (map_sum (RingHom.fst D (Matrix C C D)) p S).symm
      (map_sum (RingHom.snd D (Matrix C C D)) p S).symm
  have hz := h.eq_zero_of_mem_cyclicGraph φ χ b hr hm
  intro z hzs
  let i := b (Multiplicative.ofAdd z)
  have hh : (∑ x ∈ S, Y x i 1) = 0 := by
    simpa only [Matrix.sum_apply, Matrix.zero_apply] using congrArg (fun M => M i 1) hz
  have hy (x : ℤ) : Y x i 1 =
      if b (Multiplicative.ofAdd x) = i then c x * characterPower φ t x else 0 := by
    change (Matrix.diagonal (fun _ : C => c x) * F x) i 1 = _
    rw [Matrix.diagonal_mul]
    unfold F
    rw [cyclicRepresentation_single, characterPower_degree χ t ht, mul_one, mul_ite, mul_zero]
    rfl
  rw [Finset.sum_eq_single_of_mem z hzs (fun x hx hne => by
    rw [hy, ite_eq_right (fun h' => hne (hb hx hzs h'))]), hy, ite_eq_left rfl] at hh
  refine (mul_eq_zero.mp hh).resolve_right ?_
  have hu : characterPower φ t z * φ (single ((t.val ^ z)⁻¹) 1) = 1 := by
    rw [characterPower, ← map_mul, single_mul_single, mul_inv_cancel, one_mul,
      ← MonoidAlgebra.one_def, map_one]
  intro hx
  rw [hx, zero_mul] at hu
  exact zero_ne_one hu

theorem isHughesFree_iff_cyclicInvariant (hi : Function.Injective φ)
    (hg : Subfield.closure (Set.range φ) = ⊤) :
    IsHughesFree E G D φ ↔ ∃ r : SylvesterRank (MonoidAlgebra E G),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = rowRank (A.map φ)) ∧
      ∀ K : Subgroup G, K.FG → ∀ ψ : K →* Multiplicative ℤ, Function.Surjective ψ →
        CyclicInvariant r ψ := by
  constructor
  · intro hf
    exact ⟨(divisionRank D).comap φ, fun _ _ A => (divisionRank D).rank_eq_rowRank (A.map φ),
      fun _ hk ψ hs => hf.cyclicInvariant φ ψ hk hs⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨hi, hg, fun K hk ψ hs => (h K hk ψ hs).independent φ ψ hr⟩

end B0194
