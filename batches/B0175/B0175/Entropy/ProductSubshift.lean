module

public import B0175.Entropy.UpperBound
public import B0175.Entropy.Coordinates
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0175

open Filter Topology

variable {G A : Type*} [Group G] [AddCommGroup A]

def blockCoordinates (d k : ℕ) : (ℕ → A) →+ (Fin d → A) where
  toFun a t := a (k * d + t)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem blockCoordinates_apply (d k : ℕ) (a : ℕ → A) (t : Fin d) :
    blockCoordinates d k a t = a (k * d + t) := rfl

def productSubshift (d : ℕ) (L : ℕ → Subgroup G) (Y : ∀ k, AddSubgroup (L k → Fin d → A)) :
    AddSubgroup (G → ℕ → A) where
  carrier := {x | ∀ k (g : G), (fun l : L k => blockCoordinates d k (x (g * l))) ∈ Y k}
  add_mem' {x y} hx hy k g := by
    have h := (Y k).add_mem (hx k g) (hy k g)
    have e : (fun l : L k => blockCoordinates d k ((x + y) (g * l))) =
        (fun l : L k => blockCoordinates d k (x (g * l))) +
          (fun l : L k => blockCoordinates d k (y (g * l))) := by
      funext l
      simp only [Pi.add_apply, map_add]
    exact e ▸ h
  zero_mem' k g := by
    have e : (fun l : L k => blockCoordinates d k ((0 : G → ℕ → A) (g * l))) = 0 := by
      funext l
      simp only [Pi.zero_apply, map_zero]
    exact e ▸ (Y k).zero_mem
  neg_mem' {x} hx k g := by
    have h := (Y k).neg_mem (hx k g)
    have e : (fun l : L k => blockCoordinates d k ((-x) (g * l))) =
        -(fun l : L k => blockCoordinates d k (x (g * l))) := by
      funext l
      simp only [Pi.neg_apply, map_neg]
    exact e ▸ h

theorem mem_productSubshift {d : ℕ} {L : ℕ → Subgroup G} {Y : ∀ k, AddSubgroup (L k → Fin d → A)}
    {x : G → ℕ → A} : x ∈ productSubshift d L Y ↔
      ∀ k (g : G), (fun l : L k => blockCoordinates d k (x (g * l))) ∈ Y k := Iff.rfl

theorem block_lt {K d : ℕ} (k : Fin K) (t : Fin d) : (k : ℕ) * d + t < K * d :=
  lt_of_lt_of_le (Nat.add_lt_add_left t.2 _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d k.2)

def firstBlock (K d : ℕ) (k : Fin K) : (Fin (K * d) → A) →+ (Fin d → A) where
  toFun a t := a ⟨k * d + t, block_lt k t⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem eq_zero_of_firstBlock_eq_zero {K d : ℕ} (hd : 0 < d) (a : Fin (K * d) → A)
    (h : ∀ k, firstBlock K d k a = 0) : a = 0 := by
  funext i
  have hk : (i : ℕ) / d < K := (Nat.div_lt_iff_lt_mul hd).mpr i.2
  have hi : (⟨((i : ℕ) / d) * d + (i : ℕ) % d, block_lt ⟨(i : ℕ) / d, hk⟩
      ⟨(i : ℕ) % d, Nat.mod_lt _ hd⟩⟩ : Fin (K * d)) = i := Fin.ext (Nat.div_add_mod' i d)
  have := congr_fun (h ⟨(i : ℕ) / d, hk⟩) ⟨(i : ℕ) % d, Nat.mod_lt _ hd⟩
  rw [← hi]
  exact this

theorem log_card_windowMicrostates_div_index (N L : Subgroup G) [N.Normal] [N.FiniteIndex]
    {B : Type*} [AddCommGroup B] (W₀ : Finset L) (P : AddSubgroup (W₀ → B)) :
    Real.log (Nat.card (windowMicrostates N L W₀ P)) / N.index =
      Real.log (Nat.card (periodicPoints L N (finiteTypeSubshift L W₀ P))) /
        (N.subgroupOf L).index := by
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have h := card_orbits_mul_index (L := L) (N := N)
  have hne : (Nat.card (MulAction.orbitRel.Quotient L (G ⧸ N)) : ℝ) ≠ 0 := by
    have h0 : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    rw [← h] at h0
    exact_mod_cast left_ne_zero_of_mul h0
  rw [card_windowMicrostates, Nat.cast_pow, Real.log_pow, ← h, Nat.cast_mul,
    mul_div_mul_left _ _ hne]

theorem coe_sum_le_tsum (γ : ℕ → ℝ) (hγ0 : ∀ k, 0 ≤ γ k) (K : ℕ) :
    ((∑ k : Fin K, γ k : ℝ) : EReal) ≤ ((∑' k, ENNReal.ofReal (γ k) : ENNReal) : EReal) := by
  have h0 : 0 ≤ ∑ k : Fin K, γ k := Finset.sum_nonneg fun k _ => hγ0 k
  have h1 : ((∑ k : Fin K, γ k : ℝ) : EReal) =
      ((ENNReal.ofReal (∑ k : Fin K, γ k) : ENNReal) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left h0]
  rw [h1, ← Finset.sum_range fun k => γ k, ENNReal.ofReal_sum_of_nonneg fun k _ => hγ0 k]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (sum_le_tsum _)

theorem coordinateSoficTopologicalEntropy_productSubshift_le [Fintype A] {d : ℕ} (hd : 0 < d)
    (L : ℕ → Subgroup G) (W₀ : ∀ k, Finset (L k)) (P : ∀ k, AddSubgroup (W₀ k → Fin d → A))
    (Y : ∀ k, AddSubgroup (L k → Fin d → A))
    (hY : ∀ k, (Y k : Set (L k → Fin d → A)) ⊆ finiteTypeSubshift (L k) (W₀ k) (P k))
    (c : ℕ → Subgroup G) [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex] (γ : ℕ → ℝ)
    (hγ0 : ∀ k, 0 ≤ γ k)
    (hup : ∀ k, Tendsto (fun j => Real.log (Nat.card (periodicPoints (L k) (c j)
      (finiteTypeSubshift (L k) (W₀ k) (P k)))) / ((c j).subgroupOf (L k)).index) atTop
        (𝓝 (γ k))) :
    coordinateSoficTopologicalEntropy (productSubshift d L Y : Set (G → ℕ → A)) c ≤
      ((∑' k, ENNReal.ofReal (γ k) : ENNReal) : EReal) := by
  refine (coordinateSoficTopologicalEntropy_le _ c inferInstance).trans (iSup_le fun K => ?_)
  refine (iInf_le _ (K * d)).trans ((iInf_le _ (le_mul_of_one_le_right (Nat.zero_le K) hd)).trans
    ((le_of_eq_of_le rfl ?_).trans (coe_sum_le_tsum γ hγ0 K)))
  refine soficTopologicalEntropy_le_sum (ι := Fin K) (A := Fin (K * d) → A)
    (B := fun _ => Fin d → A) (firstBlock K d) (fun k => L k) (fun k => W₀ k) (fun k => P k)
    (fun a ha => eq_zero_of_firstBlock_eq_zero hd a ha) ?_ c inferInstance (fun k => γ k)
    fun k => ?_
  · rintro _ ⟨x, hx, rfl⟩ k g l
    exact hY k ((mem_productSubshift.mp hx) k g) l
  · refine (hup k).congr fun j => ?_
    rw [log_card_windowMicrostates_div_index]

theorem soficTopologicalEntropy_productSubshift_le [Fintype A] {d : ℕ} (hd : 0 < d)
    (L : ℕ → Subgroup G) (W₀ : ∀ k, Finset (L k)) (P : ∀ k, AddSubgroup (W₀ k → Fin d → A))
    (Y : ∀ k, AddSubgroup (L k → Fin d → A))
    (hY : ∀ k, (Y k : Set (L k → Fin d → A)) ⊆ finiteTypeSubshift (L k) (W₀ k) (P k))
    (c : ℕ → Subgroup G) [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex] (γ : ℕ → ℝ)
    (hup : ∀ k, Tendsto (fun j => Real.log (Nat.card (periodicPoints (L k) (c j)
      (finiteTypeSubshift (L k) (W₀ k) (P k)))) / ((c j).subgroupOf (L k)).index) atTop
        (𝓝 (γ k))) (K : ℕ) :
    soficTopologicalEntropy
      (firstCoordinates (K * d) '' (productSubshift d L Y : Set (G → ℕ → A))) c ≤
        ((∑ k : Fin K, γ k : ℝ) : EReal) := by
  refine soficTopologicalEntropy_le_sum (ι := Fin K) (A := Fin (K * d) → A)
    (B := fun _ => Fin d → A) (firstBlock K d) (fun k => L k) (fun k => W₀ k) (fun k => P k)
    (fun a ha => eq_zero_of_firstBlock_eq_zero hd a ha) ?_ c inferInstance (fun k => γ k)
    fun k => ?_
  · rintro _ ⟨x, hx, rfl⟩ k g l
    exact hY k ((mem_productSubshift.mp hx) k g) l
  · refine (hup k).congr fun j => ?_
    rw [log_card_windowMicrostates_div_index]

end B0175
