module

public import B0105.Multilinear.Induction
public import B0105.Tensor.PartitionSum

@[expose] public section

namespace B0105

open B0055 B0055.Statements
open B0057

open Finset Function Module
open scoped Classical BigOperators

noncomputable section

theorem IsMultilinear.mem_forms {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq α] {S : Finset α} {f : (α → V) → K} (hf : IsMultilinear K S f) :
    f ∈ forms S := by
  refine ⟨hf.1, fun i hi u c x y => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.2 i hi u
  rw [hφ, hφ, hφ, map_add, map_smul, smul_eq_mul]

theorem card_snoc_filter {V : Type*} [Fintype V] {d : ℕ} (p : (Fin d → V) → Prop)
    [DecidablePred p] :
    #{x : Fin (d + 1) → V | p (Fin.init x)} = #{h : Fin d → V | p h} * Fintype.card V := by
  rw [← card_univ (α := V), ← card_product]
  refine card_nbij' (fun x => (Fin.init x, x (Fin.last d))) (fun q => Fin.snoc q.1 q.2)
    (fun x hx => ?_) (fun q hq => ?_) (fun x _ => Fin.snoc_init_self x) (fun q _ => ?_)
  · simpa using hx
  · simpa using hq
  · simp [Fin.init_snoc, Fin.snoc_last]

def PolynomialPartitionRankBound : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] (r : ℕ) (T : (Fin (d + 1) → V) →ₘₗ[K] K),
      Fintype.card V ^ d ≤ Fintype.card K ^ r * Nat.card {h : Fin d → V //
        ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0} →
      PartitionRankLE (⇑T) (C * (1 + r) ^ C)

theorem polynomialPartitionRankBound : PolynomialPartitionRankBound := by
  intro d
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, fun K V _ _ _ _ _ r T hT => ?_⟩
    have hne : Nonempty {h : Fin 0 → V // ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0} := by
      rcases Nat.eq_zero_or_pos (Nat.card {h : Fin 0 → V //
          ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0}) with h0 | h0
      · rw [h0, mul_zero, pow_zero] at hT
        exact absurd hT (by norm_num)
      · exact (Nat.card_pos_iff.1 h0).1
    obtain ⟨⟨h₀, hh₀⟩⟩ := hne
    rw [zero_mul]
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun u => ?_⟩
    rw [Finset.univ_eq_empty, sum_empty]
    have hu : u = Fin.snoc (α := fun _ => V) h₀ (u (Fin.last 0)) := by
      rw [Subsingleton.elim h₀ (Fin.init u)]
      exact (Fin.snoc_init_self u).symm
    rw [hu]
    exact hh₀ _
  obtain ⟨Cs, hCs⟩ := exists_strongInverseWith d
  refine ⟨Cs, fun K V _ _ _ _ _ r T hT => ?_⟩
  let n := finrank K V
  let b : Basis (Fin n) K V := Module.finBasis K V
  let last := Fin.last d
  let I : Finset (Fin (d + 1)) := univ.erase last
  have hI : I.card = d := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  let A : (Fin (d + 1) → V) → (Fin n → K) := fun x k => T (update x last (b k))
  have hTlin : ∀ (x : Fin (d + 1) → V) (c : Fin (d + 1)) (t : V),
      T (update x c t) = T.toLinearMap x c t := fun x c t => by
    rw [MultilinearMap.toLinearMap_apply]
  have hA : IsMultilinear K I A := by
    refine ⟨fun x x' hxx' => funext fun k => ?_, fun c hc x => ?_⟩
    · simp only [A]
      congr 1
      funext i
      by_cases hi : i = last
      · subst hi
        simp
      · rw [update_of_ne hi, update_of_ne hi]
        exact hxx' i (mem_erase.2 ⟨hi, mem_univ i⟩)
    · have hcl : c ≠ last := (mem_erase.1 hc).1
      refine ⟨LinearMap.pi fun k => T.toLinearMap (update x last (b k)) c, fun t => ?_⟩
      funext k
      simp only [A, LinearMap.pi_apply]
      rw [update_comm hcl, hTlin]
  have hTA : ∀ x, ⇑T x = ∑ k, b.coord k (x last) * A x k := by
    intro x
    have h1 : x = update x last (∑ k, b.coord k (x last) • b k) := by
      simp only [b.coord_apply, b.sum_repr, update_eq_self]
    conv_lhs => rw [h1]
    rw [hTlin, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, ← hTlin]
  have hzero : ∀ x, A x = 0 ↔ ∀ y, T (update x last y) = 0 := by
    intro x
    constructor
    · intro hx y
      have h1 := hTA (update x last y)
      have h2 : A (update x last y) = A x := by
        funext k
        simp only [A, update_idem]
      rw [h2, hx] at h1
      simpa using h1
    · intro hx
      funext k
      exact hx (b k)
  have hcount : Fintype.card (Fin (d + 1) → V) ≤
      Fintype.card K ^ r * Nat.card {x // A x = 0} := by
    have e1 : Nat.card {x // A x = 0} =
        #{h : Fin d → V | ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0} * Fintype.card V := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_snoc_filter]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      rw [hzero]
      refine forall_congr' fun y => ?_
      have : update x last y = Fin.snoc (α := fun _ => V) (Fin.init x) y := by
        conv_lhs => rw [← Fin.snoc_init_self x]
        exact Fin.update_snoc_last _ _ _
      rw [this]
    have e2 : Nat.card {h : Fin d → V // ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0} =
        #{h : Fin d → V | ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [e1, Fintype.card_fun, Fintype.card_fin, pow_succ, ← mul_assoc]
    rw [e2] at hT
    exact Nat.mul_le_mul_right _ hT
  obtain ⟨R, J, β, Λ, hR, hJ, hβ⟩ := hCs K V (Fin (d + 1)) (Fin n → K) I A r hI hA hcount
  let B : Fin R → (Fin (d + 1) → V) → K := fun i x => ∑ k, b.coord k (x last) * Λ i x k
  have hlast : ∀ i, last ∈ (J i)ᶜ := fun i => mem_compl.2 fun h' =>
    (mem_erase.1 ((hJ i).2.1 h')).1 rfl
  have hB : ∀ i, IsMultilinear K (J i)ᶜ (B i) := by
    intro i
    have hΛ := (hJ i).2.2.2
    refine ⟨fun x x' hxx' => ?_, fun c hc x => ?_⟩
    · have h1 : Λ i x = Λ i x' := hΛ.1 x x' fun j hj => hxx' j (by
        rw [mem_compl]
        exact (mem_sdiff.1 hj).2)
      simp only [B, h1, hxx' last (hlast i)]
    · by_cases hcl : c = last
      · subst hcl
        have hnot : last ∉ I \ J i := fun h' => (mem_erase.1 (mem_sdiff.1 h').1).1 rfl
        refine ⟨∑ k, Λ i x k • b.coord k, fun t => ?_⟩
        simp only [B, update_self, hΛ.1.update_of_notMem hnot, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun k _ => mul_comm _ _
      · have hcI : c ∈ I \ J i := mem_sdiff.2 ⟨mem_erase.2 ⟨hcl, mem_univ c⟩, mem_compl.1 hc⟩
        obtain ⟨φ, hφ⟩ := hΛ.2 c hcI x
        refine ⟨∑ k, b.coord k (x last) • (LinearMap.proj k).comp φ, fun t => ?_⟩
        simp only [B, update_of_ne (Ne.symm hcl), hφ, LinearMap.sum_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  have hsum : IsPartitionSum (F := K) R ⇑T := by
    refine ⟨J, β, B, fun i => ⟨(hJ i).1, ⟨last, hlast i⟩, (hJ i).2.2.1.mem_forms,
      (hB i).mem_forms⟩, funext fun x => ?_⟩
    rw [hTA x, hβ x, Finset.sum_apply]
    simp only [Pi.mul_apply, B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have h0 : ({0} : Finset (Fin (d + 1))).Nonempty := singleton_nonempty 0
  have h0' : ({0} : Finset (Fin (d + 1)))ᶜ.Nonempty :=
    ⟨last, by simp [last, Fin.ext_iff, Nat.pos_iff_ne_zero.1 hd]⟩
  exact partitionRankLE_of_isPartitionSum (hsum.mono h0 h0' hR)

end

end B0105
