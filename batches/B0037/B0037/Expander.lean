module

public import B0037.KronModule
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u

variable {K : Type u} [Field K] [Fintype K]

section Counts

variable (K) (n : ℕ)

instance finite_submodule_fin : Finite (Submodule K (Fin n → K)) :=
  Finite.of_injective (fun p : Submodule K (Fin n → K) => (p : Set (Fin n → K)))
    SetLike.coe_injective

instance fintype_submodule_fin : Fintype (Submodule K (Fin n → K)) := Fintype.ofFinite _

def padTuple (d : ℕ) (W : Submodule K (Fin n → K)) : Fin d → (Fin n → K) := fun i =>
  if h : i.val < finrank K W then ((Module.finBasisOfFinrankEq K W rfl) ⟨i.val, h⟩ : Fin n → K)
  else 0

omit [Fintype K] in
theorem span_padTuple (d : ℕ) (W : Submodule K (Fin n → K)) (hW : finrank K W ≤ d) :
    Submodule.span K (Set.range (padTuple K n d W)) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [padTuple]
    split_ifs
    · exact Subtype.coe_prop _
    · exact W.zero_mem
  · intro x hx
    let b := Module.finBasisOfFinrankEq K W rfl
    have hx' : (⟨x, hx⟩ : W) ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
    have hmap := Submodule.mem_map_of_mem (f := W.subtype) hx'
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨⟨k.val, lt_of_lt_of_le k.2 hW⟩, ?_⟩
    simp [padTuple, k.2]
    rfl

theorem card_subspaces_le (d : ℕ) :
    (Finset.univ.filter fun W : Submodule K (Fin n → K) => finrank K W ≤ d).card ≤
      Fintype.card K ^ (n * d) := by
  classical
  have h := Finset.card_le_card_of_injOn (padTuple K n d)
    (s := Finset.univ.filter fun W : Submodule K (Fin n → K) => finrank K W ≤ d) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun W hW W' hW' hWW' => by
      have h1 := span_padTuple K n d W (Finset.mem_filter.mp hW).2
      have h2 := span_padTuple K n d W' (Finset.mem_filter.mp hW').2
      rw [← h1, ← h2, hWW'])
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul] at h
  exact h

open Classical in
theorem card_maps_into_le (U W : Submodule K (Fin n → K)) :
    (Finset.univ.filter fun Y : Matrix (Fin n) (Fin n) K =>
      U.map (Matrix.toLin' Y) ≤ W).card ≤
      Fintype.card K ^ (finrank K U * finrank K W + (n - finrank K U) * n) := by
  obtain ⟨C, hC⟩ := U.exists_isCompl
  have hCdim : finrank K C = n - finrank K U := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [Module.finrank_fin_fun] at this
    omega
  have : Finite (U →ₗ[K] W) :=
    Finite.of_injective (fun f : U →ₗ[K] W => (f : U → W)) DFunLike.coe_injective
  have : Finite (C →ₗ[K] (Fin n → K)) :=
    Finite.of_injective (fun f : C →ₗ[K] (Fin n → K) => (f : C → (Fin n → K)))
      DFunLike.coe_injective
  let _ : Fintype (U →ₗ[K] W) := Fintype.ofFinite _
  let _ : Fintype (C →ₗ[K] (Fin n → K)) := Fintype.ofFinite _
  let f : Matrix (Fin n) (Fin n) K → (U →ₗ[K] W) × (C →ₗ[K] (Fin n → K)) := fun Y =>
    if h : U.map (Matrix.toLin' Y) ≤ W then
      (((Matrix.toLin' Y).comp U.subtype).codRestrict W fun x =>
        h (Submodule.mem_map_of_mem x.2), (Matrix.toLin' Y).comp C.subtype)
    else 0
  have hinj : Set.InjOn f ↑(Finset.univ.filter fun Y : Matrix (Fin n) (Fin n) K =>
      U.map (Matrix.toLin' Y) ≤ W) := by
    intro Y hY Y' hY' hYY'
    have hY1 := (Finset.mem_filter.mp hY).2
    have hY1' := (Finset.mem_filter.mp hY').2
    simp only [f, dite_eq_left hY1, dite_eq_left hY1', Prod.mk.injEq] at hYY'
    obtain ⟨h1, h2⟩ := hYY'
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    have hx : x ∈ U ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    have e1 := congrArg Subtype.val (LinearMap.congr_fun h1 ⟨u, hu⟩)
    have e2 := LinearMap.congr_fun h2 ⟨c, hc⟩
    simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype] at e1 e2
    rw [map_add, map_add, e1, e2]
  have h := Finset.card_le_card_of_injOn f (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Module.card_eq_pow_finrank (K := K),
    Module.card_eq_pow_finrank (K := K) (V := C →ₗ[K] (Fin n → K)), Module.finrank_linearMap,
    Module.finrank_linearMap, Module.finrank_fin_fun, hCdim, pow_add]

end Counts

theorem geom_bound (q N : ℕ) (hq : 2 ≤ q) : ∀ m : ℕ, 2 * m ≤ N →
    3 * ∑ s ∈ Finset.range m, q ^ (N - 2 * (s + 1)) + q ^ (N - 2 * m) ≤ q ^ N := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    rw [Finset.sum_range_succ]
    have h4 : 4 * q ^ (N - 2 * (m + 1)) ≤ q ^ (N - 2 * m) := by
      have e : N - 2 * m = (N - 2 * (m + 1)) + 2 := by omega
      have hq2 : 4 ≤ q ^ 2 := by nlinarith
      rw [e, pow_add, mul_comm 4]
      exact Nat.mul_le_mul_left _ hq2
    omega

theorem exponent_bound (n s r : ℕ) (hn : 4 ≤ n) (hs : 2 * s ≤ n) (hr : 2 * r ≤ 3 * s) :
    n * s + n * r + 12 * (s * r + (n - s) * n) + 2 * s ≤ 12 * (n * n) := by
  have hsn : s ≤ n := by omega
  have h1 : (n - s) * n = n * n - s * n := Nat.sub_mul n s n
  have h2 : s * n ≤ n * n := Nat.mul_le_mul_right n hsn
  rw [h1]
  have h3 : n * (2 * r) ≤ n * (3 * s) := Nat.mul_le_mul_left n hr
  have h4 : s * (2 * r) ≤ s * (3 * s) := Nat.mul_le_mul_left s hr
  have h5 : s * (2 * s) ≤ s * n := Nat.mul_le_mul_left s hs
  have h6 : 4 * s ≤ n * s := Nat.mul_le_mul_right s hn
  have h7 : 12 * (s * r + (n * n - s * n)) = 12 * (s * r) + 12 * (n * n) - 12 * (s * n) := by
    omega
  rw [h7]
  have h8 : n * s + n * r + 12 * (s * r) + 2 * s ≤ 12 * (s * n) := by nlinarith
  omega

theorem exists_expander (n : ℕ) (hn : 4 ≤ n) :
    ∃ X : Fin 12 → Matrix (Fin n) (Fin n) K, IsExpander X := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let Ω := Fin 12 → Matrix (Fin n) (Fin n) K
  let G : Submodule K (Fin n → K) × Submodule K (Fin n → K) → Finset Ω := fun p =>
    Finset.univ.filter fun X => ∀ j, p.1.map (Matrix.toLin' (X j)) ≤ p.2
  let P : Finset (Submodule K (Fin n → K) × Submodule K (Fin n → K)) :=
    Finset.univ.filter fun p => 1 ≤ finrank K p.1 ∧ 2 * finrank K p.1 ≤ n ∧
      2 * finrank K p.2 < 3 * finrank K p.1
  have hbad : (Finset.univ.filter fun X : Ω => ¬ IsExpander X) ⊆ P.biUnion G := by
    intro X hX
    have hX' := (Finset.mem_filter.mp hX).2
    unfold IsExpander at hX'
    push Not at hX'
    obtain ⟨U, hU1, hU2⟩ := hX'
    have hU0 : 1 ≤ finrank K U := by
      by_contra h0
      push Not at h0
      omega
    refine Finset.mem_biUnion.mpr ⟨(U, joinJ X U), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU0, hU1, hU2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => le_iSup (fun j =>
        U.map (Matrix.toLin' (X j))) j⟩
  have hG : ∀ p ∈ P, (G p).card ≤
      q ^ (12 * (finrank K p.1 * finrank K p.2 + (n - finrank K p.1) * n)) := by
    intro p _
    have hcard : (G p).card = (Finset.univ.filter fun Y : Matrix (Fin n) (Fin n) K =>
        p.1.map (Matrix.toLin' Y) ≤ p.2).card ^ 12 := by
      have hG' : G p = Fintype.piFinset fun _ : Fin 12 =>
          Finset.univ.filter fun Y : Matrix (Fin n) (Fin n) K =>
            p.1.map (Matrix.toLin' Y) ≤ p.2 := by
        ext X
        rw [Fintype.mem_piFinset]
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hG', Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard, mul_comm 12, pow_mul]
    exact Nat.pow_le_pow_left (card_maps_into_le K n p.1 p.2) 12
  let m := n / 2
  let r : ℕ → ℕ := fun s => (3 * (s + 1) - 1) / 2
  have hsum : ∑ p ∈ P, (G p).card ≤ ∑ s ∈ Finset.range m,
      q ^ (n * (s + 1)) * q ^ (n * r s) * q ^ (12 * ((s + 1) * r s + (n - (s + 1)) * n)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := Finset.range m)
      (g := fun p => finrank K p.1 - 1) (fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_range, m]
        omega)]
    refine Finset.sum_le_sum fun s _ => ?_
    have hsub : P.filter (fun p => finrank K p.1 - 1 = s) ⊆
        (Finset.univ.filter fun U : Submodule K (Fin n → K) => finrank K U ≤ s + 1) ×ˢ
          (Finset.univ.filter fun W : Submodule K (Fin n → K) => finrank K W ≤ r s) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hp1
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [r]
      omega
    calc ∑ p ∈ P.filter (fun p => finrank K p.1 - 1 = s), (G p).card
        ≤ ∑ p ∈ P.filter (fun p => finrank K p.1 - 1 = s),
            q ^ (12 * ((s + 1) * r s + (n - (s + 1)) * n)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hp1
          refine (hG p hp1).trans (Nat.pow_le_pow_right (by omega) ?_)
          have hd : finrank K p.1 = s + 1 := by omega
          have hw : finrank K p.2 ≤ r s := by simp only [r]; omega
          rw [hd]
          exact Nat.mul_le_mul_left 12 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)
      _ = (P.filter (fun p => finrank K p.1 - 1 = s)).card *
            q ^ (12 * ((s + 1) * r s + (n - (s + 1)) * n)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((Finset.univ.filter fun U : Submodule K (Fin n → K) => finrank K U ≤ s + 1) ×ˢ
            (Finset.univ.filter fun W : Submodule K (Fin n → K) => finrank K W ≤ r s)).card *
            q ^ (12 * ((s + 1) * r s + (n - (s + 1)) * n)) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ q ^ (n * (s + 1)) * q ^ (n * r s) * q ^ (12 * ((s + 1) * r s + (n - (s + 1)) * n)) := by
          rw [Finset.card_product]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (card_subspaces_le K n (s + 1))
            (card_subspaces_le K n (r s)))
  have hterm : ∀ s ∈ Finset.range m,
      q ^ (n * (s + 1)) * q ^ (n * r s) * q ^ (12 * ((s + 1) * r s + (n - (s + 1)) * n)) ≤
        q ^ (12 * (n * n) - 2 * (s + 1)) := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    have := exponent_bound n (s + 1) (r s) hn (by simp only [m] at hs; omega)
      (by simp only [r]; omega)
    omega
  have hgeom := geom_bound q (12 * (n * n)) hq m ((Nat.mul_div_le n 2).trans (by nlinarith))
  have hlt : (Finset.univ.filter fun X : Ω => ¬ IsExpander X).card < Fintype.card Ω := by
    calc (Finset.univ.filter fun X : Ω => ¬ IsExpander X).card
        ≤ (P.biUnion G).card := Finset.card_le_card hbad
      _ ≤ ∑ p ∈ P, (G p).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ Finset.range m, q ^ (12 * (n * n) - 2 * (s + 1)) :=
          hsum.trans (Finset.sum_le_sum hterm)
      _ < q ^ (12 * (n * n)) := by
          have : 1 ≤ q ^ (12 * (n * n) - 2 * m) := Nat.one_le_pow _ _ (by omega)
          omega
      _ = Fintype.card Ω := by
          have h1 : Fintype.card (Matrix (Fin n) (Fin n) K) = q ^ (n * n) := by
            rw [show Fintype.card (Matrix (Fin n) (Fin n) K) =
              Fintype.card (Fin n → Fin n → K) from rfl, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, ← pow_mul]
          simp only [Ω]
          rw [Fintype.card_fun, h1, Fintype.card_fin, ← pow_mul, mul_comm]
  obtain ⟨X, -, hX⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Finset.univ.filter fun X : Ω => ¬ IsExpander X) (t := Finset.univ)
    (by rwa [Finset.card_univ])
  refine ⟨X, ?_⟩
  by_contra hne
  exact hX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)

end

end B0037
