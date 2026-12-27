module

public import B0055.RankBound
public import B0169.BinomialSum

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements

open scoped Classical

variable {p : ℕ}

noncomputable def partialSum {V : Type} [AddCommGroup V] [Module (ZMod p) V] {m : ℕ}
    (π : V →ₗ[ZMod p] V) (ℓ : Fin m → Module.Dual (ZMod p) V) (u : Fin m → V) :
    ℕ → V →ₗ[ZMod p] V
  | 0 => π
  | t + 1 => partialSum π ℓ u t + if h : t < m then (ℓ ⟨t, h⟩).smulRight (u ⟨t, h⟩) else 0

section

variable [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] {m : ℕ}

theorem partialSum_zero_apply (π : V →ₗ[ZMod p] V) (ℓ : Fin m → Module.Dual (ZMod p) V)
    (u : Fin m → V) (x : V) : partialSum π ℓ u 0 x = π x := rfl

theorem partialSum_succ_apply (π : V →ₗ[ZMod p] V) (ℓ : Fin m → Module.Dual (ZMod p) V)
    (u : Fin m → V) {t : ℕ} (ht : t < m) (x : V) :
    partialSum π ℓ u (t + 1) x = partialSum π ℓ u t x + (ℓ ⟨t, ht⟩ x).val • u ⟨t, ht⟩ := by
  rw [partialSum, LinearMap.add_apply, dite_eq_left ht, LinearMap.smulRight_apply,
    ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

theorem partialSum_apply (π : V →ₗ[ZMod p] V) (ℓ : Fin m → Module.Dual (ZMod p) V)
    (u : Fin m → V) (x : V) : ∀ t, partialSum π ℓ u t x =
      π x + ∑ s ∈ range t, if h : s < m then ℓ ⟨s, h⟩ x • u ⟨s, h⟩ else 0
  | 0 => by rw [range_zero, sum_empty, add_zero]; rfl
  | t + 1 => by
    rw [partialSum, LinearMap.add_apply, partialSum_apply π ℓ u x t, sum_range_succ, add_assoc]
    congr 2
    split_ifs with h
    · rfl
    · rfl

theorem partialSum_self_apply (π : V →ₗ[ZMod p] V) (ℓ : Fin m → Module.Dual (ZMod p) V)
    (u : Fin m → V) (x : V) :
    partialSum π ℓ u m x = π x + ∑ s : Fin m, ℓ s x • u s := by
  rw [partialSum_apply, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [dite_eq_left s.2]

end

variable [hp : Fact p.Prime] {n : ℕ}

theorem exists_function_of_kernel_decomposition {E : ℕ} (hE : 2 ≤ E)
    (P : (Fin n → ZMod p) → UnitAddCircle) (hP : IsNonclassicalPoly E P)
    (L : Finset (Module.Dual (ZMod p) (Fin n → ZMod p))) (Φ : BinomialSum (Fin n → ZMod p))
    (Lo : (Fin n → ZMod p) → UnitAddCircle) (hΦ : Φ.IsValid p E)
    (hLo : IsNonclassicalPoly (E - 1) Lo) (hPx : ∀ x ∈ kernel L, P x = Lo x + Φ.toFun p x) :
    ∃ (m : ℕ) (F₀ : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ L.card * (E + 1) + 1 + Φ.k ∧ (∀ i, IsNonclassicalPoly (E - 1) (F₀ i)) ∧
      ∀ x, P x = F fun i => F₀ i x := by
  obtain ⟨π, u, hπ0, hπid, hdec⟩ := exists_projection (K := ZMod p) L
  have hπW : ∀ x, π x ∈ kernel L := fun x ℓ hℓ => hπ0 ℓ hℓ x
  obtain ⟨G, hG, hGx⟩ := (hΦ.comp π.toAddMonoidHom).exists_inputs
  have hk : (Φ.comp π.toAddMonoidHom).k = Φ.k := rfl
  set m := L.card
  let eL : Fin m ≃ L := L.equivFin.symm
  let ℓ : Fin m → Module.Dual (ZMod p) (Fin n → ZMod p) := fun t => (eL t : _)
  let uu : Fin m → Fin n → ZMod p := fun t => u (eL t)
  let z := partialSum π ℓ uu
  have hzm : ∀ x, z m x = x := by
    intro x
    show partialSum π ℓ uu m x = x
    rw [partialSum_self_apply]
    conv_rhs => rw [hdec x]
    congr 1
    exact Equiv.sum_comp eL (fun ℓ' : L => (ℓ' : Module.Dual (ZMod p) _) x • u ℓ')
  let I := Fin m ⊕ ((Fin m × Fin E) ⊕ (Unit ⊕ Fin (Φ.comp π.toAddMonoidHom).k))
  let inp : I → (Fin n → ZMod p) → UnitAddCircle := fun i => match i with
    | Sum.inl t => fun x => toCircle p (ℓ t x)
    | Sum.inr (Sum.inl tb) => fun x => (fwdDiff (uu tb.1))^[tb.2 + 1] P (z tb.1 x)
    | Sum.inr (Sum.inr (Sum.inl _)) => fun x => Lo (π x)
    | Sum.inr (Sum.inr (Sum.inr i)) => G i
  have hdeg : ∀ i, IsNonclassicalPoly (E - 1) (inp i) := by
    intro i
    match i with
    | Sum.inl t =>
      exact (isNonclassicalPoly_one_of_hom
        ((toCircleHom p).comp (ℓ t).toAddMonoidHom)).mono (by omega)
    | Sum.inr (Sum.inl tb) =>
      exact ((hP.iterate_fwdDiff (uu tb.1) (tb.2 + 1)).comp_hom
        (z tb.1).toAddMonoidHom).mono (by omega)
    | Sum.inr (Sum.inr (Sum.inl _)) => exact hLo.comp_hom π.toAddMonoidHom
    | Sum.inr (Sum.inr (Sum.inr i)) => exact hG i
  have hdet : ∀ x x', (∀ i, inp i x = inp i x') → P x = P x' := by
    intro x x' hxx
    have hℓ : ∀ t, ℓ t x = ℓ t x' := fun t => toCircle_injective (hxx (Sum.inl t))
    have hz : ∀ t, t ≤ m → P (z t x) = P (z t x') := by
      intro t
      induction t with
      | zero =>
        intro _
        show P (π x) = P (π x')
        rw [hPx _ (hπW x), hPx _ (hπW x')]
        congr 1
        · exact hxx (Sum.inr (Sum.inr (Sum.inl ())))
        · exact hGx x x' fun i => hxx (Sum.inr (Sum.inr (Sum.inr i)))
      | succ t ih =>
        intro ht
        have htm : t < m := by omega
        show P (partialSum π ℓ uu (t + 1) x) = P (partialSum π ℓ uu (t + 1) x')
        rw [partialSum_succ_apply π ℓ uu htm, partialSum_succ_apply π ℓ uu htm,
          shift_eq_sum_fwdDiff_iter (uu ⟨t, htm⟩) P, shift_eq_sum_fwdDiff_iter (uu ⟨t, htm⟩) P,
          hℓ]
        refine sum_congr rfl fun b _ => ?_
        congr 1
        rcases b with _ | b
        · exact ih (by omega)
        · by_cases hbE : b < E
          · exact hxx (Sum.inr (Sum.inl (⟨t, htm⟩, ⟨b, hbE⟩)))
          · have hbig : E < b + 1 := by omega
            rw [fwdDiff_iter_eq_zero hP _ hbig, fwdDiff_iter_eq_zero hP _ hbig]
    rw [← hzm x, ← hzm x']
    exact hz m le_rfl
  let eI := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => inp (eI.symm i),
    fun w => if h : ∃ x, ∀ i, inp i x = w (eI i) then P h.choose else 0, ?_, fun i => hdeg _,
    fun x => ?_⟩
  · simp only [I, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit, hk]
    exact le_of_eq (by ring)
  · beta_reduce
    split_ifs with h
    · exact hdet _ _ fun i => by rw [h.choose_spec i]; simp
    · exact absurd ⟨x, fun i => by simp⟩ h

end B0169
