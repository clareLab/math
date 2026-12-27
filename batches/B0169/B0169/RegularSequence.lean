module

public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

namespace B0169

open RingTheory.Sequence

variable {R : Type*} [CommRing R]

theorem mem_of_mul_mem_of_isSMulRegular {I : Ideal R} {r g : R}
    (hr : IsSMulRegular (R ⧸ (I • ⊤ : Submodule R R)) r) (h : r * g ∈ I) : g ∈ I := by
  have hI : (I • ⊤ : Submodule R R) = I := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have h0 : r • (Submodule.Quotient.mk g : R ⧸ (I • ⊤ : Submodule R R)) = r • 0 := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hI]
    exact h
  have h1 := hr h0
  rwa [Submodule.Quotient.mk_eq_zero, hI] at h1

theorem isSMulRegular_of_forall_mul_mem {I : Ideal R} {r : R} (h : ∀ x, r * x ∈ I → x ∈ I) :
    IsSMulRegular (R ⧸ (I • ⊤ : Submodule R R)) r := by
  have hI : (I • ⊤ : Submodule R R) = I := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
  intro a a' haa
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a'
  have h1 : Submodule.Quotient.mk (p := (I • ⊤ : Submodule R R)) (r • x) =
      Submodule.Quotient.mk (r • y) := by
    rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
    exact haa
  rw [Submodule.Quotient.eq, hI] at h1
  rw [Submodule.Quotient.eq, hI]
  apply h
  rw [mul_sub]
  exact h1

theorem ofList_ofFn {n : ℕ} (f : Fin n → R) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) :=
  congrArg Ideal.span (Set.ext fun x => by simp [List.mem_ofFn])

theorem mem_span_range_of_sum_mul_eq_zero : ∀ (n : ℕ) (f g : Fin n → R),
    IsWeaklyRegular R (List.ofFn f) → ∑ t, f t * g t = 0 →
      ∀ t, g t ∈ Ideal.span (Set.range f) := by
  intro n
  induction n with
  | zero => intro f g _ _ t; exact t.elim0
  | succ n ih =>
    intro f g hf hs
    rw [List.ofFn_succ', List.concat_eq_append, isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff, ofList_ofFn] at hf
    obtain ⟨hf', hr⟩ := hf
    set I := Ideal.span (Set.range fun i : Fin n => f i.castSucc) with hIdef
    rw [Fin.sum_univ_castSucc] at hs
    have hmem : ∀ i : Fin n, f i.castSucc ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
    have hlast : g (Fin.last n) ∈ I := by
      apply mem_of_mul_mem_of_isSMulRegular hr
      have he : f (Fin.last n) * g (Fin.last n) = -∑ i : Fin n, f i.castSucc * g i.castSucc := by
        rw [eq_neg_iff_add_eq_zero, add_comm]
        exact hs
      rw [he]
      exact I.neg_mem (I.sum_mem fun i _ => I.mul_mem_right _ (hmem i))
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hlast
    have hs' : ∑ i : Fin n, f i.castSucc * (g i.castSucc + f (Fin.last n) * c i) = 0 := by
      have he : ∑ i : Fin n, f i.castSucc * (g i.castSucc + f (Fin.last n) * c i) =
          ∑ i : Fin n, f i.castSucc * g i.castSucc + f (Fin.last n) * g (Fin.last n) := by
        rw [← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [he, hs]
    have hind := ih (fun i => f i.castSucc) _ hf' hs'
    have hle : I ≤ Ideal.span (Set.range f) :=
      Ideal.span_mono (Set.range_subset_iff.2 fun i => ⟨i.castSucc, rfl⟩)
    have hfl : f (Fin.last n) ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨_, rfl⟩
    intro t
    induction t using Fin.lastCases with
    | last => exact hle hlast
    | cast i =>
      have h1 : g i.castSucc = (g i.castSucc + f (Fin.last n) * c i) - f (Fin.last n) * c i := by
        ring
      rw [h1]
      exact Ideal.sub_mem _ (hle (hind i)) (Ideal.mul_mem_right _ _ hfl)

end B0169
