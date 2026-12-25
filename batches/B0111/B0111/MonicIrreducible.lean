module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section

namespace B0111

open Polynomial UniqueFactorizationMonoid Finset

variable (K : Type*) [Field K] [Fintype K]

open scoped Classical in
def monicIrreducibleOfDegree (d : ℕ) : Finset K[X] :=
  ((normalizedFactors (X ^ Fintype.card K ^ d - X : K[X])).toFinset).filter
    fun P => P.natDegree = d

theorem mem_monicIrreducibleOfDegree {d : ℕ} {P : K[X]} :
    P ∈ monicIrreducibleOfDegree K d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = d := by
  classical
  unfold monicIrreducibleOfDegree
  rw [mem_filter, Multiset.mem_toFinset]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · constructor
    · rintro ⟨h, -⟩
      simp at h
    · rintro ⟨-, hi, h0⟩
      exact absurd h0 (Irreducible.natDegree_pos hi).ne'
  · have hq : 1 < Fintype.card K ^ d := Nat.one_lt_pow hd.ne' Fintype.one_lt_card
    rw [Polynomial.mem_normalizedFactors_iff (X_pow_sub_X_ne_zero hq)]
    constructor
    · rintro ⟨⟨hi, hm, -⟩, hdeg⟩
      exact ⟨hm, hi, hdeg⟩
    · rintro ⟨hm, hi, hdeg⟩
      refine ⟨⟨hi, hm, ?_⟩, hdeg⟩
      have := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).1 (hdeg ▸ dvd_refl _)
      rwa [Nat.card_eq_fintype_card] at this

theorem sum_divisors_mul_card_monicIrreducibleOfDegree {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * (monicIrreducibleOfDegree K d).card = Fintype.card K ^ n := by
  classical
  have hq : 1 < Fintype.card K ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  set f : K[X] := X ^ Fintype.card K ^ n - X with hf_def
  have hf : f ≠ 0 := X_pow_sub_X_ne_zero hq
  have hsq : Squarefree f := by
    obtain ⟨p, hp⟩ := CharP.exists K
    have hpq : p ∣ Fintype.card K ^ n := by
      have : ((Fintype.card K : ℕ) : K) = 0 := FiniteField.cast_card_eq_zero K
      exact dvd_pow ((CharP.cast_eq_zero_iff K p _).1 this) hn.ne'
    exact (galois_poly_separable p _ hpq).squarefree
  have hnodup := (squarefree_iff_nodup_normalizedFactors hf).1 hsq
  have hdeg := sum_natDegree_normalizedFactors f
  rw [hf_def, natDegree_X_pow_sub_X hq, ← hf_def] at hdeg
  have hS : ∑ P ∈ (normalizedFactors f).toFinset, P.natDegree = Fintype.card K ^ n := by
    rw [← hdeg, sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hSeq : (normalizedFactors f).toFinset = n.divisors.biUnion (monicIrreducibleOfDegree K) := by
    ext P
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf, mem_biUnion]
    constructor
    · rintro ⟨hi, hm, hdvd⟩
      have hd : P.natDegree ∣ n :=
        hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (by rwa [Nat.card_eq_fintype_card])
      exact ⟨P.natDegree, Nat.mem_divisors.2 ⟨hd, hn.ne'⟩,
        (mem_monicIrreducibleOfDegree K).2 ⟨hm, hi, rfl⟩⟩
    · rintro ⟨d, hd, hP⟩
      obtain ⟨hm, hi, hdeg⟩ := (mem_monicIrreducibleOfDegree K).1 hP
      refine ⟨hi, hm, ?_⟩
      have := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).1
        (hdeg ▸ (Nat.mem_divisors.1 hd).1)
      rwa [Nat.card_eq_fintype_card] at this
  rw [← hS, hSeq, sum_biUnion]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_congr rfl fun P hP => ((mem_monicIrreducibleOfDegree K).1 hP).2.2, sum_const,
      smul_eq_mul, mul_comm]
  · intro d _ d' _ hdd'
    refine Finset.disjoint_left.mpr fun P hP hP' => hdd' ?_
    rw [← ((mem_monicIrreducibleOfDegree K).1 hP).2.2, ((mem_monicIrreducibleOfDegree K).1 hP').2.2]

open scoped Classical in
def placesOfDegree (d : ℕ) : Finset {P : K[X] // P.Monic ∧ Irreducible P} :=
  (monicIrreducibleOfDegree K d).subtype _

theorem mem_placesOfDegree (v : {P : K[X] // P.Monic ∧ Irreducible P}) (d : ℕ) :
    v ∈ placesOfDegree K d ↔ v.1.natDegree = d := by
  classical
  rw [placesOfDegree, Finset.mem_subtype, mem_monicIrreducibleOfDegree]
  exact ⟨fun h => h.2.2, fun h => ⟨v.2.1, v.2.2, h⟩⟩

theorem card_placesOfDegree (d : ℕ) :
    (placesOfDegree K d).card = (monicIrreducibleOfDegree K d).card := by
  classical
  rw [placesOfDegree, Finset.card_subtype, Finset.filter_true_of_mem]
  intro P hP
  obtain ⟨hm, hi, -⟩ := (mem_monicIrreducibleOfDegree K).1 hP
  exact ⟨hm, hi⟩

open scoped Classical in
def allPlacesOfDegree (d : ℕ) : Finset (Option {P : K[X] // P.Monic ∧ Irreducible P}) :=
  if d = 1 then Finset.insertNone (placesOfDegree K d)
  else (placesOfDegree K d).map Function.Embedding.some

theorem mem_allPlacesOfDegree (v : Option {P : K[X] // P.Monic ∧ Irreducible P}) (d : ℕ) :
    v ∈ allPlacesOfDegree K d ↔ (v.elim 1 fun P => P.1.natDegree) = d := by
  classical
  unfold allPlacesOfDegree
  rcases v with _ | P
  · split_ifs with h
    · simp [h]
    · simp [Ne.symm h]
  · split_ifs with h
    · simp [mem_placesOfDegree]
    · simp [mem_placesOfDegree]

theorem card_monicIrreducibleOfDegree_le (d : ℕ) :
    (monicIrreducibleOfDegree K d).card ≤ Fintype.card K ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : monicIrreducibleOfDegree K 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun P hP => ?_
      obtain ⟨-, hi, h0⟩ := (mem_monicIrreducibleOfDegree K).1 hP
      exact (Irreducible.natDegree_pos hi).ne' h0
    simp [this]
  · have h := sum_divisors_mul_card_monicIrreducibleOfDegree K hd
    have : d * (monicIrreducibleOfDegree K d).card ≤ Fintype.card K ^ d := by
      rw [← h]
      exact single_le_sum (f := fun d => d * (monicIrreducibleOfDegree K d).card)
        (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self d hd.ne')
    exact le_trans (Nat.le_mul_of_pos_left _ hd) this

end B0111
