module

public import B0198.Moment.Cube.CubePhaseAssembly
public import B0198.Moment.Cube.RepresentativeTransfer
public import B0198.Moment.Cube.FixedPrefix

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

section Characters

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem quadraticCharacter_of_bit (a : SquareClass F) (g : Gal(L/F)) :
    quadraticCharacter L a g = if quadraticBit L a g = 0 then 1 else -1 := by
  apply Units.ext
  rw [quadraticCharacter_coe]
  split_ifs <;> simp

theorem even_of_bit (a : SquareClass F) (q : PrimeIdeal F) (hq : (2 : 𝓞 F) ∉ q.asIdeal)
    (h : quadraticBit L a (selTau L q) = 0) : Even (ord q (Quotient.out a)) := by
  by_contra hodd
  have h1 := (quadraticBit_selTau_eq_one_iff (L := L) a q hq).mpr hodd
  rw [h] at h1
  exact zero_ne_one h1

theorem zmod_two_eq_ite (x : ZMod 2) : x = if decide (x = 1) then 1 else 0 := by
  revert x
  decide

end Characters

theorem cornerBit_prefix {k : ℕ} (ε : Local.Corner k) (w : Local.CubeGroup k) (i₀ : Fin k)
    (h1 : ∀ i, i ≠ i₀ → w.1 i = 0) (h2 : w.2.1 = 0) (h3 : w.2.2 = 0) :
    cornerBit ε w = if ε.1 i₀ then w.1 i₀ else 0 := by
  unfold cornerBit
  rw [h2, h3, Finset.sum_eq_single i₀ (fun i _ hi => by rw [h1 i hi]; split_ifs <;> rfl)
    (by simp)]
  split_ifs <;> simp

theorem cornerBit_first {k : ℕ} (ε : Local.Corner k) (w : Local.CubeGroup k) (h1 : w.1 = 0)
    (h3 : w.2.2 = 0) : cornerBit ε w = if ε.2.1 then w.2.1 else 0 := by
  unfold cornerBit
  rw [h1, h3]
  simp

theorem cornerBit_second {k : ℕ} (ε : Local.Corner k) (w : Local.CubeGroup k) (h1 : w.1 = 0)
    (h2 : w.2.1 = 0) : cornerBit ε w = if ε.2.2 then w.2.2 else 0 := by
  unfold cornerBit
  rw [h1, h2]
  simp

variable {D : Datum}

namespace CubeFrame

variable {fr : CubeFrame D}

theorem twistDifference_selTau_left (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {p q : PrimeIdeal D.F} (hp : p ∉ enlargedSet D)
    (hq : q ∉ enlargedSet D) (hpq : p ≠ q) : twistDifference fr.d p q (selTau D.L p) = 1 := by
  unfold twistDifference
  rw [fr.sectionScalar_selTau_ne hS hsec hp hq (Ne.symm hpq),
    fr.sectionScalar_selTau_self hS hsec hp]
  decide

theorem twistDifference_selTau_right (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {p q : PrimeIdeal D.F} (hp : p ∉ enlargedSet D)
    (hq : q ∉ enlargedSet D) (hpq : p ≠ q) : twistDifference fr.d p q (selTau D.L q) = 1 := by
  unfold twistDifference
  rw [fr.sectionScalar_selTau_ne hS hsec hq hp hpq, fr.sectionScalar_selTau_self hS hsec hq]
  decide

theorem twistDifference_selTau_other (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {p q r : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (hq : q ∉ enlargedSet D) (hr : r ∉ enlargedSet D) (hrp : r ≠ p)
    (hrq : r ≠ q) : twistDifference fr.d p q (selTau D.L r) = 0 := by
  unfold twistDifference
  rw [fr.sectionScalar_selTau_ne hS hsec hr hq (Ne.symm hrq),
    fr.sectionScalar_selTau_ne hS hsec hr hp (Ne.symm hrp), sub_self]

theorem quadraticBit_twistAt_selTau_position (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) (t : ActiveTuple fr.k D.F)
    (ht : fr.IsAdmissible t) (y : Fin fr.k ⊕ Bool) :
    quadraticBit D.L (fr.twistAt t) (selTau D.L (positionPrime t y)) = 1 := by
  have hqS := positionPrime_not_mem ht y
  have hqI := positionPrime_not_inactive ht y
  have hq2 := odd_of_not_mem_enlargedSet hS hqS
  have hin := (selTau_spec (L := D.L) (positionPrime t y) hq2).1
  have hbase : quadraticBit D.L fr.base (selTau D.L (positionPrime t y)) = 0 := by
    rw [quadraticBit_eq_zero_iff]
    refine quadraticCharacter_inertia_of_even _ _ hq2 ?_ hin
    by_contra hodd
    apply hqI
    have hmem : positionPrime t y ∈ oddSupport (enlargedSet D) fr.base := ⟨hqS, hodd⟩
    rw [ht.2.2.2.2] at hmem
    exact Finset.mem_coe.mp hmem
  have zero : ∀ y', y' ≠ y →
      sectionScalar fr.d (positionPrime t y') 1 (selTau D.L (positionPrime t y)) = 0 :=
    fun y' hy' => fr.sectionScalar_selTau_ne hS hsec hqS (positionPrime_not_mem ht y')
      (positionPrime_ne ht hy')
  have one : sectionScalar fr.d (positionPrime t y) 1 (selTau D.L (positionPrime t y)) = 1 :=
    fr.sectionScalar_selTau_self hS hsec hqS
  rw [fr.quadraticBit_twistAt_position hS hsec ht, hbase,
    Finset.sum_eq_single y (fun y' _ hy' => zero y' hy') (by simp), one, zero_add]

end CubeFrame

end B0198.Moment.Cube
