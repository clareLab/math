module

public import B0075.Rank.StructureTheorem

@[expose] public section

namespace B0075

open Finset Function Labelling

open scoped Classical

def iteratedDiff {V G : Type*} [AddCommGroup V] [AddCommGroup G] :
    {m : ℕ} → (Fin m → V) → (Fin m → ℕ) → (V → G) → V → G
  | 0, _, _, f => f
  | _ + 1, u, b, f => iteratedDiff (Fin.tail u) (Fin.tail b) ((fwdDiff (u 0))^[b 0] f)

variable {V G : Type} [AddCommGroup V] [AddCommGroup G]

theorem iteratedDiff_zero_fun : ∀ {m : ℕ} (u : Fin m → V) (b : Fin m → ℕ),
    iteratedDiff u b (fun _ : V => (0 : G)) = fun _ => 0
  | 0, _, _ => rfl
  | m + 1, u, b => by
    show iteratedDiff (Fin.tail u) (Fin.tail b) ((fwdDiff (u 0))^[b 0] fun _ => (0 : G)) = _
    rw [iterate_fixed (by funext y; simp [fwdDiff])]
    exact iteratedDiff_zero_fun _ _

theorem iteratedDiff_zero_index : ∀ {m : ℕ} (u : Fin m → V) (f : V → G),
    iteratedDiff u (fun _ => 0) f = f
  | 0, _, _ => rfl
  | m + 1, u, f => by
    show iteratedDiff (Fin.tail u) (fun _ => 0) ((fwdDiff (u 0))^[0] f) = f
    rw [iterate_zero, id_eq]
    exact iteratedDiff_zero_index _ _

theorem IsNonclassicalPoly.iteratedDiff_eq_zero : ∀ {m E : ℕ} {f : V → G},
    IsNonclassicalPoly E f → ∀ (u : Fin m → V) (b : Fin m → ℕ), E < ∑ i, b i →
      ∀ y, B0075.iteratedDiff u b f y = 0
  | 0, E, f, _, u, b, hb, y => by simp at hb
  | m + 1, E, f, hf, u, b, hb, y => by
    show B0075.iteratedDiff (Fin.tail u) (Fin.tail b)
      ((_root_.fwdDiff (u 0))^[b 0] f) y = 0
    rw [Fin.sum_univ_succ] at hb
    by_cases h0 : E < b 0
    · have : (_root_.fwdDiff (u 0))^[b 0] f = fun _ => 0 :=
        funext fun z => fwdDiff_iter_eq_zero hf _ h0 z
      rw [this, iteratedDiff_zero_fun]
    · exact (hf.iterate_fwdDiff (u 0) (b 0)).iteratedDiff_eq_zero (Fin.tail u) (Fin.tail b)
        (by simp only [Fin.tail]; omega) y

theorem IsNonclassicalPoly.iteratedDiff : ∀ {m E : ℕ} {f : V → G},
    IsNonclassicalPoly E f → ∀ (u : Fin m → V) (b : Fin m → ℕ),
      IsNonclassicalPoly (E - ∑ i, b i) (B0075.iteratedDiff u b f)
  | 0, E, f, hf, u, b => by
    show IsNonclassicalPoly (E - ∑ i : Fin 0, b i) f
    simpa using hf
  | m + 1, E, f, hf, u, b => by
    show IsNonclassicalPoly _ (B0075.iteratedDiff (Fin.tail u) (Fin.tail b)
      ((_root_.fwdDiff (u 0))^[b 0] f))
    have := (hf.iterate_fwdDiff (u 0) (b 0)).iteratedDiff (Fin.tail u) (Fin.tail b)
    rwa [Fin.sum_univ_succ, ← Nat.sub_sub]

theorem add_sum_nsmul_eq : ∀ {m : ℕ} (f : V → G) (u : Fin m → V) (a : Fin m → ℕ) (y : V),
    f (y + ∑ i, a i • u i) = ∑ b ∈ Fintype.piFinset (fun i => range (a i + 1)),
      (∏ i, (a i).choose (b i)) • iteratedDiff u b f y
  | 0, f, u, a, y => by simp [iteratedDiff]
  | m + 1, f, u, a, y => by
    rw [Fin.sum_univ_succ, add_comm (a 0 • u 0), ← add_assoc,
      shift_eq_sum_fwdDiff_iter (u 0) f (a 0)]
    rw [sum_congr rfl fun k _ => by
      rw [add_sum_nsmul_eq ((fwdDiff (u 0))^[k] f) (fun i => u i.succ) (fun i => a i.succ) y,
        smul_sum]]
    rw [← sum_product']
    refine sum_nbij' (fun x => Fin.cons x.1 x.2) (fun b => (b 0, Fin.tail b)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, b'⟩ hkb
      rw [mem_product] at hkb
      rw [Fintype.mem_piFinset]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hkb.1
      · simpa using Fintype.mem_piFinset.1 hkb.2 j
    · intro b hb
      rw [Fintype.mem_piFinset] at hb
      exact mem_product.2 ⟨hb 0, Fintype.mem_piFinset.2 fun j => hb j.succ⟩
    · rintro ⟨k, b'⟩ _
      simp
    · intro b _
      exact Fin.cons_self_tail b
    · rintro ⟨k, b'⟩ _
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul]
      rfl

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

theorem isNonclassicalPoly_one_of_hom (φ : (Fin n → ZMod p) →+ UnitAddCircle) :
    IsNonclassicalPoly 1 (fun x => φ x) := fun h x => by
  rw [← Fin.cons_self_tail h, cubeDiff_cons]
  have : fwdDiff (h 0) (fun x => φ x) = fun _ => φ (h 0) := by
    funext y
    simp [fwdDiff]
  rw [this, cubeDiff_eq_mixedDiff]
  exact mixedDiff_const _ _ ⟨0, mem_univ _⟩ _

theorem exists_function_of_structure {E : ℕ} (hE : 2 ≤ E) (P : (Fin n → ZMod p) → UnitAddCircle)
    (hP : IsNonclassicalPoly E P) (L : Finset (Module.Dual (ZMod p) (Fin n → ZMod p))) {mq : ℕ}
    (Q : Fin mq → BinomialTerm (Fin n → ZMod p)) (z : Fin mq → ℤ)
    (Lo : (Fin n → ZMod p) → UnitAddCircle) (hQ : ∀ j, (Q j).Admissible p ∧ (Q j).degreeBound p = E)
    (hLo : IsNonclassicalPoly (E - 1) Lo)
    (hPx : ∀ x ∈ kernel L, P x = Lo x + ∑ j, z j • (Q j).toFun p x) :
    ∃ (m : ℕ) (F₀ : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      m ≤ L.card + (L.card + 1) ^ E + 1 + mq * E ∧ (∀ i, IsNonclassicalPoly (E - 1) (F₀ i)) ∧
      ∀ x, P x = F fun i => F₀ i x := by
  obtain ⟨π, u, hπ0, hπid, hdec⟩ := exists_projection (K := ZMod p) L
  have hπW : ∀ x, π x ∈ kernel L := fun x ℓ hℓ => hπ0 ℓ hℓ x
  set m := L.card
  let eL : Fin m ≃ L := L.equivFin.symm
  let ℓ : Fin m → Module.Dual (ZMod p) (Fin n → ZMod p) := fun t => (eL t : _)
  let uu : Fin m → Fin n → ZMod p := fun t => u (eL t)
  let B := (Fintype.piFinset fun _ : Fin m => range (E + 1)).filter
    (fun b => ∑ i, b i ≤ E ∧ b ≠ fun _ => 0)
  have hsub : B ⊆ (Fintype.piFinset fun _ : Fin m => range (E + 1)).filter
      (fun b => ∑ i, b i ≤ E) := fun b hb =>
    mem_filter.2 ⟨(mem_filter.1 hb).1, (mem_filter.1 hb).2.1⟩
  have hB : B.card ≤ (m + 1) ^ E := (card_le_card hsub).trans (by
    have := card_filter_sum_le_pow (Λ := Fin m) E (E + 1)
    rw [Fintype.card_fin] at this
    convert this)
  choose G hG hGx using fun j => BinomialTerm.exists_lower_degree_factors (hQ j).1
  let I := Fin m ⊕ ({b // b ∈ B} ⊕ (Unit ⊕ (Σ j : Fin mq, Fin (Q j).M)))
  let inp : I → (Fin n → ZMod p) → UnitAddCircle := fun i => match i with
    | Sum.inl t => fun x => ZMod.toAddCircle (ℓ t x)
    | Sum.inr (Sum.inl b) => fun x => iteratedDiff uu b.1 P (π x)
    | Sum.inr (Sum.inr (Sum.inl _)) => fun x => Lo (π x)
    | Sum.inr (Sum.inr (Sum.inr ⟨j, i⟩)) => fun x => G j i (π x)
  have hdeg : ∀ i, IsNonclassicalPoly (E - 1) (inp i) := by
    intro i
    match i with
    | Sum.inl t =>
      exact (isNonclassicalPoly_one_of_hom
        ((ZMod.toAddCircle (N := p)).comp (ℓ t).toAddMonoidHom)).mono (by omega)
    | Sum.inr (Sum.inl b) =>
      have hb := (mem_filter.1 b.2).2
      have hpos : 1 ≤ ∑ i, b.1 i := by
        by_contra h0
        apply hb.2
        funext i
        have := single_le_sum (fun j _ => Nat.zero_le (b.1 j)) (mem_univ i)
        omega
      have := (hP.iteratedDiff uu b.1).comp_addMonoidHom π.toAddMonoidHom 0
      simp only [add_zero] at this
      exact this.mono (by omega)
    | Sum.inr (Sum.inr (Sum.inl _)) =>
      have := hLo.comp_addMonoidHom π.toAddMonoidHom 0
      simp only [add_zero] at this
      exact this
    | Sum.inr (Sum.inr (Sum.inr ⟨j, i⟩)) =>
      have := (hG j i).comp_addMonoidHom π.toAddMonoidHom 0
      simp only [add_zero] at this
      rwa [(hQ j).2] at this
  have hdet : ∀ x x', (∀ i, inp i x = inp i x') → P x = P x' := by
    intro x x' hxx
    have hℓ : ∀ t, ℓ t x = ℓ t x' := fun t => ZMod.toAddCircle_injective _ (hxx (Sum.inl t))
    have hsplit : ∀ y, y = π y + ∑ t, (ℓ t y).val • uu t := by
      intro y
      conv_lhs => rw [hdec y]
      congr 1
      rw [← Equiv.sum_comp eL]
      refine sum_congr rfl fun t _ => ?_
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    have hexp : ∀ y, P y = ∑ b ∈ Fintype.piFinset (fun i => range ((ℓ i y).val + 1)),
        (∏ i, (ℓ i y).val.choose (b i)) • iteratedDiff uu b P (π y) := by
      intro y
      conv_lhs => rw [hsplit y]
      exact add_sum_nsmul_eq P uu _ (π y)
    rw [hexp x, hexp x']
    simp only [hℓ]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    by_cases hbig : E < ∑ i, b i
    · rw [hP.iteratedDiff_eq_zero uu b hbig, hP.iteratedDiff_eq_zero uu b hbig]
    by_cases hb0 : b = fun _ => 0
    · subst hb0
      rw [iteratedDiff_zero_index, hPx _ (hπW x), hPx _ (hπW x')]
      congr 1
      · exact hxx (Sum.inr (Sum.inr (Sum.inl ())))
      · refine sum_congr rfl fun j _ => ?_
        rw [hGx j (π x) (π x') fun i => hxx (Sum.inr (Sum.inr (Sum.inr ⟨j, i⟩)))]
    · have hbB : b ∈ B := by
        refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, by omega, hb0⟩
        have := single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i)
        omega
      exact hxx (Sum.inr (Sum.inl ⟨b, hbB⟩))
  let eI := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => inp (eI.symm i),
    fun w => if h : ∃ x, ∀ i, inp i x = w (eI i) then P h.choose else 0, ?_, fun i => hdeg _,
    fun x => ?_⟩
  · simp only [I, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_unit,
      Fintype.card_sigma]
    have hM : ∑ j : Fin mq, (Q j).M ≤ mq * E := by
      calc ∑ j : Fin mq, (Q j).M ≤ ∑ _j : Fin mq, E := sum_le_sum fun j _ => by
            have := BinomialTerm.card_le_degreeBound (hQ j).1
            rw [(hQ j).2] at this
            exact this
        _ = mq * E := by simp
    omega
  · beta_reduce
    split_ifs with h
    · exact hdet _ _ fun i => by rw [h.choose_spec i]; simp
    · exact absurd ⟨x, fun i => by simp⟩ h

theorem nonclassicalPolynomialRank :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (n R : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle)
      (T : (Fin (d + 1) → Fin n → ZMod p) → ZMod p),
      IsNonclassicalPoly (d + 1) P → PartitionRankLE T R →
      (∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h)) →
      ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
        (F : (Fin m → UnitAddCircle) → UnitAddCircle),
        m ≤ C * (1 + R) ^ C ∧ (∀ i, IsNonclassicalPoly d (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun p _ n R P T _ hT hTP => ?_⟩
    obtain ⟨ι, _, t, -, ht, hTe⟩ := decompOn_of_partitionRankLE hT (Set.univ : Set (Fin n → ZMod p))
    have hι : IsEmpty ι := ⟨fun a => by
      have h1 := (ht a).1.part.card_le
      have h2 := (ht a).2
      rw [card_univ, Fintype.card_fin] at h1
      omega⟩
    have hT0 : ∀ h, T h = 0 := fun h => by
      rw [hTe h fun _ => Set.mem_univ _]
      simp
    refine ⟨0, fun i => i.elim0, fun _ => P 0, by simp, fun i => i.elim0, fun x => ?_⟩
    have h1 : cubeDiff P (Fin.cons x Fin.elim0 : Fin (0 + 1) → Fin n → ZMod p) 0 =
        P (0 + x) - P 0 := by
      rw [cubeDiff_cons, cubeDiff_eq_mixedDiff, univ_eq_empty, mixedDiff_empty]
      rfl
    rw [hTP, hT0, map_zero, zero_add] at h1
    exact (sub_eq_zero.1 h1.symm)
  · obtain ⟨Cs, hCs⟩ := exists_structure (d + 1)
    have hS := hCs (d + 1) (by omega) le_rfl
    let C2 := (d + 2) * (1 + Cs) ^ (d + 2) + Cs * (d + 2)
    let C4 := Cs * (d + 1) + Cs + (d + 1)
    refine ⟨Cs + C2 + 1 + C4, fun p _ n R P T hP hT hTP => ?_⟩
    have hTd := decompOn_of_partitionRankLE hT (Set.univ : Set (Fin n → ZMod p))
    obtain ⟨L, mq, Q, z, Lo, hL, hmq, hQ, hLo, hPx⟩ := hS p n P T R hP hTP hTd
    obtain ⟨m, F₀, F, hm, hF₀, hF⟩ :=
      exists_function_of_structure (by omega) P hP L Q z Lo hQ hLo hPx
    refine ⟨m, F₀, F, hm.trans ?_, fun i => by simpa using hF₀ i, hF⟩
    have h2 : (L.card + 1) ^ (d + 1) ≤ polyBound C2 R := by
      rw [add_comm]
      exact (pow_le_polyBound _ _).trans (polyBound_comp hL)
    exact polyBound_add (polyBound_add (polyBound_add hL h2) (le_polyBound_const 1 R))
      (polyBound_mul hmq (le_polyBound_const (d + 1) R))

end B0075
