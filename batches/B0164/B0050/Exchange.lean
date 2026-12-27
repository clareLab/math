module

public import B0050.MaximalFamily

@[expose] public section

namespace B0050

open Polynomial Module Finset

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {A : Module.End F V} {ι : Type*} [Fintype ι]

namespace CyclicDecomposition

variable (D : CyclicDecomposition A ι)

noncomputable def socleImage (y : ι → V) (k : ι) : V :=
  aeval A (D.prime k ^ (D.exponent k - 1)) (y k)

open Classical in
theorem exists_exchange_step [FiniteDimensional F V] (p : F[X]) (hpm : p.Monic)
    (hp : Irreducible p) (e : ℕ) (M : Finset ι)
    (hlt : M.card < (univ.filter (fun k => D.prime k = p ∧ D.exponent k = e)).card)
    (z : ι → V) (hz : ∀ m ∈ M, aeval A p (z m) = 0) :
    ∃ j ∈ univ.filter (fun k => D.prime k = p ∧ D.exponent k = e),
      Disjoint (socleFiltration A p e ⊔ ⨆ m ∈ M, cyclicSubspace A (z m))
        (cyclicSubspace A (D.socleGen j)) := by
  set I := univ.filter (fun k => D.prime k = p ∧ D.exponent k = e)
  set S := socleFiltration A p e
  set X := S ⊔ ⨆ m ∈ M, cyclicSubspace A (z m)
  by_contra hcon
  have hall : ∀ j ∈ I, cyclicSubspace A (D.socleGen j) ≤ X := fun j hj => by
    have hpj : D.prime j = p := (mem_filter.mp hj).2.1
    refine cyclicSubspace_le_of_not_disjoint hpm hp ?_ X
      (invariant_sup_biSup S (socleFiltration_invariant p e) _
        (fun _ _ h => apply_mem_of_mem h) M)
      (fun hd => hcon ⟨j, hj, hd⟩)
    rw [← hpj]
    exact D.aeval_prime_socleGen j
  have hle : S ⊔ ⨆ j ∈ I, cyclicSubspace A (D.socleGen j) ≤ X :=
    sup_le le_sup_left (iSup₂_le hall)
  have h1 := (D.independentModulo_socleGen p hpm hp e).finrank_eq
  have h2 : ∑ j ∈ I, finrank F (cyclicSubspace A (D.socleGen j)) = I.card * p.natDegree := by
    rw [card_eq_sum_ones, sum_mul]
    exact sum_congr rfl fun j hj => by
      rw [D.finrank_cyclicSubspace_socleGen, (mem_filter.mp hj).2.1, one_mul]
  have h3 : finrank F X ≤ finrank F S + M.card * p.natDegree := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    refine (finrank_biSup_le _ M).trans ?_
    rw [card_eq_sum_ones, sum_mul]
    exact sum_le_sum fun m hm => by rw [one_mul]; exact finrank_cyclicSubspace_le hpm (hz m hm)
  have h1' : finrank F ↥(S ⊔ ⨆ j ∈ I, cyclicSubspace A (D.socleGen j)) =
      finrank F S + I.card * p.natDegree := h2 ▸ h1
  have h4 := (Submodule.finrank_mono hle).trans h3
  rw [h1'] at h4
  have := Nat.le_of_mul_le_mul_right (show I.card * p.natDegree ≤ M.card * p.natDegree by omega)
    hp.natDegree_pos
  omega

open Classical in
theorem exists_exchange [FiniteDimensional F V] (B : Module.End F V) (L : Finset ι)
    (hL : ∀ k ∉ L, cyclicSubspace A (D.gen k) ≤ LinearMap.ker (A * B - B * A)) (T : Finset ι)
    (hTL : ∀ k ∈ T, k ∉ L)
    (hT : ∀ (p : F[X]) (e : ℕ), IndependentModulo (socleFiltration A p e)
      (fun k => cyclicSubspace A (B (D.socleGen k)))
      (univ.filter (fun k => D.prime k = p ∧ D.exponent k = e) ∩ T)) :
    ∃ y : ι → V, (∀ k ∈ T, y k = B (D.gen k)) ∧
      (∀ k ∉ T, ∃ j, D.prime j = D.prime k ∧ D.exponent j = D.exponent k ∧ y k = D.gen j) ∧
      ∀ (p : F[X]) (e : ℕ), IndependentModulo (socleFiltration A p e)
        (fun k => cyclicSubspace A (D.socleImage y k))
        (univ.filter (fun k => D.prime k = p ∧ D.exponent k = e)) := by
  have key : ∀ U : Finset ι, Disjoint U T → ∃ y : ι → V, (∀ k ∈ T, y k = B (D.gen k)) ∧
      (∀ k ∈ U, ∃ j, D.prime j = D.prime k ∧ D.exponent j = D.exponent k ∧ y k = D.gen j) ∧
      ∀ (p : F[X]) (e : ℕ), IndependentModulo (socleFiltration A p e)
        (fun k => cyclicSubspace A (D.socleImage y k))
        (univ.filter (fun k => D.prime k = p ∧ D.exponent k = e) ∩ (T ∪ U)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun k => B (D.gen k), fun k _ => rfl, fun k hk => absurd hk (notMem_empty k),
        fun p e => ?_⟩
      rw [union_empty]
      refine (hT p e).congr fun k hk => ?_
      rw [socleImage, ← D.apply_socleGen B (hL k (hTL k (mem_inter.mp hk).2))]
    | insert a U ha ih =>
      intro hdisj
      have haT : a ∉ T := disjoint_left.mp hdisj (mem_insert_self a U)
      obtain ⟨y, hyT, hyU, hyI⟩ := ih (disjoint_of_subset_left (subset_insert a U) hdisj)
      set I := univ.filter (fun k => D.prime k = D.prime a ∧ D.exponent k = D.exponent a)
      set M := I ∩ (T ∪ U)
      have haI : a ∈ I := mem_filter.mpr ⟨mem_univ a, rfl, rfl⟩
      have haM : a ∉ M := fun h => (mem_union.mp (mem_inter.mp h).2).elim haT ha
      have hMsub : M ⊆ I := inter_subset_left
      have hlt : M.card < I.card :=
        card_lt_card ⟨hMsub, fun h => haM (h haI)⟩
      have hkill : ∀ m ∈ M, aeval A (D.prime a) (D.socleImage y m) = 0 := by
        intro m hm
        obtain ⟨hmI, hmTU⟩ := mem_inter.mp hm
        obtain ⟨hmp, -⟩ := (mem_filter.mp hmI).2
        rw [← hmp]
        refine aeval_prime_aeval_pow (D.exponent_pos m) ?_
        rcases mem_union.mp hmTU with hmT | hmU
        · rw [hyT m hmT]
          exact D.aeval_gen_apply_eq_zero B (hL m (hTL m hmT))
        · obtain ⟨j, hjp, hje, hyj⟩ := hyU m hmU
          rw [hyj, ← hjp, ← hje]
          exact D.aeval_gen j
      obtain ⟨j, hjI, hjd⟩ := D.exists_exchange_step (D.prime a) (D.monic a) (D.irreducible a)
        (D.exponent a) M hlt (D.socleImage y) hkill
      obtain ⟨hjp, hje⟩ := (mem_filter.mp hjI).2
      have hcongr : ∀ k, k ≠ a →
          D.socleImage (Function.update y a (D.gen j)) k = D.socleImage y k := fun k hk => by
        simp only [socleImage, Function.update_of_ne hk]
      refine ⟨Function.update y a (D.gen j), fun k hk => ?_, fun k hk => ?_, fun p e => ?_⟩
      · rw [Function.update_of_ne (fun h : k = a => haT (h ▸ hk))]
        exact hyT k hk
      · rcases mem_insert.mp hk with rfl | hk
        · exact ⟨j, hjp, hje, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne (fun h : k = a => ha (h ▸ hk))]
          exact hyU k hk
      · by_cases hpe : D.prime a = p ∧ D.exponent a = e
        · obtain ⟨rfl, rfl⟩ := hpe
          have hset : univ.filter (fun k => D.prime k = D.prime a ∧ D.exponent k = D.exponent a) ∩
              (T ∪ insert a U) = insert a M := by
            ext k
            simp only [M, mem_inter, mem_union, mem_insert]
            constructor
            · rintro ⟨hkI, hk | rfl | hk⟩
              · exact Or.inr ⟨hkI, Or.inl hk⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hkI, Or.inr hk⟩
            · rintro (rfl | ⟨hkI, hk | hk⟩)
              · exact ⟨haI, Or.inr (Or.inl rfl)⟩
              · exact ⟨hkI, Or.inl hk⟩
              · exact ⟨hkI, Or.inr (Or.inr hk)⟩
          rw [hset]
          refine IndependentModulo.insert_of_disjoint haM ((hyI _ _).congr fun k hk => by
            rw [hcongr k (fun h : k = a => haM (h ▸ hk))]) ?_
          have hsa : D.socleImage (Function.update y a (D.gen j)) a = D.socleGen j := by
            simp only [socleImage, socleGen, Function.update_self, hjp, hje]
          have hsup :
              (⨆ m ∈ M, cyclicSubspace A (D.socleImage (Function.update y a (D.gen j)) m)) =
              ⨆ m ∈ M, cyclicSubspace A (D.socleImage y m) :=
            iSup_congr fun m => iSup_congr fun hm => by
              rw [hcongr m (fun h : m = a => haM (h ▸ hm))]
          rw [hsa, hsup]
          exact hjd
        · have hset :
              univ.filter (fun k => D.prime k = p ∧ D.exponent k = e) ∩ (T ∪ insert a U) =
              univ.filter (fun k => D.prime k = p ∧ D.exponent k = e) ∩ (T ∪ U) := by
            ext k
            simp only [mem_inter, mem_union, mem_insert, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hk, hk' | rfl | hk'⟩
              · exact ⟨hk, Or.inl hk'⟩
              · exact absurd hk hpe
              · exact ⟨hk, Or.inr hk'⟩
            · rintro ⟨hk, hk' | hk'⟩
              · exact ⟨hk, Or.inl hk'⟩
              · exact ⟨hk, Or.inr (Or.inr hk')⟩
          rw [hset]
          refine (hyI p e).congr fun k hk => ?_
          have hk' := (mem_filter.mp (mem_inter.mp hk).1).2
          rw [hcongr k (fun h : k = a => hpe (h ▸ hk'))]
  obtain ⟨y, hyT, hyU, hyI⟩ := key (univ \ T) disjoint_sdiff_self_left
  refine ⟨y, hyT, fun k hk => hyU k (mem_sdiff.mpr ⟨mem_univ k, hk⟩), fun p e => ?_⟩
  have h := hyI p e
  rwa [union_sdiff_of_subset (subset_univ T), inter_univ] at h

end CyclicDecomposition

end B0050
