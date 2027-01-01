module

public import B0199.Moment.Algebra.Replacement

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {T : AddSubgroup (SpaceP p n)} {S : Type} [Fintype S] [DecidableEq S]

set_option linter.deprecated false in
theorem lamInv_pow_lam_pow_succ (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (j : ℕ)
    {x : SpaceP p n} (hx : x ∈ lamPowSet Z T (j + 1)) : (lamInv Z ^ j) x ∈ lamPowSet Z T 1 := by
  obtain ⟨y, hy, hyy⟩ := hx
  simp only [LinearMap.toAddMonoidHom_coe] at hyy
  rw [← hyy, pow_succ, Module.End.mul_apply, lamInv_pow_apply hZ]
  exact ⟨y, hy, by simp⟩

set_option linter.unusedSectionVars false in
theorem filter_empty_union (J : Finset S) :
    J.powerset.filter (fun K' => ∅ ∪ K' = J) = {J} := by
  ext K'
  simp only [mem_filter, mem_powerset, empty_union, mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨le_rfl, rfl⟩

theorem mobius_cube_split (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {A : Module.End ℚ_[p] (SpaceP p n)} (hA : ∀ x ∈ T, A x ∈ T) (hc : Commute A Z)
    (w : S → ℤ[X]) (X' : Cube S → SpaceP p n) (J : Finset S) {j : ℕ}
    (hJ : mobius X' J ∈ lamPowSet Z T j)
    (hlow : ∀ K ⊆ J, K ≠ J → mobius X' K ∈ lamPowSet Z T K.card) (hjJ : j < J.card) :
    mobius (fun ε => cubeOperator Z A w ε (X' ε)) J - A (mobius X' J) ∈
      lamPowSet Z T (j + 1) := by
  rw [mobius_cubeOperator, ← add_sum_erase _ _ (empty_mem_powerset J), filter_empty_union,
    sum_singleton, prod_empty, map_one, mul_one, add_sub_cancel_left]
  refine (lamPowSet Z T (j + 1)).sum_mem fun K hK => (lamPowSet Z T (j + 1)).sum_mem
    fun K' hK' => ?_
  rw [mem_erase, mem_powerset] at hK
  rw [mem_filter, mem_powerset] at hK'
  have hKc : 1 ≤ K.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hK.1)
  by_cases hKJ : K' = J
  · subst hKJ
    exact lamPowSet_mono hT (by omega) (term_mem hZ hT hA hc w K hJ)
  · have hu := card_union_le K K'
    rw [hK'.2] at hu
    exact lamPowSet_mono hT (by omega) (term_mem hZ hT hA hc w K (hlow K' hK'.1 hKJ))

set_option linter.deprecated false in
theorem boxDivisibilityCore : BoxDivisibilityCore := by
  intro p _ n Z T S _ _ G _ N hZ hT
  refine ⟨fun A w X J => mobius_cubeOperator Z A w X J, ?_⟩
  intro A w c hA hc hcT hcoc hone hsep
  have main : ∀ k (J : Finset S), J.card = k → k ≤ N → ∀ g,
      mobius (fun ε => c ε g) J ∈ lamPowSet Z T J.card := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro J hJk hkN
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · intro g
        rw [hJk, hk0, lamPowSet_zero]
        exact mobius_mem (fun ε => hcT ε g) J
      · have hlow : ∀ g, ∀ K ⊆ J, K ≠ J → mobius (fun ε => c ε g) K ∈ lamPowSet Z T K.card := by
          intro g K hK hne
          have hlt : K.card < k := hJk ▸ card_lt_card (ssubset_of_subset_of_ne hK hne)
          exact ih K.card hlt K rfl (by omega) g
        have step : ∀ j, 1 ≤ j → j ≤ k → ∀ g, mobius (fun ε => c ε g) J ∈ lamPowSet Z T j := by
          intro j hj1 hjk
          induction j with
          | zero => omega
          | succ j ihj =>
            rcases Nat.eq_zero_or_pos j with hj0 | hj0
            · subst hj0
              exact hone J (nonempty_iff_ne_empty.mpr (by
                rintro rfl
                simp at hJk
                omega))
            · have hjJ : ∀ g, mobius (fun ε => c ε g) J ∈ lamPowSet Z T j :=
                ihj hj0 (by omega)
              refine hsep J j hj0 (by omega) (by omega) hjJ (fun g h => ?_)
              have hdef : mobius (fun ε => c ε (g * h)) J - mobius (fun ε => c ε g) J -
                  mobius (fun ε => cubeOperator Z (A g) (w g) ε (c ε h)) J ∈
                    lamPowSet Z T N := by
                have := mobius_mem (fun ε => hcoc ε g h) J
                rwa [show (fun ε => c ε (g * h) - c ε g - cubeOperator Z (A g) (w g) ε (c ε h)) =
                  (fun ε => c ε (g * h)) - (fun ε => c ε g) -
                    (fun ε => cubeOperator Z (A g) (w g) ε (c ε h)) from rfl,
                  mobius_sub, mobius_sub] at this
              have hsplit := mobius_cube_split hZ hT (hA g) (hc g) (w g) (fun ε => c ε h) J
                (hjJ h) (hlow h) (by omega)
              have hsum : mobius (fun ε => c ε (g * h)) J - mobius (fun ε => c ε g) J -
                  A g (mobius (fun ε => c ε h) J) ∈ lamPowSet Z T (j + 1) := by
                have e : mobius (fun ε => c ε (g * h)) J - mobius (fun ε => c ε g) J -
                    A g (mobius (fun ε => c ε h) J) =
                    (mobius (fun ε => c ε (g * h)) J - mobius (fun ε => c ε g) J -
                      mobius (fun ε => cubeOperator Z (A g) (w g) ε (c ε h)) J) +
                    (mobius (fun ε => cubeOperator Z (A g) (w g) ε (c ε h)) J -
                      A g (mobius (fun ε => c ε h) J)) := by abel
                rw [e]
                exact (lamPowSet Z T (j + 1)).add_mem (lamPowSet_mono hT (by omega) hdef) hsplit
              have := lamInv_pow_lam_pow_succ hZ j hsum
              rwa [map_sub, map_sub, ← Module.End.mul_apply (lamInv Z ^ j) (A g),
                ← ((commute_lamInv hZ (hc g)).pow_right j).eq, Module.End.mul_apply] at this
        intro g
        rw [hJk]
        exact step k hk0 le_rfl g
  intro J hJ g
  exact main J.card J rfl hJ g

theorem defectDivisibility : DefectDivisibility := by
  intro p _ n Z T S _ _ G _ hZ hT A w c hA hc hcT htop hface
  have h1 : ∀ g h, mobius (fun ε => c ε (g * h) - c ε g -
      cubeOperator Z (A g) (w g) ε (c ε h)) univ ∈ lamPowSet Z T (Fintype.card S) := by
    intro g h
    rw [show (fun ε => c ε (g * h) - c ε g - cubeOperator Z (A g) (w g) ε (c ε h)) =
      (fun ε => c ε (g * h)) - (fun ε => c ε g) -
        (fun ε => cubeOperator Z (A g) (w g) ε (c ε h)) from rfl,
      mobius_sub, mobius_sub, htop, htop, sub_self, zero_sub, mobius_cubeOperator]
    refine (lamPowSet Z T _).neg_mem ((lamPowSet Z T _).sum_mem fun K _ =>
      (lamPowSet Z T _).sum_mem fun K' hK' => ?_)
    rw [mem_filter] at hK'
    by_cases hK : K' = univ
    · rw [hK, htop, map_zero]
      exact (lamPowSet Z T _).zero_mem
    · have hu := card_union_le K K'
      rw [hK'.2, card_univ] at hu
      exact lamPowSet_mono hT hu (term_mem hZ hT (hA g) (hc g) (w g) K (hface K' hK h))
  refine ⟨h1, fun N hN hcor g h => ?_⟩
  set d := fun ε => c ε (g * h) - c ε g - cubeOperator Z (A g) (w g) ε (c ε h) with hd
  have e : mobius d univ = d (fun _ => true) +
      ∑ ε ∈ univ.erase (fun _ => true),
        ((-1 : ℤ) ^ (Fintype.card S - (cornerSet ε).card)) • d ε := by
    rw [mobius, filter_true_of_mem (fun ε _ => subset_univ _), card_univ,
      ← add_sum_erase _ _ (mem_univ (fun _ => true))]
    congr 1
    have : cornerSet (fun _ : S => true) = univ := by
      ext s
      simp [cornerSet]
    rw [this, card_univ, Nat.sub_self, pow_zero, one_smul]
  have hmem := lamPowSet_mono hT hN (h1 g h)
  rw [e] at hmem
  have hrest : ∑ ε ∈ univ.erase (fun _ => true),
      ((-1 : ℤ) ^ (Fintype.card S - (cornerSet ε).card)) • d ε ∈ lamPowSet Z T N :=
    (lamPowSet Z T N).sum_mem fun ε hε =>
      (lamPowSet Z T N).zsmul_mem (hcor ε (mem_erase.mp hε).1 g h) _
  have := (lamPowSet Z T N).sub_mem hmem hrest
  rwa [add_sub_cancel_right] at this

theorem prefixUniquenessAbstract : PrefixUniquenessAbstract := by
  refine ⟨?_, ?_⟩
  · intro G _ R _ V _ _ P _ ρ η E hE F F' hF hF' h0 hmem
    have main : ∀ k (J : Finset P), J.card = k → (fun g => F g J) = (fun g => F' g J) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro J hJ
        rcases J.eq_empty_or_nonempty with rfl | hne
        · funext g
          exact h0 g
        · have hδ : (fun g => F g J - F' g J) ∈ E :=
            E.sub_mem (hmem J hne).1 (hmem J hne).2
          have hcoc : ∀ g h, (fun g => F g J - F' g J) (g * h) =
              (fun g => F g J - F' g J) g + ρ g ((fun g => F g J - F' g J) h) := by
            intro g h
            simp only
            rw [hF g h, hF' g h, Pi.add_apply, Pi.add_apply, sqAct, sqAct,
              ← add_sum_erase _ _ (empty_mem_powerset J),
              ← add_sum_erase _ _ (empty_mem_powerset J)]
            have hz : ∀ K ∈ J.powerset.erase ∅, (∏ i ∈ K, η g i) • ρ g (F h (J \ K)) =
                (∏ i ∈ K, η g i) • ρ g (F' h (J \ K)) := by
              intro K hK
              rw [mem_erase, mem_powerset] at hK
              have hlt : (J \ K).card < k := by
                rw [← hJ]
                exact card_lt_card (sdiff_ssubset hK.2 (nonempty_iff_ne_empty.mpr hK.1))
              have := congrFun (ih _ hlt (J \ K) rfl) h
              rw [this]
            rw [sum_congr rfl hz]
            simp only [prod_empty, one_smul, sdiff_empty, map_sub]
            abel
          have := hE _ hδ hcoc
          funext g
          exact sub_eq_zero.mp (congrFun this g)
    funext g J
    exact congrFun (main J.card J rfl) g
  · intro p _ n Z T S _ _ G _ N hZ hT A w c hA hc hcT hnorm hcoc g h J hJ
    have hBC := (booleanCoefficients p n Z T S hZ hT).2 (A g) (w g) (hA g) (hc g)
      (fun ε => c ε h) (fun ε => hcT ε h) (hnorm h)
    rw [← hBC.2.2]
    simp only [residueB]
    set d := fun ε => c ε (g * h) - c ε g - cubeOperator Z (A g) (w g) ε (c ε h) with hd
    have hsplit : (fun ε => c ε (g * h)) = (fun ε => c ε g) +
        (fun ε => cubeOperator Z (A g) (w g) ε (c ε h)) + d := by
      funext ε
      simp only [hd, Pi.add_apply]
      abel
    have hdm : mobius d J ∈ lamPowSet Z T (J.card + 1) :=
      lamPowSet_mono hT (by omega) (mobius_mem (fun ε => hcoc ε g h) J)
    rw [hsplit, mobius_add, mobius_add, map_add, map_add,
      toResidue_add (T.add_mem ((mem_lamPowSet hZ _ _).mp (hnorm g J))
        ((mem_lamPowSet hZ _ _).mp (hBC.2.1 J)))
        ((mem_lamPowSet hZ _ _).mp (lamPowSet_mono hT (Nat.le_succ _) hdm)),
      toResidue_add ((mem_lamPowSet hZ _ _).mp (hnorm g J)) ((mem_lamPowSet hZ _ _).mp (hBC.2.1 J)),
      toResidue_eq_zero hT (lamInv_pow_lam_pow_succ hZ _ hdm), add_zero]

end B0199.Moment.Algebra
