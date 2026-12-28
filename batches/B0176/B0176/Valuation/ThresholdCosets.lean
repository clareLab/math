module

public import B0176.Valuation.Approximation

@[expose] public section

noncomputable section

namespace B0176.Series

universe u v w

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)} {T : Set Γ}

def CofinalCoset (T : Set Γ) : Prop :=
  ∃ (D : AddSubgroup Γ) (η : Γ), (∀ δ ∈ D, ∃ t ∈ T, η + δ ≤ t) ∧
    ∀ t ∈ T, ∃ δ ∈ D, t ≤ η + δ

theorem constantImage_mono {δ ε : Γ} (hle : δ ≤ ε) (j : Fin r) :
    constantImage P v ε j ≤ constantImage P v δ j := by
  rintro _ ⟨u, hu, h0, rfl⟩
  exact ⟨u, hu.mono hle, h0, rfl⟩

theorem constantImage_module (δ : Γ) (j : Fin r) :
    IsIntegerModule v (constantImage P v δ j) :=
  fun _ ha _ hz => mul_mem_constantImage P (le_add_of_nonneg_right ha) hz

theorem constantImage_gap (hsurj : ∀ γ : Γ, ∃ x, v x = γ) {j : Fin r} {x y : K}
    {δ ε α β : Γ} (hx : x ∉ constantImage P v δ j) (hy : y ∈ constantImage P v ε j)
    (hxv : v x = α) (hyv : v y = β) : α - δ < β - ε := by
  obtain ⟨b, hb⟩ := hsurj (δ - ε)
  have hy' : b * y ∈ constantImage P v δ j := by
    apply mul_mem_constantImage P _ hy
    rw [hb, ← WithTop.coe_add, add_comm, sub_add_cancel]
  have h := (constantImage_module δ j).val_lt hy' hx
  rw [hxv, v.map_mul, hb, hyv, ← WithTop.coe_add, WithTop.coe_lt_coe] at h
  rw [sub_lt_iff_lt_add]
  rwa [show β - ε + δ = δ - ε + β by abel]

theorem cofinalCoset_of_interlacing (hn : NestedBallsCondition v) (hb : BddAbove T)
    (c : ℕ → K) (ρ : ℕ → Γ) (t : ℕ → T) (γ : Γ)
    (ht : ∀ δ : T, ∃ n, δ ≤ t n)
    (hlo : ∀ n, (t n).val + γ ≤ ρ n) (hhi : ∀ n, ρ n ≤ (t (n + 1)).val + γ)
    (hanti : Antitone (fun n => closedBall v (c n) (ρ n)))
    (hempty : (⋂ n, closedBall v (c n) (ρ n)) = ∅) : CofinalCoset T := by
  obtain ⟨b, hb⟩ := hb
  have hr : BddAbove (Set.range ρ) := ⟨b + γ, by
    rintro _ ⟨n, rfl⟩
    exact (hhi n).trans (add_le_add (hb (t (n + 1)).property) le_rfl)⟩
  obtain ⟨D, η, N, -, hD, hco⟩ := hn c ρ hanti hr hempty
  have hmono : Monotone ρ := monotone_nat_of_le_succ (fun i => (hhi i).trans (hlo _))
  refine ⟨D, η - γ, fun δ hδ => ?_, fun s hs => ?_⟩
  · obtain ⟨n, -, hn'⟩ := hco δ hδ
    refine ⟨_, (t (n + 1)).property, ?_⟩
    rw [show η - γ + δ = η + δ - γ by abel, sub_le_iff_le_add]
    exact hn'.trans (hhi n)
  · obtain ⟨n, hn'⟩ := ht ⟨s, hs⟩
    refine ⟨_, hD (max n N) (le_max_right _ _), ?_⟩
    rw [show η - γ + (ρ (max n N) - η) = ρ (max n N) - γ by abel, le_sub_iff_add_le]
    exact (add_le_add (show s ≤ (t n).val from hn') le_rfl).trans
      ((hlo n).trans (hmono (le_max_left _ _)))

theorem exists_separated_sequence {j : Fin r} (c : T → K)
    (hc : ∀ δ ε, δ ≤ ε → c ε - c δ ∈ constantImage P v δ.val j)
    (hn : ¬ ∃ z, ∀ δ, z - c δ ∈ constantImage P v δ.val j)
    (s : ℕ → T) (hs : ∀ δ : T, ∃ n, δ ≤ s n) :
    ∃ t : ℕ → T, (∀ δ : T, ∃ n, δ ≤ t n) ∧ Monotone t ∧
      ∀ n, c (t n) - c (t (n + 1)) ∉ constantImage P v (t (n + 1)).val j := by
  push Not at hn
  have hstep : ∀ δ : T, ∀ n, ∃ ε : T, δ ≤ ε ∧ s n ≤ ε ∧
      c δ - c ε ∉ constantImage P v ε.val j := by
    intro δ n
    obtain ⟨β, hβ⟩ := hn (c δ)
    let ε := max (max δ (s n)) β
    have hβε : β ≤ ε := le_max_right _ _
    refine ⟨ε, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), fun h => hβ ?_⟩
    have h1 := (constantImage_mono hβε j (P := P) (v := v)) h
    simpa using (constantImage P v β.val j).add_mem h1 (hc β ε hβε)
  choose step hstep using hstep
  let t (n : ℕ) : T := Nat.rec (motive := fun _ => T) (s 0) (fun n a => step a n) n
  refine ⟨t, fun δ => ?_, monotone_nat_of_le_succ fun i => (hstep (t i) i).1,
    fun i => (hstep (t i) i).2.2⟩
  obtain ⟨n, hn'⟩ := hs δ
  exact ⟨n + 1, hn'.trans (hstep (t n) n).2.1⟩

theorem cofinalCoset_of_not_intersect (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hI : InterpolationOver Γ ℕ) (hn : NestedBallsCondition v) (hb : BddAbove T)
    (s : ℕ → T) (hs : ∀ δ : T, ∃ n, δ ≤ s n) (hem : ¬ ConstantCosetsIntersect P T v) :
    CofinalCoset T := by
  unfold ConstantCosetsIntersect at hem
  obtain ⟨j, h⟩ := not_forall.mp hem
  obtain ⟨c, h⟩ := not_forall.mp h
  obtain ⟨hc, hno⟩ := not_imp.mp h
  obtain ⟨t, ht, hm, hsep⟩ := exists_separated_sequence c hc hno s hs
  let z := fun n => c (t n)
  let H := fun n => constantImage P v (t n).val j
  have hmem : ∀ n, z n - z (n + 1) ∈ H n := by
    intro n
    simpa [z, H] using (H n).neg_mem (hc _ _ (hm (Nat.le_succ n)))
  have hv : ∀ n, ∃ γ : Γ, v (z n - z (n + 1)) = γ := by
    intro n
    have hne : z n - z (n + 1) ≠ 0 := fun he => hsep n (he ▸ (H (n + 1)).zero_mem)
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hne)
    exact ⟨γ, hγ.symm⟩
  choose ρ hρ using hv
  obtain ⟨γ, hl, hr⟩ := hI (fun n => ρ n - (t (n + 1)).val) (fun n => ρ n - (t n).val)
    (fun n m => (constantImage_gap hsurj (hsep n) (hmem m) (hρ n) (hρ m)).le)
  have hinside : ∀ n, ∀ x ∈ closedBall v (z n) (ρ n), x - z n ∈ H n := by
    intro n x hx
    apply (constantImage_module _ _).mem_of_val_le (hmem n) (ne_zero_of_val_eq (hρ n))
    rw [hρ]
    exact hx
  have houtside : ∀ n x, x - z (n + 1) ∈ H (n + 1) → x ∈ closedBall v (z n) (ρ n) := by
    intro n x hx
    have hlt := (constantImage_module _ _).val_lt hx (hsep n)
    change (ρ n : WithTop Γ) ≤ v (x - z n)
    rw [← hρ, show x - z n = x - z (n + 1) + (z (n + 1) - z n) by abel]
    exact v.map_le_add hlt.le (by rw [v.map_sub_swap])
  refine cofinalCoset_of_interlacing hn hb z ρ t γ ht (fun n => ?_) (fun n => ?_)
    (antitone_nat_of_succ_le fun n x hx => houtside n x (hinside (n + 1) x hx)) ?_
  · rw [add_comm]
    exact le_sub_iff_add_le.mp (hr n)
  · rw [add_comm]
    exact sub_le_iff_le_add.mp (hl n)
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    refine hno ⟨x, fun δ => ?_⟩
    obtain ⟨n, hδ⟩ := ht δ
    have h1 := constantImage_mono (P := P) (v := v) hδ j (hinside n x (Set.mem_iInter.mp hx n))
    simpa [z] using (constantImage P v δ.val j).add_mem h1 (hc δ _ hδ)

end B0176.Series
