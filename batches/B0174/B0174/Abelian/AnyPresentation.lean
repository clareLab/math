module

public import B0174.Abelian.Presentation

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

universe u

theorem exists_far_units (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k) (P₀ : ℕ) :
    ∃ (n c : ℕ) (a : Fin k → Matrix.GeneralLinearGroup (Fin n) F), 0 < n ∧ (P₀ : ℝ) * c ≤ n ∧
      (∀ i j, glDist F n (a i * a j) (a j * a i) ≤ c) ∧
      ∀ (n' : ℕ) (B : Fin k → Matrix (Fin n') (Fin n') F), (∀ i j, B i * B j = B j * B i) →
        ∃ i, (n : ℝ) / 10 ^ 16 ≤ padDist (a i : Matrix (Fin n) (Fin n) F) (B i) := by
  obtain ⟨n, A, hn, hu, hc, hfar⟩ := exists_far_family F k hk (1 / (P₀ + 1)) (by positivity)
  set c := Finset.univ.sup fun ij : Fin k × Fin k => (A ij.1 * A ij.2 - A ij.2 * A ij.1).rank
    with hcdef
  have hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨ij, -, hij⟩ := Finset.exists_mem_eq_sup _ hne
    fun ij : Fin k × Fin k => (A ij.1 * A ij.2 - A ij.2 * A ij.1).rank
  refine ⟨n, c, fun i => (hu i).unit, hn, ?_, fun i j => ?_, fun n' B hB => ?_⟩
  · have h := hc ij.1 ij.2
    rw [← hij, ← hcdef] at h
    have hP : (0 : ℝ) < P₀ + 1 := by positivity
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hP] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) c]
  · have h := Finset.le_sup (f := fun ij : Fin k × Fin k =>
      (A ij.1 * A ij.2 - A ij.2 * A ij.1).rank) (Finset.mem_univ (i, j))
    simp only [glDist, Units.val_mul, IsUnit.unit_spec]
    exact h
  · obtain ⟨i, hi⟩ := hfar n' B hB
    refine ⟨i, ?_⟩
    change (n : ℝ) / 10 ^ 16 ≤ padDist (A i) (B i)
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem padDist_eq_of_le {F : Type*} [Field F] {n M : ℕ} (h : n ≤ M)
    (X : Matrix (Fin n) (Fin n) F) (Y : Matrix (Fin M) (Fin M) F) :
    padDist X Y = (pad M X - Y).rank := by
  have e : max n M = M := max_eq_right h
  unfold padDist
  rw [e, pad_self]

theorem zkNotRankStableAnyPresentation : ZkNotRankStableAnyPresentation.{u} := by
  intro F _ _ k hk S _ rels hrels hψ
  classical
  obtain ⟨ψ⟩ := hψ
  set v : S → Fin k → ℤ := fun s => Multiplicative.toAdd (ψ (PresentedGroup.of s)) with hv
  have hhom : ∀ w : FreeGroup S, ψ (PresentedGroup.mk rels w) =
      FreeGroup.lift (fun s => ψ (PresentedGroup.of s)) w := by
    intro w
    have h : ψ.toMonoidHom.comp (PresentedGroup.mk rels) =
        FreeGroup.lift (fun s => ψ (PresentedGroup.of s)) :=
      FreeGroup.ext_hom _ _ fun s => by simp [PresentedGroup.of]
    exact DFunLike.congr_fun h w
  have haux : ∀ L : List (S × Bool), Multiplicative.toAdd
      (L.map fun x => cond x.2 (ψ (PresentedGroup.of x.1)) (ψ (PresentedGroup.of x.1))⁻¹).prod =
        letterSum v L := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih =>
      obtain ⟨s, b⟩ := x
      rw [List.map_cons, List.prod_cons, toAdd_mul, ih, letterSum]
      cases b
      · rw [Bool.cond_false, toAdd_inv]
        rfl
      · rfl
  have hsum : ∀ L : List (S × Bool),
      Multiplicative.toAdd (ψ (PresentedGroup.mk rels (FreeGroup.mk L))) = letterSum v L := by
    intro L
    rw [hhom, FreeGroup.lift_mk]
    exact haux L
  have hword : ∀ w : FreeGroup S,
      Multiplicative.toAdd (ψ (PresentedGroup.mk rels w)) = letterSum v w.toWord := by
    intro w
    rw [← hsum, FreeGroup.mk_toWord]
  choose w hw using fun i : Fin k =>
    PresentedGroup.mk_surjective rels (ψ.symm (Multiplicative.ofAdd (Pi.single i 1)))
  have hsw : ∀ i, letterSum v (w i).toWord = Pi.single i 1 := by
    intro i
    rw [← hword, hw]
    simp
  have hsr : ∀ r ∈ rels, letterSum v r.toWord = 0 := by
    intro r hr
    rw [← hword, PresentedGroup.one_of_mem hr, map_one]
    rfl
  have hS : Nonempty S := by
    by_contra hS
    set i₀ : Fin k := ⟨0, by omega⟩
    have h0 : (w i₀).toWord = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x _ => hS ⟨x.1⟩
    have h1 := hsw i₀
    rw [h0] at h1
    have h2 := congrFun h1 i₀
    simp [letterSum] at h2
  set K := hrels.toFinset.sup (fun r => wordConstant v r.toWord) ⊔
    Finset.univ.sup (fun i => wordConstant v (w i).toWord) with hK
  set W := Finset.univ.sup fun i => (w i).toWord.length with hW
  refine ⟨1 / (4 * 10 ^ 16 * (2 * W + 1)), by positivity, fun δ hδ => ?_⟩
  obtain ⟨n, c, a, hn, hPc, hc, hfar⟩ :=
    exists_far_units F k hk (⌈(K : ℝ) / δ⌉₊ + 4 * 10 ^ 16 * K + 1)
  have hd := isBiInvariant_glDist (F := F) n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hceil := Nat.le_ceil ((K : ℝ) / δ)
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  push_cast at hPc
  have hKc2 : (K : ℝ) * c ≤ n / (4 * 10 ^ 16) := by
    rw [le_div_iff₀ (by positivity)]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  have hKc1 : (K : ℝ) * c < δ * n := by
    rcases eq_or_lt_of_le hc0 with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    · have hKd : (K : ℝ) ≤ δ * ⌈(K : ℝ) / δ⌉₊ := by
        rw [div_le_iff₀ hδ] at hceil
        linarith
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have hP1 : ((⌈(K : ℝ) / δ⌉₊ : ℝ) + 1) * c ≤ n := by
        refine le_trans ?_ hPc
        refine mul_le_mul_of_nonneg_right ?_ hc0
        have : (0 : ℝ) ≤ 4 * 10 ^ 16 * K := by positivity
        linarith
      have h1 : δ * (((⌈(K : ℝ) / δ⌉₊ : ℝ) + 1) * c) ≤ δ * n :=
        mul_le_mul_of_nonneg_left hP1 hδ.le
      have h2 : (K : ℝ) * c ≤ δ * ⌈(K : ℝ) / δ⌉₊ * c := mul_le_mul_of_nonneg_right hKd hc0
      have h3 : 0 < δ * c := mul_pos hδ h0
      nlinarith
  set A : S → Matrix.GeneralLinearGroup (Fin n) F := fun s => normalWord a (v s) with hA
  have hliftA : ∀ x : FreeGroup S, FreeGroup.lift A x =
      (x.toWord.map fun y => cond y.2 (normalWord a (v y.1)) (normalWord a (v y.1))⁻¹).prod := by
    intro x
    conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
    rw [FreeGroup.lift_mk]
  have hKr : ∀ r ∈ rels, wordConstant v r.toWord ≤ K := fun r hr =>
    le_sup_left.trans' (Finset.le_sup (f := fun r => wordConstant v r.toWord)
      (hrels.mem_toFinset.mpr hr))
  have hKw : ∀ i, wordConstant v (w i).toWord ≤ K := fun i =>
    le_sup_right.trans' (Finset.le_sup (f := fun i => wordConstant v (w i).toWord)
      (Finset.mem_univ i))
  refine ⟨n, A, hn, fun r hr => ?_, fun n' B hB => ?_⟩
  · have hle := hd.word_le a c hc v r.toWord
    rw [hsr r hr, IsBiInvariantDistance.normalWord_zero, ← hliftA] at hle
    have h1 : ((((FreeGroup.lift A r : Matrix.GeneralLinearGroup (Fin n) F) :
        Matrix (Fin n) (Fin n) F) - 1).rank : ℝ) ≤ wordConstant v r.toWord * c := by
      have : glDist F n (FreeGroup.lift A r) 1 =
          (((FreeGroup.lift A r : Matrix.GeneralLinearGroup (Fin n) F) :
            Matrix (Fin n) (Fin n) F) - 1).rank := by
        simp [glDist]
      rw [← this]
      exact_mod_cast hle
    have h2 : (wordConstant v r.toWord : ℝ) * c ≤ K * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hKr r hr) hc0
    linarith
  · by_contra hall
    push Not at hall
    have hnM : n ≤ max n n' := le_max_left _ _
    have hn'M : n' ≤ max n n' := le_max_right _ _
    set M := max n n' with hM
    obtain ⟨s₀⟩ := hS
    set ρ := Finset.univ.sup fun s =>
      padDist (A s : Matrix (Fin n) (Fin n) F) (B s : Matrix (Fin n') (Fin n') F) with hρdef
    have hρs : ∀ s, padDist (A s : Matrix (Fin n) (Fin n) F)
        (B s : Matrix (Fin n') (Fin n') F) ≤ ρ := fun s =>
      Finset.le_sup (f := fun s => padDist (A s : Matrix (Fin n) (Fin n) F)
        (B s : Matrix (Fin n') (Fin n') F)) (Finset.mem_univ s)
    obtain ⟨s₁, -, hs₁⟩ := Finset.exists_mem_eq_sup _ ⟨s₀, Finset.mem_univ s₀⟩
      fun s => padDist (A s : Matrix (Fin n) (Fin n) F) (B s : Matrix (Fin n') (Fin n') F)
    have hρ : (ρ : ℝ) < 1 / (4 * 10 ^ 16 * (2 * W + 1)) * n := by
      rw [hρdef, hs₁]
      exact hall s₁
    have hgap : max n n' - min n n' ≤ ρ := (card_sub_le_rank_pad_sub hnM hn'M _ _
      (A s₀).isUnit (B s₀).isUnit).trans (hρs s₀)
    set A₁ : S → Matrix.GeneralLinearGroup (Fin M) F := fun s => Units.map (padOneHom hnM) (A s)
      with hA₁
    set B₁ : S → Matrix.GeneralLinearGroup (Fin M) F := fun s => Units.map (padOneHom hn'M) (B s)
      with hB₁
    have hAB : ∀ s, glDist F M (A₁ s) (B₁ s) ≤ 2 * ρ := by
      intro s
      have e : ((A₁ s : Matrix.GeneralLinearGroup (Fin M) F) : Matrix (Fin M) (Fin M) F) -
          (B₁ s : Matrix (Fin M) (Fin M) F) =
          (pad M (A s : Matrix (Fin n) (Fin n) F) - pad M (B s : Matrix (Fin n') (Fin n') F)) -
            (pad M (1 : Matrix (Fin n) (Fin n) F) - pad M (1 : Matrix (Fin n') (Fin n') F)) := by
        simp only [hA₁, hB₁, Units.coe_map, padOneHom, MonoidHom.coe_mk, OneHom.coe_mk, padOne]
        abel
      unfold glDist
      rw [e]
      refine (rank_sub_le_add _ _).trans ?_
      have h1 := hρs s
      have h2 := rank_pad_one_sub_pad_one (F := F) M n n'
      change (pad M (A s : Matrix (Fin n) (Fin n) F) -
        pad M (B s : Matrix (Fin n') (Fin n') F)).rank ≤ ρ at h1
      omega
    have hliftA₁ : ∀ x : FreeGroup S, FreeGroup.lift A₁ x = Units.map (padOneHom hnM)
        (FreeGroup.lift A x) := by
      intro x
      have h : FreeGroup.lift A₁ = (Units.map (padOneHom hnM)).comp (FreeGroup.lift A) :=
        FreeGroup.ext_hom _ _ fun s => by simp [hA₁]
      exact DFunLike.congr_fun h x
    have hliftB₁ : ∀ x : FreeGroup S, FreeGroup.lift B₁ x = Units.map (padOneHom hn'M)
        (FreeGroup.lift B x) := by
      intro x
      have h : FreeGroup.lift B₁ = (Units.map (padOneHom hn'M)).comp (FreeGroup.lift B) :=
        FreeGroup.ext_hom _ _ fun s => by simp [hB₁]
      exact DFunLike.congr_fun h x
    have hwordAB : ∀ x : FreeGroup S,
        glDist F M (FreeGroup.lift A₁ x) (FreeGroup.lift B₁ x) ≤ x.toWord.length * (2 * ρ) := by
      intro x
      have e1 : ∀ (G : S → Matrix.GeneralLinearGroup (Fin M) F), FreeGroup.lift G x =
          (x.toWord.map fun y => cond y.2 (G y.1) (G y.1)⁻¹).prod := by
        intro G
        conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
        rw [FreeGroup.lift_mk]
      rw [e1, e1]
      exact (isBiInvariant_glDist (F := F) M).word_dist_le A₁ B₁ _ hAB _
    have hAw : ∀ i, glDist F n (a i) (FreeGroup.lift A (w i)) ≤ K * c := by
      intro i
      have hle := hd.word_le a c hc v (w i).toWord
      rw [hsw i, IsBiInvariantDistance.normalWord_single, ← hliftA] at hle
      rw [hd.symm]
      exact hle.trans (Nat.mul_le_mul_right _ (hKw i))
    set B'' : Fin k → Matrix (Fin M) (Fin M) F := fun i =>
      ((FreeGroup.lift B₁ (w i) : Matrix.GeneralLinearGroup (Fin M) F) :
        Matrix (Fin M) (Fin M) F) with hB''
    have hB''comm : ∀ i j, B'' i * B'' j = B'' j * B'' i := by
      intro i j
      have hg : ∀ i, FreeGroup.lift B (w i) =
          PresentedGroup.toGroup hB (ψ.symm (Multiplicative.ofAdd (Pi.single i 1))) := by
        intro i
        rw [← hw i]
        rfl
      simp only [hB'', hliftB₁, hg, ← Units.val_mul, ← map_mul]
      rw [mul_comm (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : Fin k → ℤ))]
    obtain ⟨i, hi⟩ := hfar M B'' hB''comm
    rw [padDist_eq_of_le hnM] at hi
    have hsplit : pad M ((a i : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) -
        B'' i = (pad M (1 : Matrix (Fin n) (Fin n) F) - pad M (1 : Matrix (Fin M) (Fin M) F)) +
          ((padOne M ((a i : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) -
            padOne M ((FreeGroup.lift A (w i) : Matrix.GeneralLinearGroup (Fin n) F) :
              Matrix (Fin n) (Fin n) F)) +
          ((((FreeGroup.lift A₁ (w i)) : Matrix.GeneralLinearGroup (Fin M) F) :
              Matrix (Fin M) (Fin M) F) - B'' i)) := by
      rw [hliftA₁]
      simp only [Units.coe_map, padOneHom, MonoidHom.coe_mk, OneHom.coe_mk, padOne, pad_self]
      abel
    have r1 := rank_pad_one_sub_pad_one (F := F) M n M
    have r2 : (padOne M ((a i : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) -
        padOne M ((FreeGroup.lift A (w i) : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F)).rank ≤ K * c := by
      rw [padOne_sub_padOne, rank_pad hnM]
      exact hAw i
    have r3 := hwordAB (w i)
    have hWi : (w i).toWord.length ≤ W :=
      Finset.le_sup (f := fun i => (w i).toWord.length) (Finset.mem_univ i)
    have htot : (pad M ((a i : Matrix.GeneralLinearGroup (Fin n) F) :
        Matrix (Fin n) (Fin n) F) - B'' i).rank ≤ ρ + (K * c + W * (2 * ρ)) := by
      rw [hsplit]
      refine (rank_add_le_add _ _).trans ?_
      refine Nat.add_le_add ?_ ((rank_add_le_add _ _).trans (Nat.add_le_add r2 ?_))
      · have : max n M - min n M ≤ max n n' - min n n' := by omega
        omega
      · exact r3.trans (Nat.mul_le_mul_right _ hWi)
    have htotR : (n : ℝ) / 10 ^ 16 ≤ ρ + (K * c + W * (2 * ρ)) := by
      refine hi.trans ?_
      exact_mod_cast htot
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    have hρ' : (2 * W + 1) * (ρ : ℝ) < n / (4 * 10 ^ 16) := by
      have := mul_lt_mul_of_pos_left hρ (by positivity : (0 : ℝ) < 2 * W + 1)
      calc (2 * W + 1) * (ρ : ℝ) < (2 * W + 1) * (1 / (4 * 10 ^ 16 * (2 * W + 1)) * n) := this
        _ = n / (4 * 10 ^ 16) := by field_simp
    nlinarith

end

end B0174
