module

public import B0163.Abelian.CharacterFiltration
public import B0163.Abelian.Box
public import B0163.Abelian.Compactness
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k]

section Factor

variable {m : Type*} [Fintype m] {p : ℕ}

theorem exists_mul_eq_one_of_rank_eq (B : Matrix (Fin p) m k) (h : B.rank = p) :
    ∃ R : Matrix m (Fin p) k, B * R = 1 := by
  rw [← mulVec_surjective_iff_exists_right_inverse]
  have htop : LinearMap.range B.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; exact h)
  intro y
  have hy : y ∈ LinearMap.range B.mulVecLin := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

theorem exists_mul_eq_one_of_rank_eq' (O : Matrix m (Fin p) k) (h : O.rank = p) :
    ∃ L : Matrix (Fin p) m k, L * O = 1 := by
  obtain ⟨R, hR⟩ := exists_mul_eq_one_of_rank_eq Oᵀ (by rw [rank_transpose, h])
  refine ⟨Rᵀ, ?_⟩
  rw [← transpose_transpose (Rᵀ * O), transpose_mul, transpose_transpose, hR, transpose_one]

omit [Fintype m] in
theorem rank_eq_of_rank_mul_eq {n : Type*} [Fintype n] (A : Matrix m (Fin p) k)
    (B : Matrix (Fin p) n k) (h : (A * B).rank = p) : A.rank = p ∧ B.rank = p :=
  ⟨le_antisymm ((rank_le_card_width A).trans (Fintype.card_fin p).le)
      (h.symm.le.trans (rank_mul_le_left A B)),
    le_antisymm ((rank_le_card_height B).trans (Fintype.card_fin p).le)
      (h.symm.le.trans (rank_mul_le_right A B))⟩

end Factor

section Shift

variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {d p : ℕ}

def leftBlock (O : Γ → Matrix (Fin d) (Fin p) k) (Q : Finset Γ) :
    Matrix (Q × Fin d) (Fin p) k :=
  Matrix.of fun z c => O z.1 z.2 c

def rightBlock (P : Γ → Matrix (Fin p) (Fin d) k) (Q : Finset Γ) :
    Matrix (Fin p) (Q × Fin d) k :=
  Matrix.of fun c z => P z.1 c z.2

omit [DecidableEq Γ] in
theorem blockHankel_eq_mul {Z : Γ → Matrix (Fin d) (Fin d) k} {O : Γ → Matrix (Fin d) (Fin p) k}
    {P : Γ → Matrix (Fin p) (Fin d) k} {Q : Finset Γ}
    (h : ∀ a ∈ Q, ∀ b ∈ Q, Z (a + b) = O a * P b) :
    blockHankel Z Q = leftBlock O Q * rightBlock P Q := by
  ext z w
  rw [blockHankel, Matrix.of_apply, h z.1.1 z.1.2 w.1.1 w.1.2]
  simp only [Matrix.mul_apply, leftBlock, rightBlock, Matrix.of_apply]

omit [DecidableEq Γ] in
theorem rank_blockHankel_mono (Z : Γ → Matrix (Fin d) (Fin d) k) {Q Q' : Finset Γ}
    (hQ : Q ⊆ Q') : (blockHankel Z Q).rank ≤ (blockHankel Z Q').rank := by
  have e : blockHankel Z Q = (blockHankel Z Q').submatrix
      (fun z => (⟨z.1.1, hQ z.1.2⟩, z.2)) (fun z => (⟨z.1.1, hQ z.1.2⟩, z.2)) := by
    ext z w
    rfl
  rw [e]
  exact rank_submatrix_le _ _ _

omit [DecidableEq Γ] in
theorem exists_shift {Z : Γ → Matrix (Fin d) (Fin d) k} {O : Γ → Matrix (Fin d) (Fin p) k}
    {P : Γ → Matrix (Fin p) (Fin d) k} {Q₁ Q₂ S : Finset Γ}
    (hZ : ∀ a ∈ Q₂, ∀ b ∈ Q₂, Z (a + b) = O a * P b) (hQ : Q₁ ⊆ Q₂)
    (hS : ∀ b ∈ Q₁, ∀ s ∈ S, b + s ∈ Q₂) (hrank : (blockHankel Z Q₁).rank = p) :
    ∃ T : Γ → Matrix (Fin p) (Fin p) k, ∀ s ∈ S, ∀ b ∈ Q₁, T s * P b = P (b + s) := by
  have h1 : ∀ a ∈ Q₁, ∀ b ∈ Q₁, Z (a + b) = O a * P b := fun a ha b hb =>
    hZ a (hQ ha) b (hQ hb)
  rw [blockHankel_eq_mul h1] at hrank
  obtain ⟨hO, hP⟩ := rank_eq_of_rank_mul_eq _ _ hrank
  obtain ⟨L, hL⟩ := exists_mul_eq_one_of_rank_eq' _ hO
  obtain ⟨R, hR⟩ := exists_mul_eq_one_of_rank_eq _ hP
  refine ⟨fun s => (Matrix.of fun (c : Fin p) (z : Q₁ × Fin d) => P (z.1.1 + s) c z.2) * R, ?_⟩
  intro s hs b hb
  set B := rightBlock P Q₁ with hB
  set Bs : Matrix (Fin p) (Q₁ × Fin d) k := Matrix.of fun c z => P (z.1.1 + s) c z.2 with hBs'
  set Os : Matrix (Q₁ × Fin d) (Fin p) k := Matrix.of fun z c => O (z.1.1 + s) z.2 c with hOs
  have hid : leftBlock O Q₁ * Bs = Os * B := by
    ext z w
    have e1 := hZ z.1.1 (hQ z.1.2) (w.1.1 + s) (hS _ w.1.2 s hs)
    have e2 := hZ (z.1.1 + s) (hS _ z.1.2 s hs) w.1.1 (hQ w.1.2)
    rw [show z.1.1 + (w.1.1 + s) = z.1.1 + s + w.1.1 by abel, e2] at e1
    have := congrFun (congrFun e1 z.2) w.2
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, leftBlock, hBs', hOs, hB, rightBlock, Matrix.of_apply]
    exact this.symm
  have hBs : Bs = L * Os * B := by
    rw [Matrix.mul_assoc, ← hid, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  have hTB : Bs * R * B = Bs := by
    calc Bs * R * B = L * Os * (B * R * B) := by
          rw [hBs]
          simp only [Matrix.mul_assoc]
      _ = Bs := by rw [hR, Matrix.one_mul, hBs]
  ext x y
  have := congrFun (congrFun hTB x) (⟨b, hb⟩, y)
  rw [Matrix.mul_apply] at this
  rw [Matrix.mul_apply]
  exact this

omit [AddCommGroup Γ] [DecidableEq Γ] in
theorem eq_of_mul_eq {P : Γ → Matrix (Fin p) (Fin d) k} {Q : Finset Γ}
    (hP : (rightBlock P Q).rank = p) {X Y : Matrix (Fin p) (Fin p) k}
    (h : ∀ b ∈ Q, X * P b = Y * P b) : X = Y := by
  obtain ⟨R, hR⟩ := exists_mul_eq_one_of_rank_eq _ hP
  have hXY : X * rightBlock P Q = Y * rightBlock P Q := by
    ext x z
    have := congrFun (congrFun (h z.1.1 z.1.2) x) z.2
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mul_apply, rightBlock, Matrix.of_apply]
    exact this
  calc X = X * rightBlock P Q * R := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]
    _ = Y * rightBlock P Q * R := by rw [hXY]
    _ = Y := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]

end Shift

theorem commutingPower_single {s d : ℕ} (a : Fin s → GL (Fin d) k)
    (ha : ∀ i j, Commute (a i) (a j)) (i : Fin s) (t : ℤ) :
    commutingPower a ha (Pi.single i t) = a i ^ t := by
  unfold commutingPower
  have e : (fun l => Multiplicative.ofAdd ((Pi.single i t : Fin s → ℤ) l)) =
      Pi.mulSingle i (Multiplicative.ofAdd t) := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  rw [e]
  exact (MonoidHom.noncommPiCoprod_mulSingle _ i _).trans (by simp)

section Box

variable {r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [DecidableEq F] in
theorem add_single_mem_box {j : ℕ} {b : (Fin r → ℤ) × F} (i : Fin r) {t m : ℤ}
    (hb : b ∈ box r F j) (hbt : b + (Pi.single i t, 0) ∈ box r F j)
    (hm : (0 ≤ m ∧ m ≤ t) ∨ (t ≤ m ∧ m ≤ 0)) : b + (Pi.single i m, 0) ∈ box r F j := by
  rw [mem_box] at hb hbt ⊢
  intro l
  have h1 := hb l
  have h2 := hbt l
  by_cases hl : l = i
  · subst hl
    simp only [Prod.fst_add, Pi.add_apply, Pi.single_eq_same] at h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    omega
  · simp only [Prod.fst_add, Pi.add_apply, Pi.single_eq_of_ne hl, add_zero] at h2 ⊢
    exact h2

omit [DecidableEq F] in
theorem pow_mul_eq_of_step {j p : ℕ} {P : (Fin r → ℤ) × F → Matrix (Fin p) (Fin d) k}
    (i : Fin r) (g : Matrix (Fin p) (Fin p) k) (σ : ℤ)
    (hg : ∀ b ∈ box r F j, g * P b = P (b + (Pi.single i σ, 0))) :
    ∀ (m : ℕ) (b : (Fin r → ℤ) × F), (∀ m' ≤ m, b + (Pi.single i (σ * m'), 0) ∈ box r F j) →
      g ^ m * P b = P (b + (Pi.single i (σ * m), 0)) := by
  intro m
  induction m with
  | zero =>
    intro b _
    rw [pow_zero, Matrix.one_mul, Nat.cast_zero, mul_zero, Pi.single_zero, Prod.mk_zero_zero,
      add_zero]
  | succ m ih =>
    intro b hb
    rw [pow_succ', Matrix.mul_assoc, ih b fun m' hm' => hb m' (by omega),
      hg _ (hb m (by omega))]
    congr 1
    refine Prod.ext (funext fun l => ?_) (by simp)
    by_cases hl : l = i
    · subst hl
      simp only [Prod.fst_add, Pi.add_apply, Pi.single_eq_same]
      push_cast
      ring
    · simp [Pi.single_eq_of_ne hl]

theorem exists_hom_of_rank_blockHankel (Z : (Fin r → ℤ) × F → Matrix (Fin d) (Fin d) k)
    (j : ℕ) (h : (blockHankel Z (box r F (j + 2))).rank ≤ (blockHankel Z (box r F j)).rank) :
    ∃ (τ : Multiplicative ((Fin r → ℤ) × F) →*
        GL (Fin (blockHankel Z (box r F (j + 2))).rank) k)
      (O : Matrix (Fin d) (Fin (blockHankel Z (box r F (j + 2))).rank) k)
      (P : Matrix (Fin (blockHankel Z (box r F (j + 2))).rank) (Fin d) k),
      ∀ u ∈ box r F j, Z u = O * (τ (Multiplicative.ofAdd u) : Matrix _ _ k) * P := by
  classical
  set p := (blockHankel Z (box r F (j + 2))).rank with hp
  obtain ⟨A, B, hAB⟩ := exists_rank_factor (blockHankel Z (box r F (j + 2)))
  set O : (Fin r → ℤ) × F → Matrix (Fin d) (Fin p) k := fun u x c =>
    if hu : u ∈ box r F (j + 2) then A (⟨u, hu⟩, x) c else 0 with hO
  set Pf : (Fin r → ℤ) × F → Matrix (Fin p) (Fin d) k := fun u c y =>
    if hu : u ∈ box r F (j + 2) then B c (⟨u, hu⟩, y) else 0 with hPf
  have hZ : ∀ a ∈ box r F (j + 2), ∀ b ∈ box r F (j + 2), Z (a + b) = O a * Pf b := by
    intro a ha b hb
    ext x y
    have := congrFun (congrFun hAB (⟨a, ha⟩, x)) (⟨b, hb⟩, y)
    simp only [blockHankel, Matrix.of_apply] at this
    simp only [hO, hPf, dite_eq_left ha, dite_eq_left hb]
    exact this
  have h01 := rank_blockHankel_mono Z (box_mono (r := r) (F := F) (by omega : j ≤ j + 1))
  have h12 := rank_blockHankel_mono Z (box_mono (r := r) (F := F) (by omega : j + 1 ≤ j + 2))
  have hr0 : (blockHankel Z (box r F j)).rank = p := by omega
  have hr1 : (blockHankel Z (box r F (j + 1))).rank = p := by omega
  have hZ0 : ∀ a ∈ box r F j, ∀ b ∈ box r F j, Z (a + b) = O a * Pf b := fun a ha b hb =>
    hZ a (box_mono (by omega) ha) b (box_mono (by omega) hb)
  have hP0 : (rightBlock Pf (box r F j)).rank = p := by
    rw [blockHankel_eq_mul hZ0] at hr0
    exact (rank_eq_of_rank_mul_eq _ _ hr0).2
  have hS : ∀ b ∈ box r F (j + 1), ∀ s ∈ box r F 1, b + s ∈ box r F (j + 2) := by
    intro b hb s hs
    have := add_mem_box hb hs
    rwa [show j + 1 + 1 = j + 2 by omega] at this
  obtain ⟨T, hTP⟩ := exists_shift hZ (box_mono (by omega)) hS hr1
  have hsub : ∀ b ∈ box r F j, b ∈ box r F (j + 1) := fun b hb => box_mono (by omega) hb
  have hext : ∀ X Y : Matrix (Fin p) (Fin p) k, (∀ b ∈ box r F j, X * Pf b = Y * Pf b) →
      X = Y := fun X Y hXY => eq_of_mul_eq hP0 hXY
  have hT0 : T 0 = 1 := hext _ _ fun b hb => by
    rw [hTP 0 (zero_mem_box 1) b (hsub b hb), add_zero, Matrix.one_mul]
  have hTT : ∀ s ∈ box r F 1, ∀ t ∈ box r F 1, ∀ b ∈ box r F j,
      T s * T t * Pf b = Pf (b + t + s) := by
    intro s hs t ht b hb
    rw [Matrix.mul_assoc, hTP t ht b (hsub b hb), hTP s hs _ (add_mem_box hb ht)]
  have hmul : ∀ s ∈ box r F 1, ∀ t ∈ box r F 1, s + t ∈ box r F 1 → T s * T t = T (s + t) :=
    fun s hs t ht hst => hext _ _ fun b hb => by
      rw [hTT s hs t ht b hb, hTP _ hst b (hsub b hb), add_assoc, add_comm t s]
  have hcomm : ∀ s ∈ box r F 1, ∀ t ∈ box r F 1, T s * T t = T t * T s :=
    fun s hs t ht => hext _ _ fun b hb => by
      rw [hTT s hs t ht b hb, hTT t ht s hs b hb, add_right_comm]
  have he : ∀ i : Fin r, ((Pi.single i 1 : Fin r → ℤ), (0 : F)) ∈ box r F 1 := fun i =>
    single_mem_box_one i 1 (by simp) 0
  have hne : ∀ i : Fin r, -((Pi.single i 1 : Fin r → ℤ), (0 : F)) ∈ box r F 1 := fun i =>
    neg_mem_box (he i)
  have hc : ∀ φ : F, ((0 : Fin r → ℤ), φ) ∈ box r F 1 := fun φ => mem_box.2 fun i => by simp
  let a : Fin r → GL (Fin p) k := fun i =>
    ⟨T (Pi.single i 1, 0), T (-(Pi.single i 1, 0)),
      by rw [hmul _ (he i) _ (hne i) (by rw [add_neg_cancel]; exact zero_mem_box 1),
        add_neg_cancel, hT0],
      by rw [hmul _ (hne i) _ (he i) (by rw [neg_add_cancel]; exact zero_mem_box 1),
        neg_add_cancel, hT0]⟩
  have ha : ∀ i l, Commute (a i) (a l) := fun i l =>
    show a i * a l = a l * a i from Units.ext (hcomm _ (he i) _ (he l))
  have hadd : ∀ φ ψ : F, ((0 : Fin r → ℤ), φ) + ((0 : Fin r → ℤ), ψ) = ((0 : Fin r → ℤ), φ + ψ) :=
    fun φ ψ => by rw [Prod.mk_add_mk, add_zero]
  let χ : Multiplicative F →* GL (Fin p) k :=
    { toFun := fun φ => ⟨T (0, Multiplicative.toAdd φ), T (0, -Multiplicative.toAdd φ),
        by rw [hmul _ (hc _) _ (hc _) (by rw [hadd]; exact hc _), hadd, add_neg_cancel,
          Prod.mk_zero_zero, hT0],
        by rw [hmul _ (hc _) _ (hc _) (by rw [hadd]; exact hc _), hadd, neg_add_cancel,
          Prod.mk_zero_zero, hT0]⟩
      map_one' := Units.ext (show T (0, Multiplicative.toAdd (1 : Multiplicative F)) = 1 by
        rw [toAdd_one, Prod.mk_zero_zero, hT0])
      map_mul' := fun φ ψ => Units.ext (show T (0, Multiplicative.toAdd (φ * ψ)) =
          T (0, Multiplicative.toAdd φ) * T (0, Multiplicative.toAdd ψ) by
        rw [hmul _ (hc _) _ (hc _) (by rw [hadd]; exact hc _), hadd, toAdd_mul]) }
  have haχ : ∀ i (φ : Multiplicative F), Commute (a i) (χ φ) := fun i φ =>
    show a i * χ φ = χ φ * a i from Units.ext (hcomm _ (he i) _ (hc _))
  have hcp : ∀ (n : Fin r → ℤ) (φ : Multiplicative F), Commute (commutingPower a ha n) (χ φ) := by
    intro n φ
    rw [commutingPower_eq_prod]
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact (haχ i φ).zpow_left (n i)
  have hcp0 : commutingPower a ha 0 = 1 := by
    have := commutingPower_add a ha 0 0
    rw [add_zero] at this
    simpa using this
  let τ : Multiplicative ((Fin r → ℤ) × F) →* GL (Fin p) k :=
    { toFun := fun u => commutingPower a ha (Multiplicative.toAdd u).1 *
        χ (Multiplicative.ofAdd (Multiplicative.toAdd u).2)
      map_one' := by
        simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, ofAdd_zero, map_one, hcp0, mul_one]
      map_mul' := fun u v => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, commutingPower_add, ofAdd_add,
          map_mul]
        simp only [mul_assoc]
        congr 1
        rw [← mul_assoc, ← mul_assoc, (hcp _ _).eq] }
  have hτ : ∀ (n : Fin r → ℤ) (φ : F),
      τ (Multiplicative.ofAdd (n, φ)) = commutingPower a ha n * χ (Multiplicative.ofAdd φ) :=
    fun n φ => rfl
  have hwalk1 : ∀ (i : Fin r) (b : (Fin r → ℤ) × F) (t : ℤ), b ∈ box r F j →
      b + (Pi.single i t, 0) ∈ box r F j →
      ((a i ^ t : GL (Fin p) k) : Matrix (Fin p) (Fin p) k) * Pf b =
        Pf (b + (Pi.single i t, 0)) := by
    intro i b t hb hbt
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg t
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      have key := pow_mul_eq_of_step (P := Pf) i (T (Pi.single i 1, 0)) 1
        (fun b hb => hTP _ (he i) b (hsub b hb)) m b fun m' hm' =>
          add_single_mem_box i hb hbt (Or.inl ⟨by positivity, by
            rw [one_mul]
            exact_mod_cast hm'⟩)
      rw [one_mul] at key
      exact key
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      have hstep : ∀ b ∈ box r F j, T (-(Pi.single i 1, 0)) * Pf b =
          Pf (b + (Pi.single i (-1), 0)) := fun b hb => by
        rw [hTP _ (hne i) b (hsub b hb)]
        congr 1
        rw [Prod.neg_mk, neg_zero, Pi.single_neg]
      have key := pow_mul_eq_of_step (P := Pf) i (T (-(Pi.single i 1, 0))) (-1) hstep m b
        fun m' hm' => add_single_mem_box i hb hbt (Or.inr ⟨by
          have : (m' : ℤ) ≤ m := by exact_mod_cast hm'
          linarith, by
          have : (0 : ℤ) ≤ m' := by positivity
          linarith⟩)
      rw [show (-1 : ℤ) * m = -m by ring] at key
      exact key
  have hwalk : ∀ (s : Finset (Fin r)) (n : Fin r → ℤ) (φ : F), (∀ i ∉ s, n i = 0) →
      (n, φ) ∈ box r F j →
      ((τ (Multiplicative.ofAdd (n, φ)) : GL (Fin p) k) : Matrix (Fin p) (Fin p) k) * Pf 0 =
        Pf (n, φ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro n φ hn _
      have hn0 : n = 0 := funext fun i => hn i (by simp)
      subst hn0
      rw [hτ, hcp0, one_mul]
      show T (0, φ) * Pf 0 = Pf (0, φ)
      rw [hTP _ (hc φ) 0 (zero_mem_box _), zero_add]
    | @insert i s hi ih =>
      intro n φ hn hu
      set n' := Function.update n i 0 with hn'def
      have hn' : ∀ l ∉ s, n' l = 0 := by
        intro l hl
        by_cases hli : l = i
        · subst hli
          simp [hn'def]
        · simp only [hn'def, Function.update_apply, ite_eq_right hli]
          exact hn l (by simp [hli, hl])
      have hu' : (n', φ) ∈ box r F j := mem_box.2 fun l => by
        by_cases hli : l = i
        · subst hli
          simp [hn'def]
        · simp only [hn'def, Function.update_apply, ite_eq_right hli]
          exact mem_box.1 hu l
      have hsplit : ((n, φ) : (Fin r → ℤ) × F) = (n', φ) + (Pi.single i (n i), 0) := by
        refine Prod.ext (funext fun l => ?_) (by simp)
        by_cases hli : l = i
        · subst hli
          simp [hn'def]
        · simp [hn'def, hli]
      rw [hsplit, add_comm, ofAdd_add, map_mul, Units.val_mul, Matrix.mul_assoc,
        ih n' φ hn' hu', hτ, ofAdd_zero, map_one, mul_one, commutingPower_single, add_comm]
      exact hwalk1 i _ _ hu' (hsplit ▸ hu)
  refine ⟨τ, O 0, Pf 0, fun u hu => ?_⟩
  obtain ⟨n, φ⟩ := u
  rw [Matrix.mul_assoc, hwalk Finset.univ n φ (fun i hi => absurd (Finset.mem_univ i) hi) hu,
    ← hZ 0 (zero_mem_box _) _ (box_mono (by omega) hu), zero_add]

end Box

end B0163
