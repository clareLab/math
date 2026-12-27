module

public import B0163.Abelian.Family
public import B0163.Abelian.InvariantRestriction

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k]

theorem eq_zero_of_rank_eq_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n k) (h : A.rank = 0) : A = 0 := by
  have h1 : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  have h2 : A.mulVecLin = 0 := LinearMap.range_eq_bot.1 h1
  ext i j
  have := congrFun (LinearMap.congr_fun h2 (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem exists_step_le (f : ℕ → ℕ) (N : ℕ) (h : f N < N) : ∃ t < N, f (t + 1) ≤ f t := by
  by_contra hne
  push Not at hne
  have key : ∀ t ≤ N, t ≤ f t := by
    intro t
    induction t with
    | zero => exact fun _ => Nat.zero_le _
    | succ t ih =>
      intro ht
      have := hne t (by omega)
      have := ih (by omega)
      omega
  have := key N le_rfl
  omega

variable {r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [AddCommGroup F] [DecidableEq F] in
theorem exists_box_superset (S : Finset ((Fin r → ℤ) × F)) :
    ∃ c : ℕ, ∀ x ∈ S, x ∈ box r F c := by
  refine ⟨∑ x ∈ S, ∑ i, (x.1 i).natAbs, fun x hx => mem_box.2 fun i => ?_⟩
  have h1 : (x.1 i).natAbs ≤ ∑ l, (x.1 l).natAbs :=
    Finset.single_le_sum (f := fun l => (x.1 l).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 : ∑ l, (x.1 l).natAbs ≤ ∑ y ∈ S, ∑ l, (y.1 l).natAbs :=
    Finset.single_le_sum (f := fun y => ∑ l, (y.1 l).natAbs) (fun _ _ => Nat.zero_le _) hx
  have h3 : ((x.1 i).natAbs : ℤ) ≤ ((∑ y ∈ S, ∑ l, (y.1 l).natAbs : ℕ) : ℤ) := by
    exact_mod_cast h1.trans h2
  rw [Int.abs_eq_natAbs]
  exact h3

theorem rank_sub_le_of_near_hom {Γ : Type*} [AddCommGroup Γ] (g : Γ → GL (Fin d) k) {H : ℕ}
    (hg : ∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H)
    (ρ : Multiplicative Γ →* GL (Fin d) k) (x u : Γ) :
    ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤
      H + ((ρ (Multiplicative.ofAdd (u + x)) : Matrix (Fin d) (Fin d) k) - g (u + x)).rank +
        ((ρ (Multiplicative.ofAdd u) : Matrix (Fin d) (Fin d) k) - g u).rank := by
  have hρ : (ρ (Multiplicative.ofAdd (u + x)) : Matrix (Fin d) (Fin d) k) =
      (ρ (Multiplicative.ofAdd x) : Matrix (Fin d) (Fin d) k) * ρ (Multiplicative.ofAdd u) := by
    rw [add_comm, ofAdd_add, map_mul, Units.val_mul]
  have e : ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)) * g u =
      -((g (x + u) : Matrix (Fin d) (Fin d) k) - g x * g u) +
        ((g (u + x) : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd (u + x))) +
        (ρ (Multiplicative.ofAdd x) : Matrix (Fin d) (Fin d) k) *
          ((ρ (Multiplicative.ofAdd u) : Matrix (Fin d) (Fin d) k) - g u) := by
    rw [hρ, add_comm u x, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [← rank_mul_units _ (g u), e]
  refine (rank_add_le _ _).trans (add_le_add ((rank_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [rank_neg]
    exact hg x u
  · rw [rank_sub_comm]
  · exact rank_mul_le_right _ _

theorem card_mul_le_of_average {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (Q A : Finset Γ)
    (x : Γ) (hA : ∀ u ∈ A, u ∈ Q ∧ u + x ∈ Q) (e : Γ → ℕ) (R H : ℕ)
    (hR : ∀ u ∈ A, R ≤ H + e (u + x) + e u) :
    A.card * R ≤ A.card * H + 2 * ∑ u ∈ Q, e u := by
  have h1 : ∑ u ∈ A, e (u + x) ≤ ∑ u ∈ Q, e u := by
    rw [← Finset.sum_image (f := e) (fun a _ b _ h => add_right_cancel h)]
    exact Finset.sum_le_sum_of_subset (fun v hv => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      exact (hA u hu).2)
  have h2 : ∑ u ∈ A, e u ≤ ∑ u ∈ Q, e u :=
    Finset.sum_le_sum_of_subset fun u hu => (hA u hu).1
  have h3 := Finset.sum_le_sum hR
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul] at h3
  omega

theorem exists_hom_near_on_finset [IsAlgClosed k] (hF : (Fintype.card F : k) ≠ 0)
    (g : (Fin r → ℤ) × F → GL (Fin d) k) (hg0 : g 0 = 1) (H : ℕ)
    (hg : ∀ x y, ((g (x + y) : Matrix (Fin d) (Fin d) k) - g x * g y).rank ≤ H)
    (S : Finset ((Fin r → ℤ) × F)) :
    ∃ ρ : Multiplicative ((Fin r → ℤ) × F) →* GL (Fin d) k,
      ∀ x ∈ S, ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤
        24769 * H := by
  classical
  rcases Nat.eq_zero_or_pos H with hH | hH
  · subst hH
    have hmul : ∀ x y, g (x + y) = g x * g y := fun x y =>
      Units.ext (sub_eq_zero.1 (eq_zero_of_rank_eq_zero _ (Nat.le_zero.1 (hg x y))))
    refine ⟨{ toFun := fun u => g (Multiplicative.toAdd u)
              map_one' := by rw [toAdd_one, hg0]
              map_mul' := fun u v => by rw [toAdd_mul, hmul] }, fun x _ => ?_⟩
    show ((g x : Matrix (Fin d) (Fin d) k) - g (Multiplicative.toAdd (Multiplicative.ofAdd x))).rank
      ≤ _
    rw [toAdd_ofAdd, sub_self, rank_zero]
  obtain ⟨c, hc⟩ := exists_box_superset S
  set D₀ := 774 * H with hD₀
  set w := 2 * (d + D₀ + 2) with hw
  set c' := w + c with hc'
  set L := c' + 2 * r * c' + 2 with hL
  set b := 129 * (r * (2 * (2 * L))) with hb
  obtain ⟨M, hMN, hM⟩ := exists_cast_ne_zero k (2 * (b + 2 * L) + 1 + r * (b + 2 * L) * d)
  have : NeZero M := ⟨by omega⟩
  have hMb : 2 * (b + 2 * L) < M := by omega
  have hwrap : r * (b + 2 * L) * d ≤ M * H :=
    (show r * (b + 2 * L) * d ≤ M * 1 by linarith).trans (Nat.mul_le_mul_left _ hH)
  have hb' : 129 * (r * (2 * (2 * L))) ≤ 2 * b + 1 := by omega
  obtain ⟨Z, hZ⟩ := exists_near_family hF g hg0 H hg hM hMb hwrap hb'
  have hQpos : 0 < (box r F L).card := card_box_pos L
  have hZ1 : (blockHankel Z (box r F L)).rank - d + (Z 0 - 1).rank ≤ D₀ := by
    have h1 : (box r F L).card * ((blockHankel Z (box r F L)).rank - d + (Z 0 - 1).rank) ≤
        (box r F L).card * D₀ := by
      rw [hD₀, mul_comm _ (774 * H)]
      exact le_trans (Nat.le_add_right _ _) hZ
    exact Nat.le_of_mul_le_mul_left h1 hQpos
  have hZ2 : ∑ u ∈ box r F L, (Z u - g u).rank ≤ D₀ * (box r F L).card := by
    rw [hD₀]
    exact le_trans (Nat.le_add_left _ _) hZ
  obtain ⟨t, ht, hstep⟩ := exists_step_le (fun t => (blockHankel Z (box r F (L - w + 2 * t))).rank)
    (d + D₀ + 2) (by
      show (blockHankel Z (box r F (L - w + 2 * (d + D₀ + 2)))).rank < _
      rw [show L - w + 2 * (d + D₀ + 2) = L by omega]
      omega)
  set j := L - w + 2 * t with hj
  have hstep' : (blockHankel Z (box r F (j + 2))).rank ≤ (blockHankel Z (box r F j)).rank := by
    rw [show j + 2 = L - w + 2 * (t + 1) by omega]
    exact hstep
  obtain ⟨τ, O, P, hOP⟩ := exists_hom_of_rank_blockHankel Z j hstep'
  have hpL : (blockHankel Z (box r F (j + 2))).rank ≤ d + D₀ := by
    have := rank_blockHankel_mono Z (box_mono (r := r) (F := F) (show j + 2 ≤ L by omega))
    omega
  obtain ⟨τ', O', P', hτ'⟩ := exists_hom_rank_sub_le (d := d) (box r F 1) closure_box_one τ O P
  have hτ'D : ∀ u, ((O * (τ u).1 * P) -
      O' * (τ' u : Matrix (Fin d) (Fin d) k) * P').rank ≤ D₀ := fun u =>
    (hτ' u).trans (by omega)
  have hZ0 : Z 0 = O * P := by
    rw [hOP 0 (zero_mem_box j), ofAdd_zero, map_one, Units.val_one, Matrix.mul_one]
  have hOP' : (O' * P' - 1).rank ≤ 2 * D₀ := by
    have h1 := hτ'D 1
    rw [map_one, map_one, Units.val_one, Units.val_one, Matrix.mul_one, Matrix.mul_one,
      ← hZ0, rank_sub_comm] at h1
    have h2 : (Z 0 - 1).rank ≤ D₀ := by omega
    exact (rank_sub_le_sub_add_sub _ (Z 0) _).trans (by omega)
  obtain ⟨ρ, hρ⟩ := exists_hom_conj τ' O' P' hOP'
  refine ⟨ρ, fun x hx => ?_⟩
  have hρZ : ∀ u ∈ box r F j,
      ((ρ (Multiplicative.ofAdd u) : Matrix (Fin d) (Fin d) k) - Z u).rank ≤ 7 * D₀ := by
    intro u hu
    rw [hOP u hu]
    refine (rank_sub_le_sub_add_sub _
      (O' * (τ' (Multiplicative.ofAdd u) : Matrix (Fin d) (Fin d) k) * P') _).trans ?_
    have h1 := hρ (Multiplicative.ofAdd u)
    have h2 := hτ'D (Multiplicative.ofAdd u)
    rw [rank_sub_comm] at h2
    omega
  set e : (Fin r → ℤ) × F → ℕ := fun u =>
    ((ρ (Multiplicative.ofAdd u) : Matrix (Fin d) (Fin d) k) - g u).rank with he
  have he_le : ∀ u ∈ box r F j, e u ≤ 7 * D₀ + (Z u - g u).rank := by
    intro u hu
    exact (rank_sub_le_sub_add_sub _ (Z u) _).trans (add_le_add (hρZ u hu) le_rfl)
  have hjL : box r F j ⊆ box r F L := box_mono (by omega)
  have hsum : ∑ u ∈ box r F j, e u ≤ 8 * D₀ * (box r F L).card := by
    have h1 := Finset.sum_le_sum he_le
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    have h2 : ∑ u ∈ box r F j, (Z u - g u).rank ≤ ∑ u ∈ box r F L, (Z u - g u).rank :=
      Finset.sum_le_sum_of_subset hjL
    have h3 := Finset.card_le_card hjL
    have h4 := Nat.mul_le_mul_right (7 * D₀) h3
    linarith
  have hxc := hc x hx
  have hcj : c ≤ j := by omega
  set A := (box r F j).filter fun u => u + x ∈ box r F j with hA
  have hAsub : box r F (j - c) ⊆ A := box_sub_subset_filter j c hcj hxc
  have hcard : (box r F L).card ≤ 2 * A.card := by
    have h1 := card_box_le_two_mul (r := r) (F := F) L c' (by omega) (by
      have : L - c' = 2 * r * c' + 2 := by omega
      rw [this]
      nlinarith)
    have h2 : (box r F (L - c')).card ≤ A.card :=
      (Finset.card_le_card (box_mono (by omega))).trans (Finset.card_le_card hAsub)
    have h3 : ((box r F L).card : ℝ) ≤ 2 * A.card := h1.trans (by
      have : ((box r F (L - c')).card : ℝ) ≤ A.card := by exact_mod_cast h2
      linarith)
    exact_mod_cast h3
  have hApos : 0 < A.card := by
    have := card_box_pos (r := r) (F := F) (j - c)
    exact this.trans_le (Finset.card_le_card hAsub)
  have hav := card_mul_le_of_average (box r F j) A x
    (fun u hu => (Finset.mem_filter.1 hu)) e
    ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank H
    (fun u _ => rank_sub_le_of_near_hom g hg ρ x u)
  have hfin : A.card * ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤
      A.card * (24769 * H) := by
    have h6 : 2 * ∑ u ∈ box r F j, e u ≤ A.card * (32 * D₀) := by
      calc 2 * ∑ u ∈ box r F j, e u ≤ 2 * (8 * D₀ * (box r F L).card) :=
            Nat.mul_le_mul_left _ hsum
        _ = 16 * D₀ * (box r F L).card := by ring
        _ ≤ 16 * D₀ * (2 * A.card) := Nat.mul_le_mul_left _ hcard
        _ = A.card * (32 * D₀) := by ring
    calc A.card * ((g x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤
          A.card * H + A.card * (32 * D₀) := hav.trans (by omega)
      _ = A.card * (24769 * H) := by rw [hD₀]; ring
  exact Nat.le_of_mul_le_mul_left hfin hApos

end B0163
