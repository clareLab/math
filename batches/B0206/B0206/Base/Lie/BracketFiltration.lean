module

public import B0206.Base.Lie.CarnotGroupLaw

@[expose] public section

namespace B0206.Base

theorem rightNormedBracket_eq_zero_of_smul {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (w : 𝔤) :
    ∀ l : List 𝔤, (∀ x ∈ l, ∃ c : ℝ, x = c • w) → 2 ≤ l.length → rightNormedBracket l = 0
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | [x, y], hl, _ => by
    obtain ⟨c, rfl⟩ := hl x (by simp)
    obtain ⟨d, rfl⟩ := hl y (by simp)
    show ⁅c • w, d • w⁆ = 0
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  | x :: y :: z :: l, hl, _ => by
    show ⁅x, rightNormedBracket (y :: z :: l)⁆ = 0
    rw [rightNormedBracket_eq_zero_of_smul w (y :: z :: l)
      (fun v hv => hl v (List.mem_cons_of_mem _ hv)) (by simp), lie_zero]

theorem forall₂_dynkinWord {α β : Type*} {R : α → β → Prop} {a b : α} {a' b' : β}
    (ha : R a a') (hb : R b b') {n s : ℕ} (e : Fin n → Fin (s + 1) × Fin (s + 1)) :
    List.Forall₂ R (dynkinWord a b e) (dynkinWord a' b' e) := by
  have h1 : dynkinWord a b e = (dynkinWord true false e).map fun i => cond i a b := by
    rw [← dynkinWord_map]; rfl
  have h2 : dynkinWord a' b' e = (dynkinWord true false e).map fun i => cond i a' b' := by
    rw [← dynkinWord_map]; rfl
  rw [h1, h2, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro i _
  cases i
  · exact hb
  · exact ha

section HigherOrder

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

noncomputable def bchHigherOrderTerms (s : ℕ) (a b : 𝔤) : 𝔤 :=
  ∑ n ∈ Finset.range s, ∑ e : Fin (n + 1) → Fin (s + 1) × Fin (s + 1),
    if (∀ i, 0 < ((e i).1 : ℕ) + (e i).2) ∧ ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ s ∧
        3 ≤ ∑ i, (((e i).1 : ℕ) + (e i).2) then
      ((-1 : ℝ) ^ n / (((n : ℝ) + 1) * ((∑ i, (((e i).1 : ℕ) + (e i).2) : ℕ) : ℝ) *
        ((∏ i, (((e i).1 : ℕ).factorial * ((e i).2 : ℕ).factorial) : ℕ) : ℝ))) •
        rightNormedBracket (dynkinWord a b e)
    else 0

theorem dynkinWord_castLE {α : Type*} {n m k : ℕ} (h : m + 1 ≤ k + 1) (a b : α)
    (e : Fin n → Fin (m + 1) × Fin (m + 1)) :
    dynkinWord a b (fun i => (Fin.castLE h (e i).1, Fin.castLE h (e i).2)) =
      dynkinWord a b e := rfl

theorem le_sum_dynkinWord {n s : ℕ} {e : Fin (n + 1) → Fin (s + 1) × Fin (s + 1)}
    (he : ∀ i, 0 < ((e i).1 : ℕ) + (e i).2) : n + 1 ≤ ∑ i, (((e i).1 : ℕ) + (e i).2) :=
  calc n + 1 = ∑ _i : Fin (n + 1), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => he i

theorem bchProduct_sub_bchHigherOrderTerms {s : ℕ} (hs : 2 ≤ s) (a b : 𝔤) :
    bchProduct s a b - bchHigherOrderTerms s a b = bchProduct 2 a b := by
  unfold bchProduct bchHigherOrderTerms
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hs) ?vanish]
  case vanish =>
    intro n _ hn
    rw [Finset.mem_range, not_lt] at hn
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h1 : (∀ i, 0 < ((e i).1 : ℕ) + (e i).2) ∧ ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ s
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, le_trans (by omega)
        (le_sum_dynkinWord h1.1)⟩, sub_self]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), sub_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h3s : 3 ≤ s + 1 := by omega
  symm
  refine Fintype.sum_of_injective
    (fun (e : Fin (n + 1) → Fin 3 × Fin 3) i =>
      ((Fin.castLE h3s (e i).1, Fin.castLE h3s (e i).2) : Fin (s + 1) × Fin (s + 1)))
    ?inj _ _ ?out ?eq
  case inj =>
    intro e e' h
    funext i
    have h1 := congrArg (fun f => ((f i).1 : ℕ)) h
    have h2 := congrArg (fun f => ((f i).2 : ℕ)) h
    simp only [Fin.val_castLE] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  case out =>
    intro e he
    by_cases h1 : (∀ i, 0 < ((e i).1 : ℕ) + (e i).2) ∧ ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ s
    · by_cases h3 : 3 ≤ ∑ i, (((e i).1 : ℕ) + (e i).2)
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, h3⟩, sub_self]
      · exfalso
        apply he
        have hle : ∀ i, ((e i).1 : ℕ) + (e i).2 ≤ 2 := fun i => by
          have := Finset.single_le_sum (f := fun i => ((e i).1 : ℕ) + (e i).2)
            (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        exact ⟨fun i => (⟨(e i).1, by have := hle i; omega⟩,
          ⟨(e i).2, by have := hle i; omega⟩), rfl⟩
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), sub_zero]
  case eq =>
    intro e
    simp only [Fin.val_castLE, dynkinWord_castLE]
    by_cases h1 : ∀ i, 0 < ((e i).1 : ℕ) + (e i).2
    · by_cases h2 : ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ 2
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, by omega⟩,
          ite_eq_right (fun h => by omega), sub_zero]
      · rw [ite_eq_right (fun h => h2 h.2)]
        by_cases h3 : ∑ i, (((e i).1 : ℕ) + (e i).2) ≤ s
        · rw [ite_eq_left ⟨h1, h3⟩, ite_eq_left ⟨h1, h3, by omega⟩, sub_self]
        · rw [ite_eq_right (fun h => h3 h.2), ite_eq_right (fun h => h3 h.2.1), sub_zero]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h1 h.1),
        ite_eq_right (fun h => h1 h.1), sub_zero]

theorem bchProduct_eq_add_bchHigherOrderTerms {s : ℕ} (hs : 2 ≤ s) (a b : 𝔤) :
    bchProduct s a b = a + b + (1 / 2 : ℝ) • ⁅a, b⁆ + bchHigherOrderTerms s a b := by
  rw [← bchProduct_two, ← bchProduct_sub_bchHigherOrderTerms hs, sub_add_cancel]

theorem bchHigherOrderTerms_mem {S : Submodule ℝ 𝔤} (s : ℕ) (a b : 𝔤)
    (h : ∀ l : List 𝔤, (∀ x ∈ l, x = a ∨ x = b) → 3 ≤ l.length → rightNormedBracket l ∈ S) :
    bchHigherOrderTerms s a b ∈ S := by
  refine Submodule.sum_mem _ fun n _ => Submodule.sum_mem _ fun e _ => ?_
  split_ifs with he
  · refine Submodule.smul_mem _ _ (h _ (fun x hx => mem_dynkinWord a b e hx) ?_)
    rw [length_dynkinWord]
    exact he.2.2
  · exact zero_mem _

theorem bchHigherOrderTerms_sub_mem {S : Submodule ℝ 𝔤} (s : ℕ) (a b a' b' : 𝔤)
    (h : ∀ (n : ℕ) (e : Fin (n + 1) → Fin (s + 1) × Fin (s + 1)),
      3 ≤ ∑ i, (((e i).1 : ℕ) + (e i).2) →
        rightNormedBracket (dynkinWord a b e) - rightNormedBracket (dynkinWord a' b' e) ∈ S) :
    bchHigherOrderTerms s a b - bchHigherOrderTerms s a' b' ∈ S := by
  unfold bchHigherOrderTerms
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e _ => ?_
  split_ifs with he
  · rw [← smul_sub]
    exact Submodule.smul_mem _ _ (h n e he.2.2)
  · rw [sub_zero]
    exact zero_mem _

theorem bchHigherOrderTerms_smul_smul (s : ℕ) (w : 𝔤) (c d : ℝ) :
    bchHigherOrderTerms s (c • w) (d • w) = 0 := by
  have h := bchHigherOrderTerms_mem (S := ⊥) s (c • w) (d • w) fun l hl hlen => by
    rw [rightNormedBracket_eq_zero_of_smul w l (fun x hx => by
      rcases hl x hx with rfl | rfl
      · exact ⟨c, rfl⟩
      · exact ⟨d, rfl⟩) (by omega)]
    exact zero_mem _
  rwa [Submodule.mem_bot] at h

end HigherOrder

namespace Stratification

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

theorem mem_lowerCentralPiece_of_le_one {k : ℕ} (hk : k ≤ 1) (x : 𝔤) :
    x ∈ σ.lowerCentralPiece k :=
  σ.lowerCentralPiece_antitone hk (by rw [σ.lowerCentralPiece_one]; exact Submodule.mem_top)

theorem lie_mem_lowerCentralPiece_add {p q : ℕ} {x y : 𝔤} (hx : x ∈ σ.lowerCentralPiece p)
    (hy : y ∈ σ.lowerCentralPiece q) : ⁅x, y⁆ ∈ σ.lowerCentralPiece (p + q) := by
  refine Submodule.iSup_induction (motive := fun x => ⁅x, y⁆ ∈ σ.lowerCentralPiece (p + q)) _ hx
    (fun m a ha => ?_) (by rw [zero_lie]; exact zero_mem _)
    (fun a b ha hb => by rw [add_lie]; exact add_mem ha hb)
  exact Submodule.iSup_induction (motive := fun y => ⁅a, y⁆ ∈ σ.lowerCentralPiece (p + q)) _ hy
    (fun n b hb => σ.gradedPiece_le_lowerCentralPiece (by omega)
      (σ.lie_mem_gradedPiece _ ha _ hb))
    (by rw [lie_zero]; exact zero_mem _) (fun b c hb hc => by rw [lie_add]; exact add_mem hb hc)

theorem lie_mem_lowerCentralPiece_succ {k : ℕ} {u : 𝔤} (hu : u ∈ σ.lowerCentralPiece k)
    (x : 𝔤) : ⁅u, x⁆ ∈ σ.lowerCentralPiece (k + 1) := by
  rw [← lie_skew]
  exact neg_mem (σ.lie_mem_lowerCentralPiece x hu)

theorem rightNormedBracket_mem_lowerCentralPiece (b : ℕ) :
    ∀ l : List 𝔤, (∀ x ∈ l, x ∈ σ.lowerCentralPiece b) →
      rightNormedBracket l ∈ σ.lowerCentralPiece (l.length * b)
  | [], _ => zero_mem _
  | [x], h => by simpa [rightNormedBracket] using h x (by simp)
  | x :: y :: l, h => by
    have ih := rightNormedBracket_mem_lowerCentralPiece b (y :: l)
      (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hl : (x :: y :: l).length * b = b + (y :: l).length * b := by
      simp only [List.length_cons]; ring
    show ⁅x, rightNormedBracket (y :: l)⁆ ∈ _
    rw [hl]
    exact σ.lie_mem_lowerCentralPiece_add (h x (by simp)) ih

theorem rightNormedBracket_sub_mem_lowerCentralPiece (a : ℕ) {l l' : List 𝔤}
    (h : List.Forall₂ (fun x x' => x - x' ∈ σ.lowerCentralPiece a) l l') :
    rightNormedBracket l - rightNormedBracket l' ∈
      σ.lowerCentralPiece (a + (l.length - 1)) := by
  induction h with
  | nil => simp [rightNormedBracket]
  | @cons x x' t t' hx ht ih =>
    cases ht with
    | nil => simpa [rightNormedBracket] using hx
    | @cons y y' u u' hy hu =>
      show ⁅x, rightNormedBracket (y :: u)⁆ - ⁅x', rightNormedBracket (y' :: u')⁆ ∈ _
      have e : ⁅x, rightNormedBracket (y :: u)⁆ - ⁅x', rightNormedBracket (y' :: u')⁆ =
          ⁅x - x', rightNormedBracket (y :: u)⁆ +
            ⁅x', rightNormedBracket (y :: u) - rightNormedBracket (y' :: u')⁆ := by
        rw [sub_lie, lie_sub]; abel
      rw [e]
      have hR := σ.rightNormedBracket_mem_lowerCentralPiece 1 (y :: u)
        (fun z _ => σ.mem_lowerCentralPiece_of_le_one le_rfl z)
      have h1 := σ.lie_mem_lowerCentralPiece_add hx hR
      have h2 := σ.lie_mem_lowerCentralPiece_add
        (σ.mem_lowerCentralPiece_of_le_one le_rfl x') ih
      refine add_mem (σ.lowerCentralPiece_antitone ?_ h1) (σ.lowerCentralPiece_antitone ?_ h2)
      · simp only [List.length_cons, mul_one]; omega
      · simp only [List.length_cons]; omega

theorem bchHigherOrderTerms_sub_mem_lowerCentralPiece (s k : ℕ) {a b a' b' : 𝔤}
    (ha : a - a' ∈ σ.lowerCentralPiece k) (hb : b - b' ∈ σ.lowerCentralPiece k) :
    bchHigherOrderTerms s a b - bchHigherOrderTerms s a' b' ∈ σ.lowerCentralPiece (k + 2) := by
  refine bchHigherOrderTerms_sub_mem s a b a' b' fun n e he => ?_
  have h := σ.rightNormedBracket_sub_mem_lowerCentralPiece k
    (forall₂_dynkinWord (R := fun x x' => x - x' ∈ σ.lowerCentralPiece k) ha hb e)
  rw [length_dynkinWord] at h
  exact σ.lowerCentralPiece_antitone (by omega) h

theorem bchHigherOrderTerms_mem_lowerCentralPiece (s j : ℕ) {a b : 𝔤}
    (ha : a ∈ σ.lowerCentralPiece j) (hb : b ∈ σ.lowerCentralPiece j) :
    bchHigherOrderTerms s a b ∈ σ.lowerCentralPiece (3 * j) := by
  refine bchHigherOrderTerms_mem s a b fun l hl hlen => ?_
  have h := σ.rightNormedBracket_mem_lowerCentralPiece j l fun x hx => by
    rcases hl x hx with rfl | rfl
    · exact ha
    · exact hb
  exact σ.lowerCentralPiece_antitone (Nat.mul_le_mul_right j hlen) h

theorem bchHigherOrderTerms_mem_of_smul (s k : ℕ) (w : 𝔤) (c d : ℝ) {a b : 𝔤}
    (ha : a - c • w ∈ σ.lowerCentralPiece k) (hb : b - d • w ∈ σ.lowerCentralPiece k) :
    bchHigherOrderTerms s a b ∈ σ.lowerCentralPiece (k + 2) := by
  have h := σ.bchHigherOrderTerms_sub_mem_lowerCentralPiece s k ha hb
  rwa [bchHigherOrderTerms_smul_smul, sub_zero] at h

variable (h2 : 2 ≤ σ.step)
include h2

theorem bchProduct_sub_add_mem {j : ℕ} {a b : 𝔤} (ha : a ∈ σ.lowerCentralPiece j)
    (hb : b ∈ σ.lowerCentralPiece j) :
    bchProduct σ.step a b - (a + b) ∈ σ.lowerCentralPiece (2 * j) := by
  rw [bchProduct_eq_add_bchHigherOrderTerms h2]
  have e : a + b + (1 / 2 : ℝ) • ⁅a, b⁆ + bchHigherOrderTerms σ.step a b - (a + b) =
      (1 / 2 : ℝ) • ⁅a, b⁆ + bchHigherOrderTerms σ.step a b := by abel
  rw [e]
  refine add_mem (Submodule.smul_mem _ _ ?_) ?_
  · rw [two_mul]; exact σ.lie_mem_lowerCentralPiece_add ha hb
  · exact σ.lowerCentralPiece_antitone (by omega)
      (σ.bchHigherOrderTerms_mem_lowerCentralPiece σ.step j ha hb)

theorem bchProduct_sub_sub_mem {k : ℕ} {y y' : 𝔤} (hy : y - y' ∈ σ.lowerCentralPiece k)
    (v : 𝔤) : (bchProduct σ.step y v - y) - (bchProduct σ.step y' v - y') ∈
      σ.lowerCentralPiece (k + 1) := by
  rw [bchProduct_eq_add_bchHigherOrderTerms h2, bchProduct_eq_add_bchHigherOrderTerms h2]
  have e : y + v + (1 / 2 : ℝ) • ⁅y, v⁆ + bchHigherOrderTerms σ.step y v - y -
      (y' + v + (1 / 2 : ℝ) • ⁅y', v⁆ + bchHigherOrderTerms σ.step y' v - y') =
      (1 / 2 : ℝ) • ⁅y - y', v⁆ +
        (bchHigherOrderTerms σ.step y v - bchHigherOrderTerms σ.step y' v) := by
    rw [sub_lie, smul_sub]; abel
  rw [e]
  refine add_mem (Submodule.smul_mem _ _ (σ.lie_mem_lowerCentralPiece_succ hy v)) ?_
  exact σ.lowerCentralPiece_antitone (by omega)
    (σ.bchHigherOrderTerms_sub_mem_lowerCentralPiece σ.step k hy
      (by rw [sub_self]; exact zero_mem _))

theorem groupCommutator_sub_lie_mem {k : ℕ} (hk : 1 ≤ k) (u : 𝔤) {v : 𝔤}
    (hv : v ∈ σ.lowerCentralPiece k) :
    bchProduct σ.step (bchProduct σ.step (bchProduct σ.step u v) (-u)) (-v) - ⁅u, v⁆ ∈
      σ.lowerCentralPiece (k + 2) := by
  set p := bchProduct σ.step u v with hp
  set q := bchProduct σ.step p (-u) with hq
  set γ := bchProduct σ.step q (-v) with hγ
  have hL1 : ∀ x : 𝔤, x ∈ σ.lowerCentralPiece 1 := σ.mem_lowerCentralPiece_of_le_one le_rfl
  have e1 : p - (u + v + (1 / 2 : ℝ) • ⁅u, v⁆) ∈ σ.lowerCentralPiece (k + 2) := by
    rw [hp, bchProduct_eq_add_bchHigherOrderTerms h2, add_sub_cancel_left]
    exact σ.bchHigherOrderTerms_mem_of_smul σ.step k u 1 0 (by simp) (by simpa using hv)
  have huv : ⁅u, v⁆ ∈ σ.lowerCentralPiece (k + 1) := by
    have := σ.lie_mem_lowerCentralPiece_add (hL1 u) hv
    rwa [add_comm] at this
  have hpu : p - u ∈ σ.lowerCentralPiece k := by
    have e : p - u = (p - (u + v + (1 / 2 : ℝ) • ⁅u, v⁆)) + v + (1 / 2 : ℝ) • ⁅u, v⁆ := by abel
    rw [e]
    refine add_mem (add_mem (σ.lowerCentralPiece_antitone (by omega) e1) hv)
      (Submodule.smul_mem _ _ (σ.lowerCentralPiece_antitone (by omega) huv))
  have e2 : q - (p + -u + (1 / 2 : ℝ) • ⁅p, -u⁆) ∈ σ.lowerCentralPiece (k + 2) := by
    rw [hq, bchProduct_eq_add_bchHigherOrderTerms h2, add_sub_cancel_left]
    exact σ.bchHigherOrderTerms_mem_of_smul σ.step k u 1 (-1) (by simpa using hpu)
      (by simp)
  have hpu' : ⁅p, -u⁆ - ⁅u, v⁆ ∈ σ.lowerCentralPiece (k + 2) := by
    have e : ⁅p, -u⁆ - ⁅u, v⁆ = -⁅p - (u + v + (1 / 2 : ℝ) • ⁅u, v⁆), u⁆ -
        (1 / 2 : ℝ) • ⁅⁅u, v⁆, u⁆ := by
      simp only [lie_neg, sub_lie, add_lie, smul_lie, lie_self]
      rw [← lie_skew v u]
      abel
    rw [e]
    refine sub_mem (neg_mem (σ.lowerCentralPiece_antitone (by omega)
      (σ.lie_mem_lowerCentralPiece_succ e1 u))) (Submodule.smul_mem _ _ ?_)
    exact σ.lie_mem_lowerCentralPiece_succ huv u
  have hqv : q - v ∈ σ.lowerCentralPiece (k + 1) := by
    have e : q - v = (q - (p + -u + (1 / 2 : ℝ) • ⁅p, -u⁆)) +
        (p - (u + v + (1 / 2 : ℝ) • ⁅u, v⁆)) + (1 / 2 : ℝ) • (⁅p, -u⁆ - ⁅u, v⁆) + ⁅u, v⁆ := by
      rw [smul_sub]
      module
    rw [e]
    refine add_mem (add_mem (add_mem ?_ ?_) (Submodule.smul_mem _ _ ?_)) huv
    · exact σ.lowerCentralPiece_antitone (by omega) e2
    · exact σ.lowerCentralPiece_antitone (by omega) e1
    · exact σ.lowerCentralPiece_antitone (by omega) hpu'
  have e3 : γ - (q + -v + (1 / 2 : ℝ) • ⁅q, -v⁆) ∈ σ.lowerCentralPiece (k + 2) := by
    rw [hγ, bchProduct_eq_add_bchHigherOrderTerms h2, add_sub_cancel_left]
    exact σ.lowerCentralPiece_antitone (by omega)
      (σ.bchHigherOrderTerms_mem_of_smul σ.step (k + 1) v 1 (-1) (by simpa using hqv)
        (by simp))
  have hqv' : ⁅q, -v⁆ ∈ σ.lowerCentralPiece (k + 2) := by
    have e : ⁅q, -v⁆ = -⁅q - v, v⁆ := by rw [lie_neg, sub_lie, lie_self, sub_zero]
    rw [e]
    refine neg_mem (σ.lowerCentralPiece_antitone (by omega)
      (σ.lie_mem_lowerCentralPiece_add hqv hv))
  have e : γ - ⁅u, v⁆ = (γ - (q + -v + (1 / 2 : ℝ) • ⁅q, -v⁆)) +
      (q - (p + -u + (1 / 2 : ℝ) • ⁅p, -u⁆)) + (p - (u + v + (1 / 2 : ℝ) • ⁅u, v⁆)) +
      (1 / 2 : ℝ) • (⁅p, -u⁆ - ⁅u, v⁆) + (1 / 2 : ℝ) • ⁅q, -v⁆ := by
    rw [smul_sub]
    module
  rw [e]
  exact add_mem (add_mem (add_mem (add_mem e3 e2) e1) (Submodule.smul_mem _ _ hpu'))
    (Submodule.smul_mem _ _ hqv')

end Stratification

end B0206.Base
