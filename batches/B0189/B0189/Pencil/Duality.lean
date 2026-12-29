module

public import B0189.Pencil.Class
public import B0189.Pencil.RankFunction

@[expose] public section

namespace B0189.Pencil

open Matrix LinearPencil

noncomputable def complexRank : SylvesterRankFunction ℂ where
  toFun _ _ A := (A.rank : ℝ)
  map_zero _ _ := by rw [Matrix.rank_zero, Nat.cast_zero]
  map_one := by rw [Matrix.rank_one, Fintype.card_fin, Nat.cast_one]
  mul_le_left A B := by exact_mod_cast Matrix.rank_mul_le_left A B
  mul_le_right A B := by exact_mod_cast Matrix.rank_mul_le_right A B
  map_blockDiagonal A B := by
    rw [Matrix.rank_reindex, rank_fromBlocks_zero, Nat.cast_add]
  le_blockTriangular A B C := by
    rw [Matrix.rank_reindex]
    exact_mod_cast rank_le_fromBlocks A B C

section Evaluation

variable {R : Type*} [Ring R] [Algebra ℂ R] {s : ℕ}

theorem ev_directSum {m n m' n' : Type*} (x : Fin s → R) (P : Fin s → Matrix m n ℂ)
    (Q : Fin s → Matrix m' n' ℂ) :
    ev x (directSum P Q) = Matrix.fromBlocks (ev x P) 0 0 (ev x Q) := by
  ext (i | i) (j | j) <;> simp [ev, directSum]

theorem ev_copies {m n : Type*} [DecidableEq m] (k : ℕ) (x : Fin s → R)
    (P : Fin s → Matrix m n ℂ) :
    ev x (copies k P) = Matrix.blockDiagonal fun _ : Fin k => ev x P :=
  (blockDiagonal_ev k x P).symm

theorem mul_rankOf_le_of_degenerates (ρ : SylvesterRankFunction R) (x : Fin s → R)
    {p q p' q' k l : ℕ} (P : Fin s → Matrix (Fin p) (Fin q) ℂ)
    (Q : Fin s → Matrix (Fin p') (Fin q') ℂ) (Z : Fin s → Matrix (Fin k) (Fin l) ℂ) (m b : ℕ)
    (h : Degenerates (directSum (copies m P) Z) (directSum (copies b Q) Z)) :
    b * rankOf ρ (ev x Q) ≤ m * rankOf ρ (ev x P) := by
  have h' := rankOf_ev_le_of_degenerates ρ x h
  rw [ev_directSum, ev_directSum, rankOf_fromBlocks_zero, rankOf_fromBlocks_zero, ev_copies,
    ev_copies, rankOf_blockDiagonal, rankOf_blockDiagonal] at h'
  linarith

end Evaluation

theorem le_of_forall_le_add_div {d x y : ℝ} (h : ∀ t : ℕ, 1 ≤ t → d ≤ x + y / t) : d ≤ x := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, ht⟩ := exists_nat_gt (max 1 (y / (d - x)))
  have ht1 : (1 : ℝ) ≤ t := (le_max_left _ _).trans ht.le
  have htpos : (0 : ℝ) < t := by linarith
  have h1 := h t (by exact_mod_cast ht1)
  have h2 : y / (d - x) < t := (le_max_right _ _).trans_lt ht
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at h2
  have h3 : y / t < d - x := by
    rw [div_lt_iff₀ htpos, mul_comm]
    exact h2
  linarith

def pencilOf {s : ℕ} {m n : Type} [Fintype m] [Fintype n] (P : Fin s → Matrix m n ℂ) :
    PencilData s where
  rows := m
  cols := n
  coeff := P

namespace PencilClass

variable {s : ℕ}

def toPencilRank (f : PencilClass s →+ ℝ) (hf : ∀ a b, CatalyticLE a b → f a ≤ f b) :
    PencilRank s where
  toFun P := f (mk (pencilOf P))
  mono h := hf _ _ (catalyticLE_of_degeneratesTo ((degeneratesTo_mk _ _).mpr h))
  add P Q := by
    rw [← map_add, mk_add]
    rfl

theorem degeneratesTo_nsmul_iff {p q p' q' : ℕ} (P : Fin s → Matrix (Fin p) (Fin q) ℂ)
    (Q : Fin s → Matrix (Fin p') (Fin q') ℂ) (m b : ℕ) :
    DegeneratesTo (m • mk (pencilOf P)) (b • mk (pencilOf Q)) ↔
      Degenerates (copies m P) (copies b Q) := by
  rw [nsmul_mk, nsmul_mk]
  exact degeneratesTo_mk _ _

theorem degeneratesTo_add_iff {p q p' q' k l : ℕ} (P : Fin s → Matrix (Fin p) (Fin q) ℂ)
    (Q : Fin s → Matrix (Fin p') (Fin q') ℂ) (Z : Fin s → Matrix (Fin k) (Fin l) ℂ) (m b : ℕ) :
    DegeneratesTo (m • mk (pencilOf P) + mk (pencilOf Z)) (b • mk (pencilOf Q) + mk (pencilOf Z)) ↔
      Degenerates (directSum (copies m P) Z) (directSum (copies b Q) Z) := by
  rw [nsmul_mk, nsmul_mk, mk_add, mk_add]
  exact degeneratesTo_mk _ _

theorem exists_fin (a : PencilClass s) :
    ∃ (k l : ℕ) (Z : Fin s → Matrix (Fin k) (Fin l) ℂ), a = mk (pencilOf Z) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  refine ⟨Fintype.card x.rows, Fintype.card x.cols, fun c =>
    (x.coeff c).submatrix (Fintype.equivFin x.rows).symm (Fintype.equivFin x.cols).symm, ?_⟩
  refine mk_eq_mk ⟨degenerates_submatrix x.coeff (Fintype.equivFin x.rows).symm
    (Fintype.equivFin x.cols).symm, ?_⟩
  exact degenerates_of_submatrix_equiv (Fintype.equivFin x.rows).symm
    (Fintype.equivFin x.cols).symm fun c => rfl

theorem exists_degeneratesTo_nsmul {p q : ℕ} {P : Fin s → Matrix (Fin p) (Fin q) ℂ}
    (hP : SpansLinearForms P) (a : PencilClass s) :
    ∃ n : ℕ, DegeneratesTo (n • mk (pencilOf P)) a := by
  classical
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨L, R, hLR⟩ := exists_eq_sum_of_spans hP x.coeff
  refine ⟨Fintype.card (Fin p × x.rows), ?_⟩
  rw [nsmul_mk]
  refine (degeneratesTo_mk _ _).mpr ?_
  have h₁ : Degenerates (copies (Fintype.card (Fin p × x.rows)) P)
      (fun a => Matrix.blockDiagonal fun _ : Fin p × x.rows => P a) :=
    degenerates_of_submatrix (Prod.map id (Fintype.equivFin (Fin p × x.rows)))
      (Prod.map id (Fintype.equivFin (Fin p × x.rows))) fun a => by
        show Matrix.blockDiagonal (fun _ : Fin p × x.rows => P a) = _
        ext ⟨i, u⟩ ⟨j, v⟩
        simp [copies, Matrix.blockDiagonal_apply,
          (Fintype.equivFin (Fin p × x.rows)).injective.eq_iff]
  have h₂ : Degenerates (fun a => Matrix.blockDiagonal fun _ : Fin p × x.rows => P a)
      x.coeff := by
    rw [hLR]
    exact degenerates_blockDiagonal_sum P L R
  exact degenerates_trans h₁ h₂

theorem not_degeneratesTo_add_self {p q : ℕ} {P : Fin s → Matrix (Fin p) (Fin q) ℂ}
    (hs : 1 ≤ s) (hP : SpansLinearForms P) (z : PencilClass s) :
    ¬ DegeneratesTo z (mk (pencilOf P) + z) := by
  obtain ⟨k, l, Z, rfl⟩ := exists_fin z
  intro h
  rw [mk_add] at h
  have h' : Degenerates Z (directSum P Z) := (degeneratesTo_mk _ _).mp h
  have hzero : ∀ a, P a = 0 := by
    intro a
    ext i j
    by_contra hne
    have h₁ := rankOf_ev_le_of_degenerates complexRank (Pi.single a (1 : ℂ)) h'
    rw [ev_directSum, rankOf_fromBlocks_zero] at h₁
    have hev : ev (Pi.single a (1 : ℂ)) P i j = P a i j := by
      simp [ev, Pi.single_apply]
    have hM : (ev (Pi.single a (1 : ℂ)) P).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) *
        Matrix.of (fun _ _ => (P a i j)⁻¹) = 1 := by
      ext u v
      rw [Subsingleton.elim u v]
      simp [Matrix.mul_apply, hev]
      exact mul_inv_cancel₀ hne
    have h₂ := complexRank.mul_le_left
      ((ev (Pi.single a (1 : ℂ)) P).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j))
      (Matrix.of (fun _ _ => (P a i j)⁻¹) : Matrix (Fin 1) (Fin 1) ℂ)
    rw [hM, complexRank.map_one] at h₂
    have h₃ := rankOf_submatrix_le complexRank (ev (Pi.single a (1 : ℂ)) P)
      (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
    rw [rankOf_fin] at h₃
    linarith
  have hbot : Submodule.span ℂ (Set.range fun ij : Fin p × Fin q => fun a => P a ij.1 ij.2) =
      ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨ij, rfl⟩
    funext a
    simp [hzero a]
  have h₁ : (Pi.single (⟨0, hs⟩ : Fin s) (1 : ℂ) : Fin s → ℂ) ∈ (⊥ : Submodule ℂ (Fin s → ℂ)) := by
    rw [← hbot, hP]
    exact Submodule.mem_top
  rw [Submodule.mem_bot] at h₁
  have h₂ := congrFun h₁ ⟨0, hs⟩
  simp at h₂

end PencilClass

open PencilClass

section Sets

variable {s p q p' q' : ℕ} (P : Fin s → Matrix (Fin p) (Fin q) ℂ)
  (Q : Fin s → Matrix (Fin p') (Fin q') ℂ)

def ratioSet : Set ℝ :=
  {r : ℝ | ∃ m b : ℕ, 1 ≤ m ∧ 1 ≤ b ∧ Degenerates (copies m P) (copies b Q) ∧ r = m / b}

def catalyticRatioSet : Set ℝ :=
  {r : ℝ | ∃ (m b k l : ℕ) (Z : Fin s → Matrix (Fin k) (Fin l) ℂ), 1 ≤ m ∧ 1 ≤ b ∧
    Degenerates (directSum (copies m P) Z) (directSum (copies b Q) Z) ∧ r = m / b}

variable {P Q}

theorem mem_catalyticRatioSet {m b : ℕ}
    (h : CatalyticLE (b • mk (pencilOf Q)) (m • mk (pencilOf P))) (hm : 1 ≤ m) (hb : 1 ≤ b) :
    ((m : ℝ) / b) ∈ catalyticRatioSet P Q := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨k, l, Z, rfl⟩ := exists_fin z
  exact ⟨m, b, k, l, Z, hm, hb, (degeneratesTo_add_iff P Q Z m b).mp hz, rfl⟩

theorem catalyticLE_of_mem {r : ℝ} (hr : r ∈ catalyticRatioSet P Q) :
    ∃ m b : ℕ, 1 ≤ m ∧ 1 ≤ b ∧ CatalyticLE (b • mk (pencilOf Q)) (m • mk (pencilOf P)) ∧
      r = m / b := by
  obtain ⟨m, b, k, l, Z, hm, hb, h, rfl⟩ := hr
  exact ⟨m, b, hm, hb, ⟨mk (pencilOf Z), (degeneratesTo_add_iff P Q Z m b).mpr h⟩, rfl⟩

variable (P Q)

theorem ratioSet_subset : ratioSet P Q ⊆ catalyticRatioSet P Q := by
  rintro _ ⟨m, b, hm, hb, h, rfl⟩
  exact ⟨m, b, 0, 0, fun _ => 0, hm, hb, degenerates_fromBlocks h (degenerates_refl _), rfl⟩

theorem catalyticRatioSet_bddBelow : BddBelow (catalyticRatioSet P Q) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, b, k, l, Z, hm, hb, h, rfl⟩
  positivity

variable {P Q}

theorem ratioSet_nonempty (hP : SpansLinearForms P) : (ratioSet P Q).Nonempty := by
  obtain ⟨n, hn⟩ := exists_degeneratesTo_nsmul hP (mk (pencilOf Q))
  have h : DegeneratesTo ((n + 1) • mk (pencilOf P)) (1 • mk (pencilOf Q)) := by
    rw [add_nsmul, one_nsmul, one_nsmul]
    exact (degeneratesTo_add_right _ _).trans hn
  exact ⟨_, n + 1, 1, Nat.le_add_left 1 n, le_rfl, (degeneratesTo_nsmul_iff P Q _ _).mp h, rfl⟩

theorem ratio_le_of_mem (ρ : SylvesterRankFunction (SquareZeroAlgebra s))
    (hρ : 0 < ρ.toFun p q (pencilMatrix P)) {r : ℝ} (hr : r ∈ catalyticRatioSet P Q) :
    ρ.toFun p' q' (pencilMatrix Q) / ρ.toFun p q (pencilMatrix P) ≤ r := by
  obtain ⟨m, b, k, l, Z, hm, hb, h, rfl⟩ := hr
  have h' := mul_rankOf_le_of_degenerates ρ generator P Q Z m b h
  rw [← pencilMatrix_eq_ev, ← pencilMatrix_eq_ev, rankOf_fin, rankOf_fin] at h'
  have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  rw [div_le_div_iff₀ hρ hb', mul_comm _ (b : ℝ)]
  exact h'

theorem le_of_mem_catalyticRatioSet (hP : SpansLinearForms P) {d r : ℝ}
    (hd : d ∈ lowerBounds (ratioSet P Q)) (hr : r ∈ catalyticRatioSet P Q) : d ≤ r := by
  obtain ⟨m, b, hm, hb, ⟨z, hz⟩, rfl⟩ := catalyticLE_of_mem hr
  obtain ⟨h, hh⟩ := exists_degeneratesTo_nsmul hP z
  have key : ∀ t : ℕ, DegeneratesTo ((t * m) • mk (pencilOf P) + z)
      ((t * b) • mk (pencilOf Q) + z) := by
    intro t
    induction t with
    | zero => simpa using degeneratesTo_refl z
    | succ t ih =>
      have e₁ : ((t + 1) * m) • mk (pencilOf P) + z =
          m • mk (pencilOf P) + ((t * m) • mk (pencilOf P) + z) := by
        rw [add_mul, one_mul, add_nsmul]
        abel
      have e₂ : m • mk (pencilOf P) + ((t * b) • mk (pencilOf Q) + z) =
          (m • mk (pencilOf P) + z) + (t * b) • mk (pencilOf Q) := by
        abel
      have e₃ : (b • mk (pencilOf Q) + z) + (t * b) • mk (pencilOf Q) =
          ((t + 1) * b) • mk (pencilOf Q) + z := by
        rw [add_mul, one_mul, add_nsmul]
        abel
      have h₁ := (degeneratesTo_refl (m • mk (pencilOf P))).add ih
      have h₂ := hz.add (degeneratesTo_refl ((t * b) • mk (pencilOf Q)))
      rw [← e₂] at h₂
      rw [e₁, ← e₃]
      exact h₁.trans h₂
  have hmem : ∀ t : ℕ, 1 ≤ t →
      ((t * m + h : ℕ) : ℝ) / ((t * b : ℕ) : ℝ) ∈ ratioSet P Q := by
    intro t ht
    refine ⟨t * m + h, t * b,
      Nat.le_add_right_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))),
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, rfl⟩
    refine (degeneratesTo_nsmul_iff P Q _ _).mp ?_
    rw [add_nsmul]
    exact (((degeneratesTo_refl _).add hh).trans (key t)).trans (degeneratesTo_add_right _ _)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  refine le_of_forall_le_add_div (y := (h : ℝ) / b) fun t ht => ?_
  have h₁ := hd (hmem t ht)
  have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos ht
  have e : ((t * m + h : ℕ) : ℝ) / ((t * b : ℕ) : ℝ) = (m : ℝ) / b + (h : ℝ) / b / t := by
    push_cast
    field_simp
  linarith

theorem sInf_mul_le {m b : ℕ} (hb : 0 < b)
    (h : CatalyticLE (b • mk (pencilOf Q)) (m • mk (pencilOf P))) :
    sInf (catalyticRatioSet P Q) * b ≤ m := by
  have hmem : ∀ t : ℕ, 1 ≤ t →
      ((t * m + 1 : ℕ) : ℝ) / ((t * b : ℕ) : ℝ) ∈ catalyticRatioSet P Q := by
    intro t ht
    refine mem_catalyticRatioSet ?_ (Nat.le_add_left 1 _)
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    have h₁ := catalyticLE_preorder.nsmul h t
    have h₂ := catalyticLE_preorder.add h₁ (catalyticLE_preorder.zero_le (mk (pencilOf P)))
    refine rel_of_eq h₂ ?_ ?_
    · rw [add_zero, nsmul_nsmul]
    · rw [nsmul_nsmul, add_nsmul, one_nsmul]
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : ∀ t : ℕ, 1 ≤ t → sInf (catalyticRatioSet P Q) ≤ (m : ℝ) / b + 1 / b / t := by
    intro t ht
    have h₁ := csInf_le (catalyticRatioSet_bddBelow P Q) (hmem t ht)
    have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos ht
    have e : ((t * m + 1 : ℕ) : ℝ) / ((t * b : ℕ) : ℝ) = (m : ℝ) / b + 1 / b / t := by
      push_cast
      field_simp
    linarith
  have h₁ := le_of_forall_le_add_div hc
  rwa [le_div_iff₀ hbpos] at h₁

end Sets

theorem pencil_duality_degeneration : PencilDualityDegeneration := by
  intro s p q p' q' P Q hs hP
  have hne : (ratioSet P Q).Nonempty := ratioSet_nonempty hP
  have hne₂ : (catalyticRatioSet P Q).Nonempty := hne.mono (ratioSet_subset P Q)
  have hbdd := catalyticRatioSet_bddBelow P Q
  have hu : ¬ CatalyticLE (mk (pencilOf P)) 0 := by
    rintro ⟨z, hz⟩
    rw [zero_add] at hz
    exact not_degeneratesTo_add_self hs hP z hz
  obtain ⟨f, hf, hfu, hfw⟩ := exists_monotone_hom catalyticLE_preorder hu
    (fun a => (exists_degeneratesTo_nsmul hP a).imp fun _ h => catalyticLE_of_degeneratesTo h)
    (mk (pencilOf Q)) (sInf (catalyticRatioSet P Q)) fun m b hb h => sInf_mul_le hb h
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (toPencilRank f hf).sylvester := ⟨_, rfl⟩
  have hκ := (toPencilRank f hf).kappa_pos
  have hρP : ρ.toFun p q (pencilMatrix P) = (toPencilRank f hf).kappa := by
    rw [hρ, PencilRank.sylvester_pencilMatrix]
    show (toPencilRank f hf).kappa * f (mk (pencilOf P)) = _
    rw [hfu, mul_one]
  have hρQ : ρ.toFun p' q' (pencilMatrix Q) = (toPencilRank f hf).kappa * f (mk (pencilOf Q)) := by
    rw [hρ, PencilRank.sylvester_pencilMatrix]
    rfl
  have hpos : 0 < ρ.toFun p q (pencilMatrix P) := hρP ▸ hκ
  have hratio : ρ.toFun p' q' (pencilMatrix Q) / ρ.toFun p q (pencilMatrix P) =
      f (mk (pencilOf Q)) := by
    rw [hρP, hρQ]
    field_simp
  have hle : f (mk (pencilOf Q)) ≤ sInf (catalyticRatioSet P Q) := by
    rw [← hratio]
    exact le_csInf hne₂ fun r hr => ratio_le_of_mem ρ hpos hr
  refine ⟨sInf (catalyticRatioSet P Q), ⟨fun r hr => csInf_le hbdd (ratioSet_subset P Q hr),
    fun d hd => le_csInf hne₂ fun r hr => le_of_mem_catalyticRatioSet hP hd hr⟩,
    isGLB_csInf hne₂ hbdd, ⟨ρ, hpos, ?_⟩, ?_⟩
  · rw [hratio]
    exact le_antisymm hfw hle
  · rintro _ ⟨ρ', hρ', rfl⟩
    exact le_csInf hne₂ fun r hr => ratio_le_of_mem ρ' hρ' hr

end B0189.Pencil
