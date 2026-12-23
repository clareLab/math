module

public import B0061.Defs

@[expose] public section

namespace B0061

open Finset

section General

variable {α : Type*}

private theorem weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    0 ≤ p ^ m * (1 - p) ^ n :=
  mul_nonneg (pow_nonneg hp0 m) (pow_nonneg (sub_nonneg.mpr hp1) n)

theorem bern_empty (p : ℝ) (φ : Finset α → ℝ) : bern p ∅ φ = φ ∅ := by
  simp [bern]

theorem bern_congr {p : ℝ} {Ω : Finset α} {φ ψ : Finset α → ℝ} (h : ∀ S ⊆ Ω, φ S = ψ S) :
    bern p Ω φ = bern p Ω ψ := by
  unfold bern
  exact Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.mp hS)]

theorem bern_add (p : ℝ) (Ω : Finset α) (φ ψ : Finset α → ℝ) :
    bern p Ω (fun S => φ S + ψ S) = bern p Ω φ + bern p Ω ψ := by
  unfold bern
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => mul_add _ _ _

theorem bern_sub (p : ℝ) (Ω : Finset α) (φ ψ : Finset α → ℝ) :
    bern p Ω (fun S => φ S - ψ S) = bern p Ω φ - bern p Ω ψ := by
  unfold bern
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => mul_sub _ _ _

theorem bern_const_mul (p : ℝ) (Ω : Finset α) (c : ℝ) (φ : Finset α → ℝ) :
    bern p Ω (fun S => c * φ S) = c * bern p Ω φ := by
  unfold bern
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem bern_mul_const (p : ℝ) (Ω : Finset α) (c : ℝ) (φ : Finset α → ℝ) :
    bern p Ω (fun S => φ S * c) = bern p Ω φ * c := by
  unfold bern
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem bern_div_const (p : ℝ) (Ω : Finset α) (c : ℝ) (φ : Finset α → ℝ) :
    bern p Ω (fun S => φ S / c) = bern p Ω φ / c := by
  simp only [div_eq_mul_inv]
  exact bern_mul_const p Ω c⁻¹ φ

theorem bern_neg (p : ℝ) (Ω : Finset α) (φ : Finset α → ℝ) :
    bern p Ω (fun S => -φ S) = -bern p Ω φ := by
  have h := bern_const_mul p Ω (-1) φ
  simp only [neg_one_mul] at h
  exact h

theorem bern_sum {ι : Type*} (p : ℝ) (Ω : Finset α) (s : Finset ι) (φ : ι → Finset α → ℝ) :
    bern p Ω (fun S => ∑ i ∈ s, φ i S) = ∑ i ∈ s, bern p Ω (φ i) := by
  unfold bern
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem bern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Ω : Finset α} {φ : Finset α → ℝ}
    (h : ∀ S ⊆ Ω, 0 ≤ φ S) : 0 ≤ bern p Ω φ := by
  unfold bern
  exact Finset.sum_nonneg fun S hS =>
    mul_nonneg (weight_nonneg hp0 hp1 _ _) (h S (Finset.mem_powerset.mp hS))

theorem bern_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Ω : Finset α} {φ ψ : Finset α → ℝ}
    (h : ∀ S ⊆ Ω, φ S ≤ ψ S) : bern p Ω φ ≤ bern p Ω ψ := by
  unfold bern
  exact Finset.sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (weight_nonneg hp0 hp1 _ _)

end General

section Insert

variable {α : Type*} [DecidableEq α]

theorem bern_insert {x : α} {Ω : Finset α} (hx : x ∉ Ω) (p : ℝ) (φ : Finset α → ℝ) :
    bern p (insert x Ω) φ = p * bern p Ω (fun S => φ (insert x S)) + (1 - p) * bern p Ω φ := by
  unfold bern
  rw [Finset.sum_powerset_insert hx, Finset.card_insert_of_notMem hx, Finset.mul_sum,
    Finset.mul_sum]
  refine (add_comm _ _).trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem hxS,
      show Ω.card + 1 - (S.card + 1) = Ω.card - S.card by omega]
    ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hc : S.card ≤ Ω.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [show Ω.card + 1 - S.card = Ω.card - S.card + 1 by omega]
    ring

theorem bern_const (p : ℝ) (Ω : Finset α) (c : ℝ) : bern p Ω (fun _ => c) = c := by
  induction Ω using Finset.induction_on with
  | empty => exact bern_empty p _
  | insert x Ω hx ih =>
    rw [bern_insert hx, ih]
    ring

theorem bern_one (Ω : Finset α) (φ : Finset α → ℝ) : bern 1 Ω φ = φ Ω := by
  induction Ω using Finset.induction_on generalizing φ with
  | empty => exact bern_empty 1 φ
  | insert x Ω hx ih =>
    rw [bern_insert hx, ih (fun S => φ (insert x S)), sub_self, zero_mul, add_zero, one_mul]

theorem bern_zero (Ω : Finset α) (φ : Finset α → ℝ) : bern 0 Ω φ = φ ∅ := by
  induction Ω using Finset.induction_on generalizing φ with
  | empty => exact bern_empty 0 φ
  | insert x Ω hx ih =>
    rw [bern_insert hx, ih φ, sub_zero, zero_mul, zero_add, one_mul]

theorem bern_union_disjoint {Ω₁ Ω₂ : Finset α} (h : Disjoint Ω₁ Ω₂) (p : ℝ)
    (φ : Finset α → ℝ) :
    bern p (Ω₁ ∪ Ω₂) φ = bern p Ω₁ (fun S₁ => bern p Ω₂ (fun S₂ => φ (S₁ ∪ S₂))) := by
  revert h φ
  induction Ω₂ using Finset.induction_on with
  | empty =>
    intro _ φ
    simp only [Finset.union_empty, bern_empty]
  | insert x Ω₂ hx ih =>
    intro h φ
    rw [Finset.disjoint_insert_right] at h
    have hx' : x ∉ Ω₁ ∪ Ω₂ := fun h' => (Finset.mem_union.mp h').elim h.1 hx
    rw [Finset.union_insert, bern_insert hx', ih h.2 (fun S => φ (insert x S)), ih h.2 φ]
    simp only [bern_insert hx, Finset.union_insert]
    rw [bern_add, bern_const_mul, bern_const_mul]

private theorem union_inter_eq_left {P Q S₁ S₂ : Finset α} (h1 : S₁ ⊆ P) (h2 : S₂ ⊆ Q)
    (h : Disjoint P Q) : (S₁ ∪ S₂) ∩ P = S₁ := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h3 | h3, h4⟩
    · exact h3
    · exact absurd (h2 h3) (Finset.disjoint_left.mp h h4)
  · exact fun h3 => ⟨Or.inl h3, h1 h3⟩

private theorem union_inter_eq_right {P Q S₁ S₂ : Finset α} (h1 : S₁ ⊆ P) (h2 : S₂ ⊆ Q)
    (h : Disjoint P Q) : (S₁ ∪ S₂) ∩ Q = S₂ := by
  rw [Finset.union_comm]
  exact union_inter_eq_left h2 h1 h.symm

theorem bern_inter {Ω Ω₁ : Finset α} (h : Ω₁ ⊆ Ω) (p : ℝ) (φ : Finset α → ℝ) :
    bern p Ω (fun S => φ (S ∩ Ω₁)) = bern p Ω₁ φ := by
  have e : Ω = Ω₁ ∪ (Ω \ Ω₁) := (Finset.union_sdiff_of_subset h).symm
  rw [e, bern_union_disjoint Finset.disjoint_sdiff]
  refine bern_congr fun S₁ hS₁ => ?_
  have key : ∀ S₂ ⊆ Ω \ Ω₁, φ ((S₁ ∪ S₂) ∩ Ω₁) = φ S₁ := fun S₂ hS₂ => by
    rw [union_inter_eq_left hS₁ hS₂ Finset.disjoint_sdiff]
  rw [bern_congr key, bern_const]

theorem bern_mul_inter {Ω P Q : Finset α} (hP : P ⊆ Ω) (hQ : Q ⊆ Ω) (hPQ : Disjoint P Q)
    (p : ℝ) (φ ψ : Finset α → ℝ) :
    bern p Ω (fun S => φ (S ∩ P) * ψ (S ∩ Q)) =
      bern p Ω (fun S => φ (S ∩ P)) * bern p Ω (fun S => ψ (S ∩ Q)) := by
  have hPQ' : P ∪ Q ⊆ Ω := Finset.union_subset hP hQ
  calc bern p Ω (fun S => φ (S ∩ P) * ψ (S ∩ Q))
      = bern p Ω (fun S => φ (S ∩ (P ∪ Q) ∩ P) * ψ (S ∩ (P ∪ Q) ∩ Q)) := by
        simp only [Finset.inter_assoc, Finset.union_inter_cancel_left,
          Finset.union_inter_cancel_right]
    _ = bern p (P ∪ Q) (fun U => φ (U ∩ P) * ψ (U ∩ Q)) :=
        bern_inter hPQ' p (fun U => φ (U ∩ P) * ψ (U ∩ Q))
    _ = bern p P (fun S₁ => bern p Q (fun S₂ => φ ((S₁ ∪ S₂) ∩ P) * ψ ((S₁ ∪ S₂) ∩ Q))) :=
        bern_union_disjoint hPQ p (fun U => φ (U ∩ P) * ψ (U ∩ Q))
    _ = bern p P (fun S₁ => φ S₁ * bern p Q ψ) := by
        refine bern_congr fun S₁ hS₁ => ?_
        have key : ∀ S₂ ⊆ Q, φ ((S₁ ∪ S₂) ∩ P) * ψ ((S₁ ∪ S₂) ∩ Q) = φ S₁ * ψ S₂ :=
          fun S₂ hS₂ => by
            rw [union_inter_eq_left hS₁ hS₂ hPQ, union_inter_eq_right hS₁ hS₂ hPQ]
        rw [bern_congr key, bern_const_mul]
    _ = bern p P φ * bern p Q ψ := bern_mul_const p P _ φ
    _ = bern p Ω (fun S => φ (S ∩ P)) * bern p Ω (fun S => ψ (S ∩ Q)) := by
        rw [bern_inter hP, bern_inter hQ]

theorem bern_of_erase_eq {Ω : Finset α} {x : α} (hx : x ∈ Ω) {φ : Finset α → ℝ}
    (hφ : ∀ S, φ (S.erase x) = φ S) (p : ℝ) :
    bern p Ω φ = bern p (Ω.erase x) φ ∧
      bern p Ω (fun S => if x ∈ S then 0 else φ S) = (1 - p) * bern p Ω φ ∧
      bern p Ω (fun S => if x ∈ S then φ S else 0) = p * bern p Ω φ := by
  obtain ⟨Ω', hx', rfl⟩ : ∃ Ω', x ∉ Ω' ∧ insert x Ω' = Ω :=
    ⟨Ω.erase x, Finset.notMem_erase x Ω, Finset.insert_erase hx⟩
  have hout : ∀ S ⊆ Ω', x ∉ S := fun S hS h => hx' (hS h)
  have hins : ∀ S ⊆ Ω', φ (insert x S) = φ S := fun S hS => by
    rw [← hφ (insert x S), Finset.erase_insert (hout S hS)]
  have h1 : bern p (insert x Ω') φ = bern p Ω' φ := by
    rw [bern_insert hx', bern_congr hins]
    ring
  refine ⟨by rw [Finset.erase_insert hx', h1], ?_, ?_⟩
  · have e1 : bern p Ω' (fun S => if x ∈ insert x S then (0 : ℝ) else φ (insert x S)) = 0 := by
      have h0 : ∀ S ⊆ Ω', (if x ∈ insert x S then (0 : ℝ) else φ (insert x S)) = 0 :=
        fun S _ => ite_eq_left (Finset.mem_insert_self x S)
      rw [bern_congr h0, bern_const]
    have e2 : bern p Ω' (fun S => if x ∈ S then (0 : ℝ) else φ S) = bern p Ω' φ :=
      bern_congr fun S hS => ite_eq_right (hout S hS)
    rw [h1, bern_insert hx', e1, e2]
    ring
  · have e1 : bern p Ω' (fun S => if x ∈ insert x S then φ (insert x S) else (0 : ℝ)) =
        bern p Ω' φ := by
      have h0 : ∀ S ⊆ Ω', (if x ∈ insert x S then φ (insert x S) else (0 : ℝ)) = φ S :=
        fun S hS => by rw [ite_eq_left (Finset.mem_insert_self x S), hins S hS]
      rw [bern_congr h0]
    have e2 : bern p Ω' (fun S => if x ∈ S then φ S else (0 : ℝ)) = 0 := by
      have h0 : ∀ S ⊆ Ω', (if x ∈ S then φ S else (0 : ℝ)) = 0 :=
        fun S hS => ite_eq_right (hout S hS)
      rw [bern_congr h0, bern_const]
    rw [h1, bern_insert hx', e1, e2]
    ring

theorem bern_map {β : Type*} [DecidableEq β] (e : α ↪ β) (Ω : Finset α) (p : ℝ)
    (φ : Finset β → ℝ) : bern p (Ω.map e) φ = bern p Ω (fun S => φ (S.map e)) := by
  induction Ω using Finset.induction_on generalizing φ with
  | empty => simp only [Finset.map_empty, bern_empty]
  | insert x Ω hx ih =>
    have hx' : e x ∉ Ω.map e := fun h => hx ((Finset.mem_map' e).mp h)
    rw [Finset.map_insert, bern_insert hx', bern_insert hx, ih (fun S => φ (insert (e x) S)),
      ih φ]
    simp only [Finset.map_insert]

theorem bern_finsetCongr {β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (p : ℝ) (φ : Finset β → ℝ) :
    bern p univ φ = bern p univ (fun S : Finset α => φ (S.map e.toEmbedding)) := by
  rw [← bern_map e.toEmbedding univ p φ, Finset.map_univ_equiv]

theorem bern_compl [Fintype α] (p : ℝ) (φ : Finset α → ℝ) :
    bern p univ (fun S => φ Sᶜ) = bern (1 - p) univ φ := by
  unfold bern
  refine Finset.sum_nbij' compl compl (fun S _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun S _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) (fun S _ => compl_compl S)
    (fun S _ => compl_compl S) fun S _ => ?_
  rw [Finset.card_compl, Finset.card_univ, sub_sub_cancel,
    Nat.sub_sub_self (Finset.card_le_univ S)]
  ring

theorem bern_mem {Ω : Finset α} {x : α} (hx : x ∈ Ω) (p : ℝ) :
    bern p Ω (fun S => if x ∈ S then 1 else 0) = p := by
  have h := (bern_of_erase_eq hx (φ := fun _ => (1 : ℝ)) (fun _ => rfl) p).2.2
  rw [bern_const, mul_one] at h
  exact h

theorem bern_card (p : ℝ) (Ω : Finset α) : bern p Ω (fun S => (S.card : ℝ)) = p * Ω.card := by
  induction Ω using Finset.induction_on with
  | empty => simp [bern_empty]
  | insert x Ω hx ih =>
    have h1 : bern p Ω (fun S => ((insert x S).card : ℝ)) =
        bern p Ω (fun S => (S.card : ℝ) + 1) :=
      bern_congr fun S hS => by
        rw [Finset.card_insert_of_notMem fun h => hx (hS h), Nat.cast_succ]
    rw [bern_insert hx, h1, bern_add, bern_const, ih, Finset.card_insert_of_notMem hx,
      Nat.cast_succ]
    ring

theorem bern_eq_singleton {Ω : Finset α} {x : α} (hx : x ∈ Ω) (p : ℝ) :
    bern p Ω (fun S => if S = {x} then 1 else 0) = p * (1 - p) ^ (Ω.card - 1) := by
  unfold bern
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Ω.powerset {x},
    ite_eq_left (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx)),
    Finset.card_singleton, pow_one]

theorem bern_card_sub_sq (p : ℝ) (Ω : Finset α) :
    bern p Ω (fun S => ((S.card : ℝ) - p * Ω.card) ^ 2) = p * (1 - p) * Ω.card := by
  induction Ω using Finset.induction_on with
  | empty => simp [bern_empty]
  | insert x Ω hx ih =>
    have key : ∀ S ⊆ Ω,
        p * (((insert x S).card : ℝ) - p * (insert x Ω).card) ^ 2 +
          (1 - p) * ((S.card : ℝ) - p * (insert x Ω).card) ^ 2 =
        ((S.card : ℝ) - p * Ω.card) ^ 2 + p * (1 - p) := by
      intro S hS
      rw [Finset.card_insert_of_notMem fun h => hx (hS h), Finset.card_insert_of_notMem hx]
      push_cast
      ring
    calc bern p (insert x Ω) (fun S => ((S.card : ℝ) - p * (insert x Ω).card) ^ 2)
        = bern p Ω (fun S => p * (((insert x S).card : ℝ) - p * (insert x Ω).card) ^ 2 +
            (1 - p) * ((S.card : ℝ) - p * (insert x Ω).card) ^ 2) := by
          rw [bern_insert hx, bern_add, bern_const_mul p Ω p, bern_const_mul p Ω (1 - p)]
      _ = bern p Ω (fun S => ((S.card : ℝ) - p * Ω.card) ^ 2 + p * (1 - p)) := bern_congr key
      _ = p * (1 - p) * (insert x Ω).card := by
          rw [bern_add, bern_const, ih, Finset.card_insert_of_notMem hx]
          push_cast
          ring

end Insert

section RowSlice

variable {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]

@[simp]
theorem mem_rowSlice {S : Finset (ι × κ)} {i : ι} {y : κ} : y ∈ rowSlice S i ↔ (i, y) ∈ S := by
  simp [rowSlice]

theorem rowSlice_union (S T : Finset (ι × κ)) (i : ι) :
    rowSlice (S ∪ T) i = rowSlice S i ∪ rowSlice T i := by
  ext y
  simp only [mem_rowSlice, Finset.mem_union]

theorem rowSlice_inter (S T : Finset (ι × κ)) (i : ι) :
    rowSlice (S ∩ T) i = rowSlice S i ∩ rowSlice T i := by
  ext y
  simp only [mem_rowSlice, Finset.mem_inter]

theorem rowSlice_eq_empty {T : Finset (ι × κ)} {J : Finset ι} (hT : T ⊆ J ×ˢ univ) {i : ι}
    (hi : i ∉ J) : rowSlice T i = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hy =>
    hi (Finset.mem_product.mp (hT (mem_rowSlice.mp hy))).1

theorem rowSlice_map_sectR (U : Finset κ) (i : ι) :
    rowSlice (U.map (Function.Embedding.sectR i κ)) i = U := by
  ext y
  simp

theorem rowSlice_inter_block (S : Finset (ι × κ)) (i : ι) :
    rowSlice (S ∩ ({i} ×ˢ univ)) i = rowSlice S i := by
  ext y
  simp

theorem bern_block_rowSlice (p : ℝ) (i : ι) (ψ : Finset κ → ℝ) :
    bern p ({i} ×ˢ (univ : Finset κ)) (fun T => ψ (rowSlice T i)) = bern p univ ψ := by
  rw [Finset.singleton_product, bern_map]
  exact bern_congr fun U _ => by rw [rowSlice_map_sectR]

theorem bern_rowSlice [Fintype ι] (p : ℝ) (i : ι) (ψ : Finset κ → ℝ) :
    bern p (univ : Finset (ι × κ)) (fun T => ψ (rowSlice T i)) = bern p univ ψ := by
  calc bern p (univ : Finset (ι × κ)) (fun T => ψ (rowSlice T i))
      = bern p (univ : Finset (ι × κ)) (fun T => ψ (rowSlice (T ∩ ({i} ×ˢ univ)) i)) := by
        simp only [rowSlice_inter_block]
    _ = bern p ({i} ×ˢ (univ : Finset κ)) (fun T => ψ (rowSlice T i)) :=
        bern_inter (Finset.subset_univ _) p (fun T => ψ (rowSlice T i))
    _ = bern p univ ψ := bern_block_rowSlice p i ψ

private theorem bern_prod_rowSlice_aux (p : ℝ) (ψ : ι → Finset κ → ℝ) (J : Finset ι) :
    bern p (J ×ˢ univ) (fun T => ∏ i ∈ J, ψ i (rowSlice T i)) = ∏ i ∈ J, bern p univ (ψ i) := by
  induction J using Finset.induction_on with
  | empty => simp [bern_empty]
  | insert j J hj ih =>
    have hd : Disjoint ({j} ×ˢ (univ : Finset κ)) (J ×ˢ univ) :=
      Finset.disjoint_product.mpr (Or.inl (Finset.disjoint_singleton_left.mpr hj))
    have hsplit : insert j J ×ˢ (univ : Finset κ) = {j} ×ˢ univ ∪ J ×ˢ univ := by
      rw [Finset.insert_eq, Finset.union_product]
    calc bern p (insert j J ×ˢ univ) (fun T => ∏ i ∈ insert j J, ψ i (rowSlice T i))
        = bern p ({j} ×ˢ univ) (fun T₁ => bern p (J ×ˢ univ) (fun T₂ =>
            ∏ i ∈ insert j J, ψ i (rowSlice (T₁ ∪ T₂) i))) := by
          rw [hsplit, bern_union_disjoint hd]
      _ = bern p ({j} ×ˢ univ) (fun T₁ => ψ j (rowSlice T₁ j) *
            bern p (J ×ˢ univ) (fun T₂ => ∏ i ∈ J, ψ i (rowSlice T₂ i))) := by
          refine bern_congr fun T₁ hT₁ => ?_
          have key : ∀ T₂ ⊆ J ×ˢ univ, ∏ i ∈ insert j J, ψ i (rowSlice (T₁ ∪ T₂) i) =
              ψ j (rowSlice T₁ j) * ∏ i ∈ J, ψ i (rowSlice T₂ i) := by
            intro T₂ hT₂
            rw [Finset.prod_insert hj, rowSlice_union, rowSlice_eq_empty hT₂ hj,
              Finset.union_empty]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hij : i ∉ ({j} : Finset ι) := fun h => hj (by
              rw [← Finset.mem_singleton.mp h]
              exact hi)
            rw [rowSlice_union, rowSlice_eq_empty hT₁ hij, Finset.empty_union]
          rw [bern_congr key, bern_const_mul]
      _ = bern p ({j} ×ˢ univ) (fun T₁ => ψ j (rowSlice T₁ j)) * ∏ i ∈ J, bern p univ (ψ i) := by
          rw [bern_mul_const, ih]
      _ = ∏ i ∈ insert j J, bern p univ (ψ i) := by
          rw [Finset.prod_insert hj, bern_block_rowSlice]

theorem bern_prod_rowSlice [Fintype ι] (p : ℝ) (ψ : ι → Finset κ → ℝ) :
    bern p (univ : Finset (ι × κ)) (fun T => ∏ i, ψ i (rowSlice T i)) =
      ∏ i, bern p univ (ψ i) := by
  rw [← Finset.univ_product_univ]
  exact bern_prod_rowSlice_aux p ψ univ

theorem bern_sum_rowSlice [Fintype ι] (p : ℝ) (ψ : ι → Finset κ → ℝ) :
    bern p (univ : Finset (ι × κ)) (fun T => ∑ i, ψ i (rowSlice T i)) =
      ∑ i, bern p univ (ψ i) := by
  rw [bern_sum]
  exact Finset.sum_congr rfl fun i _ => bern_rowSlice p i (ψ i)

end RowSlice

section ColSlice

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

@[simp]
theorem mem_colSlice {S : Finset (ι × κ)} {i : ι} {y : κ} : i ∈ colSlice S y ↔ (i, y) ∈ S := by
  simp [colSlice]

theorem colSlice_map_sectL (U : Finset ι) (y : κ) :
    colSlice (U.map (Function.Embedding.sectL ι y)) y = U := by
  ext i
  simp

theorem colSlice_inter_block (S : Finset (ι × κ)) (y : κ) :
    colSlice (S ∩ ((univ : Finset ι) ×ˢ {y})) y = colSlice S y := by
  ext i
  simp

theorem bern_block_colSlice (p : ℝ) (y : κ) (ψ : Finset ι → ℝ) :
    bern p ((univ : Finset ι) ×ˢ {y}) (fun T => ψ (colSlice T y)) = bern p univ ψ := by
  rw [Finset.product_singleton, bern_map]
  exact bern_congr fun U _ => by rw [colSlice_map_sectL]

theorem bern_colSlice [Fintype κ] (p : ℝ) (y : κ) (ψ : Finset ι → ℝ) :
    bern p (univ : Finset (ι × κ)) (fun T => ψ (colSlice T y)) = bern p univ ψ := by
  calc bern p (univ : Finset (ι × κ)) (fun T => ψ (colSlice T y))
      = bern p (univ : Finset (ι × κ))
          (fun T => ψ (colSlice (T ∩ ((univ : Finset ι) ×ˢ {y})) y)) := by
        simp only [colSlice_inter_block]
    _ = bern p ((univ : Finset ι) ×ˢ {y}) (fun T => ψ (colSlice T y)) :=
        bern_inter (Finset.subset_univ _) p (fun T => ψ (colSlice T y))
    _ = bern p univ ψ := bern_block_colSlice p y ψ

end ColSlice

end B0061
