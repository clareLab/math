module

public import B0038.Linear.Defect

@[expose] public section

namespace B0145.Modulus

open Module B0038

universe u

noncomputable section

variable {k : Type u} [Field k] {W : Type*} [AddCommGroup W] [Module k W]

def trimStep (Y S : Submodule k W) : Submodule k W :=
  (Submodule.exists_isCompl (Y ⊓ S)).choose ⊓ Y

theorem trimStep_le (Y S : Submodule k W) : trimStep Y S ≤ Y := inf_le_right

theorem trimStep_disjoint (Y S : Submodule k W) : Disjoint (trimStep Y S) S := by
  have hQ := (Submodule.exists_isCompl (Y ⊓ S)).choose_spec
  rw [disjoint_iff, eq_bot_iff]
  calc trimStep Y S ⊓ S ≤ (Submodule.exists_isCompl (Y ⊓ S)).choose ⊓ (Y ⊓ S) :=
        le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    _ = ⊥ := by rw [inf_comm]; exact hQ.inf_eq_bot

theorem trimStep_sup (Y S : Submodule k W) : trimStep Y S ⊔ (Y ⊓ S) = Y := by
  have hQ := (Submodule.exists_isCompl (Y ⊓ S)).choose_spec
  rw [sup_comm]
  unfold trimStep
  rw [← sup_inf_assoc_of_le _ inf_le_left, hQ.sup_eq_top, top_inf_eq]

def trimSeq (Y : ℕ → Submodule k W) : ℕ → Submodule k W
  | 0 => ⊥
  | n + 1 => trimSeq Y n ⊔ trimStep (Y n) (trimSeq Y n)

theorem trimSeq_le_succ (Y : ℕ → Submodule k W) (n : ℕ) : trimSeq Y n ≤ trimSeq Y (n + 1) :=
  le_sup_left

theorem trimSeq_mono (Y : ℕ → Submodule k W) : Monotone (trimSeq Y) :=
  monotone_nat_of_le_succ (trimSeq_le_succ Y)

variable [FiniteDimensional k W]

theorem finrank_trimSeq (Y : ℕ → Submodule k W) (n : ℕ) :
    finrank k (trimSeq Y n) = ∑ i ∈ Finset.range n, finrank k (trimStep (Y i) (trimSeq Y i)) := by
  induction n with
  | zero =>
    simp only [trimSeq, Finset.sum_range_zero]
    exact finrank_bot k W
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (trimSeq Y n)
      (trimStep (Y n) (trimSeq Y n))
    rw [inf_comm, disjoint_iff.1 (trimStep_disjoint _ _), finrank_bot, add_zero] at h
    exact h

theorem finrank_sup_le' (A B : Submodule k W) :
    finrank k ↥(A ⊔ B) ≤ finrank k A + finrank k B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

theorem finrank_map_trimSeq_le (Y : ℕ → Submodule k W) (Φ : Module.End k W) (n : ℕ) :
    finrank k ↥((trimSeq Y n).map Φ) ≤ ∑ i ∈ Finset.range n, finrank k ↥((Y i).map Φ) := by
  induction n with
  | zero =>
    simp only [trimSeq, Finset.sum_range_zero]
    exact (Submodule.finrank_map_le Φ ⊥).trans (finrank_bot k W).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change finrank k ↥((trimSeq Y n ⊔ trimStep (Y n) (trimSeq Y n)).map Φ) ≤ _
    rw [Submodule.map_sup]
    exact (finrank_sup_le' _ _).trans (add_le_add ih
      (Submodule.finrank_mono (Submodule.map_mono (trimStep_le _ _))))

theorem exists_trim {s : ℕ} (Y : Fin s → Submodule k W) (Φ : Fin s → Module.End k W)
    (ρ₁ : ℕ) (κ : Fin s → ℕ) (hΦ : ∀ l i, i ≠ l → finrank k ↥((Y i).map (Φ l)) ≤ ρ₁)
    (hκ : ∀ l, finrank k ↥(Y l ⊓ LinearMap.ker (Φ l)) ≤ κ l) :
    ∃ Y' : Fin s → Submodule k W, (∀ l, Y' l ≤ Y l) ∧
      (∀ l, ∃ X : Submodule k W, Y l ≤ Y' l ⊔ X ∧ finrank k X ≤ κ l + s * ρ₁) ∧
      finrank k ↥(⨆ l, Y' l) = ∑ l, finrank k (Y' l) := by
  classical
  set Yn : ℕ → Submodule k W := fun n => if h : n < s then Y ⟨n, h⟩ else ⊥ with hYn
  have hY : ∀ l : Fin s, Yn l = Y l := fun l => by simp [hYn, l.2]
  set S := trimSeq Yn
  refine ⟨fun l => trimStep (Yn l) (S l), fun l => (trimStep_le _ _).trans (hY l).le,
    fun l => ?_, ?_⟩
  · refine ⟨Y l ⊓ S l, ?_, ?_⟩
    · show Y l ≤ trimStep (Yn l) (S l) ⊔ (Y l ⊓ S l)
      have h := (trimStep_sup (Yn l) (S l)).ge
      rw [hY l] at h ⊢
      exact h
    · have h1 := finrank_map_add_finrank_inf_ker (Φ l) (Y l ⊓ S l)
      have h2 : finrank k ↥(LinearMap.ker (Φ l) ⊓ (Y l ⊓ S l)) ≤ κ l :=
        (Submodule.finrank_mono (le_inf (inf_le_right.trans inf_le_left) inf_le_left)).trans
          (hκ l)
      have h3 : finrank k ↥((Y l ⊓ S l).map (Φ l)) ≤ (l : ℕ) * ρ₁ := by
        refine (Submodule.finrank_mono (Submodule.map_mono inf_le_right)).trans
          ((finrank_map_trimSeq_le Yn (Φ l) l).trans ?_)
        calc ∑ i ∈ Finset.range l, finrank k ↥((Yn i).map (Φ l))
            ≤ ∑ i ∈ Finset.range l, ρ₁ := Finset.sum_le_sum fun i hi => by
              have hil : i < s := (Finset.mem_range.1 hi).trans l.2
              have e : Yn i = Y ⟨i, hil⟩ := by simp [hYn, hil]
              rw [e]
              refine hΦ l ⟨i, hil⟩ fun h => ?_
              rw [Fin.ext_iff, Fin.val_mk] at h
              have := Finset.mem_range.1 hi
              omega
          _ = (l : ℕ) * ρ₁ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have h4 : (l : ℕ) * ρ₁ ≤ s * ρ₁ := Nat.mul_le_mul_right _ l.2.le
      omega
  · show finrank k ↥(⨆ l : Fin s, trimStep (Yn l) (S l)) =
      ∑ l : Fin s, finrank k (trimStep (Yn l) (S l))
    have hsup : (⨆ l : Fin s, trimStep (Yn l) (S l)) = S s := by
      refine le_antisymm (iSup_le fun l => ?_) ?_
      · exact (le_sup_right : trimStep (Yn l) (S l) ≤ S (l + 1)).trans
          (trimSeq_mono Yn (by omega : (l : ℕ) + 1 ≤ s))
      · have h : ∀ n ≤ s, S n ≤ ⨆ l : Fin s, trimStep (Yn l) (S l) := by
          intro n
          induction n with
          | zero => intro _; exact bot_le
          | succ n ih =>
            intro hn
            exact sup_le (ih (by omega))
              (le_iSup (fun l : Fin s => trimStep (Yn l) (S l)) ⟨n, by omega⟩)
        exact h s le_rfl
    rw [hsup, finrank_trimSeq, ← Fin.sum_univ_eq_sum_range]

end

end B0145.Modulus
