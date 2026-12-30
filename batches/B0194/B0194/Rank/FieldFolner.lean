module

public import B0194.Rank.AbelianFolner
public import B0194.Rank.FieldRank

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

def fieldWindow (S : Finset Kˣ) (n : ℕ) : Submodule k K :=
  span k (Set.range fun x : powersBox S n => (x.val : K))

instance (S : Finset Kˣ) (n : ℕ) : FiniteDimensional k (fieldWindow k K S n) := by
  unfold fieldWindow
  exact FiniteDimensional.span_of_finite k (Set.finite_range _)

theorem powersBox_nonempty {G : Type*} [CommGroup G] (S : Finset G) (n : ℕ) (hn : 0 < n) :
    (powersBox S n).Nonempty := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.univ_nonempty.image _

theorem powersBox_card {G : Type*} [CommGroup G] (S : Finset G) (n : ℕ) :
    (powersBox S n).card ≤ n ^ S.card := by
  unfold powersBox
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem fieldWindow_pos (S : Finset Kˣ) (n : ℕ) (hn : 0 < n) :
    0 < finrank k (fieldWindow k K S n) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨g, hg⟩ := powersBox_nonempty S n hn
  have h : (g : K) ∈ fieldWindow k K S n :=
    subset_span ⟨⟨g, hg⟩, rfl⟩
  exact finrank_pos_iff.mpr ⟨⟨g, h⟩, 0, fun he => g.ne_zero (congrArg Subtype.val he)⟩

theorem fieldWindow_le (S : Finset Kˣ) (n : ℕ) :
    finrank k (fieldWindow k K S n) ≤ n ^ S.card := by
  refine (finrank_range_le_card (R := k) (fun x : powersBox S n => (x.val : K))).trans ?_
  rw [Fintype.card_coe]
  exact powersBox_card S n

theorem fieldWindow_mono (S : Finset Kˣ) (n : ℕ) :
    fieldWindow k K S n ≤ fieldWindow k K S (n + 1) := by
  apply span_mono
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  have hh : g ∈ powersBox S (n + 1) := by
    simpa using mem_powersBox_succ S n hg (fun _ => 0) (fun _ => zero_le_one)
  exact ⟨⟨g, hh⟩, rfl⟩

theorem fieldWindow_mul (S : Finset Kˣ) (n : ℕ) (a : Kˣ) (ha : a ∈ S)
    (x : K) (hx : x ∈ fieldWindow k K S n) : (a : K) * x ∈ fieldWindow k K S (n + 1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨g, hg⟩, rfl⟩ := hy
    let j : S := ⟨a, ha⟩
    have hh := mem_powersBox_succ S n hg (fun i => if i = j then 1 else 0)
      (fun i => by split <;> simp)
    have hu (i : S) : (i : Kˣ) ^ (if i = j then 1 else 0 : ℕ) =
        if i = j then (i : Kˣ) else 1 := by split <;> simp
    simp only [hu] at hh
    have hm : a * g ∈ powersBox S (n + 1) := by simpa [j] using hh
    exact subset_span ⟨⟨a * g, hm⟩, rfl⟩
  | zero => simp
  | add y z _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul r y _ h => rw [mul_smul_comm]; exact smul_mem _ r h

theorem exists_fieldWindow (S : Finset Kˣ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, 0 < n ∧ (finrank k (fieldWindow k K S (n + 1)) : ℝ) ≤
      (1 + δ) * finrank k (fieldWindow k K S n) :=
  exists_small_growth _ S.card (fieldWindow_pos k K S) (fieldWindow_le k K S)
    (by linarith)

end B0194
