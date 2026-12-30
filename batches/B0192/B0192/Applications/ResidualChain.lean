module

public import Lueck.Nullity.Monotone
public import Lueck.Nullity.Chains
public import B0096.Statements.Main

@[expose] public section

namespace B0192

open Filter Topology Lueck

namespace ResidualChain

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime]

def intersection (c w : Lueck.ResidualChain G) : Lueck.ResidualChain G :=
  c.inf w.term w.antitone

def refinement (c w : Lueck.ResidualChain G) (m : ℕ) : Lueck.ResidualChain G :=
  c.inf (fun j => w.term (min j m)) (fun _ _ h => w.antitone (min_le_min h le_rfl))

theorem residual (c : Lueck.ResidualChain G) : B0096.IsResidualChain c.term :=
  ⟨c.normal, c.finiteIndex, c.antitone, c.iInf_eq_bot⟩

variable {c w : Lueck.ResidualChain G}

theorem intersection_power (hc : c.IsPChain p) (hw : w.IsPChain p) :
    (intersection c w).IsPChain p := fun j => (hc j).inf (hw j)

theorem refinement_power (hc : c.IsPChain p) (hw : w.IsPChain p) (m : ℕ) :
    (refinement c w m).IsPChain p := fun j => (hc j).inf (hw (min j m))

theorem refinement_antitone (c w : Lueck.ResidualChain G) :
    Antitone (fun m => (refinement c w m).term) := by
  intro i j h n
  exact inf_le_inf_left _ (w.antitone (min_le_min le_rfl h))

theorem intersection_le (c w : Lueck.ResidualChain G) (m : ℕ) :
    (intersection c w).term ≤ (refinement c w m).term := fun j =>
  inf_le_inf_left _ (w.antitone (min_le_left j m))

variable {a b : ℕ}
  (M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) G))

theorem intersection_zero (hc : c.IsPChain p) (hw : w.IsPChain p) (hz : HasLimit M w 0) :
    HasLimit M (intersection c w) 0 :=
  squeeze_zero (fun _ => normalizedNullity_nonneg _ _) (fun j =>
    normalizedNullity_le_of_hasPowerIndex M
      (show (intersection c w).term j ≤ w.term j from inf_le_right)
      (intersection_power hc hw j)) hz

theorem refinement_positive (h : ∀ j, 1 ≤ normalizedNullity M (c.term j))
    (w : Lueck.ResidualChain G) (m : ℕ) {l : ℝ} (hl : HasLimit M (refinement c w m) l) :
    0 < l := by
  refine lt_of_lt_of_le (one_div_pos.mpr (index_cast_pos (w.term m))) ?_
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop m] with j hj
  change 1 / ((w.term m).index : ℝ) ≤ normalizedNullity M (c.term j ⊓ w.term (min j m))
  rw [min_eq_right hj]
  have many : (c.term j).index ≤ nullity M (c.term j) :=
    Nat.cast_le.mp ((one_le_div (index_cast_pos _)).mp (h j))
  have lift := nullity_mono M (c.term j) (N' := c.term j ⊓ w.term m) inf_le_left
  have bound : (c.term j ⊓ w.term m).index ≤ nullity M (c.term j ⊓ w.term m) *
      (w.term m).index :=
    Subgroup.index_inf_le.trans (Nat.mul_le_mul (many.trans lift)
      ((w.term m).relIndex_top_right.symm.le.trans Subgroup.relIndex_le_index))
  rw [normalizedNullity, div_le_div_iff₀ (index_cast_pos _) (index_cast_pos _), one_mul]
  exact_mod_cast bound

theorem refinement_limits (hc : c.IsPChain p) (hw : w.IsPChain p) (hz : HasLimit M w 0)
    (h : ∀ j, 1 ≤ normalizedNullity M (c.term j)) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ m, 0 < t m ∧ HasLimit M (refinement c w m) (t m) := by
  choose t ht using fun m => (refinement_power hc hw m).exists_hasLimit M
  have hp (m) := refinement_positive M h w m (ht m)
  refine ⟨t, squeeze_zero (fun m => (hp m).le) ?_ hz, fun m => ⟨hp m, ht m⟩⟩
  intro m
  refine ((refinement_power hc hw m).antitone M).le_of_tendsto (ht m) m |>.trans ?_
  apply normalizedNullity_le_of_hasPowerIndex M _ (refinement_power hc hw m m)
  change c.term m ⊓ w.term (min m m) ≤ w.term m
  rw [min_self]
  exact inf_le_right

end ResidualChain

end B0192
