module

public import B0038.Linear.Eval
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace B0038

open Polynomial Filter

universe u

noncomputable section

structure Setting where
  k : ℕ → Type u
  [fld : ∀ i, Field (k i)]
  n : ℕ → ℕ
  ω : Ultrafilter ℕ
  hω : (ω : Filter ℕ) ≤ cofinite
  hn : Tendsto n (ω : Filter ℕ) atTop
  α : Prop
  β : Prop

attribute [instance] Setting.fld

namespace Setting

variable (σ : Setting.{u})

def Negl (e : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (σ.ω : Filter ℕ), e i ≤ ε * σ.n i

def PolySeq : Type u :=
  {f : ∀ i, (σ.k i)[X][X] // ∃ N, ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE N (f i) ∧ f i ≠ 0}

def PolySeq1 : Type u :=
  {h : ∀ i, (σ.k i)[X] // ∃ N, ∀ᶠ i in (σ.ω : Filter ℕ), (h i).natDegree ≤ N ∧ h i ≠ 0}

variable {σ}

theorem eventually_ge (M : ℕ) : ∀ᶠ i in (σ.ω : Filter ℕ), M ≤ σ.n i :=
  σ.hn.eventually_ge_atTop M

theorem eventually_pos : ∀ᶠ i in (σ.ω : Filter ℕ), 0 < σ.n i :=
  eventually_ge 1

theorem eventually_le_index (M : ℕ) : ∀ᶠ i in (σ.ω : Filter ℕ), M ≤ i :=
  σ.hω (by rw [Nat.cofinite_eq_atTop]; exact mem_atTop M)

theorem Negl.add {e e' : ℕ → ℝ} (h : σ.Negl e) (h' : σ.Negl e') : σ.Negl (e + e') := by
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity), h' (ε / 2) (by positivity)] with i hi hi'
  simp only [Pi.add_apply]
  linarith

theorem Negl.add_fun {e e' : ℕ → ℝ} (h : σ.Negl e) (h' : σ.Negl e') :
    σ.Negl fun i => e i + e' i :=
  h.add h'

theorem Negl.const_mul {e : ℕ → ℝ} (c : ℝ) (hc : 0 ≤ c) (h : σ.Negl e) :
    σ.Negl fun i => c * e i := by
  intro ε hε
  filter_upwards [h (ε / (c + 1)) (by positivity)] with i hi
  have hεn : 0 ≤ ε * σ.n i := by positivity
  have h3 : c / (c + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  calc c * e i ≤ c * (ε / (c + 1) * σ.n i) := mul_le_mul_of_nonneg_left hi hc
    _ = c / (c + 1) * (ε * σ.n i) := by ring
    _ ≤ 1 * (ε * σ.n i) := mul_le_mul_of_nonneg_right h3 hεn
    _ = ε * σ.n i := one_mul _

theorem Negl.mono {e e' : ℕ → ℝ} (h : σ.Negl e') (hle : ∀ᶠ i in (σ.ω : Filter ℕ), e i ≤ e' i) :
    σ.Negl e := by
  intro ε hε
  filter_upwards [h ε hε, hle] with i hi hi'
  linarith

theorem Negl.left {e₁ e₂ : ℕ → ℝ} (h : σ.Negl fun i => e₁ i + e₂ i) (h2 : ∀ i, 0 ≤ e₂ i) :
    σ.Negl e₁ :=
  h.mono (Eventually.of_forall fun i => by
    show e₁ i ≤ e₁ i + e₂ i
    linarith [h2 i])

theorem Negl.right {e₁ e₂ : ℕ → ℝ} (h : σ.Negl fun i => e₁ i + e₂ i) (h1 : ∀ i, 0 ≤ e₁ i) :
    σ.Negl e₂ :=
  h.mono (Eventually.of_forall fun i => by
    show e₂ i ≤ e₁ i + e₂ i
    linarith [h1 i])

theorem negl_const (c : ℝ) : σ.Negl fun _ => c := by
  intro ε hε
  filter_upwards [eventually_ge (⌈c / ε⌉₊)] with i hi
  have h1 : c / ε ≤ σ.n i := (Nat.le_ceil _).trans (by exact_mod_cast hi)
  rw [div_le_iff₀ hε] at h1
  linarith [mul_comm (σ.n i : ℝ) ε]

theorem negl_zero : σ.Negl fun _ => 0 :=
  negl_const 0

theorem tendsto_limUnder_of_bounded (x : ℕ → ℝ) (a b : ℝ) (h : ∀ i, x i ∈ Set.Icc a b) :
    Tendsto x (σ.ω : Filter ℕ) (nhds (limUnder (σ.ω : Filter ℕ) x)) := by
  obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds' (σ.ω.map x)
    (Ultrafilter.mem_map.2 (univ_mem' h))
  refine tendsto_nhds_limUnder ⟨y, ?_⟩
  rw [Tendsto, ← Ultrafilter.coe_map]
  exact hy

theorem ratio_mem_Icc {a m : ℕ} (h : a ≤ m) : (a : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)⟩

theorem tendsto_limUnder_ratio {x : ℕ → ℕ} (hx : ∀ i, x i ≤ σ.n i) :
    Tendsto (fun i => (x i : ℝ) / σ.n i) (σ.ω : Filter ℕ)
      (nhds (limUnder (σ.ω : Filter ℕ) fun i => (x i : ℝ) / σ.n i)) :=
  tendsto_limUnder_of_bounded _ 0 1 fun i => ratio_mem_Icc (hx i)

theorem limUnder_ratio_mem_Icc {x : ℕ → ℕ} (hx : ∀ i, x i ≤ σ.n i) :
    limUnder (σ.ω : Filter ℕ) (fun i => (x i : ℝ) / σ.n i) ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_limUnder_ratio hx)
    (Eventually.of_forall fun i => ratio_mem_Icc (hx i))

theorem limUnder_ratio_le {x y : ℕ → ℕ} (hx : ∀ i, x i ≤ σ.n i) (hy : ∀ i, y i ≤ σ.n i)
    {e : ℕ → ℝ} (he : σ.Negl e) (h : ∀ᶠ i in (σ.ω : Filter ℕ), (x i : ℝ) ≤ y i + e i) :
    limUnder (σ.ω : Filter ℕ) (fun i => (x i : ℝ) / σ.n i) ≤
      limUnder (σ.ω : Filter ℕ) (fun i => (y i : ℝ) / σ.n i) := by
  refine _root_.le_of_forall_pos_le_add fun ε hε => ?_
  refine le_of_tendsto_of_tendsto (tendsto_limUnder_ratio hx)
    ((tendsto_limUnder_ratio hy).add_const ε) ?_
  filter_upwards [h, he ε hε, eventually_pos] with i hi hei hpos
  have hn : (0 : ℝ) < σ.n i := by exact_mod_cast hpos
  have h1 : (x i : ℝ) / σ.n i ≤ ((y i : ℝ) + ε * σ.n i) / σ.n i :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  have h2 : ((y i : ℝ) + ε * σ.n i) / σ.n i = (y i : ℝ) / σ.n i + ε := by
    rw [add_div, mul_div_assoc, div_self hn.ne', mul_one]
  rw [h2] at h1
  exact h1

theorem add_limUnder_ratio_le {x y z : ℕ → ℕ} (hx : ∀ i, x i ≤ σ.n i) (hy : ∀ i, y i ≤ σ.n i)
    (hz : ∀ i, z i ≤ σ.n i) {e : ℕ → ℝ} (he : σ.Negl e)
    (h : ∀ᶠ i in (σ.ω : Filter ℕ), (y i : ℝ) + z i ≤ x i + e i) :
    limUnder (σ.ω : Filter ℕ) (fun i => (y i : ℝ) / σ.n i) +
        limUnder (σ.ω : Filter ℕ) (fun i => (z i : ℝ) / σ.n i) ≤
      limUnder (σ.ω : Filter ℕ) (fun i => (x i : ℝ) / σ.n i) := by
  refine _root_.le_of_forall_pos_le_add fun ε hε => ?_
  refine le_of_tendsto_of_tendsto ((tendsto_limUnder_ratio hy).add (tendsto_limUnder_ratio hz))
    ((tendsto_limUnder_ratio hx).add_const ε) ?_
  filter_upwards [h, he ε hε, eventually_pos] with i hi hei hpos
  have hn : (0 : ℝ) < σ.n i := by exact_mod_cast hpos
  have h1 : ((y i : ℝ) + z i) / σ.n i ≤ ((x i : ℝ) + ε * σ.n i) / σ.n i :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  have h2 : ((x i : ℝ) + ε * σ.n i) / σ.n i = (x i : ℝ) / σ.n i + ε := by
    rw [add_div, mul_div_assoc, div_self hn.ne', mul_one]
  rw [h2, add_div] at h1
  exact h1

theorem le_limUnder_ratio_of_eventually {x : ℕ → ℕ} (hx : ∀ i, x i ≤ σ.n i) {c : ℝ}
    (h : ∀ᶠ i in (σ.ω : Filter ℕ), c * σ.n i ≤ x i) :
    c ≤ limUnder (σ.ω : Filter ℕ) (fun i => (x i : ℝ) / σ.n i) := by
  refine ge_of_tendsto (tendsto_limUnder_ratio hx) ?_
  filter_upwards [h, eventually_pos] with i hi hpos
  have hn : (0 : ℝ) < σ.n i := by exact_mod_cast hpos
  rw [le_div_iff₀ hn]
  exact hi

theorem eventually_lt_of_limUnder_ratio_lt {x : ℕ → ℕ} (hx : ∀ i, x i ≤ σ.n i) {c : ℝ}
    (h : limUnder (σ.ω : Filter ℕ) (fun i => (x i : ℝ) / σ.n i) < c) :
    ∀ᶠ i in (σ.ω : Filter ℕ), (x i : ℝ) ≤ c * σ.n i := by
  filter_upwards [(tendsto_limUnder_ratio hx).eventually (gt_mem_nhds h), eventually_pos]
    with i hi hpos
  have hn : (0 : ℝ) < σ.n i := by exact_mod_cast hpos
  rw [div_lt_iff₀ hn] at hi
  exact hi.le

theorem eventually_gt_of_lt_limUnder_ratio {x : ℕ → ℕ} (hx : ∀ i, x i ≤ σ.n i) {c : ℝ}
    (h : c < limUnder (σ.ω : Filter ℕ) (fun i => (x i : ℝ) / σ.n i)) :
    ∀ᶠ i in (σ.ω : Filter ℕ), c * σ.n i ≤ x i := by
  filter_upwards [(tendsto_limUnder_ratio hx).eventually (lt_mem_nhds h), eventually_pos]
    with i hi hpos
  have hn : (0 : ℝ) < σ.n i := by exact_mod_cast hpos
  rw [lt_div_iff₀ hn] at hi
  exact hi.le

theorem exists_diagonal (S : ℕ → Set ℕ) (hS : ∀ m, S m ∈ (σ.ω : Filter ℕ)) :
    ∃ m : ℕ → ℕ, ∀ M, ∀ᶠ i in (σ.ω : Filter ℕ), M ≤ m i ∧ i ∈ S (m i) := by
  classical
  let T : ℕ → ℕ → Prop := fun m i => m ≤ i ∧ ∀ j ∈ Finset.range (m + 1), i ∈ S j
  have hT : ∀ m, ∀ᶠ i in (σ.ω : Filter ℕ), T m i := fun m =>
    (eventually_le_index m).and ((eventually_all_finset _).2 fun j _ => hS j)
  refine ⟨fun i => Nat.findGreatest (fun m => T m i) i, fun M => ?_⟩
  filter_upwards [hT M] with i hi
  refine ⟨Nat.le_findGreatest hi.1 hi, ?_⟩
  have := Nat.findGreatest_spec (P := fun m => T m i) hi.1 hi
  exact this.2 _ (Finset.self_mem_range_succ _)

theorem exists_seq_of_not_eventually {α : ℕ → Type*} (P : ∀ i, α i → Prop) (d : ∀ i, α i)
    (h : ¬ ∀ᶠ i in (σ.ω : Filter ℕ), ∀ a, ¬ P i a) :
    ∃ a : ∀ i, α i, ∀ᶠ i in (σ.ω : Filter ℕ), P i (a i) := by
  have h' : ∀ᶠ i in (σ.ω : Filter ℕ), ∃ a, P i a := by
    filter_upwards [Ultrafilter.eventually_not.2 h] with i hi
    exact not_forall_not.1 hi
  refine ⟨fun i => @Classical.epsilon (α i) ⟨d i⟩ (P i), ?_⟩
  filter_upwards [h'] with i hi
  exact Classical.epsilon_spec hi

def PolySeq.mul (f g : σ.PolySeq) : σ.PolySeq :=
  ⟨fun i => f.1 i * g.1 i, by
    obtain ⟨N, hN⟩ := f.2
    obtain ⟨M, hM⟩ := g.2
    exact ⟨N + M, by
      filter_upwards [hN, hM] with i hi hi'
      exact ⟨hi.1.mul hi'.1, mul_ne_zero hi.2 hi'.2⟩⟩⟩

theorem PolySeq.exists_boxLE₂ (f g : σ.PolySeq) :
    ∃ N, ∀ᶠ i in (σ.ω : Filter ℕ), BoxLE N (f.1 i) ∧ BoxLE N (g.1 i) := by
  obtain ⟨N, hN⟩ := f.2
  obtain ⟨M, hM⟩ := g.2
  exact ⟨max N M, by
    filter_upwards [hN, hM] with i hi hi'
    exact ⟨hi.1.mono (le_max_left _ _), hi'.1.mono (le_max_right _ _)⟩⟩

def PolySeq1.mul (g h : σ.PolySeq1) : σ.PolySeq1 :=
  ⟨fun i => g.1 i * h.1 i, by
    obtain ⟨N, hN⟩ := g.2
    obtain ⟨M, hM⟩ := h.2
    exact ⟨N + M, by
      filter_upwards [hN, hM] with i hi hi'
      exact ⟨(natDegree_mul_le).trans (Nat.add_le_add hi.1 hi'.1), mul_ne_zero hi.2 hi'.2⟩⟩⟩

theorem PolySeq1.exists_natDegree_le₂ (g h : σ.PolySeq1) :
    ∃ N, ∀ᶠ i in (σ.ω : Filter ℕ), (g.1 i).natDegree ≤ N ∧ (h.1 i).natDegree ≤ N := by
  obtain ⟨N, hN⟩ := g.2
  obtain ⟨M, hM⟩ := h.2
  exact ⟨max N M, by
    filter_upwards [hN, hM] with i hi hi'
    exact ⟨hi.1.trans (le_max_left _ _), hi'.1.trans (le_max_right _ _)⟩⟩

end Setting

end

end B0038
