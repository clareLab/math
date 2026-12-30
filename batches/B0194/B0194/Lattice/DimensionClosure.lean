module

public import B0194.Lattice.DimensionDistance

@[expose] public noncomputable section

namespace B0194

open Filter Topology

variable {L K : Type*} [CompleteLattice L] [CompleteLattice K]
  {μ : L → ℝ} {ν : K → ℝ} {P : L → Prop} {Q : K → Prop}

def DimClosure (μ : L → ℝ) (P : L → Prop) (x : L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y, P y ∧ dimDist μ x y < ε

theorem dimClosure_of_mem {x : L} (hx : P x) : DimClosure μ P x :=
  fun _ h => ⟨x, hx, by rw [dimDist_self]; exact h⟩

namespace DimClosure

variable {x y : L}

theorem map (hx : DimClosure μ P x) (f : L → K) (hm : ∀ a, P a → Q (f a))
    (hf : ∀ a b, dimDist ν (f a) (f b) ≤ dimDist μ a b) : DimClosure ν Q (f x) := by
  intro ε hε
  obtain ⟨z, hz, he⟩ := hx ε hε
  exact ⟨f z, hm z hz, (hf x z).trans_lt he⟩

theorem binary (h : IsDimension μ) (hx : DimClosure μ P x) (hy : DimClosure μ P y)
    (f : L → L → L) (hc : ∀ a b, P a → P b → P (f a b))
    (hs : ∀ a b, f a b = f b a)
    (hf : ∀ a b c, dimDist μ (f a b) (f a c) ≤ dimDist μ b c) :
    DimClosure μ P (f x y) := by
  intro ε hε
  obtain ⟨u, hu, he⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨v, hv, he'⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨f u v, hc u v hu hv, (h.dimDist_triangle _ (f u y) _).trans_lt ?_⟩
  have ha := hf y x u
  rw [hs y x, hs y u] at ha
  linarith [hf u y v]

theorem trans (h : IsDimension μ) (hx : DimClosure μ (DimClosure μ P) x) :
    DimClosure μ P x := by
  intro ε hε
  obtain ⟨y, hy, he⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨z, hz, he'⟩ := hy (ε / 2) (half_pos hε)
  exact ⟨z, hz, (h.dimDist_triangle _ y _).trans_lt (by linarith)⟩

theorem iSup (h : IsDimension μ) (a : ℕ → L) (ha : Monotone a)
    (hc : ∀ n, DimClosure μ P (a n)) : DimClosure μ P (⨆ n, a n) := by
  apply trans h
  intro ε hε
  have ht := (h.tendsto_iSup a ha).eventually
    (Ioi_mem_nhds (show μ (⨆ n, a n) - ε < μ (⨆ n, a n) from sub_lt_self _ hε))
  obtain ⟨n, hn⟩ := ht.exists
  refine ⟨a n, hc n, ?_⟩
  rw [dimDist_comm, dimDist_of_le μ (le_iSup a n)]
  exact sub_lt_comm.mp hn

theorem of_sSup (h : IsDimension μ) (hb : P ⊥) (hs : ∀ a b, P a → P b → P (a ⊔ b))
    (s : Set L) (hc : ∀ a ∈ s, DimClosure μ P a) : DimClosure μ P (sSup s) := by
  let t := {x | DimClosure μ P x ∧ x ≤ sSup s}
  have ht : t.Nonempty := ⟨⊥, dimClosure_of_mem hb, bot_le⟩
  have hs' : ∀ x ∈ t, ∀ y ∈ t, x ⊔ y ∈ t := fun _ hx _ hy =>
    ⟨binary h hx.1 hy.1 (· ⊔ ·) hs sup_comm h.dimDist_sup_le, sup_le hx.2 hy.2⟩
  obtain ⟨z, hz, hmax⟩ := h.exists_greatest t ht hs' fun a ha hat =>
    ⟨iSup h a ha (fun n => (hat n).1), iSup_le fun n => (hat n).2⟩
  have he : z = sSup s := le_antisymm hz.2
    (sSup_le fun a ha => hmax (show a ∈ t from ⟨hc a ha, le_sSup ha⟩))
  exact he ▸ hz.1

theorem dual_iff (h : IsDimension μ) :
    DimClosure (fun z : Lᵒᵈ => -μ z.ofDual) (fun z => P z.ofDual) (OrderDual.toDual x) ↔
      DimClosure μ P x := by
  have he (y : L) : dimDist (fun z : Lᵒᵈ => -μ z.ofDual) (OrderDual.toDual x)
      (OrderDual.toDual y) = dimDist μ x y := by
    change -μ x + -μ y - 2 * -μ (x ⊔ y) = _
    rw [h.dimDist_eq]
    linarith [h.modular x y]
  constructor
  · intro hx ε hε
    obtain ⟨z, hz, ht⟩ := hx ε hε
    exact ⟨z.ofDual, hz, by rw [← he]; exact ht⟩
  · intro hx ε hε
    obtain ⟨z, hz, ht⟩ := hx ε hε
    exact ⟨OrderDual.toDual z, hz, by rw [he]; exact ht⟩

theorem of_sInf (h : IsDimension μ) (ht : P ⊤) (hs : ∀ a b, P a → P b → P (a ⊓ b))
    (s : Set L) (hc : ∀ a ∈ s, DimClosure μ P a) : DimClosure μ P (sInf s) := by
  apply (dual_iff h).mp
  exact of_sSup (P := fun z : Lᵒᵈ => P z.ofDual) h.dual ht (fun a b => hs a.ofDual b.ofDual)
    (show Set Lᵒᵈ from s) fun _ ha => (dual_iff h).mpr (hc _ ha)

end DimClosure

end B0194
