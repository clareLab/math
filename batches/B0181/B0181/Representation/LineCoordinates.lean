module

public import B0181.Representation.AffinePlanes
public import B0178.Configuration.PartialLinearSpace
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open B0178

namespace B0181

open Submodule

variable {α V K : Type} [AddCommGroup V] [Field K] [Module K V]

structure LineCoordinate (p u v : V) (x : K) : Prop where
  ne_zero : x ≠ 0
  exists_scalar : ∃ t : K, t ≠ 0 ∧ t • p = u + x • v

variable {f : α → V} {L : Set (Set α)}

theorem exists_lineCoordinate
    (hf : ∀ I, IsIndepOfLines L I ↔ LinearIndepOn K f I)
    {p u v : α} (hpu : p ≠ u) (hpv : p ≠ v) (huv : u ≠ v)
    {ℓ : Set α} (hl : ℓ ∈ L) (hp : p ∈ ℓ) (hu : u ∈ ℓ) (hv : v ∈ ℓ) :
    ∃ x : K, LineCoordinate (f p) (f u) (f v) x := by
  have pair {i j : α} (h : i ≠ j) : f i ∉ span K {f j} ∧ f j ≠ 0 :=
    (linearIndepOn_pair_iff' _ h).mp ((hf _).mp (.inl
      (Set.ncard_eq_two.mpr ⟨i, j, h, rfl⟩).le))
  have hm : f p ∈ span K {f u, f v} := by
    by_contra hn
    have H := (hf _).mpr ((linearIndepOn_triple_iff f hpu hpv huv).mpr ⟨hn, pair huv⟩)
    have hc : ({p, u, v} : Set α).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨_, _, _, hpu, hpv, huv, rfl⟩
    rcases H with h | h
    · omega
    · exact h.2 ℓ hl (by simp [Set.insert_subset_iff, hp, hu, hv])
  obtain ⟨a, b, he⟩ := mem_span_pair.mp hm
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_smul, zero_add] at he
    exact (pair hpv).1 (mem_span_singleton.mpr ⟨b, he⟩)
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_smul, add_zero] at he
    exact (pair hpu).1 (mem_span_singleton.mpr ⟨a, he⟩)
  refine ⟨a⁻¹ * b, mul_ne_zero (inv_ne_zero ha) hb, a⁻¹, inv_ne_zero ha, ?_⟩
  rw [← he, smul_add, inv_smul_smul₀ ha, mul_smul]

theorem LineCoordinate.mem_span {p u v : V} {x : K}
    (hp : LineCoordinate p u v x) : p ∈ span K {u, v} := by
  obtain ⟨a, ha, he⟩ := hp.exists_scalar
  apply ((span K {u, v}).smul_mem_iff ha).mp
  exact mem_span_pair.mpr ⟨1, x, by rw [one_smul, he]⟩

theorem LineCoordinate.mem_span_of_eq {p q u v : V} {x : K}
    (hp : LineCoordinate p u v x) (hq : LineCoordinate q u v x) : p ∈ span K {q} := by
  obtain ⟨a, ha, he⟩ := hp.exists_scalar
  obtain ⟨b, -, he'⟩ := hq.exists_scalar
  apply ((span K {q}).smul_mem_iff ha).mp
  exact mem_span_singleton.mpr ⟨b, he'.trans he.symm⟩

theorem eq_zero_of_smul_add_smul_add_smul {o u v : V}
    (ho : o ∉ span K {u, v}) (hu : u ∉ span K {v}) (hv : v ≠ 0)
    {d e f : K} (h : d • o + e • u + f • v = 0) : d = 0 ∧ e = 0 ∧ f = 0 := by
  have hd : d = 0 := by
    by_contra hn
    apply ho
    apply ((span K {u, v}).smul_mem_iff hn).mp
    refine mem_span_pair.mpr ⟨-e, -f, ?_⟩
    rw [neg_smul, neg_smul, ← neg_add, eq_comm, eq_neg_iff_add_eq_zero, ← add_assoc]
    exact h
  rw [hd, zero_smul, zero_add] at h
  have he : e = 0 := by
    by_contra hn
    apply hu
    apply ((span K {v}).smul_mem_iff hn).mp
    exact mem_span_singleton.mpr ⟨-f, by rw [neg_smul, eq_comm, eq_neg_iff_add_eq_zero]; exact h⟩
  rw [he, zero_smul, zero_add] at h
  exact ⟨hd, he, (smul_eq_zero.mp h).resolve_right hv⟩

theorem LineCoordinate.mul_eq_neg {o u v a b p : V} {x y z : K}
    (ho : o ∉ span K {u, v}) (hu : u ∉ span K {v}) (hv : v ≠ 0)
    (ha : LineCoordinate a o u x) (hb : LineCoordinate b o v y)
    (hp : LineCoordinate p u v z) (hm : p ∈ span K {a, b}) : z * x = -y := by
  obtain ⟨r, hr, er⟩ := ha.exists_scalar
  obtain ⟨s, hs, es⟩ := hb.exists_scalar
  obtain ⟨t, -, et⟩ := hp.exists_scalar
  have hm' := (span K {a, b}).smul_mem t hm
  obtain ⟨c, d, he⟩ := mem_span_pair.mp hm'
  rw [et, ← inv_smul_smul₀ hr a, ← inv_smul_smul₀ hs b, er, es] at he
  have h : (c * r⁻¹ + d * s⁻¹) • o + (c * r⁻¹ * x - 1) • u + (d * s⁻¹ * y - z) • v = 0 := by
    linear_combination (norm := module) he
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_smul_add_smul_add_smul ho hu hv h
  linear_combination x * y * h₁ - y * h₂ - x * h₃

end B0181
