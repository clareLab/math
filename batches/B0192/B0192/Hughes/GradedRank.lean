module

public import B0192.Hughes.LowestDegree
public import B0192.Propositions
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Finiteness

public section

namespace B0192

variable {U G Q D I μ ν : Type*} [Group U] [Group G] [Group Q] [DivisionRing D]
  [Fintype μ] [Fintype ν] {deg : U →* G} {φ : U →* Dˣ} (π : G →* Q)

theorem exists_columnRank_le_sum_of_homogeneous_entries
    (hd : Function.Surjective deg)
    (hi : ∀ P : Subgroup G, ∀ β : P →* Multiplicative ℤ, Function.Surjective β →
      IsPowerIndependent deg φ β) (hq : IsLocallyIndicable Q)
    (r : μ → Q) (c : ν → Q) (b : I → Q) (S : Finset I) (hs : S.Nonempty)
    (hb : Set.InjOn b S) (A : I → Matrix μ ν D)
    (ha : ∀ a ∈ S, ∀ i j, A a i j ≠ 0 →
      ∃ u, A a i j = φ u ∧ π (deg u) * c j = r i * b a) :
    ∃ a ∈ S, columnRank (A a) ≤ columnRank (Matrix.of fun i j => ∑ t ∈ S, A t i j) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨o, ho⟩ := hs
    let T := (fun a => b a * (b o)⁻¹) '' (S : Set I)
    let L := Subgroup.closure T
    have hm (a) (h : a ∈ S) : b a * (b o)⁻¹ ∈ L := Subgroup.subset_closure ⟨a, h, rfl⟩
    by_cases hl : L = ⊥
    · have hS : S = {o} := by
        ext a
        rw [Finset.mem_singleton]
        refine ⟨fun h => hb h ho ?_, fun h => h.symm ▸ ho⟩
        have h' := hm a h
        rwa [hl, Subgroup.mem_bot, mul_inv_eq_one] at h'
      refine ⟨o, ho, ?_⟩
      simp only [hS, Finset.sum_singleton]
      exact le_rfl
    obtain ⟨χ, hχ⟩ := hq L hl ((Subgroup.fg_iff L).mpr ⟨T, rfl, S.finite_toSet.image _⟩)
    let z (a : I) : L := if h : a ∈ S then ⟨_, hm a h⟩ else 1
    have hz (a) (h : a ∈ S) : (z a : Q) = b a * (b o)⁻¹ := by
      unfold z
      rw [dite_eq_left h]
    let w (a : I) := (χ (z a)).toAdd
    obtain ⟨m, hm', hmin⟩ := S.exists_min_image w ⟨o, ho⟩
    let V := S.filter fun a => w a = w m
    have hv : V ⊂ S := by
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have h1 : z o = 1 := Subtype.ext ((hz o ho).trans (mul_inv_cancel _))
      have ht : L ≤ χ.ker.map L.subtype := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨a, ha', rfl⟩
        refine ⟨z a, MonoidHom.mem_ker.mpr ?_, hz a ha'⟩
        have hw : w a = w o :=
          (Finset.mem_filter.mp (h ha')).2.trans (Finset.mem_filter.mp (h ho)).2.symm
        simpa [w, h1] using congrArg Multiplicative.ofAdd hw
      obtain ⟨y, hy⟩ := hχ (Multiplicative.ofAdd 1)
      obtain ⟨x, hx, he⟩ := ht y.2
      have h0 : χ y = 1 := (show x = y from Subtype.ext he) ▸ MonoidHom.mem_ker.mp hx
      exact one_ne_zero (ofAdd_eq_one.mp (hy.symm.trans h0))
    have he := columnRank_eq_of_homogeneous_entries π hd hi χ r
      (fun j => c j * (b o)⁻¹) z S A (by
        intro a h i j hn
        obtain ⟨u, hu, he⟩ := ha a h i j hn
        exact ⟨u, hu, by rw [← mul_assoc, he, mul_assoc, hz a h]⟩)
    have hV : V.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm', rfl⟩⟩
    obtain ⟨a, ha', hr⟩ := ih V hv hV (hb.mono hv.1) (fun t ht => ha t (hv.1 ht))
    exact ⟨a, hv.1 ha', hr.trans ((columnRank_le_of_lowest_degree S A w (w m) hmin).trans_eq
      he.symm)⟩

end B0192
