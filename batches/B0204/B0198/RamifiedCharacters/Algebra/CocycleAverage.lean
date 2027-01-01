module

public import B0198.RamifiedCharacters.Algebra.OddQuotients
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public section

namespace B0198.RamifiedCharacters

variable {G H A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [ZeroDimensionalSpace G] [Group H] [TopologicalSpace H] [T2Space H]
  [AddCommGroup A] [DistribMulAction H A]

theorem cocycle_average (π : G →* H) (cp : Continuous π) (odd : oddFiniteQuotients π.ker)
    (div : ∀ n : ℕ, Odd n → Function.Bijective (fun a : A => n • a))
    (w : G → G → A) (cw : IsLocallyConstant (Function.uncurry w))
    (hw : ∀ g h k, w g h + w (g * h) k = π g • w h k + w g (h * k)) :
    ∃ b : G → A, IsLocallyConstant b ∧
      ∀ (g : G) (k : π.ker), w g k = b g + π g • b k - b (g * k) := by
  classical
  let _ : CompactSpace π.ker := isCompact_iff_compactSpace.mp
    ((isClosed_singleton (x := (1 : H))).preimage cp).isCompact
  obtain ⟨I, inst, s, card, inv⟩ := odd_translation_sum odd
    (fun g : G => fun k : π.ker => w g k)
    (cw.comp_continuous (show Continuous (fun p : G × π.ker => (p.1, (p.2 : G))) by
      fun_prop))
  let S := fun g => ∑ i, w g (s i)
  have cs : IsLocallyConstant S := by
    suffices ∀ t : Finset I, IsLocallyConstant (fun g => ∑ i ∈ t, w g (s i)) from this _
    intro t
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Function.const_def] using
        (IsLocallyConstant.const (X := G) (0 : A))
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact IsLocallyConstant.comp₂
        (cw.comp_continuous (continuous_id.prodMk (continuous_const (y := (s i : G)))))
        ih (· + ·)
  let n := Fintype.card I
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice (fun g => (div n card).2 (S g))
  change ∀ g, n • b g = S g at hb
  refine ⟨b, IsLocallyConstant.desc b (fun a : A => n • a) ?_ (div n card).1, ?_⟩
  · rwa [show (fun a : A => n • a) ∘ b = S from funext hb]
  intro g k
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => hw g k (s i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.smul_sum] at eq
  have h : n • w g k + S (g * k) = π g • S k + S g :=
    eq.trans (congrArg (π g • S k + ·) (inv g k))
  apply (div n card).1
  change n • w g k = n • (b g + π g • b k - b (g * k))
  rw [smul_sub, smul_add, smul_comm n (π g), hb, hb, hb, eq_sub_iff_add_eq, h, add_comm]

end B0198.RamifiedCharacters
