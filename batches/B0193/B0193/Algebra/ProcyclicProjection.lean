module

public import B0193.Algebra.ClosedRelations
public import B0193.Algebra.LiftRecursion
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

variable {p : ℕ} [Fact p.Prime] {Y G ι : Type} [AddCommGroup Y] [Module (PadicInt p) Y]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
  [ContinuousSMul (PadicInt p) Y] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G]

theorem procyclic_projection [Finite ι] (e : Multiplicative Y →* G)
    (s : PadicInt p → G) (g : G) (c : Module.End (PadicInt p) Y) (y : ι → Y)
    (he : Continuous e) (hs : Continuous s) (hc : Continuous c)
    (hn : ∀ n : ℕ, s n = g ^ n)
    (hb : Function.Bijective (fun z : Y × PadicInt p => e (.ofAdd z.1) * s z.2))
    (hg : ∀ x : Y, g * e (.ofAdd x) = e (.ofAdd (c x)) * g) :
    let J := relations c y
    T2Space (Y ⧸ J) ∧ ∃ f : G →* Multiplicative (Y ⧸ J),
      Continuous f ∧ Function.Surjective f ∧
      ∀ x a, f (e (.ofAdd x) * s a) = .ofAdd (J.mkQ x) := by
  intro J
  have hd : IsClosed (J : Set Y) := closed_relations c y hc
  have ht : T2Space (Y ⧸ J) := inferInstance
  let : T2Space (Multiplicative (Y ⧸ J)) := ht
  let b := Equiv.ofBijective _ hb
  have hbc : Continuous b := (he.comp (continuous_ofAdd.comp continuous_fst)).mul
    (hs.comp continuous_snd)
  let F : G → Multiplicative (Y ⧸ J) := fun z => .ofAdd (J.mkQ (b.symm z).1)
  have hf (x : Y) (a : PadicInt p) : F (e (.ofAdd x) * s a) = .ofAdd (J.mkQ x) := by
    change Multiplicative.ofAdd (J.mkQ (b.symm (b (x, a))).1) = _
    rw [b.symm_apply_apply]
  have hF : Continuous F := by
    apply (hbc.isClosedMap.isQuotientMap hbc b.surjective).continuous_iff.mpr
    change Continuous fun z : Y × PadicInt p => F (e (.ofAdd z.1) * s z.2)
    simp only [hf]
    exact continuous_ofAdd.comp (J.continuous_mkQ.comp continuous_fst)
  have h0 : s 0 = 1 := by simpa using hn 0
  have hone : F 1 = 1 := by simpa [h0] using hf 0 0
  have hmul (z w : G) : F (z * w) = F z * F w := by
    obtain ⟨⟨u, a⟩, rfl⟩ := hb.surjective z
    obtain ⟨⟨v, t⟩, rfl⟩ := hb.surjective w
    change F (e (.ofAdd u) * s a * (e (.ofAdd v) * s t)) =
      F (e (.ofAdd u) * s a) * F (e (.ofAdd v) * s t)
    rw [hf, hf]
    induction a, t using PadicInt.denseRange_natCast.induction_on₂
    · apply isClosed_eq <;> fun_prop
    · rename_i m n
      rw [hn, hn, mul_assoc, ← mul_assoc (g ^ m), conjugate_power e g c hg,
        mul_assoc _ (g ^ m), ← pow_add, ← hn, ← mul_assoc, ← map_mul, ← ofAdd_add, hf,
        map_add, relations_mkQ_pow, ofAdd_add]
  let f : G →* Multiplicative (Y ⧸ J) := ⟨⟨F, hone⟩, hmul⟩
  refine ⟨ht, f, hF, ?_, hf⟩
  intro z
  obtain ⟨x, hx⟩ := J.mkQ_surjective z.toAdd
  exact ⟨_, (hf x 0).trans (congrArg Multiplicative.ofAdd hx)⟩

end B0193
