module

public import B0203.Cone

@[expose] public noncomputable section

namespace B0203

open B0177 B0177.RankProfile B0179 B0179.RankProfile

universe u

theorem regularityForm_characterization (K : ℤ) (hK : 36000 ≤ K) (R : Type u) [Ring R]
    (r : SylvesterRank R) :
    (r.IsRegular ↔ ∀ (m : ℕ) (e : Fin circuit.size → RM R m m), (∀ i, e i * e i = e i) →
      0 ≤ evaluate (regularityForm K) (profile r (n := fun _ => m) e)) ∧
    (r.IsRegular ↔ ∀ (m : ℕ) (n : Fin circuit.size → ℕ) (A : ∀ i, RM R m (n i)),
      0 ≤ evaluate (regularityForm K) (profile r A)) ∧
    (r.IsRegular ↔ ∀ p : ℕ, p.Prime →
      0 ≤ evaluate (regularityForm K) (profile r (n := fun _ => 6 * (2 ^ (p + 1) - 1))
        fun i => (integerIdempotents p i).map (Int.castRingHom R))) := by
  have ha : r.IsRegular → ∀ (m : ℕ) (n : Fin circuit.size → ℕ) (A : ∀ i, RM R m (n i)),
      0 ≤ evaluate (regularityForm K) (profile r A) :=
    fun hr _ _ A => regularityForm_nonneg_of_isRegular hr hK A
  have hb : (∀ (m : ℕ) (n : Fin circuit.size → ℕ) (A : ∀ i, RM R m (n i)),
      0 ≤ evaluate (regularityForm K) (profile r A)) →
      ∀ (m : ℕ) (e : Fin circuit.size → RM R m m), (∀ i, e i * e i = e i) →
        0 ≤ evaluate (regularityForm K) (profile r (n := fun _ => m) e) :=
    fun h m e _ => h m _ e
  have hc : (∀ (m : ℕ) (e : Fin circuit.size → RM R m m), (∀ i, e i * e i = e i) →
      0 ≤ evaluate (regularityForm K) (profile r (n := fun _ => m) e)) →
      ∀ p : ℕ, p.Prime →
        0 ≤ evaluate (regularityForm K) (profile r (n := fun _ => 6 * (2 ^ (p + 1) - 1))
          fun i => (integerIdempotents p i).map (Int.castRingHom R)) :=
    fun h p _ => h _ _ fun i => by rw [← Matrix.map_mul, integerIdempotents_idempotent]
  have hd := isRegular_of_integerIdempotents r K
  exact ⟨⟨fun hr => hb (ha hr), fun h => hd (hc h)⟩, ⟨ha, fun h => hd (hc (hb h))⟩,
    ⟨fun hr => hc (hb (ha hr)), hd⟩⟩

theorem regularityRankForm : Statements.RegularityRankForm.{u} := by
  refine ⟨size_eq, integerIdempotents, integerIdempotents_idempotent,
    regularityForm_characterization, fun K R _ r => isRegular_of_integerIdempotents r K, ?_⟩
  obtain ⟨R, _, r, hr⟩ := exists_not_isRegular.{u}
  have hneg : ¬ ∀ (m : ℕ) (e : Fin circuit.size → RM R m m), (∀ i, e i * e i = e i) →
      0 ≤ evaluate (regularityForm 36000) (profile r (n := fun _ => m) e) :=
    fun h => hr ((regularityForm_characterization 36000 le_rfl R r).1.2 h)
  push Not at hneg
  obtain ⟨m, e, he, hlt⟩ := hneg
  refine closedCone_ssubset ?_ ?_ ⟨R, inferInstance, r, m, e, he, rfl⟩ hlt
  · rintro x ⟨R', _, r', m', e', -, he', rfl⟩
    exact ⟨R', inferInstance, r', m', e', he', rfl⟩
  · rintro x ⟨R', _, r', m', e', hr', -, rfl⟩
    exact regularityForm_nonneg_of_isRegular hr' le_rfl e'

end B0203
