module

public import B0156.Reduction.BipartiteDecomposition

@[expose] public section

namespace B0156

open Finset

variable {n v : ℕ}

def sliceVector (e : Fin v ↪ Fin n) (ψ : Config n → ℂ) (V : Config n) : Config v → ℂ :=
  fun U => ψ (V ∪ U.map e)

lemma sum_config_eq_sum_slices (e : Fin v ↪ Fin n) (f : Config n → ℝ) :
    ∑ U : Config n, f U = ∑ V ∈ (univ.map e)ᶜ.powerset, ∑ U : Config v, f (V ∪ U.map e) := by
  calc ∑ U : Config n, f U =
        ∑ p ∈ (univ.map e)ᶜ.powerset ×ˢ (univ : Finset (Config v)), f (p.1 ∪ p.2.map e) := by
        symm
        refine sum_nbij' (fun p => p.1 ∪ p.2.map e)
          (fun U => (U \ univ.map e, univ.filter fun x => e x ∈ U)) (fun _ _ => mem_univ _)
          (fun U _ => mem_product.mpr ⟨mem_powerset.mpr fun x hx =>
            mem_compl.mpr (mem_sdiff.mp hx).2, mem_univ _⟩) (fun p hp => ?_)
          (fun U _ => ?_) (fun _ _ => rfl)
        · have hp1 : p.1 ⊆ (univ.map e)ᶜ := mem_powerset.mp (mem_product.mp hp).1
          refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun a => ?_)
          · show x ∈ (p.1 ∪ p.2.map e) \ univ.map e ↔ x ∈ p.1
            rw [mem_sdiff, mem_union]
            constructor
            · rintro ⟨h | h, hW⟩
              · exact h
              · obtain ⟨a, _, rfl⟩ := mem_map.mp h
                exact absurd (mem_map_of_mem e (mem_univ a)) hW
            · intro h
              exact ⟨Or.inl h, mem_compl.mp (hp1 h)⟩
          · show a ∈ univ.filter (fun x => e x ∈ p.1 ∪ p.2.map e) ↔ a ∈ p.2
            rw [mem_filter, mem_union, mem_map']
            constructor
            · rintro ⟨_, h | h⟩
              · exact absurd (mem_map_of_mem e (mem_univ a)) (mem_compl.mp (hp1 h))
              · exact h
            · exact fun h => ⟨mem_univ a, Or.inr h⟩
        · refine Finset.ext fun x => ?_
          show x ∈ (U \ univ.map e) ∪ (univ.filter fun x => e x ∈ U).map e ↔ x ∈ U
          rw [mem_union, mem_sdiff]
          constructor
          · rintro (⟨h, _⟩ | h)
            · exact h
            · obtain ⟨a, ha, rfl⟩ := mem_map.mp h
              exact (mem_filter.mp ha).2
          · intro h
            by_cases hx : x ∈ univ.map e
            · obtain ⟨a, _, rfl⟩ := mem_map.mp hx
              exact Or.inr (mem_map_of_mem e (mem_filter.mpr ⟨mem_univ a, h⟩))
            · exact Or.inl ⟨h, hx⟩
    _ = ∑ V ∈ (univ.map e)ᶜ.powerset, ∑ U : Config v, f (V ∪ U.map e) := sum_product _ _ _

lemma exchangeEnergy_map (e : Fin v ↪ Fin n) (s : Fin n → ℝ) (ψ : Config n → ℂ) (i j : Fin v) :
    exchangeEnergy s ψ (e i) (e j) = ∑ V ∈ (univ.map e)ᶜ.powerset,
      exchangeEnergy (fun k => s (e k)) (sliceVector e ψ V) i j := by
  unfold exchangeEnergy
  rw [sum_config_eq_sum_slices e]
  refine sum_congr rfl fun V hV => sum_congr rfl fun U _ => ?_
  have hV' : V ⊆ (univ.map e)ᶜ := mem_powerset.mp hV
  have hmem : ∀ a, e a ∈ V ∪ U.map e ↔ a ∈ U := fun a => by
    rw [mem_union, mem_map']
    exact ⟨fun h => h.resolve_left fun h' =>
      mem_compl.mp (hV' h') (mem_map_of_mem e (mem_univ a)), Or.inr⟩
  have hins : ∀ a, insert (e a) (V ∪ U.map e) = V ∪ (insert a U).map e := fun a => by
    rw [map_insert, union_insert]
  simp only [hmem, hins, sliceVector]

lemma exchangeForm_map (e : Fin v ↪ Fin n) (s : Fin n → ℝ) (H : Finset (Fin v × Fin v))
    (w : Fin n × Fin n → ℝ) (ψ : Config n → ℂ) :
    exchangeForm s (H.map (e.prodMap e)) w ψ = ∑ V ∈ (univ.map e)ᶜ.powerset,
      exchangeForm (fun k => s (e k)) H (fun T => w (e T.1, e T.2)) (sliceVector e ψ V) := by
  unfold exchangeForm
  rw [sum_map]
  calc ∑ T ∈ H, w ((e.prodMap e) T) *
        exchangeEnergy s ψ ((e.prodMap e) T).1 ((e.prodMap e) T).2 =
      ∑ T ∈ H, ∑ V ∈ (univ.map e)ᶜ.powerset, w (e T.1, e T.2) *
        exchangeEnergy (fun k => s (e k)) (sliceVector e ψ V) T.1 T.2 := by
        refine sum_congr rfl fun T _ => ?_
        rw [← mul_sum]
        exact congrArg (fun r => w (e T.1, e T.2) * r) (exchangeEnergy_map e s ψ T.1 T.2)
    _ = _ := sum_comm

theorem exchangeForm_bounds_of_slices (e : Fin v ↪ Fin n) (s : Fin n → ℝ)
    (H : Finset (Fin v × Fin v)) (w₀ w : Fin n × Fin n → ℝ) {ε : ℝ}
    (h : ∀ φ, (1 - ε) * exchangeForm (fun k => s (e k)) H (fun T => w₀ (e T.1, e T.2)) φ ≤
        exchangeForm (fun k => s (e k)) H (fun T => w (e T.1, e T.2)) φ ∧
      exchangeForm (fun k => s (e k)) H (fun T => w (e T.1, e T.2)) φ ≤
        (1 + ε) * exchangeForm (fun k => s (e k)) H (fun T => w₀ (e T.1, e T.2)) φ)
    (ψ : Config n → ℂ) :
    (1 - ε) * exchangeForm s (H.map (e.prodMap e)) w₀ ψ ≤
        exchangeForm s (H.map (e.prodMap e)) w ψ ∧
      exchangeForm s (H.map (e.prodMap e)) w ψ ≤
        (1 + ε) * exchangeForm s (H.map (e.prodMap e)) w₀ ψ := by
  rw [exchangeForm_map e s H w₀, exchangeForm_map e s H w, mul_sum, mul_sum]
  exact ⟨sum_le_sum fun V _ => (h _).1, sum_le_sum fun V _ => (h _).2⟩

end B0156
