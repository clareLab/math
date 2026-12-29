module

public import B0188.ProP.CyclicLayers

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Module LinearMap

universe u v w

variable {k : Type u} [Field k] {C : Type v} [Group C] {H : Type w} [Group H]
  {a : ℕ}

def columnAction (y : Fin a → MonoidAlgebra k C) :
    MonoidAlgebra k C →ₗ[k] Fin a → MonoidAlgebra k C :=
  LinearMap.pi fun i => LinearMap.mulLeft k (y i)

theorem finrank_sup_columnAction_le [Finite C] (X : Submodule k (Fin a → MonoidAlgebra k C))
    (y : Fin a → MonoidAlgebra k C) (T : Submodule k ((Fin a → MonoidAlgebra k C) ⧸ X))
    (ht : ∀ v, X.mkQ (fun i => y i * v) ∈ T) :
    finrank k (X ⊔ range (columnAction y) : Submodule k _) ≤ finrank k T + finrank k X := by
  let W := X ⊔ range (columnAction y)
  have he : range (X.mkQ ∘ₗ W.subtype) ≤ T := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    change X.mkQ x ∈ T
    obtain ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero X).mpr hu, zero_add]
    exact ht v
  have hh := finrank_range_le_quotient W.subtype X
  rw [Submodule.range_subtype] at hh
  exact hh.trans (Nat.add_le_add_right (Submodule.finrank_mono he) _)

theorem finrank_cyclic_column_le [Fintype C] [Fintype H] {p : ℕ} [Fact p.Prime] [CharP k p]
    (f : C →* H) (g : C) (hs : Function.Surjective f) (hk : f.ker ≤ Subgroup.zpowers g)
    (hc : g ∈ Subgroup.center C) {b n m : ℕ} (hg : g ^ (p ^ m) = 1) (hm : b + n + 1 = p ^ m)
    (hd : Fintype.card C = p ^ m * Fintype.card H)
    (X : Submodule k (Fin a → MonoidAlgebra k C))
    (hx : ∀ x ∈ X, ∀ z, (fun i => x i * z) ∈ X)
    (y : Fin a → MonoidAlgebra k C) (T : Submodule k ((Fin a → MonoidAlgebra k C) ⧸ X))
    (ht : ∀ v, X.mkQ (fun i => y i * ((single g 1 - 1) ^ b * v)) ∈ T) :
    (n + 1) * finrank k ((X ⊔ range (columnAction y)).map (quotientColumns f k a)) +
      b * finrank k (X.map (quotientColumns f k a)) ≤ finrank k T + finrank k X := by
  let z := (single g (1 : k) - 1) ^ b
  let w := fun i => y i * z
  let W := X ⊔ range (columnAction w)
  have hw : finrank k W ≤ finrank k T + finrank k X := by
    apply finrank_sup_columnAction_le
    intro v
    simpa only [w, z, mul_assoc] using ht v
  refine le_trans (finrank_cyclic_layers_le f g hs hk hg hm hd X _ W le_sup_left ?_ ?_) hw
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, hx', _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
    have hz : Commute z v :=
      ((single_commute_of_mem_center hc v).sub_left (Commute.one_left _)).pow_left _
    refine Submodule.mem_sup.mpr ⟨_, hx x hx' z, _, mem_range_self (columnAction w) v, ?_⟩
    funext i
    rw [columnMulRight_pow]
    change x i * z + (y i * z) * v = (x i + y i * v) * z
    rw [add_mul, mul_assoc, mul_assoc, hz.eq]
  · intro u hu v
    obtain ⟨x, hx', _, ⟨r, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
    refine Submodule.mem_sup.mpr ⟨_, hx x hx' v, _, mem_range_self (columnAction w) (r * v), ?_⟩
    funext i
    change x i * v + w i * (r * v) = (x i + w i * r) * v
    rw [add_mul, mul_assoc (w i) r v]

end B0188
