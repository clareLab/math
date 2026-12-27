module

public import B0145.FourFactors.Assembly
public import B0145.Fano.TypeTwo

@[expose] public section

namespace B0145.FourFactors

open Statements B0017.Statements

noncomputable section

def labelEquiv : Fin 7 ≃ Fin 7 where
  toFun := ![2, 1, 4, 0, 5, 6, 3]
  invFun := ![3, 1, 0, 6, 2, 4, 5]
  left_inv := by decide
  right_inv := by decide

def reorder (E : Type) [AddCommGroup E] : W × E ≃+ Fano.Ambient E where
  toFun g := ((g.1.2.1, g.1.2.2.1, g.1.2.2.2), g.1.1, g.2)
  invFun g := ((g.2.1, g.1.1, g.1.2.1, g.1.2.2), g.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def drop (v : V) : B0017.Z4Cube.V := (v.2.1, v.2.2.1, v.2.2.2)

theorem fano_table : ∀ x : Fin 7, ∀ v : V,
    ((maskOf (fanoIndices (labelEquiv x))).testBit (code v) = true →
      B0017.Z4Cube.ortho x (drop v)) ∧
    (B0017.Z4Cube.ortho x (drop v) →
      (maskOf (fanoIndices (labelEquiv x))).testBit (code (0, v.2.1, v.2.2.1, v.2.2.2)) = true ∨
      (maskOf (fanoIndices (labelEquiv x))).testBit (code (1, v.2.1, v.2.2.1, v.2.2.2)) = true) ∧
    (x ∉ B0017.Z4Cube.line 6 → (maskOf (fanoIndices (labelEquiv x))).testBit (code e0) = true) ∧
    (x ∈ B0017.Z4Cube.line 6 → (maskOf (fanoIndices (labelEquiv x))).testBit (code v) = true →
      v.1 = Fano.phi x (drop v)) := by
  decide +kernel

theorem up_e0 : (((up e0).2.1, (up e0).2.2.1, (up e0).2.2.2) : B0017.Z4Cube.W) = 0 ∧
    (up e0).1 = (2 : Fin 4) := by
  decide

variable {E : Type} [AddCommGroup E]

theorem digitCondition_of_fano (exp : ∀ t : E, t + t = 0) (H : Fin 7 → AddSubgroup (W × E))
    (hH : ∀ i, reduction (H i) = sub (fanoIndices i)) :
    Fano.DigitCondition (fun x => (H (labelEquiv x)).map (reorder E).toAddMonoidHom) := by
  have mem : ∀ x (v : V), v ∈ reduction (H (labelEquiv x)) ↔
      (maskOf (fanoIndices (labelEquiv x))).testBit (code v) = true := fun x v => by
    rw [hH]
    exact mem_sub
  refine ⟨fun x => Set.ext fun u => ⟨?_, fun hu => ?_⟩, fun x hx => ?_, fun x hx g hg => ?_⟩
  · rintro ⟨g', hg', rfl⟩
    obtain ⟨g, hg, rfl⟩ := AddSubgroup.mem_map.mp hg'
    exact (fano_table x (low g.1)).1 ((mem x _).mp (AddSubgroup.mem_map_of_mem proj hg))
  · have h := (fano_table x (0, u.1, u.2.1, u.2.2)).2.1 hu
    have ex : ∃ b : Fin 2, (b, u.1, u.2.1, u.2.2) ∈ reduction (H (labelEquiv x)) := by
      rcases h with h | h
      · exact ⟨0, (mem x _).mpr h⟩
      · exact ⟨1, (mem x _).mpr h⟩
    obtain ⟨b, hb⟩ := ex
    obtain ⟨g, hg, e⟩ := AddSubgroup.mem_map.mp hb
    refine ⟨reorder E g, AddSubgroup.mem_map_of_mem _ hg, ?_⟩
    change drop (low g.1) = u
    rw [show low g.1 = (b, u.1, u.2.1, u.2.2) from e]
    rfl
  · have h0 := double_mem exp ((mem x e0).mpr ((fano_table x 0).2.2.1 hx))
    have h1 := AddSubgroup.mem_map_of_mem (reorder E).toAddMonoidHom h0
    have e : (reorder E).toAddMonoidHom (up e0, (0 : E)) =
        ((0 : B0017.Z4Cube.W), (2 : Fin 4), (0 : E)) :=
      Prod.ext up_e0.1 (Prod.ext up_e0.2 rfl)
    rwa [e] at h1
  · obtain ⟨g, hg', rfl⟩ := AddSubgroup.mem_map.mp hg
    exact (fano_table x (low g.1)).2.2.2 hx ((mem x _).mp (AddSubgroup.mem_map_of_mem proj hg'))

theorem fanoMixed : FanoMixed := by
  intro E _ _ exp H hH
  have m := Fano.mixed_of_digitCondition exp (digitCondition_of_fano exp H hH)
  have e := logIndex_map 2 (reorder E) fun x => H (labelEquiv x)
  rw [e] at m
  exact mixed_relabel labelEquiv m

end

end B0145.FourFactors
