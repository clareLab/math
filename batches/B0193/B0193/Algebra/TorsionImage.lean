module

public import B0193.Algebra.QuotientCard

public section

namespace B0193

open Submodule

theorem torsion_image (p e : ℕ) {R M Y : Type} [CommRing R] [AddCommGroup M]
    [Module R M] (S : Type) [CommRing S] [AddCommGroup Y] [Module S Y]
    (f : M →+ Y) (hf : ∀ t : S, ∃ r : R, ∀ x, f (r • x) = t • f x) :
    let V := LinearMap.ker ((p : R) ^ e • (LinearMap.id : M →ₗ[R] M))
    ∃ W : Submodule S Y, Ideal.span {(p : S)} ^ e • W = ⊥ ∧
      ∃ g : V →+ W, Function.Surjective g ∧ ∀ x : V, (g x).val = f x.val := by
  intro V
  let W : Submodule S Y :=
    { carrier := f '' (V : Set M)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨_, V.add_mem hx hy, map_add f x y⟩
      zero_mem' := ⟨0, V.zero_mem, map_zero f⟩
      smul_mem' := by
        rintro t _ ⟨x, hx, rfl⟩
        obtain ⟨r, hr⟩ := hf t
        exact ⟨_, V.smul_mem r hx, hr x⟩ }
  let g : V →+ W :=
    { toFun := fun x => ⟨f x.val, x.val, x.property, rfl⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val) }
  refine ⟨W, ?_, g, ?_, fun _ => rfl⟩
  · rw [Ideal.span_singleton_pow, ideal_span_singleton_smul]
    apply eq_bot_iff.mpr
    intro w hw
    rw [mem_smul_pointwise_iff_exists] at hw
    obtain ⟨y, ⟨x, hx, rfl⟩, rfl⟩ := hw
    change (p : S) ^ e • f x = 0
    change (p : R) ^ e • x = 0 at hx
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hx ⊢
    rw [← map_nsmul, hx, map_zero]
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end B0193
