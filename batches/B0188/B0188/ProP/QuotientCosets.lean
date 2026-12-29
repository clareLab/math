module

public import B0188.ProP.QuotientRestriction

@[expose] public section

open B0176 B0183

namespace B0188

open MonoidAlgebra

universe u v w z

variable {C : Type v} [Group C] {D : Type w} [Group D]
  {q : ℕ} (f : D →* C) (r : Fin q → C) (he : Function.Bijective (cosetMap f r))
  {L : Type z} [Group L] (π : C →* L) (hk : π.ker ≤ f.range)

include he in
theorem injective_of_cosetMap : Function.Injective f := by
  obtain ⟨⟨j, _⟩, _⟩ := he.surjective 1
  intro x y h
  have hh : cosetMap f r (j, x) = cosetMap f r (j, y) := by simp [cosetMap, h]
  exact (Prod.mk.inj (he.injective hh)).2

include hk in
theorem mem_range_of_image (x : C) (hx : π x ∈ (π.comp f).range) : x ∈ f.range := by
  obtain ⟨d, hd⟩ := hx
  have h : x * (f d)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show π (f d) = π x from hd, mul_inv_cancel]
  simpa using f.range.mul_mem (hk h) (show f d ∈ f.range from ⟨d, rfl⟩)

include he hk in
theorem cosetMap_range (hs : Function.Surjective π) :
    Function.Bijective (cosetMap (π.comp f).range.subtype (π ∘ r)) := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    change π (r i) * x.val = π (r j) * y.val at h
    have hij : (r i)⁻¹ * r j ∈ f.range := by
      apply mem_range_of_image f π hk
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul.mpr
        (show π (r j) = π (r i) * (x.val * y.val⁻¹) by
          rw [← mul_assoc, h, mul_inv_cancel_right])]
      exact (π.comp f).range.mul_mem x.property ((π.comp f).range.inv_mem y.property)
    obtain ⟨d, hd⟩ := hij
    have h' : cosetMap f r (i, d) = cosetMap f r (j, 1) := by simp [cosetMap, hd]
    obtain rfl := (Prod.mk.inj (he.injective h')).1
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro l
    obtain ⟨x, rfl⟩ := hs l
    obtain ⟨⟨i, d⟩, rfl⟩ := he.surjective x
    exact ⟨(i, (π.comp f).rangeRestrict d), (map_mul π _ _).symm⟩

variable {k : Type u} [Field k] [Fintype D] {a b p : ℕ} [Fact p.Prime] [CharP k p]

include he in
theorem eq_zero_of_surjective_cosetMap (hc : IsPGroup p C) (hs : Function.Surjective f)
    (A : Mat (MonoidAlgebra k C) a b)
    (ha : A.map (mapDomainAlgHom k k (1 : C →* Unit)) = 0)
    (J : Mat (MonoidAlgebra k D) (b * q) (a * q))
    (hj : cosetMatrix f r A * J * cosetMatrix f r A = cosetMatrix f r A) : A = 0 := by
  classical
  let π := (1 : C →* Unit)
  let L := (π.comp f).range
  let _ := Fintype.ofFinite L
  have hk : π.ker ≤ f.range := fun x _ => hs x
  have hπ : Function.Surjective π := fun x => ⟨1, Subsingleton.elim _ _⟩
  have h := cosetMatrix_mapDomain f r he L.subtype (π ∘ r)
    (cosetMap_range f r he π hk hπ) π (π.comp f).rangeRestrict (fun _ => rfl) (fun _ => rfl) A
  rw [ha] at h
  have hd := hc.of_injective f (injective_of_cosetMap f r he)
  apply cosetMatrix_injective f r he
  rw [eq_zero_of_map_innerInverse hd _ _ _ hj (h.trans (by ext; rfl))]
  ext
  rfl

end B0188
