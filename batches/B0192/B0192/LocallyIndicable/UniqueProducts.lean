module

public import B0192.Propositions
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Finiteness

public section

namespace B0192

variable {G : Type*} [Group G]

theorem IsLocallyIndicable.uniqueProds (hg : IsLocallyIndicable G) : UniqueProds G := by
  classical
  constructor
  intro A B ha hb
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    let T := (fun y => y * b⁻¹) '' (B : Set G)
    let L := Subgroup.closure T
    have hm (y) (hy : y ∈ B) : y * b⁻¹ ∈ L := Subgroup.subset_closure ⟨y, hy, rfl⟩
    by_cases hl : L = ⊥
    · refine ⟨a, ha, b, hb, fun x y _ hy he => ?_⟩
      have h := hm y hy
      rw [hl, Subgroup.mem_bot, mul_inv_eq_one] at h
      rw [h] at he
      exact ⟨mul_right_cancel he, h⟩
    obtain ⟨χ, hχ⟩ := hg L hl ((Subgroup.fg_iff L).mpr ⟨T, rfl, B.finite_toSet.image _⟩)
    let d (g : G) : ℤ := if h : g ∈ L then (χ ⟨g, h⟩).toAdd else 0
    have hd (g h : G) (hg : g ∈ L) (hh : h ∈ L) : d (g * h) = d g + d h := by
      simp only [d, dite_eq_left hg, dite_eq_left hh, dite_eq_left (L.mul_mem hg hh)]
      exact congrArg Multiplicative.toAdd (map_mul χ ⟨g, hg⟩ ⟨h, hh⟩)
    let f (x : G) := d (a⁻¹ * x)
    let g (y : G) := d (y * b⁻¹)
    let C := A.filter fun x => a⁻¹ * x ∈ L
    have hac : a ∈ C := Finset.mem_filter.mpr ⟨ha, by simp⟩
    obtain ⟨u, hu, hmax⟩ := C.exists_max_image f ⟨a, hac⟩
    obtain ⟨v, hv, htop⟩ := B.exists_max_image g ⟨b, hb⟩
    let U := C.filter fun x => f x = f u
    let V := B.filter fun y => g y = g v
    have hs : V ⊂ B := by
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have hz (y) (hy : y ∈ B) : g y = 0 := by
        rw [(Finset.mem_filter.mp (h hy)).2, ← (Finset.mem_filter.mp (h hb)).2]
        simp [g, d]
        exact map_one χ
      have ht : L ≤ χ.ker.map L.subtype := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨_, hm y hy⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
        have h0 := hz y hy
        simp only [g, d, dite_eq_left (hm y hy)] at h0
        exact (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd h0)
      obtain ⟨z, he⟩ := hχ (Multiplicative.ofAdd 1)
      obtain ⟨w, hw, hwz⟩ := ht z.2
      have h1 : χ z = 1 := (show w = z from Subtype.ext hwz) ▸ MonoidHom.mem_ker.mp hw
      exact one_ne_zero (ofAdd_eq_one.mp (he.symm.trans h1))
    have hU : U.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    have hV : V.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
    obtain ⟨x, hx, y, hy, hun⟩ := ih V hs hU hV
    obtain ⟨hxc, hfx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hya, hgy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxa, hxl⟩ := Finset.mem_filter.mp hxc
    refine ⟨x, hxa, y, hya, fun i j hi hj he => ?_⟩
    have he' : a⁻¹ * i * (j * b⁻¹) = a⁻¹ * x * (y * b⁻¹) := by
      rw [← mul_assoc, ← mul_assoc, mul_assoc a⁻¹, mul_assoc a⁻¹ x, he]
    have hil : a⁻¹ * i ∈ L := by
      have ht := L.mul_mem (L.mul_mem hxl (hm y hya)) (L.inv_mem (hm j hj))
      rwa [← he', mul_inv_cancel_right] at ht
    have hic : i ∈ C := Finset.mem_filter.mpr ⟨hi, hil⟩
    have hh : f i + g j = f x + g y :=
      (hd _ _ hil (hm j hj)).symm.trans ((congrArg d he').trans (hd _ _ hxl (hm y hya)))
    have hi' := hmax i hic
    have hj' := htop j hj
    exact hun (Finset.mem_filter.mpr ⟨hic, by omega⟩) (Finset.mem_filter.mpr ⟨hj, by omega⟩) he

end B0192
