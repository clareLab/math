module

public import B0180.Cover.Prefix
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d n K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x y : Fin n}

theorem earlier_info (hj : j ≤ K) (hx : x ∈ cent s K j) (hy : y ∈ earlierCenters s K j x) :
    y ∈ cent s K (jOf s K y) ∧ (jOf s K y = j ∨ jOf s K y + 1 = j) ∧
    y = orbitMap s x (cfC s x (scl K j) y) ∧ l1 (cfC s x (scl K j) y) ≤ 3 * c1B d * scl K j := by
  obtain ⟨⟨k, hk, hcy, hlt⟩, p, hp, hp'⟩ := mem_earlierCenters.1 hy
  have he := jOf_eq hk hcy
  have hsc := (earlier_scale hj hx hy).2
  rw [he] at hsc hp' ⊢
  have hov : (EC s y (scl K k) ∩ EC s x (scl K j)).Nonempty :=
    ⟨p, mem_inter.2 ⟨hp', hp⟩⟩
  exact ⟨hcy, scale_of_overlap hj (by omega) hx hcy hov,
    cfC_spec (exists_c_of_overlap (cent_spec hx).1 (one_le_scl _ _) hsc hov)⟩

theorem card_earlierCenters_le (hj : j ≤ K) (hx : x ∈ cent s K j) :
    (earlierCenters s K j x).card ≤ nNb d := by
  refine card_cubes_le (cent_spec hx).1 (one_le_scl K j) _
    (fun y => j - jOf s K y) (cfC s x (scl K j)) (fun y hy => ?_)
    (fun _ hy => (earlier_info hj hx hy).2.2) (fun y hy z hz hne he => ?_)
  · have := (earlier_info hj hx hy).2.1
    omega
  · obtain ⟨h1, h2, -⟩ := earlier_info hj hx hy
    obtain ⟨h3, h4, -⟩ := earlier_info hj hx hz
    have e : jOf s K y = jOf s K z := by omega
    rw [← e] at h3
    exact fun h => cent_sep K _ y h1 z h3 hne (h.mono s (earlier_scale hj hx hy).1)

noncomputable def blockCuts (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) :=
  latticeCuts s x (scl K j) (earlierCenters s K j x)
    (fun y => scl K (jOf s K y)) (cfC s x (scl K j))

noncomputable def blockVector (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) :=
  tileMap (latC s x (scl K j)) (levC s x (scl K j)) (-hiC d (scl K j)) (hiC d (scl K j))
    (blockCuts s K j x)

theorem blockCuts_free (hj : j ≤ K) (hx : x ∈ cent s K j)
    (a : Cut d) (ha : a ∈ blockCuts s K j x) :
    a.2.1 ∉ Piv (latC s x (scl K j)) (levC s x (scl K j)) := by
  classical
  let r := scl K j
  let M := latC s x r
  let l := levC s x r
  have hbox : ∀ i R v, ∀ b ∈ boxA M i R v, b.2.1 ∉ Piv M i := by
    intro i R v b hb
    obtain ⟨q, hq, hh⟩ := mem_biUnion.1 hb
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl <;> exact mem_compl.1 hq
  rcases mem_union.1 ha with hp | hn
  · obtain ⟨v, -, hv⟩ := mem_biUnion.1 hp
    exact hbox _ _ v a hv
  · obtain ⟨y, hy, hv⟩ := mem_biUnion.1 hn
    obtain ⟨h1, h2⟩ := earlier_scale hj hx hy
    let ry := scl K (jOf s K y)
    have hle : l ≤ lev M ry := lev_mono M h1
    have hle' : lev M ry ≤ lev M (2 * r) := lev_mono M h2
    have e : l + (lev M ry - l) = lev M ry := Nat.add_sub_of_le hle
    refine xexpNorm_free (r := 2 * r) l (kNorm d) (lev M ry - l) _
      (by rw [e]; exact hle') (fun b hb => ?_) a hv
    rw [e]
    obtain ⟨v, -, hb'⟩ := mem_biUnion.1 hb
    exact hbox _ _ _ b hb'

theorem blockVector_mem (hj : j ≤ K) (hx : x ∈ cent s K j)
    {z : Fin d → ℤ} (hz : z ∈ QC s x (scl K j)) (a : Fin d) :
    blockVector s K j x a z ∈ QC s x (scl K j) := by
  let r := scl K j
  let M := latC s x r
  let l := levC s x r
  let A := blockCuts s K j x
  have hr : 1 ≤ r := one_le_scl _ _
  have side : ∀ t ∉ Piv M l, hiC d r t - (-hiC d r) t + 1 ≤
      ((2 * c0B d + 1 : ℕ) : ℤ) * r := by
    intro t _
    simp only [hiC, Pi.neg_apply]
    have : (1 : ℤ) ≤ r := by exact_mod_cast hr
    push_cast
    nlinarith
  have closed := approximatedBy_of_cuts M l A.card (2 * c0B d + 1) r
    (-hiC d r) (hiC d r) A (QC s x r) (fun _ h => out_C h) hr
    (fun _ h => cl_le_C h) le_rfl (blockCuts_free hj hx) side
    ⟨Subset.refl _, fun _ _ _ h _ _ => h⟩
  exact closed.1.maps a z hz

end B0180
