module

public import B0193.Algebra.ProcyclicLayer
public import B0193.Algebra.ProcyclicRestriction

public section

namespace B0193

theorem procyclic_layer_relations : Statements.ProcyclicLayerRelations := by
  intro p hp D Y ι _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π e r o S c y g hπ he hi hr
    cr hs hc hg hy hS ht k hk L
  let : CompactSpace L := isCompact_iff_compactSpace.mp (procyclic_layer_closed π k hπ).isCompact
  let E := e.codRestrict L (by
    intro x
    have hu : π (e x) = 1 := by
      rw [← MonoidHom.mem_ker, ← hr]
      exact ⟨_, rfl⟩
    exact ⟨0, by rw [hu, toAdd_one, mul_zero]⟩)
  let u (i : ι) : L := ⟨r i (.ofAdd k), 1, by rw [hs, mul_one]; rfl⟩
  let s (a : PadicInt p) : L := ⟨r o (.ofAdd (k * a)), a, by rw [hs]; rfl⟩
  have hn (n : ℕ) : s n = u o ^ n := by
    apply Subtype.ext
    change r o (.ofAdd (k * (n : PadicInt p))) = (r o (.ofAdd k)) ^ n
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  have hb : Function.Bijective (fun z : Y × PadicInt p => E (.ofAdd z.1) * s z.2) := by
    rw [Function.bijective_iff_existsUnique]
    intro x
    obtain ⟨z, hz, hz'⟩ := procyclic_coordinates π k hk e hi hr (r o) (hs o) x
    exact ⟨z, Subtype.ext hz, fun w hw => hz' w (congrArg Subtype.val hw)⟩
  have hc' (j : ℕ) : Continuous (c ^ j : Module.End (PadicInt p) Y) := by
    induction j with
    | zero => rw [pow_zero]; exact continuous_id
    | succ j ih => rw [pow_succ']; exact hc.comp ih
  have hg' (x : Y) : u o * E (.ofAdd x) = E (.ofAdd ((c ^ k) x)) * u o := by
    apply Subtype.ext
    change r o (.ofAdd k) * e (.ofAdd x) = e (.ofAdd ((c ^ k) x)) * r o (.ofAdd k)
    rw [section_power]
    exact conjugate_power e g c hg k x
  obtain ⟨z, hz, hj⟩ := lift_recursion (PadicInt p) Y D ι e hi g c hg y k
  have hu (i : ι) : u i = E (.ofAdd (z i)) * u o := by
    apply Subtype.ext
    change r i (.ofAdd k) = e (.ofAdd (z i)) * r o (.ofAdd k)
    rw [section_power, section_power, hy i]
    exact hz i
  let T := insert (u o) (Set.range fun i => E (.ofAdd (z i)) * u o)
  let A := L.subtype ⁻¹' S
  have hT : T ⊆ MonoidHom.id L '' A := by
    have hm (i : ι) : u i ∈ A := hS i _
    rintro w (rfl | ⟨i, rfl⟩)
    · exact ⟨u o, hm o, rfl⟩
    · exact ⟨u i, hm i, hu i⟩
  have ha (w : L) (hw : w ∈ A) : ∃ t : L, ∃ v ∈ T,
      t * w * t⁻¹ ∈ (Subgroup.zpowers v).topologicalClosure := by
    obtain ⟨t, i, a, h⟩ := ht w.val hw
    obtain ⟨b, hb'⟩ := layer_conjugate π k (r i) (cr i) (hs i) w t a h (u i) rfl
    exact ⟨b, u i, Set.mem_insert_of_mem _ ⟨i, (hu i).symm⟩, hb'⟩
  have ce : Continuous E := he.subtype_mk _
  have cs : Continuous s :=
    ((cr o).comp (continuous_ofAdd.comp (continuous_const.mul continuous_id))).subtype_mk _
  have hker : (MonoidHom.id L).ker ≤ abelianProPKernel p A := by
    intro x hx
    rw [show x = 1 from hx]
    exact Subgroup.one_mem _
  intro x
  have h := procyclic_restriction p L L Y ι A (MonoidHom.id L) E s (u o) (c ^ k) z
    continuous_id Function.surjective_id hker ce cs (hc' k) hn hb hg' hT ha x
  rw [Subgroup.map_id, hj] at h
  rw [← h]
  constructor
  · rintro ⟨v, hv, heq⟩
    exact (show v = E (.ofAdd x) from Subtype.ext heq) ▸ hv
  · exact fun hx => ⟨E (.ofAdd x), hx, rfl⟩

end B0193
