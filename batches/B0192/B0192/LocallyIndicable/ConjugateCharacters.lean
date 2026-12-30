module

public import B0192.LocallyIndicable.OrderedTransversal

@[expose] public section

namespace B0192

variable {P : Type*} [Group P]

def DetectsCharacters (R : Set P) : Prop :=
  ∀ χ : P →* Multiplicative ℤ, (∀ x ∈ R, χ x = 1) → ∀ x, χ x = 1

def conjugateRelators (H : Subgroup P) (w : P) (A : Finset P) : Set H :=
  {x | ∃ a ∈ A, x.val = a * w * a⁻¹}

theorem DetectsCharacters.mono {R S : Set P} (hr : DetectsCharacters R) (h : R ⊆ S) :
    DetectsCharacters S :=
  fun χ hc => hr χ fun x hx => hc x (h hx)

theorem DetectsCharacters.of_transversal {H : Subgroup P} {w : P} {A B : Finset P}
    (h : DetectsCharacters (conjugateRelators H w A))
    (ht : ∀ a ∈ A, ∃ b ∈ B, a * b⁻¹ ∈ H) : DetectsCharacters (conjugateRelators H w B) := by
  intro χ hc
  apply h
  rintro x ⟨a, ha, he⟩
  obtain ⟨b, hb, hm⟩ := ht a ha
  let k : H := ⟨a * b⁻¹, hm⟩
  have hx : k⁻¹ * x * k ∈ conjugateRelators H w B := by
    refine ⟨b, hb, ?_⟩
    change (a * b⁻¹)⁻¹ * x.val * (a * b⁻¹) = b * w * b⁻¹
    rw [he, mul_inv_rev, inv_inv]
    simp only [mul_assoc, inv_mul_cancel_left]
  have hh := hc _ hx
  rwa [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul] at hh

theorem DetectsCharacters.le_ker {G : Type*} [Group G] {H : Subgroup P} {R : Set H}
    (hr : DetectsCharacters R) (hf : H.FG) (p : P →* G) (hg : IsLocallyIndicable G)
    (hk : ∀ x ∈ R, p x.val = 1) : H ≤ p.ker := by
  let _ : IsMulFG H := hf
  by_cases ht : H.map p = ⊥
  · intro x hx
    have hh : p x ∈ H.map p := ⟨x, hx, rfl⟩
    rw [ht, Subgroup.mem_bot] at hh
    exact hh
  obtain ⟨χ, hs⟩ := hg _ ht
    (IsMulFG.of_surjective (p.subgroupMap H) (p.subgroupMap_surjective H))
  obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd 1)
  obtain ⟨y, rfl⟩ := p.subgroupMap_surjective H x
  have hh := hr (χ.comp (p.subgroupMap H)) (fun a ha => by
    rw [MonoidHom.comp_apply, show p.subgroupMap H a = 1 from Subtype.ext (hk a ha), map_one]) y
  exact (one_ne_zero (ofAdd_eq_one.mp (hx.symm.trans hh))).elim

theorem exists_subgroup_detecting_characters (w : P) (A S : Finset P) (hs : S.Nonempty) :
    ∃ (H : Subgroup P) (B : Finset P) (d : P → ℕ), H.FG ∧ B ⊆ A ∧
      (∀ a ∈ A, a * w * a⁻¹ ∈ H) ∧ StrictlyOrderedTranslates H B S d ∧
      DetectsCharacters (conjugateRelators H w B) := by
  classical
  let F := A.image fun a => a * w * a⁻¹
  let T := Subgroup.closure (F : Set P)
  have ht : T.FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, F.finite_toSet⟩
  obtain ⟨Y, hy⟩ := exists_ordered_translates A S
  obtain ⟨H, C, hl, hf, he, hc, _, hz⟩ := exists_fg_subgroup_of_characters T ht Y
  obtain ⟨d, hd⟩ := hy C hc
  rw [← he] at hd
  obtain ⟨B, hb, ho, hk⟩ := exists_ordered_transversal H A S hs d hd
  have hm (a) (ha : a ∈ A) : a * w * a⁻¹ ∈ H :=
    hl (Subgroup.subset_closure (Finset.mem_image_of_mem _ ha))
  refine ⟨H, B, d, hf, hb, hm, ho, DetectsCharacters.of_transversal ?_ hk⟩
  intro χ hχ
  apply hz
  have hu : T ≤ χ.ker.map H.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨_, hm a ha⟩, MonoidHom.mem_ker.mpr (hχ _ ⟨a, ha, rfl⟩), rfl⟩
  intro x hx
  obtain ⟨y, hy, heq⟩ := hu hx
  exact (show y = x from Subtype.ext heq) ▸ MonoidHom.mem_ker.mp hy

end B0192
