module

public import B0194.Groups.ProjectiveActions

@[expose] public noncomputable section

namespace B0194

universe u

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  (A : ι → Type u) (B : κ → Type u) [∀ i, Group (A i)] [∀ j, Group (B j)]

theorem classQ_of_projective_products
    (ha : ∀ i, ∀ L : Subgroup (A i ⧸ Subgroup.center (A i)),
      L.FG → HasFiniteStabilizerImages (MonoidHom.id L))
    (hb : ∀ j, ∀ L : Subgroup (B j), L.FG → HasFiniteStabilizerImages (MonoidHom.id L))
    (H : Subgroup (((i : ι) → A i) × ((j : κ) → B j))) (ht : IsTorsionFree H) :
    ClassQ H := by
  let D : ι ⊕ κ → Type u := Sum.elim (fun i => A i ⧸ Subgroup.center (A i)) B
  let inst : ∀ a, Group (D a) := Sum.rec
    (fun i => (inferInstance : Group (A i ⧸ Subgroup.center (A i))))
    (fun j => (inferInstance : Group (B j)))
  let q : ∀ a, H →* D a := fun a => by
    cases a with
    | inl i =>
      exact (QuotientGroup.mk' (Subgroup.center (A i))).comp
        ((Pi.evalMonoidHom A i).comp ((MonoidHom.fst _ _).comp H.subtype))
    | inr j => exact (Pi.evalMonoidHom B j).comp ((MonoidHom.snd _ _).comp H.subtype)
  refine classQ_of_finite_stabilizers_of_fg q ht ?_ ?_
  · intro g hg
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    apply Prod.ext
    · funext i
      have hx : g.val.1 i ∈ Subgroup.center (A i) :=
        (QuotientGroup.eq_one_iff _).mp (hg (.inl i))
      exact Subgroup.mem_center_iff.mp hx (y.val.1 i)
    · funext j
      change y.val.2 j * g.val.2 j = g.val.2 j * y.val.2 j
      rw [show g.val.2 j = 1 from hg (.inr j), mul_one, one_mul]
  · rintro (i | j)
    · exact ha i
    · exact hb j

theorem classQ_of_finite_projective_products
    [∀ i, Finite (A i ⧸ Subgroup.center (A i))] [∀ j, Finite (B j)]
    (H : Subgroup (((i : ι) → A i) × ((j : κ) → B j))) (ht : IsTorsionFree H) :
    ClassQ H :=
  classQ_of_projective_products A B
    (fun _ _ _ => hasFiniteStabilizerImages_of_finite _)
    (fun _ _ _ => hasFiniteStabilizerImages_of_finite _) H ht

theorem classQ_of_generalLinearGroups
    (h : ∀ (k : Type u) [Field k], ringChar k ≠ 0 →
      ∀ L : Subgroup (ProjectiveGeneralLinearGroupTwo k),
        L.FG → HasFiniteStabilizerImages (MonoidHom.id L))
    (n n' : ℕ) (k : Fin n → Type u) (k' : Fin n' → Type u)
    [∀ i, Field (k i)] [∀ j, Field (k' j)]
    (hc : ∀ i, ringChar (k i) ≠ 0) (hd : ∀ j, ringChar (k' j) ≠ 0)
    (H : Subgroup (((i : Fin n) → Matrix.GeneralLinearGroup (Fin 2) (k i)) ×
      ((j : Fin n') → ProjectiveGeneralLinearGroupTwo (k' j)))) (ht : IsTorsionFree H) :
    ClassQ H :=
  classQ_of_projective_products (fun i => Matrix.GeneralLinearGroup (Fin 2) (k i))
    (fun j => ProjectiveGeneralLinearGroupTwo (k' j))
    (fun i => h _ (hc i)) (fun j => h _ (hd j)) H ht

end B0194
