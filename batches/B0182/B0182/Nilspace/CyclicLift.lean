module

public import B0182.Nilspace.CyclicCover
public import B0182.Range.Eigenphase

@[expose] public section

namespace B0182

open B0058 Function Finset

variable {Γ Z : Type} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {m d : ℕ} {S : Set Z} (t : Γ)

def returnMap (h : Set.MapsTo (d • t +ᵥ ·) S S) (x : S) : S :=
  ⟨d • t +ᵥ x.val, h x.property⟩

omit [CompactSpace Z] [T2Space Z] [TopologicalSpace Z] in
theorem returnMap_iterate (h : Set.MapsTo (d • t +ᵥ ·) S S) (n : ℕ) (x : S) :
    ((returnMap t h)^[n] x).val = (d * n) • t +ᵥ x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', Nat.mul_succ, Nat.add_comm, add_smul, add_vadd, ← ih]
    rfl

omit [CompactSpace Z] [T2Space Z] [TopologicalSpace Z] in
theorem eq_of_return (h : Set.MapsTo (d • t +ᵥ ·) S S)
    (hr : ∀ n : ℕ, ∀ x ∈ S, n • t +ᵥ x ∈ S → d ∣ n)
    {Q : S → UnitAddCircle} {a : UnitAddCircle}
    (hq : ∀ x, Q (returnMap t h x) = Q x + d • a)
    {i j : ℕ} {x y : S} (e : i • t +ᵥ x.val = j • t +ᵥ y.val) :
    Q x + i • a = Q y + j • a := by
  wlog hij : j ≤ i generalizing i j x y
  · exact (this e.symm (le_of_not_ge hij)).symm
  have he : (i - j) • t +ᵥ x.val = y.val := by
    apply (show Injective (fun w : Z => j • t +ᵥ w) from fun _ _ h =>
      by simpa using congrArg (fun w => -(j • t) +ᵥ w) h)
    dsimp only
    rw [← add_vadd, ← add_smul, Nat.add_sub_of_le hij, e]
  obtain ⟨n, hn⟩ := hr (i - j) x.val x.property (he.symm ▸ y.property)
  have he' : (returnMap t h)^[n] x = y := Subtype.ext (by rw [returnMap_iterate, ← hn, he])
  rw [← he', iterate_phase hq, ← mul_smul, Nat.mul_comm n, ← hn, add_assoc,
    ← add_smul, Nat.sub_add_cancel hij]

omit [CompactSpace Z] in
theorem exists_locallyConstant_extension [CompactSpace S]
    (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)
    (hcover : ∀ x : Z, ∃ (i : Fin m) (y : S), i.val • t +ᵥ y.val = x)
    (h : Set.MapsTo (d • t +ᵥ ·) S S)
    (hr : ∀ n : ℕ, ∀ x ∈ S, n • t +ᵥ x ∈ S → d ∣ n)
    {Q : S → UnitAddCircle} (hl : IsLocallyConstant Q) {a : UnitAddCircle}
    (hq : ∀ x, Q (returnMap t h x) = Q x + d • a) :
    ∃ P : Z → UnitAddCircle, IsLocallyConstant P ∧
      ∀ (i : ℕ) (y : S), P (i • t +ᵥ y.val) = Q y + i • a := by
  classical
  choose i y he using hcover
  let P := fun x => Q (y x) + (i x).val • a
  have hp (j : ℕ) (w : S) : P (j • t +ᵥ w.val) = Q w + j • a :=
    eq_of_return t h hr hq (he _)
  let f := fun u : Fin m × S => u.1.val • t +ᵥ u.2.val
  have hf : Continuous f := continuous_prod_of_discrete_left.mpr fun j =>
    (hc (j.val • t)).comp continuous_subtype_val
  have hs : Surjective f := fun x => ⟨(i x, y x), he x⟩
  have hqf := hf.isClosedMap.isQuotientMap hf hs
  have h1 : IsLocallyConstant (fun x : Fin m × S => x.1.val • a) :=
    ((IsLocallyConstant.iff_continuous (fun j : Fin m => j)).2
      continuous_id).comp_continuous continuous_fst |>.comp (fun j => j.val • a)
  have h2 : IsLocallyConstant (P ∘ f) := by
    have e : P ∘ f = fun x : Fin m × S => Q x.2 + x.1.val • a := funext fun _ => hp _ _
    rw [e]
    exact (hl.comp_continuous continuous_snd).comp₂ h1 (· + ·)
  refine ⟨P, IsLocallyConstant.iff_isOpen_fiber.2 fun u => ?_, hp⟩
  exact hqf.isOpen_preimage.1 (h2.isOpen_fiber u)

end B0182
