module

public import B0199.Moment.Means.CubeControl

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem classBound_of (hbd : Arith.PrefixFieldBoundsP) (d : LowDatum D) (m : ℕ) :
    ∃ J : ℕ, ∀ fr : Shape D d m, ClassBound fr J := by
  classical
  obtain ⟨J, C, -, hT⟩ := hbd D d (m - 2)
  refine ⟨J, fun fr P₀ P₁ hc _ => ?_⟩
  have h := hT Unit (fun _ => ↑fr.separators) (fun _ => prefixPairs P₀ P₁)
    (fun _ => fr.prefixDifference P₀ P₁) (fun _ => prefixSolution fr P₀ P₁)
    (univ.image P₀ ∪ univ.image P₁) (by rw [Fintype.card_unit]; exact Nat.one_le_two_pow)
    (fun _ => ⟨hc.outside, fun i => ⟨hc.locallyConstant i, hc.additive i⟩,
      hc.etaUnramified, hc.solution⟩)
    (fun _ j => ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ j)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ j))⟩)
    (by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 := Finset.card_image_le (s := (univ : Finset (Fin (m - 2)))) (f := P₀)
      have h2 := Finset.card_image_le (s := (univ : Finset (Fin (m - 2)))) (f := P₁)
      simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
      omega)
  obtain ⟨-, hcl, -⟩ := h
  have key : ∀ T T' : IntermediateField D.F D.L, T = T' →
      Nat.card (ClassGroup (𝓞 T) ⧸ (powMonoidHom D.p : ClassGroup (𝓞 T) →* _).range) ≤ J →
      Nat.card (ClassGroup (𝓞 T') ⧸ (powMonoidHom D.p : ClassGroup (𝓞 T') →* _).range) ≤ J := by
    rintro T T' rfl h
    exact h
  exact key _ _ iSup_const hcl

variable (d m) in
def oldCount : ℕ := ∏ v : OldIndex D, (Nat.card ↥(oldRestrictions d (m - 2) v.place) + 1)

variable (hLF : Arith.LocalCocycleFiniteness) (hlat : Main.LowLatticesSpec)
  (hfs : Main.FormScaleSpec) (hls : Main.LevelSignSpec) (hζ : Main.ZetaSpec)
  (hcomm : ∀ X Y : PrefixRingP D d.lattice (m - 2),
    prefixForm D d.lattice (m - 2) Y X = prefixForm D d.lattice (m - 2) X Y)
include hLF hlat hfs hls hζ hcomm

omit hLF hlat hfs hls hζ hcomm in
theorem natCard_option {α : Type} [Finite α] : Nat.card (Option α) = Nat.card α + 1 := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

omit hLF hlat hfs hls hζ hcomm in
theorem natCard_finset {α : Type} (s : Finset α) : Nat.card ↥s = s.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

omit hLF hlat hfs hls hζ hcomm in
theorem natCard_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

omit hLF hlat hfs hls hζ hcomm in
theorem card_colour_generic {M S I O : Type} [Finite M] [Finite S] [Finite I] [Fintype O]
    (Q : O → Type) [∀ o, Finite (Q o)] (J t : ℕ) :
    Nat.card (Option (Option (Fin J) × (S → M) × ((o : O) → Option (Q o)) × (I → M) ×
      (Fin t → Bool → M × M))) =
      (J + 1) * (Nat.card M ^ Nat.card S * ((∏ o, (Nat.card (Q o) + 1)) *
        (Nat.card M ^ Nat.card I * ((Nat.card M * Nat.card M) ^ 2) ^ t))) + 1 := by
  rw [natCard_option, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    natCard_option, Nat.card_fin, Nat.card_fun, Nat.card_pi, Nat.card_fun, Nat.card_fun,
    Nat.card_fun, Nat.card_prod, natCard_bool, Nat.card_fin]
  simp only [natCard_option]

theorem finite_endpointColour (fr : Shape D d m) (J : ℕ) : Finite (EndpointColour fr J) := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  have : Finite (Residue D d.lattice 1) := residue_finite D d.lattice ((hlat D).1 _ d.1.1.2)
  have : ∀ v : OldIndex D, Finite ↥(oldRestrictions d (m - 2) v.place) := fun v =>
    (oldRestrictions_finite hLF hlat hfs hls hζ hcomm v.place).to_subtype
  have h1 : Finite (Xi D d.lattice (m - 2)) := inferInstance
  have h2 : Finite (OldIndex D) := inferInstance
  have h3 : Finite ((v : OldIndex D) → Option ↥(oldRestrictions d (m - 2) v.place)) :=
    inferInstance
  have h4 : Finite (↥fr.separators → Xi D d.lattice (m - 2)) := inferInstance
  have h5 : Finite (↥fr.inactive → Xi D d.lattice (m - 2)) := inferInstance
  have h6 : Finite (Fin (m - 2) → Bool → Xi D d.lattice (m - 2) × Xi D d.lattice (m - 2)) :=
    inferInstance
  infer_instance

theorem card_endpointColour_le (fr : Shape D d m) (J : ℕ) :
    Nat.card (EndpointColour fr J) ≤
      (J + 1) * oldCount d m * Nat.card (Xi D d.lattice (m - 2)) ^
        (fr.separators.card + fr.inactive.card + 4 * (m - 2)) + 1 := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  have : Finite (Residue D d.lattice 1) := residue_finite D d.lattice ((hlat D).1 _ d.1.1.2)
  have : ∀ v : OldIndex D, Finite ↥(oldRestrictions d (m - 2) v.place) := fun v =>
    (oldRestrictions_finite hLF hlat hfs hls hζ hcomm v.place).to_subtype
  have h1 : Finite (Xi D d.lattice (m - 2)) := inferInstance
  apply le_of_eq
  rw [EndpointColour, card_colour_generic, natCard_finset, natCard_finset]
  unfold oldCount
  rw [pow_add, pow_add, pow_mul]
  ring

end B0199.Moment.Means
