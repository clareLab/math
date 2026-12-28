module

public import B0175.Chains.Transversal
public import B0175.Entropy.Transport

@[expose] public section

namespace B0175

variable {G V : Type*} [Group G] [AddCommGroup V] {H : Subgroup G} {T : Set G}
  (hT : Subgroup.IsComplement (H : Set G) T)

noncomputable def recoding : (H → T → V) ≃+ (G → V) where
  toFun z g := z (cosetPart hT g) (transversalPart hT g)
  invFun y h t := y (h * t)
  left_inv z := by
    funext h t
    simp only [cosetPart_mul_of_mem, transversalPart_mul_of_mem]
  right_inv y := by
    funext g
    simp only [cosetPart_mul_transversalPart]
  map_add' _ _ := rfl

theorem recoding_apply (z : H → T → V) (g : G) :
    recoding hT z g = z (cosetPart hT g) (transversalPart hT g) := rfl

theorem recoding_symm_apply (y : G → V) (h : H) (t : T) :
    (recoding hT).symm y h t = y (h * t) := rfl

theorem recoding_mul_of_mem (z : H → T → V) (h : H) (t : T) :
    recoding hT z (h * t) = z h t := by
  rw [recoding_apply, cosetPart_mul_of_mem, transversalPart_mul_of_mem]

theorem recoding_mul (z : H → T → V) (g w : G) :
    recoding hT z (g * w) = z (cosetPart hT g * cosetPart hT (transversalPart hT g * w))
      (transversalPart hT (transversalPart hT g * w)) := by
  conv_lhs => rw [← cosetPart_mul_transversalPart hT g, mul_assoc]
  rw [recoding_apply, cosetPart_mul, transversalPart_mul]

theorem recoding_shift (z : H → T → V) (h₀ : H) :
    recoding hT (fun h => z (h₀ * h)) = fun g => recoding hT z (h₀ * g) := by
  funext g
  rw [recoding_apply, recoding_apply, cosetPart_mul, transversalPart_mul]

noncomputable def recodedSubgroup (Y : AddSubgroup (G → V)) : AddSubgroup (H → T → V) :=
  Y.comap (recoding hT).toAddMonoidHom

theorem mem_recodedSubgroup {Y : AddSubgroup (G → V)} {z : H → T → V} :
    z ∈ recodedSubgroup hT Y ↔ recoding hT z ∈ Y := Iff.rfl

theorem recodedSubgroup_mono {Y Y' : AddSubgroup (G → V)} (h : Y ≤ Y') :
    recodedSubgroup hT Y ≤ recodedSubgroup hT Y' :=
  fun _ hz => h hz

theorem shift_mem_recodedSubgroup {Y : AddSubgroup (G → V)}
    (hY : ∀ g₀ : G, ∀ f ∈ Y, (fun g => f (g₀ * g)) ∈ Y) (h₀ : H) {z : H → T → V}
    (hz : z ∈ recodedSubgroup hT Y) : (fun h => z (h₀ * h)) ∈ recodedSubgroup hT Y := by
  rw [mem_recodedSubgroup, recoding_shift]
  exact hY h₀ _ hz

theorem periodic_recoding_iff (z : H → T → V) (M : Subgroup H) :
    (∀ m ∈ M, ∀ h, z (m * h) = z h) ↔
      ∀ n ∈ M.map H.subtype, ∀ g, recoding hT z (n * g) = recoding hT z g := by
  constructor
  · rintro hz _ ⟨m, hm, rfl⟩ g
    show recoding hT z ((m : G) * g) = recoding hT z g
    rw [recoding_apply, recoding_apply, cosetPart_mul, transversalPart_mul, hz m hm]
  · intro hz m hm h
    funext t
    rw [← recoding_mul_of_mem hT z, ← recoding_mul_of_mem hT z, Subgroup.coe_mul, mul_assoc]
    exact hz _ ⟨m, hm, rfl⟩ _

theorem natCard_periodicFunctions_recodedSubgroup (Y : AddSubgroup (G → V)) (M : Subgroup H) :
    Nat.card (periodicFunctions (recodedSubgroup hT Y) M) =
      Nat.card (periodicFunctions Y (M.map H.subtype)) :=
  Nat.card_congr (Equiv.subtypeEquiv (recoding hT).toEquiv fun z =>
    and_congr Iff.rfl (periodic_recoding_iff hT z M))

theorem natCard_recodedSubgroup (Y : AddSubgroup (G → V)) :
    Nat.card (recodedSubgroup hT Y) = Nat.card Y :=
  Nat.card_congr (Equiv.subtypeEquiv (recoding hT).toEquiv fun _ => Iff.rfl)

variable (T) in
open Classical in
noncomputable def productWindow [Finite T] (F : Finset H) : Finset G :=
  (F ×ˢ (Set.toFinite T).toFinset).image fun p => (p.1 : G) * p.2

theorem mul_mem_productWindow [Finite T] {F : Finset H} {h : H} (hh : h ∈ F) (t : T) :
    (h : G) * t ∈ productWindow T F := by
  classical
  unfold productWindow
  have hp : ((h, (t : G)) : H × G) ∈ F ×ˢ (Set.toFinite T).toFinset :=
    Finset.mem_product.2 ⟨hh, (Set.Finite.mem_toFinset _).2 t.2⟩
  exact Finset.mem_image_of_mem (fun p : H × G => (p.1 : G) * p.2) hp

theorem image_restrict_recodedSubgroup_subset [Finite T] {C Y : AddSubgroup (G → V)}
    (F : Finset H)
    (h : (fun f : G → V => fun w : productWindow T F => f w) '' (C : Set (G → V)) ⊆
      (fun f : G → V => fun w : productWindow T F => f w) '' (Y : Set (G → V))) :
    (fun z : H → T → V => fun x : F => z x) '' (recodedSubgroup hT C : Set (H → T → V)) ⊆
      (fun z : H → T → V => fun x : F => z x) '' (recodedSubgroup hT Y : Set (H → T → V)) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨f, hf, hff⟩ := h ⟨recoding hT z, hz, rfl⟩
  refine ⟨(recoding hT).symm f, ?_, funext fun x => funext fun t => ?_⟩
  · show recoding hT ((recoding hT).symm f) ∈ Y
    rw [AddEquiv.apply_symm_apply]
    exact hf
  · have h1 := congr_fun hff ⟨((x : H) : G) * t, mul_mem_productWindow x.2 t⟩
    simp only at h1
    dsimp only
    rw [recoding_symm_apply, h1, recoding_mul_of_mem]

theorem image_restrict_recodedSubgroup_eq [Finite T] {C Y : AddSubgroup (G → V)}
    (F : Finset H)
    (h : (fun f : G → V => fun w : productWindow T F => f w) '' (C : Set (G → V)) =
      (fun f : G → V => fun w : productWindow T F => f w) '' (Y : Set (G → V))) :
    (fun z : H → T → V => fun x : F => z x) '' (recodedSubgroup hT C : Set (H → T → V)) =
      (fun z : H → T → V => fun x : F => z x) '' (recodedSubgroup hT Y : Set (H → T → V)) :=
  (image_restrict_recodedSubgroup_subset hT F h.le).antisymm
    (image_restrict_recodedSubgroup_subset hT F h.ge)

def windowSubgroup (W₀ : Finset G) (P₀ : AddSubgroup (W₀ → V)) : AddSubgroup (G → V) where
  carrier := {f | ∀ g, (fun w : W₀ => f (g * w)) ∈ P₀}
  add_mem' hf hf' g := add_mem (hf g) (hf' g)
  zero_mem' _ := zero_mem P₀
  neg_mem' hf g := neg_mem (hf g)

section Window

variable {Γ B : Type*} [Group Γ] [AddCommGroup B] (L : Subgroup Γ) (e : H ≃* L) (b : B ≃+ (T → V))
  (W₀ : Finset G) (P₀ : AddSubgroup (W₀ → V))

open Classical in
noncomputable def recodedWindow [Finite T] : Finset L :=
  ((Set.toFinite T).toFinset ×ˢ W₀).image fun p => e (cosetPart hT (p.1 * p.2))

theorem mem_recodedWindow [Finite T] (t : T) (w : W₀) :
    e (cosetPart hT (t * w)) ∈ recodedWindow hT L e W₀ := by
  classical
  unfold recodedWindow
  have hp : (((t : G), (w : G)) : G × G) ∈ (Set.toFinite T).toFinset ×ˢ W₀ :=
    Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 t.2, w.2⟩
  exact Finset.mem_image_of_mem (fun p : G × G => e (cosetPart hT (p.1 * p.2))) hp

def recodedPattern [Finite T] : AddSubgroup (recodedWindow hT L e W₀ → B) where
  carrier := {ψ | ∀ t : T, (fun w : W₀ => b (ψ ⟨e (cosetPart hT (t * w)),
    mem_recodedWindow hT L e W₀ t w⟩) (transversalPart hT (t * w))) ∈ P₀}
  add_mem' {ψ ψ'} h h' t := by
    convert add_mem (h t) (h' t) using 1
    funext w
    simp
  zero_mem' t := by
    convert zero_mem P₀ using 1
    funext w
    simp
  neg_mem' {ψ} h t := by
    convert neg_mem (h t) using 1
    funext w
    simp

theorem finiteTypeSubshift_recodedPattern [Finite T] :
    finiteTypeSubshift L (recodedWindow hT L e W₀) (recodedPattern hT L e b W₀ P₀) =
      (transport L e b (recodedSubgroup hT (windowSubgroup W₀ P₀)) : Set (L → B)) := by
  ext y
  rw [SetLike.mem_coe, mem_transport, mem_recodedSubgroup]
  constructor
  · intro hy g
    have h1 := hy (e (cosetPart hT g)) (transversalPart hT g)
    convert h1 using 1
    funext w
    dsimp only
    rw [recoding_mul, transportMap_apply, map_mul]
  · intro hy l t
    have h1 := hy ((e.symm l : G) * t)
    convert h1 using 1
    funext w
    dsimp only
    rw [recoding_mul, cosetPart_mul_of_mem, transversalPart_mul_of_mem, transportMap_apply,
      map_mul, MulEquiv.apply_symm_apply]

theorem natCard_periodicPoints_recodedPattern [Finite T] (N : Subgroup Γ) :
    Nat.card (periodicPoints L N
      (finiteTypeSubshift L (recodedWindow hT L e W₀) (recodedPattern hT L e b W₀ P₀))) =
      Nat.card (periodicFunctions (windowSubgroup W₀ P₀)
        ((N.comap (L.subtype.comp e.toMonoidHom)).map H.subtype)) := by
  rw [finiteTypeSubshift_recodedPattern, natCard_periodicPoints_transport,
    natCard_periodicFunctions_recodedSubgroup]

end Window

end B0175
