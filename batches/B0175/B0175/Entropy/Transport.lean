module

public import B0175.Entropy.FiniteType

@[expose] public section

namespace B0175

open Filter

variable {G P V B : Type*} [Group G] [Group P] [AddCommGroup V] [AddCommGroup B]
  (L : Subgroup G) (e : P ≃* L) (b : B ≃+ V)

def transportMap : (L → B) →+ (P → V) where
  toFun y g := b (y (e g))
  map_zero' := by
    funext g
    simp
  map_add' y y' := by
    funext g
    simp

theorem transportMap_apply (y : L → B) (g : P) : transportMap L e b y g = b (y (e g)) := rfl

theorem transportMap_bijective : Function.Bijective (transportMap L e b) := by
  refine ⟨fun y y' h => funext fun x => ?_, fun f => ⟨fun x => b.symm (f (e.symm x)), ?_⟩⟩
  · have h1 := congr_fun h (e.symm x)
    simp only [transportMap_apply, MulEquiv.apply_symm_apply] at h1
    exact b.injective h1
  · funext g
    simp [transportMap_apply]

def transport (Y : AddSubgroup (P → V)) : AddSubgroup (L → B) :=
  Y.comap (transportMap L e b)

theorem mem_transport {Y : AddSubgroup (P → V)} {y : L → B} :
    y ∈ transport L e b Y ↔ transportMap L e b y ∈ Y := Iff.rfl

variable {L e b}

theorem shift_mem_transport {Y : AddSubgroup (P → V)}
    (hY : ∀ g₀ : P, ∀ f ∈ Y, (fun h => f (g₀ * h)) ∈ Y) (l₀ : L) {y : L → B}
    (hy : y ∈ transport L e b Y) : (fun l => y (l₀ * l)) ∈ transport L e b Y := by
  have h := hY (e.symm l₀) (transportMap L e b y) hy
  rw [mem_transport]
  convert h using 1
  funext g
  simp only [transportMap_apply, map_mul, MulEquiv.apply_symm_apply]

def periodicFunctions (Y : AddSubgroup (P → V)) (M : Subgroup P) : Set (P → V) :=
  {f | f ∈ Y ∧ ∀ n ∈ M, ∀ g, f (n * g) = f g}

theorem mem_periodicPoints_transport_iff {Y : AddSubgroup (P → V)} {N : Subgroup G}
    (y : L → B) : y ∈ periodicPoints L N (transport L e b Y : Set (L → B)) ↔
      transportMap L e b y ∈ periodicFunctions Y (N.comap (L.subtype.comp e.toMonoidHom)) := by
  constructor
  · rintro ⟨hy, hper⟩
    refine ⟨hy, fun n hn g => ?_⟩
    simp only [transportMap_apply, map_mul]
    exact congrArg b (hper (e n) hn (e g))
  · rintro ⟨hy, hper⟩
    refine ⟨hy, fun m hm l => ?_⟩
    have hm' : e.symm m ∈ N.comap (L.subtype.comp e.toMonoidHom) := by
      simpa using hm
    have h := hper _ hm' (e.symm l)
    simp only [transportMap_apply, map_mul, MulEquiv.apply_symm_apply] at h
    exact b.injective h

theorem natCard_periodicPoints_transport (Y : AddSubgroup (P → V)) (N : Subgroup G) :
    Nat.card (periodicPoints L N (transport L e b Y : Set (L → B))) =
      Nat.card (periodicFunctions Y (N.comap (L.subtype.comp e.toMonoidHom))) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ (transportMap_bijective L e b))
    fun y => ?_)
  exact mem_periodicPoints_transport_iff y

theorem index_subgroupOf_eq_index_comap (N : Subgroup G) :
    (N.subgroupOf L).index = (N.comap (L.subtype.comp e.toMonoidHom)).index := by
  have h : N.comap (L.subtype.comp e.toMonoidHom) = (N.subgroupOf L).comap e.toMonoidHom := by
    ext g
    simp [Subgroup.mem_subgroupOf]
  rw [h, Subgroup.index_comap_of_surjective _ e.surjective]

theorem image_restrict_transport_subset [DecidableEq P] {C Y : AddSubgroup (P → V)}
    (F : Finset L)
    (h : (fun f : P → V => fun w : (F.image e.symm) => f w) '' (C : Set (P → V)) ⊆
      (fun f : P → V => fun w : (F.image e.symm) => f w) '' (Y : Set (P → V))) :
    (fun y : L → B => fun x : F => y x) '' (transport L e b C : Set (L → B)) ⊆
      (fun y : L → B => fun x : F => y x) '' (transport L e b Y : Set (L → B)) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f', hf', hff⟩ := h ⟨transportMap L e b y, hy, rfl⟩
  obtain ⟨y', rfl⟩ := (transportMap_bijective L e b).2 f'
  refine ⟨y', hf', funext fun x => ?_⟩
  have h1 := congr_fun hff ⟨e.symm x, Finset.mem_image_of_mem _ x.2⟩
  simp only [transportMap_apply, MulEquiv.apply_symm_apply] at h1
  exact b.injective h1

theorem image_restrict_transport_eq [DecidableEq P] {C Y : AddSubgroup (P → V)} (F : Finset L)
    (h : (fun f : P → V => fun w : (F.image e.symm) => f w) '' (C : Set (P → V)) =
      (fun f : P → V => fun w : (F.image e.symm) => f w) '' (Y : Set (P → V))) :
    (fun y : L → B => fun x : F => y x) '' (transport L e b C : Set (L → B)) =
      (fun y : L → B => fun x : F => y x) '' (transport L e b Y : Set (L → B)) :=
  (image_restrict_transport_subset F h.le).antisymm (image_restrict_transport_subset F h.ge)

end B0175
