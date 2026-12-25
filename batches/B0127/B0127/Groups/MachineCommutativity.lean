module

public import B0127.Groups.BaumslagRemeslennikov
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace B0127.Groups

open BaumslagRemeslennikov

section CommutingHom

variable {M : Type*} [Group M] {ι : Type*}

theorem ofAdd_split [DecidableEq ι] (α : ι → ℤ) (c : ι) :
    Multiplicative.ofAdd α = Multiplicative.ofAdd (Function.update α c 0) *
      Multiplicative.ofAdd (Pi.single c (α c) : ι → ℤ) := by
  rw [← ofAdd_add]
  congr 1
  funext d
  by_cases h : d = c
  · subst h
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

variable [Fintype ι]

def commutingHom (f : ι → M) (hf : ∀ c d, Commute (f c) (f d)) :
    Multiplicative (ι → ℤ) →* M where
  toFun α := Finset.univ.noncommProd (fun c => f c ^ Multiplicative.toAdd α c)
    fun c _ d _ _ => (hf c d).zpow_zpow _ _
  map_one' := by
    refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun c _ => ?_).trans (one_pow _)
    simp
  map_mul' α β := by
    refine Eq.trans ?_ (Finset.noncommProd_mul_distrib (s := Finset.univ)
      (fun c => f c ^ Multiplicative.toAdd α c) (fun c => f c ^ Multiplicative.toAdd β c)
      (fun c _ d _ _ => (hf c d).zpow_zpow _ _) (fun c _ d _ _ => (hf c d).zpow_zpow _ _)
      (fun c _ d _ _ => (hf c d).zpow_zpow _ _))
    exact Finset.noncommProd_congr rfl (fun c _ => by simp [zpow_add]) _

variable {f : ι → M} {hf : ∀ c d, Commute (f c) (f d)}

theorem commutingHom_apply (α : Multiplicative (ι → ℤ)) :
    commutingHom f hf α = Finset.univ.noncommProd (fun c => f c ^ Multiplicative.toAdd α c)
      (fun c _ d _ _ => (hf c d).zpow_zpow _ _) := rfl

theorem commute_commutingHom {y : M} {α : Multiplicative (ι → ℤ)}
    (h : ∀ c, Multiplicative.toAdd α c ≠ 0 → Commute y (f c)) :
    Commute y (commutingHom f hf α) := by
  rw [commutingHom_apply]
  refine Finset.noncommProd_commute _ _ _ _ fun c _ => ?_
  by_cases hc : Multiplicative.toAdd α c = 0
  · rw [hc, zpow_zero]
    exact Commute.one_right y
  · exact (h c hc).zpow_right _

theorem commutingHom_mem {K : Subgroup M} {α : Multiplicative (ι → ℤ)}
    (h : ∀ c, Multiplicative.toAdd α c ≠ 0 → f c ∈ K) : commutingHom f hf α ∈ K := by
  rw [commutingHom_apply]
  refine Subgroup.noncommProd_mem _ _ fun c _ => ?_
  by_cases hc : Multiplicative.toAdd α c = 0
  · rw [hc, zpow_zero]
    exact Subgroup.one_mem _
  · exact Subgroup.zpow_mem _ (h c hc) _

variable [DecidableEq ι]

theorem commutingHom_single (c : ι) (n : ℤ) :
    commutingHom f hf (Multiplicative.ofAdd (Pi.single c n : ι → ℤ)) = f c ^ n := by
  rw [commutingHom_apply]
  refine (Finset.noncommProd_erase_mul _ (Finset.mem_univ c) _ _).symm.trans ?_
  refine (congrArg (· * _) (Finset.noncommProd_eq_pow_card _ _ _ 1 fun d hd => ?_)).trans ?_
  · simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hd)]
  · simp

theorem commutingHom_unitVector (c : ι) : commutingHom f hf (unitVector c) = f c := by
  rw [unitVector, commutingHom_single, zpow_one]

end CommutingHom

section Automorphisms

variable {G : Type*} [Group G]

theorem apply_comm {φ ψ : MulAut G} (h : Commute φ ψ) (y : G) : φ (ψ y) = ψ (φ y) := by
  rw [← MulAut.mul_apply, h.eq, MulAut.mul_apply]

theorem pow_apply_eq {φ ψ : MulAut G} (h : Commute φ ψ) {x : G} (hx : φ x = ψ x) :
    ∀ k : ℕ, (φ ^ k) x = (ψ ^ k) x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    calc (φ ^ (k + 1)) x = (φ ^ k) (φ x) := by rw [pow_succ, MulAut.mul_apply]
      _ = (φ ^ k) (ψ x) := by rw [hx]
      _ = ψ ((φ ^ k) x) := apply_comm (h.pow_left k) x
      _ = ψ ((ψ ^ k) x) := by rw [ih]
      _ = (ψ ^ (k + 1)) x := by rw [pow_succ', MulAut.mul_apply]

theorem inv_apply_eq {φ ψ : MulAut G} (h : Commute φ ψ) {x : G} (hx : φ x = ψ x) :
    (φ⁻¹) x = (ψ⁻¹) x := by
  calc (φ⁻¹) x = (φ⁻¹) ((ψ⁻¹) (ψ x)) := by rw [MulAut.inv_apply_self]
    _ = (φ⁻¹) ((ψ⁻¹) (φ x)) := by rw [hx]
    _ = (ψ⁻¹) ((φ⁻¹) (φ x)) := apply_comm h.inv_inv _
    _ = (ψ⁻¹) x := by rw [MulAut.inv_apply_self]

theorem zpow_apply_eq {φ ψ : MulAut G} (h : Commute φ ψ) {x : G} (hx : φ x = ψ x) (n : ℤ) :
    (φ ^ n) x = (ψ ^ n) x := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast]
    exact pow_apply_eq h hx k
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_apply_eq (h.pow_pow k k) (pow_apply_eq h hx k)

theorem mem_normalizer_of_maps {N : Subgroup G} {g : G}
    (h₁ : ∀ n ∈ N, g * n * g⁻¹ ∈ N) (h₂ : ∀ n ∈ N, g⁻¹ * n * g ∈ N) :
    g ∈ Subgroup.normalizer (N : Set G) :=
  Subgroup.mem_normalizer_iff.mpr fun n => ⟨h₁ n, fun hn => by
    simpa [mul_assoc] using h₂ _ hn⟩

theorem conj_mem_of_closure {Y : Set G} (φ : MulAut G)
    (h : ∀ y ∈ Y, φ y ∈ Subgroup.closure Y) :
    ∀ z ∈ Subgroup.closure Y, φ z ∈ Subgroup.closure Y := by
  have hle : Subgroup.closure Y ≤ (Subgroup.closure Y).comap φ.toMonoidHom :=
    (Subgroup.closure_le _).mpr fun y hy => h y hy
  exact fun z hz => hle hz

def autStabilizer (y : G) : Subgroup (MulAut G) where
  carrier := {φ | φ y = y}
  mul_mem' {φ ψ} hφ hψ := by
    change φ y = y at hφ
    change ψ y = y at hψ
    change φ (ψ y) = y
    rw [hψ, hφ]
  one_mem' := rfl
  inv_mem' {φ} hφ := by
    change φ y = y at hφ
    change (φ⁻¹) y = y
    calc (φ⁻¹) y = (φ⁻¹) (φ y) := by rw [hφ]
      _ = y := MulAut.inv_apply_self G φ y

theorem commute_conj_of_generators {Y Z : Set G}
    (h : ∀ y ∈ Y, ∀ z ∈ Z, Commute (MulAut.conj y) (MulAut.conj z)) :
    ∀ y ∈ Subgroup.closure Y, ∀ z ∈ Subgroup.closure Z,
      Commute (MulAut.conj y) (MulAut.conj z) := by
  intro y hy z hz
  have h₁ : ∀ z ∈ Z, Subgroup.closure Y ≤
      (Subgroup.centralizer {MulAut.conj z}).comap MulAut.conj := fun z hz =>
    (Subgroup.closure_le _).mpr fun y hy => Subgroup.mem_comap.mpr
      (Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [Set.mem_singleton_iff.mp hw]
        exact (h y hy z hz).symm.eq)
  have h₂ : Subgroup.closure Z ≤
      (Subgroup.centralizer {MulAut.conj y}).comap MulAut.conj :=
    (Subgroup.closure_le _).mpr fun z hz' => Subgroup.mem_comap.mpr
      (Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [Set.mem_singleton_iff.mp hw]
        exact (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp (h₁ z hz' hy)) _
          rfl).symm)
  exact Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp (h₂ hz)) _ rfl

end Automorphisms

structure MachineElements (K : ℕ) (G : Type*) where
  x : ℕ → Finset (Option (Fin K)) → G
  A : Option (Fin K) → G
  a : Fin K → G
  a' : Fin K → G
  b : Fin K → G
  b' : Fin K → G

namespace MachineElements

variable {K : ℕ} {G : Type*} [Group G] (E : MachineElements K G)

def gen : Fin K ⊕ Fin K → G := Sum.elim E.a E.b

def gen' : Fin K ⊕ Fin K → G := Sum.elim E.a' E.b'

def coordClass : Fin K ⊕ Fin K → Option (Fin K) := Sum.elim some fun _ => none

structure CommutationRelations : Prop where
  gen_gen : ∀ c d, Commute (MulAut.conj (E.gen c)) (MulAut.conj (E.gen d))
  gen_gen' : ∀ c d, Commute (MulAut.conj (E.gen c)) (MulAut.conj (E.gen' d))
  gen'_gen' : ∀ c d, Commute (MulAut.conj (E.gen' c)) (MulAut.conj (E.gen' d))
  A_A : ∀ μ ν, Commute (E.A μ) (E.A ν)
  A_mul_self : ∀ μ, E.A μ * E.A μ = 1
  A_gen : ∀ μ c, coordClass c ≠ μ → Commute (E.A μ) (E.gen c)
  A_gen' : ∀ μ c, coordClass c ≠ μ → Commute (E.A μ) (E.gen' c)
  A_x : ∀ q u μ, μ ∉ u → MulAut.conj (E.A μ) (E.x q u) = E.x q u * E.x q (insert μ u)
  A_x_fixed : ∀ q u μ, μ ∈ u → MulAut.conj (E.A μ) (E.x q u) = E.x q u
  unfixed : ∀ q u c, coordClass c ∉ u →
    MulAut.conj (E.gen' c) (E.x q u) = E.x q u * MulAut.conj (E.gen c) (E.x q u)
  fixed : ∀ q u c, coordClass c ∈ u →
    MulAut.conj (E.gen c) (E.x q u) = E.x q u ∧ MulAut.conj (E.gen' c) (E.x q u) = E.x q u
  transfer : ∀ q u (i : Fin K), none ∉ u → some i ∉ u →
    MulAut.conj (E.a i) (E.x q u) = MulAut.conj (E.b i) (E.x q u) ∧
      MulAut.conj (E.a' i) (E.x q u) = MulAut.conj (E.b' i) (E.x q u)
  br : ∀ α : Fin K ⊕ Fin K → ℤ, (∀ c, |α c| ≤ 1) → ∀ q u q' u',
    Commute (commutingHom (fun c => MulAut.conj (E.gen c)) gen_gen (Multiplicative.ofAdd α)
      (E.x q u)) (E.x q' u')

def H : Subgroup G := Subgroup.closure (Set.range E.gen ∪ Set.range E.gen' ∪ Set.range E.A)

def H₀ : Subgroup G :=
  Subgroup.closure (Set.range E.b ∪ Set.range E.b' ∪ {E.A none})

def Hplus : Subgroup G :=
  Subgroup.closure (Set.range E.a ∪ Set.range E.a' ∪ Set.range fun i => E.A (some i))

def normalPart : Set G := {y | ∃ z ∈ E.H, ∃ q, y = MulAut.conj z (E.x q ∅)}

theorem A_mem_H (μ : Option (Fin K)) : E.A μ ∈ E.H :=
  Subgroup.subset_closure (Or.inr ⟨μ, rfl⟩)

namespace CommutationRelations

variable {E} (hE : E.CommutationRelations)

abbrev S : Multiplicative (Fin K ⊕ Fin K → ℤ) →* MulAut G :=
  commutingHom (fun c => MulAut.conj (E.gen c)) hE.gen_gen

abbrev T : Multiplicative (Fin K ⊕ Fin K → ℤ) →* MulAut G :=
  commutingHom (fun c => MulAut.conj (E.gen' c)) hE.gen'_gen'

theorem S_unitVector (c : Fin K ⊕ Fin K) : hE.S (unitVector c) = MulAut.conj (E.gen c) :=
  commutingHom_unitVector c

theorem T_unitVector (c : Fin K ⊕ Fin K) : hE.T (unitVector c) = MulAut.conj (E.gen' c) :=
  commutingHom_unitVector c

theorem S_single (c : Fin K ⊕ Fin K) (n : ℤ) :
    hE.S (Multiplicative.ofAdd (Pi.single c n : Fin K ⊕ Fin K → ℤ)) =
      MulAut.conj (E.gen c) ^ n :=
  commutingHom_single c n

theorem T_single (c : Fin K ⊕ Fin K) (n : ℤ) :
    hE.T (Multiplicative.ofAdd (Pi.single c n : Fin K ⊕ Fin K → ℤ)) =
      MulAut.conj (E.gen' c) ^ n :=
  commutingHom_single c n

theorem S_T (g h : Multiplicative (Fin K ⊕ Fin K → ℤ)) : Commute (hE.S g) (hE.T h) := by
  refine commute_commutingHom fun d _ => ?_
  exact (commute_commutingHom fun c _ => (hE.gen_gen' c d).symm).symm

theorem S_S (g h : Multiplicative (Fin K ⊕ Fin K → ℤ)) : Commute (hE.S g) (hE.S h) :=
  commute_commutingHom fun d _ => (commute_commutingHom fun c _ => hE.gen_gen d c).symm

theorem T_T (g h : Multiplicative (Fin K ⊕ Fin K → ℤ)) : Commute (hE.T g) (hE.T h) :=
  commute_commutingHom fun d _ => (commute_commutingHom fun c _ => hE.gen'_gen' d c).symm

def X : Set G := Set.range fun p : ℕ × Finset (Option (Fin K)) => E.x p.1 p.2

theorem fixing (y : G) (hy : y ∈ X (E := E)) (c : Fin K ⊕ Fin K) :
    hE.T (unitVector c) y = y * hE.S (unitVector c) y ∨
      (hE.S (unitVector c) y = y ∧ hE.T (unitVector c) y = y) := by
  obtain ⟨⟨q, u⟩, rfl⟩ := hy
  rw [S_unitVector, T_unitVector]
  by_cases hc : coordClass c ∈ u
  · exact Or.inr (hE.fixed q u c hc)
  · exact Or.inl (hE.unfixed q u c hc)

theorem commute_orbit {q u q' u'} (g g' h h' : Multiplicative (Fin K ⊕ Fin K → ℤ)) :
    Commute (hE.T h (hE.S g (E.x q u))) (hE.T h' (hE.S g' (E.x q' u'))) :=
  commute_apply hE.S_T hE.fixing (fun α hα y hy z hz => by
    obtain ⟨⟨q₁, u₁⟩, rfl⟩ := hy
    obtain ⟨⟨q₂, u₂⟩, rfl⟩ := hz
    exact hE.br α hα q₁ u₁ q₂ u₂) ⟨(q, u), rfl⟩ ⟨(q', u'), rfl⟩ g g' h h'

def orbit (p : Finset (Option (Fin K)) → Prop) : Set G :=
  {z | ∃ g h q u, p u ∧ z = hE.T h (hE.S g (E.x q u))}

theorem commute_closure_orbit (p : Finset (Option (Fin K)) → Prop) :
    ∀ y ∈ Subgroup.closure (hE.orbit p), ∀ z ∈ Subgroup.closure (hE.orbit p), Commute y z := by
  refine commute_of_closure ?_
  rintro _ ⟨g, h, q, u, -, rfl⟩ _ ⟨g', h', q', u', -, rfl⟩
  exact hE.commute_orbit g g' h h'

theorem T_S_mem_orbit {p : Finset (Option (Fin K)) → Prop} {y : G} (hy : y ∈ hE.orbit p)
    (g h : Multiplicative (Fin K ⊕ Fin K → ℤ)) :
    hE.T h (hE.S g y) ∈ hE.orbit p := by
  obtain ⟨g₁, h₁, q, u, hu, rfl⟩ := hy
  refine ⟨g * g₁, h * h₁, q, u, hu, ?_⟩
  rw [apply_comm (hE.S_T g h₁), map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]

def move (i : Fin K) (α : Fin K ⊕ Fin K → ℤ) : Fin K ⊕ Fin K → ℤ :=
  Function.update (Function.update α (Sum.inl i) 0) (Sum.inr i) (α (Sum.inr i) + α (Sum.inl i))

theorem ofAdd_move (i : Fin K) (α : Fin K ⊕ Fin K → ℤ) :
    Multiplicative.ofAdd (move i α) = Multiplicative.ofAdd (Function.update α (Sum.inl i) 0) *
      Multiplicative.ofAdd (Pi.single (Sum.inr i) (α (Sum.inl i)) : Fin K ⊕ Fin K → ℤ) := by
  rw [← ofAdd_add]
  congr 1
  funext d
  rcases d with d | d
  · by_cases h : d = i
    · subst h
      simp [move]
    · have h' : (Sum.inl d : Fin K ⊕ Fin K) ≠ Sum.inl i := fun e => h (Sum.inl_injective e)
      simp [move, Function.update_of_ne h']
  · by_cases h : d = i
    · subst h
      simp [move]
    · have h' : (Sum.inr d : Fin K ⊕ Fin K) ≠ Sum.inr i := fun e => h (Sum.inr_injective e)
      simp [move, Function.update_of_ne h', Pi.single_eq_of_ne h']

theorem T_S_mul (g₁ g₂ h₁ h₂ : Multiplicative (Fin K ⊕ Fin K → ℤ)) (y : G) :
    hE.T (h₁ * h₂) (hE.S (g₁ * g₂) y) = hE.T h₁ (hE.S g₁ (hE.T h₂ (hE.S g₂ y))) := by
  rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, apply_comm (hE.S_T g₁ h₂)]

theorem mem_closure_orbit {p : Finset (Option (Fin K)) → Prop} {q u} (hu : p u)
    (g h : Multiplicative (Fin K ⊕ Fin K → ℤ)) :
    hE.T h (hE.S g (E.x q u)) ∈ Subgroup.closure (hE.orbit p) :=
  Subgroup.subset_closure ⟨g, h, q, u, hu, rfl⟩

include hE in
theorem core_move {q u} {i : Fin K} (hn : none ∉ u) (hi : some i ∉ u) (m n : ℤ) :
    (MulAut.conj (E.a' i) ^ n) ((MulAut.conj (E.a i) ^ m) (E.x q u)) =
      (MulAut.conj (E.b' i) ^ n) ((MulAut.conj (E.b i) ^ m) (E.x q u)) := by
  obtain ⟨ha, ha'⟩ := hE.transfer q u i hn hi
  have c₁ : Commute (MulAut.conj (E.a i)) (MulAut.conj (E.b i)) :=
    hE.gen_gen (Sum.inl i) (Sum.inr i)
  have c₂ : Commute (MulAut.conj (E.a' i)) (MulAut.conj (E.b' i)) :=
    hE.gen'_gen' (Sum.inl i) (Sum.inr i)
  have c₃ : Commute (MulAut.conj (E.a' i)) (MulAut.conj (E.b i)) :=
    (hE.gen_gen' (Sum.inr i) (Sum.inl i)).symm
  have c₄ : Commute (MulAut.conj (E.b i)) (MulAut.conj (E.b' i)) :=
    hE.gen_gen' (Sum.inr i) (Sum.inr i)
  rw [zpow_apply_eq c₁ ha m, ← MulAut.mul_apply, (c₃.zpow_zpow n m).eq, MulAut.mul_apply,
    zpow_apply_eq c₂ ha' n, ← MulAut.mul_apply, (c₄.zpow_zpow m n).eq, MulAut.mul_apply]

theorem T_S_move {q u} {i : Fin K} (hn : none ∉ u) (hi : some i ∉ u) (g h : Fin K ⊕ Fin K → ℤ) :
    hE.T (Multiplicative.ofAdd h) (hE.S (Multiplicative.ofAdd g) (E.x q u)) =
      hE.T (Multiplicative.ofAdd (move i h))
        (hE.S (Multiplicative.ofAdd (move i g)) (E.x q u)) := by
  rw [ofAdd_split g (Sum.inl i), ofAdd_split h (Sum.inl i), ofAdd_move, ofAdd_move, T_S_mul,
    T_S_mul, S_single, S_single, T_single, T_single]
  congr 2
  exact hE.core_move hn hi _ _

def moveSet (D : Finset (Fin K)) (α : Fin K ⊕ Fin K → ℤ) : Fin K ⊕ Fin K → ℤ
  | Sum.inl i => if i ∈ D then 0 else α (Sum.inl i)
  | Sum.inr i => if i ∈ D then α (Sum.inr i) + α (Sum.inl i) else α (Sum.inr i)

theorem moveSet_insert {D : Finset (Fin K)} {i : Fin K} (hi : i ∉ D) (α : Fin K ⊕ Fin K → ℤ) :
    moveSet (insert i D) α = move i (moveSet D α) := by
  funext c
  rcases c with j | j
  · by_cases h : j = i
    · subst h
      simp [moveSet, move, hi]
    · simp [moveSet, move, h]
  · by_cases h : j = i
    · subst h
      simp [moveSet, move, hi]
    · simp [moveSet, move, h]

theorem T_S_moveSet {q u} (hn : none ∉ u) (D : Finset (Fin K)) (hD : ∀ i ∈ D, some i ∉ u)
    (g h : Fin K ⊕ Fin K → ℤ) :
    hE.T (Multiplicative.ofAdd h) (hE.S (Multiplicative.ofAdd g) (E.x q u)) =
      hE.T (Multiplicative.ofAdd (moveSet D h))
        (hE.S (Multiplicative.ofAdd (moveSet D g)) (E.x q u)) := by
  induction D using Finset.induction_on with
  | empty =>
    have hm : ∀ α : Fin K ⊕ Fin K → ℤ, moveSet ∅ α = α := fun α => by
      funext c
      rcases c with j | j <;> simp [moveSet]
    rw [hm, hm]
  | insert i D hiD ih =>
    rw [ih fun j hj => hD j (Finset.mem_insert_of_mem hj), moveSet_insert hiD,
      moveSet_insert hiD]
    exact hE.T_S_move hn (hD i (Finset.mem_insert_self i D)) _ _

theorem commute_A_S {μ : Option (Fin K)} {g : Multiplicative (Fin K ⊕ Fin K → ℤ)}
    (hg : ∀ c, Multiplicative.toAdd g c ≠ 0 → coordClass c ≠ μ) :
    Commute (MulAut.conj (E.A μ)) (hE.S g) :=
  commute_commutingHom fun c hc => (hE.A_gen μ c (hg c hc)).map MulAut.conj

theorem commute_A_T {μ : Option (Fin K)} {h : Multiplicative (Fin K ⊕ Fin K → ℤ)}
    (hh : ∀ c, Multiplicative.toAdd h c ≠ 0 → coordClass c ≠ μ) :
    Commute (MulAut.conj (E.A μ)) (hE.T h) :=
  commute_commutingHom fun c hc => (hE.A_gen' μ c (hh c hc)).map MulAut.conj

theorem conj_A_T_S {μ : Option (Fin K)} {g h : Multiplicative (Fin K ⊕ Fin K → ℤ)}
    (hg : ∀ c, Multiplicative.toAdd g c ≠ 0 → coordClass c ≠ μ)
    (hh : ∀ c, Multiplicative.toAdd h c ≠ 0 → coordClass c ≠ μ) (y : G) :
    MulAut.conj (E.A μ) (hE.T h (hE.S g y)) = hE.T h (hE.S g (MulAut.conj (E.A μ) y)) := by
  rw [apply_comm (hE.commute_A_T hh), apply_comm (hE.commute_A_S hg)]

theorem S_apply_eq_self {g : Multiplicative (Fin K ⊕ Fin K → ℤ)} {y : G}
    (hg : ∀ c, Multiplicative.toAdd g c ≠ 0 → MulAut.conj (E.gen c) y = y) : hE.S g y = y :=
  commutingHom_mem (K := autStabilizer y) hg

theorem T_apply_eq_self {h : Multiplicative (Fin K ⊕ Fin K → ℤ)} {y : G}
    (hh : ∀ c, Multiplicative.toAdd h c ≠ 0 → MulAut.conj (E.gen' c) y = y) : hE.T h y = y :=
  commutingHom_mem (K := autStabilizer y) hh

theorem S_mem_orbit {p : Finset (Option (Fin K)) → Prop} (g : Multiplicative (Fin K ⊕ Fin K → ℤ)) :
    ∀ y ∈ Subgroup.closure (hE.orbit p), hE.S g y ∈ Subgroup.closure (hE.orbit p) :=
  conj_mem_of_closure (hE.S g) fun y hy => Subgroup.subset_closure (by
    simpa using hE.T_S_mem_orbit hy g 1)

theorem T_mem_orbit {p : Finset (Option (Fin K)) → Prop} (h : Multiplicative (Fin K ⊕ Fin K → ℤ)) :
    ∀ y ∈ Subgroup.closure (hE.orbit p), hE.T h y ∈ Subgroup.closure (hE.orbit p) :=
  conj_mem_of_closure (hE.T h) fun y hy => Subgroup.subset_closure (by
    simpa using hE.T_S_mem_orbit hy 1 h)

theorem mem_normalizer_of_conj_eq {p : Finset (Option (Fin K)) → Prop} {z : G}
    {φ : MulAut G} (hφ : MulAut.conj z = φ)
    (h₁ : ∀ y ∈ Subgroup.closure (hE.orbit p), φ y ∈ Subgroup.closure (hE.orbit p))
    (h₂ : ∀ y ∈ Subgroup.closure (hE.orbit p), φ⁻¹ y ∈ Subgroup.closure (hE.orbit p)) :
    z ∈ Subgroup.normalizer (Subgroup.closure (hE.orbit p) : Set G) := by
  refine mem_normalizer_of_maps (fun y hy => ?_) (fun y hy => ?_)
  · rw [← MulAut.conj_apply, hφ]
    exact h₁ y hy
  · have e : z⁻¹ * y * z = MulAut.conj z⁻¹ y := by rw [MulAut.conj_apply, inv_inv]
    rw [e, map_inv, hφ]
    exact h₂ y hy

theorem S_mem_normalizer {p : Finset (Option (Fin K)) → Prop} (c : Fin K ⊕ Fin K) :
    E.gen c ∈ Subgroup.normalizer (Subgroup.closure (hE.orbit p) : Set G) :=
  hE.mem_normalizer_of_conj_eq (hE.S_unitVector c).symm (hE.S_mem_orbit _)
    (by rw [← map_inv]; exact hE.S_mem_orbit _)

theorem T_mem_normalizer {p : Finset (Option (Fin K)) → Prop} (c : Fin K ⊕ Fin K) :
    E.gen' c ∈ Subgroup.normalizer (Subgroup.closure (hE.orbit p) : Set G) :=
  hE.mem_normalizer_of_conj_eq (hE.T_unitVector c).symm (hE.T_mem_orbit _)
    (by rw [← map_inv]; exact hE.T_mem_orbit _)

include hE in
theorem A_inv (μ : Option (Fin K)) : (MulAut.conj (E.A μ))⁻¹ = MulAut.conj (E.A μ) := by
  rw [← map_inv, inv_eq_of_mul_eq_one_right (hE.A_mul_self μ)]

theorem A_mem_normalizer {p : Finset (Option (Fin K)) → Prop} (μ : Option (Fin K))
    (h : ∀ y ∈ hE.orbit p, MulAut.conj (E.A μ) y ∈ Subgroup.closure (hE.orbit p)) :
    E.A μ ∈ Subgroup.normalizer (Subgroup.closure (hE.orbit p) : Set G) :=
  hE.mem_normalizer_of_conj_eq rfl (conj_mem_of_closure _ h)
    (by rw [hE.A_inv]; exact conj_mem_of_closure _ h)

theorem eq_zero_of_update {α : Fin K ⊕ Fin K → ℤ} {c d : Fin K ⊕ Fin K}
    (h : Multiplicative.toAdd (Multiplicative.ofAdd (Function.update α c 0)) d ≠ 0) : d ≠ c := by
  rintro rfl
  simp at h

theorem eq_of_single {c d : Fin K ⊕ Fin K} {n : ℤ}
    (h : Multiplicative.toAdd (Multiplicative.ofAdd (Pi.single c n : Fin K ⊕ Fin K → ℤ)) d ≠ 0) :
    d = c := by
  by_contra hd
  simp [Pi.single_eq_of_ne hd] at h

def IsUnmarked : Finset (Option (Fin K)) → Prop := fun u => none ∉ u

theorem A_some_maps (i : Fin K) :
    ∀ y ∈ hE.orbit IsUnmarked, MulAut.conj (E.A (some i)) y ∈
      Subgroup.closure (hE.orbit IsUnmarked) := by
  rintro _ ⟨g, h, q, u, hu, rfl⟩
  have hn : none ∉ u := hu
  set g₀ := Multiplicative.toAdd g
  set h₀ := Multiplicative.toAdd h
  have hgr : ∀ c, Multiplicative.toAdd (Multiplicative.ofAdd (Function.update g₀ (Sum.inl i) 0)) c ≠
      0 → coordClass c ≠ some i := fun c hc e => by
    have := eq_zero_of_update hc
    rcases c with j | j
    · exact this (by simp only [coordClass, Sum.elim_inl, Option.some.injEq] at e; rw [e])
    · simp [coordClass] at e
  have hhr : ∀ c, Multiplicative.toAdd (Multiplicative.ofAdd (Function.update h₀ (Sum.inl i) 0)) c ≠
      0 → coordClass c ≠ some i := fun c hc e => by
    have := eq_zero_of_update hc
    rcases c with j | j
    · exact this (by simp only [coordClass, Sum.elim_inl, Option.some.injEq] at e; rw [e])
    · simp [coordClass] at e
  have eg : g = Multiplicative.ofAdd g₀ := rfl
  have eh : h = Multiplicative.ofAdd h₀ := rfl
  by_cases hi : some i ∈ u
  · rw [eg, eh, ofAdd_split g₀ (Sum.inl i), ofAdd_split h₀ (Sum.inl i), T_S_mul,
      hE.conj_A_T_S hgr hhr]
    obtain ⟨hs, ht⟩ := hE.fixed q u (Sum.inl i) hi
    have hcore : hE.T (Multiplicative.ofAdd (Pi.single (Sum.inl i) (h₀ (Sum.inl i))))
        (hE.S (Multiplicative.ofAdd (Pi.single (Sum.inl i) (g₀ (Sum.inl i)))) (E.x q u)) =
        E.x q u := by
      rw [hE.S_apply_eq_self fun c hc => by rw [eq_of_single hc]; exact hs,
        hE.T_apply_eq_self fun c hc => by rw [eq_of_single hc]; exact ht]
    rw [hcore, hE.A_x_fixed q u _ hi]
    exact hE.mem_closure_orbit hn _ _
  · rw [eg, eh, hE.T_S_move hn hi, ofAdd_move, ofAdd_move, T_S_mul, hE.conj_A_T_S hgr hhr,
      hE.conj_A_T_S (fun c hc => by rw [eq_of_single hc]; simp [coordClass])
        (fun c hc => by rw [eq_of_single hc]; simp [coordClass]),
      hE.A_x q u _ hi, map_mul, map_mul, map_mul, map_mul]
    refine Subgroup.mul_mem _ ?_ ?_
    · rw [← T_S_mul]
      exact hE.mem_closure_orbit hn _ _
    · rw [← T_S_mul]
      exact hE.mem_closure_orbit (p := IsUnmarked) (by simpa [IsUnmarked] using hn) _ _

theorem Hplus_le :
    E.Hplus ≤ Subgroup.normalizer (Subgroup.closure (hE.orbit IsUnmarked) : Set G) := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro z ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hE.S_mem_normalizer (Sum.inl i)
  · exact hE.T_mem_normalizer (Sum.inl i)
  · exact hE.A_mem_normalizer _ (hE.A_some_maps i)

def IsMarkedOnly : Finset (Option (Fin K)) → Prop := fun u => ∀ μ ∈ u, μ = none

def toAPart (α : Fin K ⊕ Fin K → ℤ) : Fin K ⊕ Fin K → ℤ
  | Sum.inl i => α (Sum.inl i) + α (Sum.inr i)
  | Sum.inr _ => 0

def aPart (α : Fin K ⊕ Fin K → ℤ) : Fin K ⊕ Fin K → ℤ
  | Sum.inl i => α (Sum.inl i)
  | Sum.inr _ => 0

def bPart (α : Fin K ⊕ Fin K → ℤ) : Fin K ⊕ Fin K → ℤ
  | Sum.inl _ => 0
  | Sum.inr i => α (Sum.inr i)

theorem ofAdd_aPart_bPart (α : Fin K ⊕ Fin K → ℤ) :
    Multiplicative.ofAdd α = Multiplicative.ofAdd (aPart α) *
      Multiplicative.ofAdd (bPart α) := by
  rw [← ofAdd_add]
  congr 1
  funext c
  rcases c with j | j <;> simp [aPart, bPart]

theorem moveSet_toAPart (α : Fin K ⊕ Fin K → ℤ) :
    moveSet Finset.univ (toAPart α) = moveSet Finset.univ α := by
  funext c
  rcases c with j | j <;> simp [moveSet, toAPart, add_comm]

theorem A_none_maps :
    ∀ y ∈ hE.orbit IsMarkedOnly,
      MulAut.conj (E.A none) y ∈ Subgroup.closure (hE.orbit IsMarkedOnly) := by
  rintro _ ⟨g, h, q, u, hu, rfl⟩
  set g₀ := Multiplicative.toAdd g
  set h₀ := Multiplicative.toAdd h
  have eg : g = Multiplicative.ofAdd g₀ := rfl
  have eh : h = Multiplicative.ofAdd h₀ := rfl
  have haPart : ∀ α : Fin K ⊕ Fin K → ℤ, ∀ c,
      Multiplicative.toAdd (Multiplicative.ofAdd (aPart α)) c ≠ 0 → coordClass c ≠ none := by
    intro α c hc
    rcases c with j | j
    · simp [coordClass]
    · simp [aPart] at hc
  have htw : ∀ α : Fin K ⊕ Fin K → ℤ, ∀ c,
      Multiplicative.toAdd (Multiplicative.ofAdd (toAPart α)) c ≠ 0 → coordClass c ≠ none := by
    intro α c hc
    rcases c with j | j
    · simp [coordClass]
    · simp [toAPart] at hc
  by_cases hn : none ∈ u
  · rw [eg, eh, ofAdd_aPart_bPart g₀, ofAdd_aPart_bPart h₀, T_S_mul, hE.conj_A_T_S (haPart g₀)
      (haPart h₀)]
    have hcore : hE.T (Multiplicative.ofAdd (bPart h₀))
        (hE.S (Multiplicative.ofAdd (bPart g₀)) (E.x q u)) = E.x q u := by
      rw [hE.S_apply_eq_self fun c hc => ?_, hE.T_apply_eq_self fun c hc => ?_]
      · rcases c with j | j
        · simp [bPart] at hc
        · exact (hE.fixed q u (Sum.inr j) hn).2
      · rcases c with j | j
        · simp [bPart] at hc
        · exact (hE.fixed q u (Sum.inr j) hn).1
    rw [hcore, hE.A_x_fixed q u _ hn]
    exact hE.mem_closure_orbit hu _ _
  · have hu' : u = ∅ := Finset.eq_empty_of_forall_notMem fun μ hμ => hn (hu μ hμ ▸ hμ)
    subst hu'
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin K)), some i ∉ (∅ : Finset (Option (Fin K))) :=
      fun i _ => Finset.notMem_empty _
    have e := hE.T_S_moveSet (q := q) hn Finset.univ hall g₀ h₀
    have e' := hE.T_S_moveSet (q := q) hn Finset.univ hall (toAPart g₀) (toAPart h₀)
    rw [moveSet_toAPart, moveSet_toAPart] at e'
    rw [eg, eh, e, ← e', hE.conj_A_T_S (htw g₀) (htw h₀), hE.A_x q ∅ none hn, map_mul, map_mul]
    refine Subgroup.mul_mem _ (hE.mem_closure_orbit hu _ _) (hE.mem_closure_orbit ?_ _ _)
    intro μ hμ
    simpa using hμ

theorem H₀_le : E.H₀ ≤ Subgroup.normalizer (Subgroup.closure (hE.orbit IsMarkedOnly) : Set G) := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro z ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hz)
  · exact hE.S_mem_normalizer (Sum.inr i)
  · exact hE.T_mem_normalizer (Sum.inr i)
  · rw [Set.mem_singleton_iff.mp hz]
    exact hE.A_mem_normalizer _ hE.A_none_maps

include hE in
theorem commute_H₀_Hplus :
    ∀ y ∈ E.H₀, ∀ z ∈ E.Hplus, Commute (MulAut.conj y) (MulAut.conj z) := by
  refine commute_conj_of_generators ?_
  rintro y ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hy) z ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · exact hE.gen_gen (Sum.inr i) (Sum.inl j)
  · exact hE.gen_gen' (Sum.inr i) (Sum.inl j)
  · exact ((hE.A_gen (some j) (Sum.inr i) (by simp [coordClass])).map MulAut.conj).symm
  · exact (hE.gen_gen' (Sum.inl j) (Sum.inr i)).symm
  · exact hE.gen'_gen' (Sum.inr i) (Sum.inl j)
  · exact ((hE.A_gen' (some j) (Sum.inr i) (by simp [coordClass])).map MulAut.conj).symm
  · rw [Set.mem_singleton_iff.mp hy]
    exact (hE.A_gen none (Sum.inl j) (by simp [coordClass])).map MulAut.conj
  · rw [Set.mem_singleton_iff.mp hy]
    exact (hE.A_gen' none (Sum.inl j) (by simp [coordClass])).map MulAut.conj
  · rw [Set.mem_singleton_iff.mp hy]
    exact (hE.A_A none (some j)).map MulAut.conj

include hE in
theorem exists_decomposition {z : G} (hz : z ∈ E.H) :
    ∃ z₀ ∈ E.H₀, ∃ z₁ ∈ E.Hplus, MulAut.conj z = MulAut.conj z₀ * MulAut.conj z₁ := by
  induction hz using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with (⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨μ, rfl⟩
    · rcases c with i | i
      · exact ⟨1, Subgroup.one_mem _, E.a i, Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩)),
          by rw [map_one, one_mul]; rfl⟩
      · exact ⟨E.b i, Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩)), 1, Subgroup.one_mem _,
          by rw [map_one, mul_one]; rfl⟩
    · rcases c with i | i
      · exact ⟨1, Subgroup.one_mem _, E.a' i, Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩)),
          by rw [map_one, one_mul]; rfl⟩
      · exact ⟨E.b' i, Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩)), 1, Subgroup.one_mem _,
          by rw [map_one, mul_one]; rfl⟩
    · rcases μ with _ | i
      · exact ⟨E.A none, Subgroup.subset_closure (Or.inr rfl), 1, Subgroup.one_mem _,
          by rw [map_one, mul_one]⟩
      · exact ⟨1, Subgroup.one_mem _, E.A (some i), Subgroup.subset_closure (Or.inr ⟨i, rfl⟩),
          by rw [map_one, one_mul]⟩
  | one => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
  | mul y w _ _ ihy ihw =>
    obtain ⟨y₀, hy₀, y₁, hy₁, ey⟩ := ihy
    obtain ⟨w₀, hw₀, w₁, hw₁, ew⟩ := ihw
    refine ⟨y₀ * w₀, Subgroup.mul_mem _ hy₀ hw₀, y₁ * w₁, Subgroup.mul_mem _ hy₁ hw₁, ?_⟩
    rw [map_mul, ey, ew, map_mul, map_mul, mul_assoc, ← mul_assoc (MulAut.conj y₁),
      (hE.commute_H₀_Hplus w₀ hw₀ y₁ hy₁).symm.eq]
    simp only [mul_assoc]
  | inv y _ ih =>
    obtain ⟨y₀, hy₀, y₁, hy₁, ey⟩ := ih
    refine ⟨y₀⁻¹, Subgroup.inv_mem _ hy₀, y₁⁻¹, Subgroup.inv_mem _ hy₁, ?_⟩
    rw [map_inv, ey, mul_inv_rev, map_inv, map_inv,
      ((hE.commute_H₀_Hplus y₀ hy₀ y₁ hy₁).inv_inv).symm.eq]

theorem orbit_le (p : Finset (Option (Fin K)) → Prop) :
    Subgroup.closure (hE.orbit p) ≤ Subgroup.closure (hE.orbit fun _ => True) :=
  Subgroup.closure_mono fun _ ⟨g, h, q, u, _, e⟩ => ⟨g, h, q, u, trivial, e⟩

theorem x_mem_closure_orbit {p : Finset (Option (Fin K)) → Prop} {q u} (hu : p u) :
    E.x q u ∈ Subgroup.closure (hE.orbit p) := by
  simpa using hE.mem_closure_orbit hu 1 1

include hE in
theorem commute_conj_x {z : G} (hz : z ∈ E.H) (q q' : ℕ) :
    Commute (MulAut.conj z (E.x q ∅)) (E.x q' ∅) := by
  obtain ⟨z₀, hz₀, z₁, hz₁, e⟩ := hE.exists_decomposition hz
  have hw : MulAut.conj z₁ (E.x q ∅) ∈ Subgroup.closure (hE.orbit IsUnmarked) := by
    rw [MulAut.conj_apply]
    exact (Subgroup.mem_normalizer_iff.mp (hE.Hplus_le hz₁) _).mp
      (hE.x_mem_closure_orbit (p := IsUnmarked) (Finset.notMem_empty _))
  have he : MulAut.conj z₀⁻¹ (E.x q' ∅) ∈ Subgroup.closure (hE.orbit IsMarkedOnly) := by
    rw [MulAut.conj_apply]
    exact (Subgroup.mem_normalizer_iff.mp (hE.H₀_le (Subgroup.inv_mem _ hz₀)) _).mp
      (hE.x_mem_closure_orbit (p := IsMarkedOnly) fun μ hμ => absurd hμ (Finset.notMem_empty _))
  have k := hE.commute_closure_orbit (fun _ => True) _ (hE.orbit_le _ hw) _ (hE.orbit_le _ he)
  have k' := commute_map (MulAut.conj z₀) k
  have e₁ : MulAut.conj z₀ (MulAut.conj z₁ (E.x q ∅)) = MulAut.conj z (E.x q ∅) := by
    rw [← MulAut.mul_apply, ← e]
  have e₂ : MulAut.conj z₀ (MulAut.conj z₀⁻¹ (E.x q' ∅)) = E.x q' ∅ := by
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  rwa [e₁, e₂] at k'

include hE in
theorem commute_closure_normalPart :
    ∀ y ∈ Subgroup.closure E.normalPart, ∀ w ∈ Subgroup.closure E.normalPart, Commute y w := by
  refine commute_of_closure ?_
  rintro _ ⟨z, hz, q, rfl⟩ _ ⟨z', hz', q', rfl⟩
  have k := hE.commute_conj_x (Subgroup.mul_mem _ (Subgroup.inv_mem _ hz') hz) q q'
  have k' := commute_map (MulAut.conj z') k
  have e : MulAut.conj z' (MulAut.conj (z'⁻¹ * z) (E.x q ∅)) = MulAut.conj z (E.x q ∅) := by
    rw [← MulAut.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  rwa [e] at k'

theorem H_le_normalizer : E.H ≤ Subgroup.normalizer (Subgroup.closure E.normalPart : Set G) := by
  intro z hz
  refine mem_normalizer_of_maps (fun y hy => ?_) (fun y hy => ?_)
  · rw [← MulAut.conj_apply]
    refine conj_mem_of_closure _ (fun w hw => ?_) y hy
    obtain ⟨z', hz', q, rfl⟩ := hw
    exact Subgroup.subset_closure ⟨z * z', Subgroup.mul_mem _ hz hz', q, by
      rw [map_mul, MulAut.mul_apply]⟩
  · have e : z⁻¹ * y * z = MulAut.conj z⁻¹ y := by rw [MulAut.conj_apply, inv_inv]
    rw [e]
    refine conj_mem_of_closure _ (fun w hw => ?_) y hy
    obtain ⟨z', hz', q, rfl⟩ := hw
    exact Subgroup.subset_closure ⟨z⁻¹ * z', Subgroup.mul_mem _ (Subgroup.inv_mem _ hz) hz', q, by
      rw [map_mul, MulAut.mul_apply]⟩

include hE in
theorem x_mem_normalPart (q : ℕ) (u : Finset (Option (Fin K))) :
    E.x q u ∈ Subgroup.closure E.normalPart := by
  induction u using Finset.induction_on with
  | empty => exact Subgroup.subset_closure ⟨1, Subgroup.one_mem _, q, by simp⟩
  | insert μ u hμ ih =>
    have e : E.x q (insert μ u) = (E.x q u)⁻¹ * MulAut.conj (E.A μ) (E.x q u) := by
      rw [hE.A_x q u μ hμ, inv_mul_cancel_left]
    rw [e]
    refine Subgroup.mul_mem _ (Subgroup.inv_mem _ ih) ?_
    rw [MulAut.conj_apply]
    exact (Subgroup.mem_normalizer_iff.mp (H_le_normalizer (E.A_mem_H μ)) _).mp ih

include hE in
theorem exists_abelian_normal : ∃ N : Subgroup G, (∀ y ∈ N, ∀ w ∈ N, Commute y w) ∧
    E.H ≤ Subgroup.normalizer (N : Set G) ∧ ∀ q u, E.x q u ∈ N :=
  ⟨_, hE.commute_closure_normalPart, H_le_normalizer, hE.x_mem_normalPart⟩

end CommutationRelations

end MachineElements

end B0127.Groups
