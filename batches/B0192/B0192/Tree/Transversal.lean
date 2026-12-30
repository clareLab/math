module

public import B0192.Tree.Extension
public import B0192.Tree.Subtree
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0192

universe u

open MulAction SimpleGraph

theorem walkSum_map {V W A : Type*} [AddCommGroup A] {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (E : W → W → A) (f : Γ →g Δ) {a b : V} (q : Γ.Walk a b) :
    walkSum E (q.map f) = walkSum (fun x y => E (f x) (f y)) q := by
  induction q with
  | nil => rw [Walk.map_nil, walkSum_nil, walkSum_nil]
  | cons h q ih => rw [Walk.map_cons, walkSum_cons, walkSum_cons, ih]

theorem walkSum_eq_zero {V A : Type*} [AddCommGroup A] {Γ : SimpleGraph V} (E : V → V → A)
    (s : Set V) (hE : ∀ x y, x ∈ s → y ∈ s → Γ.Adj x y → E x y = 0) {a b : V}
    (q : Γ.Walk a b) (hq : ∀ v ∈ q.support, v ∈ s) : walkSum E q = 0 := by
  induction q with
  | nil => exact walkSum_nil E _
  | cons h q ih =>
    rw [walkSum_cons, ih fun v hv => hq v (List.mem_cons_of_mem _ hv),
      hE _ _ (hq _ (List.mem_cons_self ..)) (hq _ (List.mem_cons_of_mem _ q.start_mem_support)) h,
      add_zero]

theorem exists_adj_mem_not_mem {V : Type*} {Γ : SimpleGraph V} (M : Set V) {x y : V}
    (q : Γ.Walk x y) (hx : x ∈ M) (hy : y ∉ M) : ∃ a b, Γ.Adj a b ∧ a ∈ M ∧ b ∉ M := by
  induction q with
  | nil => exact absurd hx hy
  | @cons a b c h q ih =>
    by_cases hb : b ∈ M
    · exact ih hb hy
    · exact ⟨a, b, h, hx, hb⟩

theorem induce_singleton_connected {V : Type*} (Γ : SimpleGraph V) (x : V) :
    (Γ.induce ({x} : Set V)).Connected := by
  have hsub : ∀ a b : ({x} : Set V), a = b := fun a b =>
    Subtype.ext ((Set.mem_singleton_iff.1 a.2).trans (Set.mem_singleton_iff.1 b.2).symm)
  exact { preconnected := fun a b => hsub a b ▸ Reachable.refl a,
          nonempty := ⟨⟨x, rfl⟩⟩ }

namespace TreeAction

variable {H : Type u} [Group H] (T : TreeAction H)

def IsRepresentativeTree (R : Finset T.V) : Prop :=
  (∀ a ∈ R, ∀ b ∈ R, ∀ g : H, g • a = b → a = b) ∧ (T.graph.induce (R : Set T.V)).Connected

def EdgesCovered (R : Finset T.V) : Prop :=
  ∀ r ∈ R, ∀ w, T.graph.Adj r w →
    ∃ s ∈ stabilizer H r, ∃ r' ∈ R, T.graph.Adj r r' ∧ w = s • r'

theorem exists_walk_of_connected {R : Finset T.V}
    (hR : (T.graph.induce (R : Set T.V)).Connected) {a b : T.V} (ha : a ∈ R) (hb : b ∈ R) :
    ∃ q : T.graph.Walk a b, ∀ v ∈ q.support, v ∈ R := by
  obtain ⟨q⟩ := hR.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have key : ∀ v ∈ (q.map (Embedding.induce (R : Set T.V)).toHom).support, v ∈ R := by
    intro v hv
    rw [Walk.support_map] at hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
    exact w.2
  exact ⟨q.map (Embedding.induce (R : Set T.V)).toHom, key⟩

theorem exists_representativeTree
    (hfin : ∃ F : Finset T.V, ∀ v, ∃ g : H, ∃ f ∈ F, v = g • f) :
    ∃ R : Finset T.V, T.IsRepresentativeTree R ∧ ∀ v, ∃ g : H, ∃ r ∈ R, v = g • r := by
  classical
  obtain ⟨F, hF⟩ := hfin
  choose gsel fsel hfsel hv using hF
  have hbound : ∀ R : Finset T.V, (∀ a ∈ R, ∀ b ∈ R, ∀ g : H, g • a = b → a = b) →
      R.card ≤ F.card := by
    intro R hR
    refine Finset.card_le_card_of_injOn fsel (fun r _ => hfsel r) ?_
    intro a ha b hb hab
    apply hR a ha b hb (gsel b * (gsel a)⁻¹)
    have hab' : fsel a = fsel b := hab
    have e1 : (gsel a)⁻¹ • a = fsel a := by
      rw [inv_smul_eq_iff]
      exact hv a
    rw [mul_smul, e1, hab', ← hv b]
  obtain ⟨x₀⟩ := T.isTree.connected.nonempty
  have hsingle : T.IsRepresentativeTree {x₀} := by
    refine ⟨fun a ha b hb _ _ => by
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb], ?_⟩
    rw [Finset.coe_singleton]
    exact induce_singleton_connected _ _
  have h1 : 1 ≤ F.card := by
    have := hbound {x₀} hsingle.1
    rwa [Finset.card_singleton] at this
  obtain ⟨R, hR, hcard⟩ := Nat.findGreatest_spec
    (P := fun n => ∃ R : Finset T.V, T.IsRepresentativeTree R ∧ R.card = n) h1
    ⟨{x₀}, hsingle, Finset.card_singleton _⟩
  refine ⟨R, hR, ?_⟩
  by_contra hcov
  obtain ⟨y, hy⟩ := not_forall.1 hcov
  let M : Set T.V := {v | ∃ g : H, ∃ r ∈ R, v = g • r}
  obtain ⟨⟨r₀, hr₀⟩⟩ := hR.2.nonempty
  have hr₀M : r₀ ∈ M := ⟨1, r₀, hr₀, (one_smul H r₀).symm⟩
  have hyM : y ∉ M := hy
  obtain ⟨q⟩ := T.isTree.connected.preconnected r₀ y
  obtain ⟨a, b, hab, ⟨g, r, hr, rfl⟩, hb⟩ := exists_adj_mem_not_mem M q hr₀M hyM
  set b' := g⁻¹ • b with hb'def
  have hadj : T.graph.Adj r b' := by
    have := T.map_adj g⁻¹ hab
    rwa [inv_smul_smul] at this
  have hb'M : b' ∉ M := by
    rintro ⟨g', r', hr', e⟩
    exact hb ⟨g * g', r', hr', by rw [mul_smul, ← e, hb'def, smul_inv_smul]⟩
  have hb'R : b' ∉ R := fun h => hb'M ⟨1, b', h, (one_smul H b').symm⟩
  have hR' : T.IsRepresentativeTree (insert b' R) := by
    refine ⟨fun x hx z hz k e => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hz with rfl | hz
      · rfl
      · exact absurd ⟨k⁻¹, z, hz, by rw [← e, inv_smul_smul]⟩ hb'M
      · exact absurd ⟨k, x, hx, e.symm⟩ hb'M
      · exact hR.1 x hx z hz k e
    · have hset : ((insert b' R : Finset T.V) : Set T.V) = (R : Set T.V) ∪ {b'} := by
        ext v
        simp
      rw [hset]
      exact connected_induce_union hR.2.preconnected
        (induce_singleton_connected _ _).preconnected (Finset.mem_coe.2 hr)
        (Set.mem_singleton b') hadj
  have hle := Nat.le_findGreatest
    (P := fun n => ∃ R : Finset T.V, T.IsRepresentativeTree R ∧ R.card = n)
    (hbound _ hR'.1) ⟨_, hR', rfl⟩
  rw [Finset.card_insert_of_notMem hb'R, ← hcard] at hle
  exact absurd hle (Nat.not_succ_le_self _)

theorem mem_orbit_smul_iff {α : Type*} [MulAction H α] (h : H) (p q : α) :
    h • p ∈ orbit H q ↔ p ∈ orbit H q := by
  rw [← orbit_eq_iff, ← orbit_eq_iff, orbit_smul]

theorem smulWalk_nil (g : H) (a : T.V) :
    T.smulWalk g (Walk.nil : T.graph.Walk a a) = Walk.nil :=
  rfl

theorem smulWalk_cons (g : H) {a b c : T.V} (h : T.graph.Adj a b) (q : T.graph.Walk b c) :
    T.smulWalk g (Walk.cons h q) = Walk.cons (T.map_adj g h) (T.smulWalk g q) :=
  rfl

theorem walkSum_smulWalk {A : Type*} [AddCommGroup A] (F : T.V → T.V → A) {g : H}
    (hF : ∀ x y, F (g • x) (g • y) = F x y) {a b : T.V} (q : T.graph.Walk a b) :
    walkSum F (T.smulWalk g q) = walkSum F q := by
  induction q with
  | nil => rw [smulWalk_nil, walkSum_nil, walkSum_nil]
  | cons h q ih => rw [smulWalk_cons, walkSum_cons, walkSum_cons, ih, hF]

theorem exists_surjective_of_not_edgesCovered {R : Finset T.V} (hR : T.IsRepresentativeTree R)
    (hcov : ∀ v, ∃ g : H, ∃ r ∈ R, v = g • r) (hn : ¬ T.EdgesCovered R) :
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ := by
  classical
  simp only [EdgesCovered, not_forall, not_exists, not_and] at hn
  obtain ⟨r, hr, w, hrw, hw⟩ := hn
  obtain ⟨k, r', hr', hk⟩ := hcov w
  let O := orbit H ((r, w) : T.V × T.V)
  let F : T.V → T.V → ℤ := fun x y => if (x, y) ∈ O then 1 else if (y, x) ∈ O then -1 else 0
  have hnot : ∀ x y, T.graph.Adj x y → (x, y) ∈ O → (y, x) ∈ O → False := by
    intro x y hxy h1 h2
    obtain ⟨g₁, e₁⟩ := mem_orbit_iff.1 h1
    obtain ⟨g₂, e₂⟩ := mem_orbit_iff.1 h2
    have e : (g₂ * g₁⁻¹) • ((x, y) : T.V × T.V) = (y, x) := by
      rw [mul_smul, ← e₁, inv_smul_smul, e₂]
    exact T.no_inversion (g₂ * g₁⁻¹) hxy (congrArg Prod.fst e) (congrArg Prod.snd e)
  have hanti : ∀ x y, T.graph.Adj x y → F y x = -F x y := by
    intro x y hxy
    by_cases h1 : (x, y) ∈ O
    · have h2 : (y, x) ∉ O := fun h2 => hnot x y hxy h1 h2
      simp [F, h1, h2]
    · by_cases h2 : (y, x) ∈ O
      · simp [F, h1, h2]
      · simp [F, h1, h2]
  have hinv : ∀ (h : H) x y, F (h • x) (h • y) = F x y := by
    intro h x y
    have e1 : ((h • x, h • y) : T.V × T.V) ∈ O ↔ (x, y) ∈ O := mem_orbit_smul_iff h (x, y) _
    have e2 : ((h • y, h • x) : T.V × T.V) ∈ O ↔ (y, x) ∈ O := mem_orbit_smul_iff h (y, x) _
    simp only [F, e1, e2]
  obtain ⟨P, hP⟩ := exists_potential_of_isTree T.isTree F hanti
  have hPinv : ∀ (h : H) a b, P (h • a) - P (h • b) = P a - P b := by
    intro h a b
    obtain ⟨q⟩ := T.isTree.connected.preconnected b a
    rw [potential_sub_eq_walkSum hP (T.smulWalk h q), potential_sub_eq_walkSum hP q]
    exact T.walkSum_smulWalk F (hinv h) q
  obtain ⟨x₀⟩ := T.isTree.connected.nonempty
  let χ : H →* Multiplicative ℤ := MonoidHom.mk' (fun h => Multiplicative.ofAdd (P (h • x₀) - P x₀))
    fun h h' => by
      rw [← ofAdd_add, mul_smul]
      congr 1
      have := hPinv h (h' • x₀) x₀
      linear_combination this
  have hχ : ∀ h a, Multiplicative.toAdd (χ h) = P (h • a) - P a := by
    intro h a
    show P (h • x₀) - P x₀ = P (h • a) - P a
    have := hPinv h a x₀
    linear_combination -this
  have hzero : ∀ x y, x ∈ (R : Set T.V) → y ∈ (R : Set T.V) → T.graph.Adj x y → F x y = 0 := by
    intro x y hx hy hxy
    have h1 : (x, y) ∉ O := by
      intro h1
      obtain ⟨g, e⟩ := mem_orbit_iff.1 h1
      have ex : g • r = x := congrArg Prod.fst e
      have ey : g • w = y := congrArg Prod.snd e
      have hxr : r = x := hR.1 r hr x hx g ex
      subst hxr
      refine hw g⁻¹ ?_ y hy hxy ?_
      · rw [Subgroup.inv_mem_iff, mem_stabilizer_iff]
        exact ex
      · rw [← ey, inv_smul_smul]
    have h2 : (y, x) ∉ O := by
      intro h2
      obtain ⟨g, e⟩ := mem_orbit_iff.1 h2
      have ey : g • r = y := congrArg Prod.fst e
      have ex : g • w = x := congrArg Prod.snd e
      have hyr : r = y := hR.1 r hr y hy g ey
      subst hyr
      refine hw g⁻¹ ?_ x hx hxy.symm ?_
      · rw [Subgroup.inv_mem_iff, mem_stabilizer_iff]
        exact ey
      · rw [← ex, inv_smul_smul]
    simp [F, h1, h2]
  obtain ⟨q, hq⟩ := T.exists_walk_of_connected hR.2 hr' hr
  have hrw' : T.graph.Adj r (k • r') := hk ▸ hrw
  have hk1 : Multiplicative.toAdd (χ k) = 1 := by
    rw [hχ k r, potential_sub_eq_walkSum hP (Walk.cons hrw' (T.smulWalk k q)), walkSum_cons]
    have hr0 : (r, k • r') ∈ O := by rw [← hk]; exact mem_orbit_self _
    have hq0 : walkSum F (T.smulWalk k q) = 0 := by
      rw [T.walkSum_smulWalk F (hinv k) q]
      exact walkSum_eq_zero F (R : Set T.V) hzero q fun v hv => Finset.mem_coe.2 (hq v hv)
    rw [hq0, add_zero]
    simp [F, hr0]
  refine ⟨χ, fun m => ⟨k ^ Multiplicative.toAdd m, ?_⟩⟩
  rw [map_zpow]
  have : χ k = Multiplicative.ofAdd 1 := hk1
  rw [this, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

end TreeAction

end B0192
