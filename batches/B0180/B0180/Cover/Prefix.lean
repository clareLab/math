module

public import B0180.Cover.CoverMap
public import B0180.Center.LatticeCuts

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d n K j u : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x y p : Fin n}

def Processed (s : Fin d → Equiv.Perm (Fin n)) (K j u : ℕ) (y : Fin n) : Prop :=
  ∃ k ≤ K, y ∈ cent s K k ∧ (k < j ∨ k = j ∧ y.1 < u)

def Covered (s : Fin d → Equiv.Perm (Fin n)) (K j u : ℕ) (p : Fin n) : Prop :=
  ∃ y, Processed s K j u y ∧ p ∈ EC s y (scl K (jOf s K y))

theorem processed_zero : ¬ Processed s K 0 0 y := by
  rintro ⟨k, -, -, hk⟩
  omega

theorem processed_succ :
    Processed s K j (u + 1) y ↔ Processed s K j u y ∨
      j ≤ K ∧ y ∈ cent s K j ∧ y.1 = u := by
  constructor
  · rintro ⟨k, hk, hy, h⟩
    by_cases h' : k = j ∧ y.1 = u
    · obtain ⟨rfl, e⟩ := h'
      exact Or.inr ⟨hk, hy, e⟩
    · exact Or.inl ⟨k, hk, hy, by omega⟩
  · rintro (⟨k, hk, hy, h⟩ | ⟨hk, hy, h⟩)
    · exact ⟨k, hk, hy, by omega⟩
    · exact ⟨j, hk, hy, by omega⟩

theorem processed_end : Processed s K j n y ↔ Processed s K (j + 1) 0 y := by
  constructor <;> rintro ⟨k, hk, hy, h⟩ <;> exact ⟨k, hk, hy, by have := y.2; omega⟩

theorem covered_end : Covered s K j n p ↔ Covered s K (j + 1) 0 p := by
  unfold Covered
  simp only [processed_end]

theorem covered_start (hj : j ≤ K + 1) : Covered s K j 0 p ↔ p ∈ covS s K j := by
  rw [mem_covS]
  constructor
  · rintro ⟨y, ⟨k, hk, hy, h⟩, hp⟩
    rw [jOf_eq hk hy] at hp
    exact ⟨k, by omega, y, hy, hp⟩
  · rintro ⟨k, hk, y, hy, hp⟩
    have h : k ≤ K := by omega
    exact ⟨y, ⟨k, h, hy, Or.inl hk⟩, by rwa [jOf_eq h hy]⟩

theorem not_processed_of_cent (hx : x ∈ cent s K j) : ¬ Processed s K j x.1 x := by
  rintro ⟨k, -, hx', h⟩
  have := cent_unique hx' hx
  omega

theorem covered_succ_of_cent (hj : j ≤ K) (hx : x ∈ cent s K j) :
    Covered s K j (x.1 + 1) p ↔ Covered s K j x.1 p ∨ p ∈ EC s x (scl K j) := by
  constructor
  · rintro ⟨y, hy, hp⟩
    rcases processed_succ.1 hy with hy | ⟨-, -, he⟩
    · exact Or.inl ⟨y, hy, hp⟩
    · have h : y = x := Fin.ext he
      rw [h, jOf_eq hj hx] at hp
      exact Or.inr hp
  · rintro (⟨y, hy, hp⟩ | hp)
    · exact ⟨y, processed_succ.2 (Or.inl hy), hp⟩
    · exact ⟨x, processed_succ.2 (Or.inr ⟨hj, hx, rfl⟩), by rwa [jOf_eq hj hx]⟩

theorem processed_iff :
    Processed s K j x.1 y ↔ ∃ k, (k, y) ∈ CS s K ∧ toLex (k, y) < toLex (j, x) := by
  simp only [Processed, mem_CS, Prod.Lex.toLex_lt_toLex, Fin.lt_def, and_assoc]

theorem mem_PB_iff_uncovered :
    p ∈ PB s K (j, x) ↔ p ∈ EC s x (scl K j) ∧ ¬ Covered s K j x.1 p := by
  classical
  rw [PB, mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro h ⟨y, hy, hp⟩
    obtain ⟨k, hk, hlt⟩ := processed_iff.1 hy
    obtain ⟨hk', hcy⟩ := mem_CS.1 hk
    rw [jOf_eq hk' hcy] at hp
    exact h (k, y) hk hlt hp
  · rintro h ⟨k, y⟩ hk hlt hp
    obtain ⟨hk', hcy⟩ := mem_CS.1 hk
    exact h ⟨y, processed_iff.2 ⟨k, hk, hlt⟩, by rw [jOf_eq hk' hcy]; exact hp⟩

noncomputable def earlierCenters (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x : Fin n) :=
  (prevC s K (j, x)).image Prod.snd

theorem mem_earlierCenters :
    y ∈ earlierCenters s K j x ↔ Processed s K j x.1 y ∧
      ∃ p ∈ EC s x (scl K j), p ∈ EC s y (scl K (jOf s K y)) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨k, y⟩, hk, rfl⟩ := mem_image.1 h
    obtain ⟨hc, hlt, p, hp⟩ := mem_filter.1 hk
    obtain ⟨hj, hy⟩ := mem_CS.1 hc
    exact ⟨processed_iff.2 ⟨k, hc, hlt⟩, p, (mem_inter.1 hp).2, by
      rw [jOf_eq hj hy]; exact (mem_inter.1 hp).1⟩
  · rintro ⟨hy, p, hp, hp'⟩
    obtain ⟨k, hc, hlt⟩ := processed_iff.1 hy
    obtain ⟨hj, hy⟩ := mem_CS.1 hc
    rw [jOf_eq hj hy] at hp'
    exact mem_image.2 ⟨(k, y), mem_filter.2 ⟨hc, hlt, p, mem_inter.2 ⟨hp', hp⟩⟩, rfl⟩

theorem earlier_scale (hj : j ≤ K) (hx : x ∈ cent s K j) (hy : y ∈ earlierCenters s K j x) :
    scl K j ≤ scl K (jOf s K y) ∧ scl K (jOf s K y) ≤ 2 * scl K j := by
  obtain ⟨h, p, hp, hp'⟩ := mem_earlierCenters.1 hy
  obtain ⟨k, hk, hcy, hlt⟩ := h
  have hle : k ≤ j := by omega
  rw [jOf_eq hk hcy] at hp' ⊢
  refine ⟨scl_anti _ hle, ?_⟩
  rcases scale_of_overlap hj hle hx hcy ⟨p, mem_inter.2 ⟨hp', hp⟩⟩ with e | e
  · rw [e]; omega
  · rw [← e, scl_succ (by omega)]

theorem mem_RX_iff {X : Type*} [DecidableEq X] {s : Fin d → Equiv.Perm X}
    {z : Fin d → ℤ} {x : X} {r : ℕ} {P : Finset X} {sc : X → ℕ} :
    z ∈ RX s x r P sc ↔ z ∈ QS s x r ∧ ∀ y ∈ P, orbitMap s x z ∉ EC s y (sc y) := by
  classical
  exact mem_filter

theorem coverMap_of_representative (hj : j ≤ K) (hx : x ∈ cent s K j)
    (hu : ¬ Covered s K j x.1 p) {z : Fin d → ℤ}
    (hz : z ∈ QS s x (scl K j)) (he : orbitMap s x z = p) (a : Fin d) :
    let r := scl K j
    let A := latticeCuts s x r (earlierCenters s K j x)
      (fun y => scl K (jOf s K y)) (cfC s x r)
    coverMap s K a p =
      orbitMap s x (tileMap (latC s x r) (levC s x r) (-hiC d r) (hiC d r) A a z) := by
  classical
  intro r A
  subst p
  have hclean := (cent_spec hx).1
  have hr := one_le_scl K j
  have hp : orbitMap s x z ∈ EC s x (scl K j) := mem_image.2 ⟨z, (mem_filter.1 hz).1, rfl⟩
  have hpb : orbitMap s x z ∈ PB s K (j, x) := mem_PB_iff_uncovered.2 ⟨hp, hu⟩
  have hcs : (j, x) ∈ CS s K := mem_CS.2 ⟨hj, hx⟩
  rw [coverMap_of_mem_PB hcs hpb]
  have hmem : z ∈ RX s x r (earlierCenters s K j x) (fun y => scl K (jOf s K y)) := by
    refine mem_RX_iff.2 ⟨hz, fun y hy hy' => ?_⟩
    exact hu ⟨y, (mem_earlierCenters.1 hy).1, hy'⟩
  have hinj := (injOn_QS hclean hr).mono
    (show (↑(RX s x r (earlierCenters s K j x) (fun y => scl K (jOf s K y))) :
      Set (Fin d → ℤ)) ⊆ ↑(QS s x r) from coe_subset.2 (fun _ h => (mem_RX_iff.1 h).1))
  unfold A
  rw [tileMap_latticeCuts hr (fun y hy => (earlier_scale hj hx hy).1)]
  unfold pbMap centerMap
  exact imageMap_apply hinj
    (tileMap (latC s x r) (levC s x r) (-hiC d r) (hiC d r)
      (cutsXNorm s x r (earlierCenters s K j x) (fun y => scl K (jOf s K y)) (cfC s x r)))
    a hmem

end B0180
