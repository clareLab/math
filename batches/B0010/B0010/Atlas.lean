module

public import B0010.Native

@[expose] public section

namespace B0010

open B0010.Flows

variable {t N : ℕ}

structure NativeAtlas (S : Finset (NativeVar t N) → NativeAssignment t N → Prop) (B : ℕ)
    (P : Finset (NativeVar t N)) (a : NativeAssignment t N) (n : ℕ) where
  view : Finset (NativeVar t N) → Fin n → NativeAssignment t N
  supported : ∀ D, (P ∪ D).card ≤ B → ∀ r, S (P ∪ D) (view D r)
  pinned : ∀ D r, ∀ x ∈ P, view D r x = a x
  transport : ∀ D D', D ⊆ D' → (P ∪ D').card ≤ B →
    ∃ e : Fin n ≃ Fin n, ∀ r, ∀ x ∈ D, view D r x = view D' (e r) x

namespace NativeAtlas

variable {S S' : Finset (NativeVar t N) → NativeAssignment t N → Prop} {B n m : ℕ}
  {P : Finset (NativeVar t N)} {a b : NativeAssignment t N}

def mono (A : NativeAtlas S B P a n)
    (h : ∀ D c, D.card ≤ B → S D c → S' D c) : NativeAtlas S' B P a n where
  view := A.view
  supported D hD r := h _ _ hD (A.supported D hD r)
  pinned := A.pinned
  transport := A.transport

def repin (A : NativeAtlas S B P a n) (h : ∀ x ∈ P, a x = b x) : NativeAtlas S B P b n where
  view := A.view
  supported := A.supported
  pinned D r x hx := (A.pinned D r x hx).trans (h x hx)
  transport := A.transport

end NativeAtlas

theorem atlas_exists {G : TwoCycle N} {B : ℕ} (hG : Robust G B) {i : Fin t}
    {P : Finset (NativeVar t N)} {a : NativeAssignment t N} (ha : Real G i P a) :
    ∃ m : ℕ, Nonempty (NativeAtlas (Real G i) B P a (modulus i.val ^ m)) := by
  obtain ⟨j, h, ha⟩ := ha
  have hshift : ∀ D : Finset (NativeVar t N), ∃ (h' : Fin N)
      (π : Fin (2 * N) → ZMod (modulus i.val)),
      (∀ e ∈ readEdges P i j, π e = 0) ∧
      (∀ v, divergence G π v = (if v = h then 1 else 0) - (if v = h' then 1 else 0)) ∧
      ((P ∪ D).card ≤ B → h' ∈ giantAfter G (readEdges (P ∪ D) i j)) := by
    intro D
    by_cases hD : (P ∪ D).card ≤ B
    · have hE' : (readEdges (P ∪ D) i j).card ≤ B := (card_readEdges_le _ i j).trans hD
      have hE : (readEdges P i j).card ≤ B := (card_readEdges_le _ i j).trans
        ((Finset.card_le_card Finset.subset_union_left).trans hD)
      obtain ⟨h', hh'⟩ := giant_nonempty hG hE'
      obtain ⟨π, hπ0, hπ⟩ := exists_pathFlow (R := ZMod (modulus i.val))
        (joined_of_mem hG hE ha.2.2.2.1
          (giantAfter_anti (readEdges_mono Finset.subset_union_left i j) hh'))
      exact ⟨h', π, hπ0, hπ, fun _ => hh'⟩
    · exact ⟨h, 0, fun _ _ => rfl, fun v => by rw [divergence_zero, sub_self],
        fun h => absurd h hD⟩
  choose c π hπ0 hπ hmem using hshift
  let _ : Fintype (circulations G (modulus i.val) (readEdges P i j)) :=
    Fintype.ofFinite _
  obtain ⟨m, hm⟩ := card_circulations G (modulus i.val) (readEdges P i j)
  let eK := Fintype.equivFinOfCardEq hm
  refine ⟨m, ⟨{
    view := fun D r => setFlow a i j (flow a i j + (π D + (eK.symm r : Fin (2 * N) → _)))
    supported := ?_
    pinned := ?_
    transport := ?_ }⟩⟩
  · intro D hDB r
    refine ⟨j, c D, realAt_move ha _ ?_ (hmem D hDB)⟩
    intro v
    rw [divergence_add, hπ, (mem_circulations.mp (eK.symm r).2).1 v, add_zero]
  · intro D r
    refine setFlow_add_agree ?_
    intro e he
    simp [hπ0 D e he, (mem_circulations.mp (eK.symm r).2).2 e he]
  · intro D D' hDD hD'
    have hU : P ∪ D ⊆ P ∪ D' := Finset.union_subset_union (subset_refl P) hDD
    have hDB : (P ∪ D).card ≤ B := (Finset.card_le_card hU).trans hD'
    have hE : (readEdges (P ∪ D) i j).card ≤ B := (card_readEdges_le _ i j).trans hDB
    obtain ⟨ρ, hρ0, hρ⟩ := exists_pathFlow (R := ZMod (modulus i.val))
      (joined_of_mem hG hE (hmem D hDB)
        (giantAfter_anti (readEdges_mono hU i j) (hmem D' hD')))
    have hcK : π D - π D' + ρ ∈ circulations G (modulus i.val) (readEdges P i j) := by
      refine mem_circulations.mpr ⟨fun v => ?_, fun e he => ?_⟩
      · rw [divergence_add, divergence_sub, hπ, hπ, hρ]
        abel
      · have he' : e ∈ readEdges (P ∪ D) i j :=
          readEdges_mono Finset.subset_union_left i j he
        simp [hπ0 D e he, hπ0 D' e he, hρ0 e he']
    refine ⟨eK.symm.trans ((Equiv.addRight ⟨_, hcK⟩).trans eK), fun r x hx => ?_⟩
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
    refine setFlow_agree (fun e he => ?_) x hx
    have he' : e ∈ readEdges (P ∪ D) i j := readEdges_mono Finset.subset_union_right i j he
    simp only [Pi.add_apply, Pi.sub_apply, Submodule.coe_add, hρ0 e he']
    ring

theorem modulus_coprime {i i' : ℕ} (hi : i' = i + 1) (m m' : ℕ) :
    Nat.Coprime (modulus i ^ m) (modulus i' ^ m') := by
  refine Nat.Coprime.pow m m' ?_
  unfold modulus
  subst hi
  split_ifs <;> first | omega | rfl

theorem two_atlases {G : TwoCycle N} {B : ℕ} (hG : Robust G B) (hB : 2 * B ≤ N)
    {i i' : Fin t} (hi : i'.val = i.val + 1) {P : Finset (NativeVar t N)} (hP : P.card ≤ B)
    {a : NativeAssignment t N} (ha : Visible G i' P a) :
    ∃ m m' : ℕ, Nonempty (NativeAtlas (Visible G i) B P a (modulus i.val ^ m)) ∧
      Nonempty (NativeAtlas (Visible G i) B P a (modulus i'.val ^ m')) := by
  obtain ⟨a₀, ha₀, he₀⟩ := ha
  obtain ⟨a₁, ha₁, he₁⟩ := real_nested hG hP (by omega) hi ha₀
  obtain ⟨m, ⟨A⟩⟩ := atlas_exists (B := B) hG ha₁
  obtain ⟨m', ⟨A'⟩⟩ := atlas_exists (B := B) hG ha₀
  refine ⟨m, m', ⟨?_⟩, ⟨?_⟩⟩
  · exact (A.mono fun _ _ _ hc => visible_of_real hc).repin
      fun x hx => (he₁ x hx).trans (he₀ x hx)
  · exact (A'.mono fun _ _ hD hc => visible_nested hG hD (by omega) hi
      (visible_of_real hc)).repin he₀

end B0010
