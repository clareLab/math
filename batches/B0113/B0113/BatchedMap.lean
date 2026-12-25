module

public import B0113.Basic

@[expose] public section

namespace B0113

open Finset

variable {Ω : Type} [DecidableEq Ω]

def BatchedMap {β : Type} : ℕ → ℕ → (Word Ω → β) → Prop
  | 0, q, F => ∃ U : Finset Ω, U.card ≤ q ∧ ∀ x y : Word Ω, (∀ i ∈ U, x i = y i) → F x = F y
  | k + 1, q, F => ∃ G : Finset Ω, G.card ≤ q ∧
      ∀ w : G → Bool, BatchedMap k (q - G.card) (fun x => F (override G w x))

theorem BatchedMap.comp {β γ : Type} (g : β → γ) {k q : ℕ} {F : Word Ω → β}
    (hF : BatchedMap k q F) : BatchedMap k q (fun x => g (F x)) := by
  induction k generalizing q F with
  | zero =>
    obtain ⟨U, hU, hd⟩ := hF
    exact ⟨U, hU, fun x y hxy => congrArg g (hd x y hxy)⟩
  | succ k ih =>
    obtain ⟨G, hG, hres⟩ := hF
    exact ⟨G, hG, fun w => ih (hres w)⟩

theorem BatchedMap.precomp {I β : Type} [DecidableEq I] {ι : I → Ω}
    (hι : Function.Injective ι) {k q : ℕ} {F : Word I → β} (hF : BatchedMap k q F) :
    BatchedMap k q (fun x : Word Ω => F (fun i => x (ι i))) := by
  induction k generalizing q F with
  | zero =>
    obtain ⟨U, hU, hd⟩ := hF
    refine ⟨U.map ⟨ι, hι⟩, by rwa [card_map], fun x y hxy => hd _ _ fun i hi => ?_⟩
    exact hxy _ (mem_map_of_mem _ hi)
  | succ k ih =>
    obtain ⟨G, hG, hres⟩ := hF
    refine ⟨G.map ⟨ι, hι⟩, by rwa [card_map], fun w => ?_⟩
    let w' : G → Bool := fun i => w ⟨ι i, mem_map_of_mem _ i.2⟩
    have e : ∀ x : Word Ω, (fun i => override (G.map ⟨ι, hι⟩) w x (ι i)) =
        override G w' (fun i => x (ι i)) := by
      intro x
      funext i
      by_cases hi : i ∈ G
      · have hm : ι i ∈ G.map ⟨ι, hι⟩ := mem_map_of_mem _ hi
        rw [override_of_mem _ _ hm, override_of_mem _ _ hi]
      · have hi' : ι i ∉ G.map ⟨ι, hι⟩ := by
          simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          exact fun j hj hji => hi (hι hji ▸ hj)
        rw [override_of_notMem _ _ hi', override_of_notMem _ _ hi]
    simp only [e, card_map]
    exact ih (hres w')

theorem batched_of_batchedMap {β : Type} {w : ℕ} (addr : β → Fin w → Ω)
    (φ : β → (Fin w → Bool) → Bool) {k q : ℕ} {F : Word Ω → β} (hF : BatchedMap k q F) :
    Batched (k + 1) (q + w) (fun x => φ (F x) (fun j => x (addr (F x) j))) := by
  induction k generalizing q F φ with
  | zero =>
    obtain ⟨U, hU, hd⟩ := hF
    refine ⟨U, by omega, fun u => ?_⟩
    let b0 := F (override U u fun _ => false)
    have hb : ∀ x, F (override U u x) = b0 := fun x => hd _ _ fun i hi => by
      rw [override_of_mem _ _ hi, override_of_mem _ _ hi]
    refine ⟨univ.image (addr b0), ?_, fun x y hxy => ?_⟩
    · calc (univ.image (addr b0)).card ≤ (univ : Finset (Fin w)).card := card_image_le
        _ = w := by simp
        _ ≤ q + w - U.card := by omega
    · simp only [hb]
      congr 1
      funext j
      by_cases hj : addr b0 j ∈ U
      · rw [override_of_mem _ _ hj, override_of_mem _ _ hj]
      · rw [override_of_notMem _ _ hj, override_of_notMem _ _ hj]
        exact hxy _ (mem_image_of_mem _ (mem_univ j))
  | succ k ih =>
    obtain ⟨G, hG, hres⟩ := hF
    refine ⟨G, by omega, fun u => ?_⟩
    rw [show q + w - G.card = q - G.card + w by omega]
    exact ih (fun b v => φ b fun j => if h : addr b j ∈ G then u ⟨_, h⟩ else v j) (hres u)

theorem batched_succ {k q : ℕ} {f : Word Ω → Bool} (hf : Batched k q f) :
    Batched (k + 1) q f := by
  refine ⟨∅, by simp, fun w => ?_⟩
  have e : (fun x => f (override ∅ w x)) = f := by
    funext x
    congr 1
  rw [e, card_empty, Nat.sub_zero]
  exact hf

theorem batched_mono {k k' q : ℕ} {f : Word Ω → Bool} (hk : k ≤ k') (hf : Batched k q f) :
    Batched k' q f := by
  induction k', hk using Nat.le_induction with
  | base => exact hf
  | succ n _ ih => exact batched_succ ih

end B0113
