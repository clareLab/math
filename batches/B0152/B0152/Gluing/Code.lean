module

public import B0152.Gluing.Network
public import B0152.Network.Routing
public import B0073.Code.LeafCut
public import B0073.Code.Scalars
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0152

open B0073 Finset

theorem countP_pairs_le {M r : ℕ} (q : Fin M → Prop) [DecidablePred q]
    (hq : ∀ m m', q m → q m' → m = m') :
    (((List.finRange M).flatMap fun m => (List.finRange r).map fun j => (m, j)).countP
      fun p => decide (q p.1)) ≤ r := by
  rw [List.countP_flatMap, ← Fin.sum_univ_def]
  have h : ∀ m, (List.countP (fun p : Fin M × Fin r => decide (q p.1)) ∘
      fun m => (List.finRange r).map fun j => (m, j)) m = if q m then r else 0 := by
    intro m
    simp only [Function.comp_apply, List.countP_map]
    by_cases hm : q m
    · simp only [hm, ↓reduceIte]
      rw [List.countP_eq_length.2 fun j _ => by simp [hm], List.length_finRange]
    · simp [hm]
  simp only [h]
  by_cases hex : ∃ m₀, q m₀
  · obtain ⟨m₀, hm₀⟩ := hex
    refine le_of_eq ?_
    calc ∑ m, (if q m then r else 0) = ∑ m, (if m = m₀ then r else 0) := by
          refine sum_congr rfl fun m _ => ?_
          by_cases hm : q m
          · obtain rfl := hq m m₀ hm hm₀
            simp [hm]
          · have : m ≠ m₀ := fun e => hm (e ▸ hm₀)
            simp [hm, this]
      _ = r := by simp
  · push Not at hex
    simp [hex]

namespace GluingData

variable {G : GluingData} {K : Type*} [Field K] {r : ℕ}

def pairs (M r : ℕ) : List (Fin M × Fin r) :=
  (List.finRange M).flatMap fun m => (List.finRange r).map fun j => (m, j)

theorem mem_pairs {M r : ℕ} (p : Fin M × Fin r) : p ∈ pairs M r := by
  simp [pairs]

section Transport

variable {i₀ : G.I} (δ : Fin G.sessions → Fin (G.copies i₀) × (G.layer i₀).S)

def pullback (x : Fin (G.copies i₀)) :
    ((G.layer i₀).S × Fin r → K) →ₗ[K] (Fin G.sessions × Fin r → K) where
  toFun y p := if (δ p.1).1 = x then y ((δ p.1).2, p.2) else 0
  map_add' y z := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c y := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem pullback_single_of_eq (hδ : Function.Injective δ) {x : Fin (G.copies i₀)}
    {d : (G.layer i₀).S} {m : Fin G.sessions} (hm : δ m = (x, d)) (j : Fin r) :
    pullback (K := K) δ x (Pi.single (d, j) 1) = Pi.single (m, j) 1 := by
  funext ⟨m', j'⟩
  simp only [pullback, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq]
  by_cases hm' : m' = m
  · subst hm'
    simp [hm]
  · have : ¬((δ m').1 = x ∧ (δ m').2 = d) := fun h => hm' (hδ (by rw [hm]; exact Prod.ext h.1 h.2))
    by_cases h1 : (δ m').1 = x
    · have h2 : (δ m').2 ≠ d := fun h2 => this ⟨h1, h2⟩
      simp [h1, h2, hm']
    · simp [h1, hm']

theorem pullback_single_of_forall_ne {x : Fin (G.copies i₀)} {d : (G.layer i₀).S}
    (hm : ∀ m, δ m ≠ (x, d)) (j : Fin r) :
    pullback (K := K) δ x (Pi.single (d, j) 1) = 0 := by
  funext ⟨m', j'⟩
  simp only [pullback, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq,
    Pi.zero_apply]
  by_cases h1 : (δ m').1 = x
  · have h2 : (δ m').2 ≠ d := fun h2 => hm m' (Prod.ext h1 h2)
    simp [h1, h2]
  · simp [h1]

variable (σ : G.Assignment)

def transportTx (x : Fin (G.copies i₀))
    (t : (G.layer i₀).Transmission K ((G.layer i₀).S × Fin r)) :
    (network G σ).Transmission K (Fin G.sessions × Fin r) :=
  ⟨.inl (.inl ⟨i₀, x, t.edge⟩), t.forward, pullback δ x t.codingVector⟩

theorem sender_transportTx (x : Fin (G.copies i₀))
    (t : (G.layer i₀).Transmission K ((G.layer i₀).S × Fin r)) :
    (network G σ).sender (transportTx δ σ x t) = copy i₀ x ((G.layer i₀).sender t) := by
  unfold Network.sender transportTx
  cases t.forward <;> rfl

theorem receiver_transportTx (x : Fin (G.copies i₀))
    (t : (G.layer i₀).Transmission K ((G.layer i₀).S × Fin r)) :
    (network G σ).receiver (transportTx δ σ x t) = copy i₀ x ((G.layer i₀).receiver t) := by
  unfold Network.receiver transportTx
  cases t.forward <;> rfl

def entry (m : Fin G.sessions) : G.Vertex := copy i₀ (δ m).1 ((G.layer i₀).src (δ m).2)

def exit (m : Fin G.sessions) : G.Vertex := copy i₀ (δ m).1 ((G.layer i₀).snk (δ m).2)

variable {δ σ}

theorem knowledge_pullback_le (hδ : Function.Injective δ) (x : Fin (G.copies i₀))
    (Q : List ((network G σ).Transmission K (Fin G.sessions × Fin r)))
    (hentry : ∀ m j, (δ m).1 = x →
      Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst Q (entry δ m))
    (l : List ((G.layer i₀).Transmission K ((G.layer i₀).S × Fin r))) (v : (G.layer i₀).V) :
    ((G.layer i₀).knowledge Prod.fst l v).map (pullback δ x) ≤
      (network G σ).knowledge Prod.fst (Q ++ l.map (transportTx δ σ x)) (copy i₀ x v) := by
  unfold Network.knowledge
  rw [Submodule.map_span_le]
  rintro y (⟨⟨d, j⟩, hd, rfl⟩ | ⟨t, ht, hv, rfl⟩)
  · by_cases hex : ∃ m, δ m = (x, d)
    · obtain ⟨m, hm⟩ := hex
      rw [pullback_single_of_eq δ hδ hm]
      have he : entry δ m = copy i₀ x v := by
        simp only [entry, hm]
        rw [← hd]
      have := hentry m j (by rw [hm])
      rw [he] at this
      exact knowledge_mono Prod.fst (fun t ht => List.mem_append_left _ ht) _ this
    · push Not at hex
      rw [pullback_single_of_forall_ne δ hex]
      exact Submodule.zero_mem _
  · refine Submodule.subset_span (Or.inr ⟨transportTx δ σ x t,
      List.mem_append_right _ (List.mem_map_of_mem ht), ?_, rfl⟩)
    rw [receiver_transportTx, hv]

theorem isCausalAfter_block (hδ : Function.Injective δ)
    {C : List ((G.layer i₀).Transmission K ((G.layer i₀).S × Fin r))}
    (hC : (G.layer i₀).IsLinearCode Prod.fst C) (x : Fin (G.copies i₀))
    (Q : List ((network G σ).Transmission K (Fin G.sessions × Fin r)))
    (hentry : ∀ m j, (δ m).1 = x →
      Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst Q (entry δ m)) :
    IsCausalAfter (network G σ) Prod.fst Q (C.map (transportTx δ σ x)) := by
  intro l₁' t' l₂' h
  obtain ⟨l₁, rest, rfl, rfl, hrest⟩ := List.map_eq_append_iff.1 h
  obtain ⟨t, l₂, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 hrest
  have h1 := hC.1 l₁ t l₂ rfl
  have h2 := knowledge_pullback_le hδ x Q hentry l₁ ((G.layer i₀).sender t)
    (Submodule.mem_map_of_mem h1)
  rw [sender_transportTx]
  exact h2

theorem single_mem_knowledge_block (hδ : Function.Injective δ)
    {C : List ((G.layer i₀).Transmission K ((G.layer i₀).S × Fin r))}
    (hC : (G.layer i₀).IsLinearCode Prod.fst C)
    (Q : List ((network G σ).Transmission K (Fin G.sessions × Fin r)))
    (hentry : ∀ m j, Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst Q (entry δ m))
    (m : Fin G.sessions) (j : Fin r) :
    Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst
      (Q ++ C.map (transportTx δ σ (δ m).1)) (exit δ m) := by
  have h1 := hC.2 ((δ m).2, j)
  have h2 := knowledge_pullback_le hδ (δ m).1 Q (fun m' j' _ => hentry m' j') C
    ((G.layer i₀).snk (δ m).2) (Submodule.mem_map_of_mem h1)
  rwa [pullback_single_of_eq δ hδ (Prod.ext rfl rfl : δ m = ((δ m).1, (δ m).2))] at h2

def blocks (C : List ((G.layer i₀).Transmission K ((G.layer i₀).S × Fin r))) :
    List ((network G σ).Transmission K (Fin G.sessions × Fin r)) :=
  (List.finRange (G.copies i₀)).flatMap fun x => C.map (transportTx δ σ x)

theorem isCausalAfter_blocks (hδ : Function.Injective δ)
    {C : List ((G.layer i₀).Transmission K ((G.layer i₀).S × Fin r))}
    (hC : (G.layer i₀).IsLinearCode Prod.fst C)
    (Q : List ((network G σ).Transmission K (Fin G.sessions × Fin r)))
    (hentry : ∀ m j, Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst Q (entry δ m)) :
    IsCausalAfter (network G σ) Prod.fst Q (blocks (δ := δ) (σ := σ) C) := by
  unfold blocks
  have key : ∀ (xs : List (Fin (G.copies i₀))) (Q' : List _), (∀ t ∈ Q, t ∈ Q') →
      IsCausalAfter (network G σ) Prod.fst Q' (xs.flatMap fun x => C.map (transportTx δ σ x)) := by
    intro xs
    induction xs with
    | nil =>
      intro Q' _ l₁ t l₂ h
      simp at h
    | cons x xs ih =>
      intro Q' hQ
      rw [List.flatMap_cons]
      refine isCausalAfter_append Prod.fst (isCausalAfter_block hδ hC x Q' fun m j _ =>
        knowledge_mono Prod.fst hQ _ (hentry m j)) (ih _ fun t ht => ?_)
      exact List.mem_append_left _ (hQ t ht)
  exact key _ Q fun t ht => ht

theorem single_mem_knowledge_blocks (hδ : Function.Injective δ)
    {C : List ((G.layer i₀).Transmission K ((G.layer i₀).S × Fin r))}
    (hC : (G.layer i₀).IsLinearCode Prod.fst C)
    (Q : List ((network G σ).Transmission K (Fin G.sessions × Fin r)))
    (hentry : ∀ m j, Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst Q (entry δ m))
    (m : Fin G.sessions) (j : Fin r) :
    Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst
      (Q ++ blocks (δ := δ) (σ := σ) C) (exit δ m) := by
  refine knowledge_mono Prod.fst (fun t ht => ?_) _ (single_mem_knowledge_block hδ hC Q hentry m j)
  rcases List.mem_append.1 ht with ht | ht
  · exact List.mem_append_left _ ht
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_finRange _, ht⟩)

theorem load_blocks {C : List ((G.layer i₀).Transmission K ((G.layer i₀).S × Fin r))}
    (hload : ∀ e, (G.layer i₀).load C e ≤ r) (e : (network G σ).E) :
    (network G σ).load (blocks (δ := δ) (σ := σ) C) e ≤ r := by
  unfold Network.load blocks
  rw [List.countP_flatMap, ← Fin.sum_univ_def]
  rcases e with (⟨i, x', e'⟩ | e) | e
  · by_cases hi : i₀ = i
    · subst hi
      calc _ = ∑ x : Fin (G.copies i₀), if x = x' then (G.layer i₀).load C e' else 0 := by
            refine sum_congr rfl fun x _ => ?_
            simp only [Function.comp_apply, List.countP_map, Network.load]
            by_cases hx : x = x'
            · subst hx
              simp [Function.comp_def, transportTx]
            · simp [transportTx, hx]
        _ ≤ r := by simpa using hload e'
    · refine le_trans (le_of_eq (sum_eq_zero fun x _ => ?_)) (Nat.zero_le _)
      simp only [Function.comp_apply, List.countP_map]
      refine List.countP_eq_zero.2 fun t _ h => ?_
      simp only [transportTx, Function.comp_apply] at h
      exact hi (congrArg Sigma.fst (Sum.inl_injective (Sum.inl_injective (of_decide_eq_true h))))
  · refine le_trans (le_of_eq (sum_eq_zero fun x _ => ?_)) (Nat.zero_le _)
    simp only [Function.comp_apply, List.countP_map]
    exact List.countP_eq_zero.2 fun t _ h => by simp [transportTx] at h
  · refine le_trans (le_of_eq (sum_eq_zero fun x _ => ?_)) (Nat.zero_le _)
    simp only [Function.comp_apply, List.countP_map]
    exact List.countP_eq_zero.2 fun t _ h => by simp [transportTx] at h

end Transport

variable (σ : G.Assignment)

def leafTx (b : Bool) (p : Fin G.sessions × Fin r) :
    (network G σ).Transmission K (Fin G.sessions × Fin r) :=
  ⟨.inr (p.1, b), true, Pi.single p 1⟩

def attachTx (i : {i // i ≠ G.base}) (b : Bool) (p : Fin G.sessions × Fin r) :
    (network G σ).Transmission K (Fin G.sessions × Fin r) :=
  ⟨.inl (.inr (i, p.1, b)), b, Pi.single p 1⟩

def leafList (b : Bool) : List ((network G σ).Transmission K (Fin G.sessions × Fin r)) :=
  (pairs G.sessions r).map (leafTx σ b)

def attachList (i : {i // i ≠ G.base}) (b : Bool) :
    List ((network G σ).Transmission K (Fin G.sessions × Fin r)) :=
  (pairs G.sessions r).map (attachTx σ i b)

variable {σ}

theorem single_mem_after_leafList (Q : List ((network G σ).Transmission K (Fin G.sessions × Fin r)))
    (m : Fin G.sessions) (j : Fin r) :
    Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst (leafList σ true ++ Q) (baseSource m) :=
  mem_knowledge_of_mem (t := leafTx σ true (m, j)) Prod.fst
    (List.mem_append_left _ (List.mem_map_of_mem (mem_pairs _)))

theorem isCausalAfter_leafList_true :
    IsCausalAfter (network G σ) Prod.fst [] (leafList (K := K) (r := r) σ true) := by
  intro l₁ t l₂ h
  have ht : t ∈ leafList σ true := by rw [h]; simp
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
  exact single_mem_knowledge (N := network G σ) Prod.fst _ p

theorem isCausalAfter_of_known {Q L : List ((network G σ).Transmission K (Fin G.sessions × Fin r))}
    (h : ∀ t ∈ L, t.codingVector ∈ (network G σ).knowledge Prod.fst Q ((network G σ).sender t)) :
    IsCausalAfter (network G σ) Prod.fst Q L := by
  intro l₁ t l₂ hL
  have ht : t ∈ L := by rw [hL]; simp
  exact knowledge_mono Prod.fst (fun t' ht' => List.mem_append_left _ ht') _ (h t ht)

theorem load_leafList (b : Bool) (e : (network G σ).E) :
    (network G σ).load (leafList (K := K) (r := r) σ b) e ≤ r := by
  unfold Network.load leafList
  rw [List.countP_map]
  refine le_trans (le_of_eq ?_) (countP_pairs_le (r := r)
    (fun m => (.inr (m, b) : (network G σ).E) = e) fun m m' h h' => ?_)
  · rfl
  · rw [← h'] at h
    simpa using h

theorem load_attachList (i : {i // i ≠ G.base}) (b : Bool) (e : (network G σ).E) :
    (network G σ).load (attachList (K := K) (r := r) σ i b) e ≤ r := by
  unfold Network.load attachList
  rw [List.countP_map]
  refine le_trans (le_of_eq ?_) (countP_pairs_le (r := r)
    (fun m => (.inl (.inr (i, m, b)) : (network G σ).E) = e) fun m m' h h' => ?_)
  · rfl
  · rw [← h'] at h
    simpa using h

theorem load_leafList_eq_zero (b : Bool) {e : (network G σ).E} (he : ∀ m, e ≠ .inr (m, b)) :
    (network G σ).load (leafList (K := K) (r := r) σ b) e = 0 := by
  unfold Network.load leafList
  refine List.countP_eq_zero.2 fun t ht h => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
  simp only [leafTx] at h
  exact he p.1 (of_decide_eq_true h).symm

theorem load_attachList_eq_zero (i : {i // i ≠ G.base}) (b : Bool) {e : (network G σ).E}
    (he : ∀ m, e ≠ .inl (.inr (i, m, b))) :
    (network G σ).load (attachList (K := K) (r := r) σ i b) e = 0 := by
  unfold Network.load attachList
  refine List.countP_eq_zero.2 fun t ht h => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
  simp only [attachTx] at h
  exact he p.1 (of_decide_eq_true h).symm

theorem load_blocks_eq_zero {i₀ : G.I} {δ : Fin G.sessions → Fin (G.copies i₀) × (G.layer i₀).S}
    {C : List ((G.layer i₀).Transmission K ((G.layer i₀).S × Fin r))} {e : (network G σ).E}
    (he : ∀ c, e ≠ .inl (.inl c)) : (network G σ).load (blocks (δ := δ) (σ := σ) C) e = 0 := by
  unfold Network.load blocks
  refine List.countP_eq_zero.2 fun t ht h => ?_
  obtain ⟨x, -, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨t', -, rfl⟩ := List.mem_map.1 ht
  simp only [transportTx] at h
  exact he _ (of_decide_eq_true h).symm

theorem achievesRate_base (hσ₁ : Function.Injective G.baseDemand)
    (hcap : ∀ e, (G.layer G.base).cap e = 1)
    (h : (G.layer G.base).AchievesRate K r r) : (network G σ).AchievesRate K r r := by
  obtain ⟨C, hC, hload⟩ := h
  have hload' : ∀ e, (G.layer G.base).load C e ≤ r := fun e => by
    simpa [hcap e] using hload e
  let T₁ := leafList (K := K) (r := r) σ true
  let T₃ := blocks (δ := G.baseDemand) (σ := σ) C
  let T₅ := leafList (K := K) (r := r) σ false
  have hentry : ∀ m j, Pi.single (m, j) 1 ∈
      (network G σ).knowledge Prod.fst T₁ (entry G.baseDemand m) := fun m j =>
    mem_knowledge_of_mem (t := leafTx σ true (m, j)) Prod.fst (List.mem_map_of_mem (mem_pairs _))
  have hexit := single_mem_knowledge_blocks hσ₁ hC T₁ hentry
  refine ⟨T₁ ++ T₃ ++ T₅, ⟨fun l₁ t l₂ hc => ?_, fun p => ?_⟩, fun e => ?_⟩
  · have hT₅ : ∀ t ∈ T₅, t.codingVector ∈
        (network G σ).knowledge Prod.fst ([] ++ (T₁ ++ T₃)) ((network G σ).sender t) := by
      intro t ht
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
      exact hexit p.1 p.2
    have hcaus : IsCausalAfter (network G σ) Prod.fst [] (T₁ ++ T₃ ++ T₅) :=
      isCausalAfter_append Prod.fst (isCausalAfter_append Prod.fst isCausalAfter_leafList_true
        (by simpa using isCausalAfter_blocks hσ₁ hC T₁ hentry))
        (isCausalAfter_of_known hT₅)
    simpa using hcaus l₁ t l₂ hc
  · obtain ⟨m, j⟩ := p
    exact mem_knowledge_of_mem (t := leafTx σ false (m, j)) Prod.fst
      (List.mem_append_right _ (List.mem_map_of_mem (mem_pairs _)))
  · show (network G σ).load (T₁ ++ T₃ ++ T₅) e ≤ 1 * r
    simp only [T₁, T₃, T₅, Network.load_append, one_mul]
    rcases e with (c | a) | ⟨m, b⟩
    · rw [load_leafList_eq_zero true (by simp), load_leafList_eq_zero false (by simp)]
      simpa using load_blocks hload' (.inl (.inl c))
    · rw [load_leafList_eq_zero true (by simp), load_leafList_eq_zero false (by simp),
        load_blocks_eq_zero (by simp)]
      exact Nat.zero_le _
    · rw [load_blocks_eq_zero (by simp)]
      cases b
      · rw [load_leafList_eq_zero true (by simp)]
        simpa using load_leafList false (.inr (m, false))
      · rw [load_leafList_eq_zero false (by simp)]
        simpa using load_leafList true (.inr (m, true))

theorem achievesRate_attached (hσ : ∀ i, Function.Injective (σ i)) (i : {i // i ≠ G.base})
    (hcap : ∀ e, (G.layer i.1).cap e = 1)
    (h : (G.layer i.1).AchievesRate K r r) : (network G σ).AchievesRate K r r := by
  obtain ⟨C, hC, hload⟩ := h
  have hload' : ∀ e, (G.layer i.1).load C e ≤ r := fun e => by
    simpa [hcap e] using hload e
  let T₁ := leafList (K := K) (r := r) σ true
  let T₂ := attachList (K := K) (r := r) σ i true
  let T₃ := blocks (δ := σ i) (σ := σ) C
  let T₄ := attachList (K := K) (r := r) σ i false
  let T₅ := leafList (K := K) (r := r) σ false
  have hentry : ∀ m j, Pi.single (m, j) 1 ∈
      (network G σ).knowledge Prod.fst (T₁ ++ T₂) (entry (σ i) m) := fun m j =>
    mem_knowledge_of_mem (t := attachTx σ i true (m, j)) Prod.fst
      (List.mem_append_right _ (List.mem_map_of_mem (mem_pairs _)))
  have hexit := single_mem_knowledge_blocks (hσ i) hC (T₁ ++ T₂) hentry
  have hT₄ : ∀ m j, Pi.single (m, j) 1 ∈ (network G σ).knowledge Prod.fst
      (T₁ ++ T₂ ++ T₃ ++ T₄) (baseTarget m) := fun m j =>
    mem_knowledge_of_mem (t := attachTx σ i false (m, j)) Prod.fst
      (List.mem_append_right _ (List.mem_map_of_mem (mem_pairs _)))
  refine ⟨T₁ ++ T₂ ++ T₃ ++ T₄ ++ T₅, ⟨fun l₁ t l₂ hc => ?_, fun p => ?_⟩, fun e => ?_⟩
  · have hcaus : IsCausalAfter (network G σ) Prod.fst [] (T₁ ++ T₂ ++ T₃ ++ T₄ ++ T₅) := by
      refine isCausalAfter_append Prod.fst (isCausalAfter_append Prod.fst
        (isCausalAfter_append Prod.fst (isCausalAfter_append Prod.fst
          isCausalAfter_leafList_true (isCausalAfter_of_known fun t ht => ?_))
          (by simpa using isCausalAfter_blocks (hσ i) hC (T₁ ++ T₂) hentry))
        (isCausalAfter_of_known fun t ht => ?_)) (isCausalAfter_of_known fun t ht => ?_)
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
        exact mem_knowledge_of_mem (t := leafTx σ true p) Prod.fst
          (List.mem_append_right _ (List.mem_map_of_mem (mem_pairs _)))
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
        exact hexit p.1 p.2
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
        exact hT₄ p.1 p.2
    simpa using hcaus l₁ t l₂ hc
  · obtain ⟨m, j⟩ := p
    exact mem_knowledge_of_mem (t := leafTx σ false (m, j)) Prod.fst
      (List.mem_append_right _ (List.mem_map_of_mem (mem_pairs _)))
  · show (network G σ).load (T₁ ++ T₂ ++ T₃ ++ T₄ ++ T₅) e ≤ 1 * r
    simp only [T₁, T₂, T₃, T₄, T₅, Network.load_append, one_mul]
    rcases e with (c | ⟨i', m, b⟩) | ⟨m, b⟩
    · rw [load_leafList_eq_zero true (by simp), load_leafList_eq_zero false (by simp),
        load_attachList_eq_zero i true (by simp), load_attachList_eq_zero i false (by simp)]
      simpa using load_blocks hload' (.inl (.inl c))
    · rw [load_leafList_eq_zero true (by simp), load_leafList_eq_zero false (by simp),
        load_blocks_eq_zero (by simp)]
      by_cases hb : b
      · subst hb
        rw [load_attachList_eq_zero i false (by simp)]
        simpa using load_attachList i true (.inl (.inr (i', m, true)))
      · simp only [Bool.not_eq_true] at hb
        subst hb
        rw [load_attachList_eq_zero i true (by simp)]
        simpa using load_attachList i false (.inl (.inr (i', m, false)))
    · rw [load_blocks_eq_zero (by simp), load_attachList_eq_zero i true (by simp),
        load_attachList_eq_zero i false (by simp)]
      cases b
      · rw [load_leafList_eq_zero true (by simp)]
        simpa using load_leafList false (.inr (m, false))
      · rw [load_leafList_eq_zero false (by simp)]
        simpa using load_leafList true (.inr (m, true))

end GluingData

end B0152
