module

public import B0127.Groups.GroupTerm
public import B0127.Groups.MachineDerivation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace B0127.Groups

open Machines

inductive MachineLetter (K : ℕ) where
  | x : ℕ → Finset (Option (Fin K)) → MachineLetter K
  | A : Option (Fin K) → MachineLetter K
  | J : (Fin K ⊕ Fin K) × Bool → MachineLetter K
  | S : MachineLetter K
  | y : ℕ → MachineLetter K

namespace MachineLetter

variable {K : ℕ}

abbrev Term (K : ℕ) : Type := GroupTerm (MachineLetter K)

abbrev Ident (K : ℕ) : Type := Term K × Term K

def act (g : (Fin K ⊕ Fin K) × Bool) (t : Term K) : Term K :=
  .conj (.base (J g)) (.conj (.base S) t)

def actInv (g : (Fin K ⊕ Fin K) × Bool) (t : Term K) : Term K :=
  .conj (.base S) (.conj (.base (J g)) t)

def conjA (μ : Option (Fin K)) (t : Term K) : Term K := .conj (.base (A μ)) t

def starT (i : Fin K) (t : Term K) : Term K :=
  .mul (.mul (.mul t (act (.inl i, false) t)) (actInv (.inl i, false) t)) (actInv (.inl i, true) t)

def fixT (μ : Option (Fin K)) (t : Term K) : Term K := .mul t (conjA μ t)

def powerT (c : Fin K ⊕ Fin K) (k : Fin 3) (t : Term K) : Term K :=
  if k.val = 1 then act (c, false) t else if k.val = 2 then actInv (c, false) t else t

noncomputable def coordList (K : ℕ) : List (Fin K ⊕ Fin K) := Finset.univ.toList

noncomputable def brT (β : Fin K ⊕ Fin K → Fin 3) (t : Term K) : Term K :=
  compList (fun c => powerT c (β c)) (coordList K) t

def fixAllT (t : Term K) : Term K := compList (fun c => fixT (some c)) (List.finRange K) t

def xT (q : ℕ) (u : Finset (Option (Fin K))) : Term K := .base (x q u)

def XT (q : ℕ) : Term K := xT q {none}

noncomputable def h2List (K : ℕ) : List ((Fin K ⊕ Fin K) × Bool) := Finset.univ.toList

noncomputable def classList (K : ℕ) : List (Option (Fin K)) := Finset.univ.toList

noncomputable def subsetList (K : ℕ) : List (Finset (Option (Fin K))) := Finset.univ.toList

noncomputable def exponentList (K : ℕ) : List (Fin K ⊕ Fin K → Fin 3) := Finset.univ.toList

noncomputable def indexList (K N : ℕ) : List (ℕ × Finset (Option (Fin K))) :=
  (List.range (N + 1)).flatMap fun q => (subsetList K).map fun u => (q, u)

noncomputable def genList (K N : ℕ) : List (MachineLetter K) :=
  (indexList K N).map (fun p => x p.1 p.2) ++ (classList K).map A ++ (h2List K).map J ++ [S]

noncomputable def commIds (K N : ℕ) : List (Ident K) :=
  (h2List K).flatMap fun g => (h2List K).flatMap fun h => (genList K N).map fun b =>
    (act g (act h (.base b)), act h (act g (.base b)))

noncomputable def fixIds (K : ℕ) : List (Ident K) :=
  (classList K).flatMap fun μ =>
    (classList K).map (fun ν => (conjA μ (.base (A ν)), .base (A ν))) ++
      (h2List K).flatMap fun g =>
        if MachineElements.coordClass g.1 = μ then [] else [(act g (.base (A μ)), .base (A μ))]

def classIds (q : ℕ) (u : Finset (Option (Fin K))) (μ : Option (Fin K)) : Ident K :=
  if μ ∈ u then (conjA μ (xT q u), xT q u)
  else (conjA μ (xT q u), .mul (xT q u) (xT q (insert μ u)))

def coordIds (q : ℕ) (u : Finset (Option (Fin K))) (c : Fin K ⊕ Fin K) : List (Ident K) :=
  if MachineElements.coordClass c ∈ u then
    [(act (c, false) (xT q u), xT q u), (act (c, true) (xT q u), xT q u)]
  else [(act (c, true) (xT q u), .mul (xT q u) (act (c, false) (xT q u)))]

def transferIds (q : ℕ) (u : Finset (Option (Fin K))) (i : Fin K) : List (Ident K) :=
  if none ∉ u ∧ some i ∉ u then
    [(act (.inl i, false) (xT q u), act (.inr i, false) (xT q u)),
      (act (.inl i, true) (xT q u), act (.inr i, true) (xT q u))]
  else []

noncomputable def vertexIds (K N : ℕ) : List (Ident K) :=
  (indexList K N).flatMap fun p =>
    (classList K).map (classIds p.1 p.2) ++ (coordList K).flatMap (coordIds p.1 p.2) ++
      (List.finRange K).flatMap (transferIds p.1 p.2)

noncomputable def bracketIds (K N : ℕ) : List (Ident K) :=
  (exponentList K).flatMap fun β => (indexList K N).flatMap fun p => (indexList K N).map fun p' =>
    (.conj (xT p'.1 p'.2) (brT β (xT p.1 p.2)), brT β (xT p.1 p.2))

def instrIds (q : ℕ) : Instr → List (Ident K)
  | .inc c j => if hc : c < K then [(XT (q + 1), starT ⟨c, hc⟩ (XT j))] else []
  | .dec c j l => if hc : c < K then
      [(starT ⟨c, hc⟩ (XT (q + 1)), XT j),
        (fixT (some ⟨c, hc⟩) (XT (q + 1)), fixT (some ⟨c, hc⟩) (XT l))]
    else []

def programIds (K : ℕ) (P : Program) : List (Ident K) :=
  (XT 0, .one) :: (List.range P.length).flatMap fun q => (P[q]?).elim [] (instrIds q)

def chainStep (i : Fin K) (k : ℕ) : Ident K := (.base (y (k + 1)), starT i (.base (y k)))

def designatedT (n : ℕ) : Term K := fixAllT (.base (y n))

noncomputable def constIds (K : ℕ) (P : Program) : List (Ident K) :=
  commIds K P.length ++ fixIds K ++ vertexIds K P.length ++ bracketIds K P.length ++
    programIds K P ++ [(.base (y 0), XT 1)]

noncomputable def machineIds (K : ℕ) (P : Program) (i : Fin K) (n : ℕ) : List (Ident K) :=
  constIds K P ++ (List.range n).map (chainStep i) ++ [(designatedT n, designatedT n)]

theorem mem_h2List (g : (Fin K ⊕ Fin K) × Bool) : g ∈ h2List K :=
  Finset.mem_toList.mpr (Finset.mem_univ g)

theorem mem_classList (μ : Option (Fin K)) : μ ∈ classList K :=
  Finset.mem_toList.mpr (Finset.mem_univ μ)

theorem mem_subsetList (u : Finset (Option (Fin K))) : u ∈ subsetList K :=
  Finset.mem_toList.mpr (Finset.mem_univ u)

theorem mem_coordList (c : Fin K ⊕ Fin K) : c ∈ coordList K :=
  Finset.mem_toList.mpr (Finset.mem_univ c)

theorem mem_exponentList (β : Fin K ⊕ Fin K → Fin 3) : β ∈ exponentList K :=
  Finset.mem_toList.mpr (Finset.mem_univ β)

theorem nodup_coordList : (coordList K).Nodup := Finset.nodup_toList _

theorem mem_indexList {N q : ℕ} (hq : q ≤ N) (u : Finset (Option (Fin K))) :
    (q, u) ∈ indexList K N :=
  List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (Nat.lt_succ_of_le hq),
    List.mem_map.mpr ⟨u, mem_subsetList u, rfl⟩⟩

theorem x_mem_genList {N q : ℕ} (hq : q ≤ N) (u : Finset (Option (Fin K))) :
    x q u ∈ genList K N :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨(q, u), mem_indexList hq u, rfl⟩)))

theorem A_mem_genList (N : ℕ) (μ : Option (Fin K)) : A μ ∈ genList K N :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨μ, mem_classList μ, rfl⟩)))

theorem J_mem_genList (N : ℕ) (g : (Fin K ⊕ Fin K) × Bool) : J g ∈ genList K N :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, mem_h2List g, rfl⟩))

theorem S_mem_genList (N : ℕ) : (S : MachineLetter K) ∈ genList K N :=
  List.mem_append_right _ List.mem_cons_self

theorem mem_genList {N : ℕ} {b : MachineLetter K} (hb : b ∈ genList K N) :
    (∃ q u, q ≤ N ∧ b = x q u) ∨ (∃ μ, b = A μ) ∨ (∃ g, b = J g) ∨ b = S := by
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
        obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hp
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hu
        exact Or.inl ⟨q, u, Nat.le_of_lt_succ (List.mem_range.mp hq), rfl⟩
      · obtain ⟨μ, -, rfl⟩ := List.mem_map.mp hb
        exact Or.inr (Or.inl ⟨μ, rfl⟩)
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hb
      exact Or.inr (Or.inr (Or.inl ⟨g, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hb)))

section Membership

variable {P : Program}

theorem commIds_mem (g h : (Fin K ⊕ Fin K) × Bool) {b : MachineLetter K}
    (hb : b ∈ genList K P.length) :
    (act g (act h (.base b)), act h (act g (.base b))) ∈ constIds K P :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, mem_h2List g,
      List.mem_flatMap.mpr ⟨h, mem_h2List h, List.mem_map.mpr ⟨b, hb, rfl⟩⟩⟩)))))

theorem fixIds_mem_A (μ ν : Option (Fin K)) :
    (conjA μ (.base (A ν)), .base (A ν)) ∈ constIds K P :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨μ, mem_classList μ,
      List.mem_append_left _ (List.mem_map.mpr ⟨ν, mem_classList ν, rfl⟩)⟩)))))

theorem fixIds_mem_act {μ : Option (Fin K)} {g : (Fin K ⊕ Fin K) × Bool}
    (h : MachineElements.coordClass g.1 ≠ μ) :
    (act g (.base (A μ)), .base (A μ)) ∈ constIds K P := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨μ, mem_classList μ,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, mem_h2List g, ?_⟩)⟩)))))
  simp only [h, ↓reduceIte, List.mem_singleton]

theorem vertexIds_mem {q : ℕ} (hq : q ≤ P.length) {u : Finset (Option (Fin K))} {e : Ident K}
    (he : e ∈ (classList K).map (classIds q u) ++ (coordList K).flatMap (coordIds q u) ++
      (List.finRange K).flatMap (transferIds q u)) :
    e ∈ constIds K P :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(q, u), mem_indexList hq u, he⟩))))

theorem classIds_mem {q : ℕ} (hq : q ≤ P.length) (u : Finset (Option (Fin K)))
    (μ : Option (Fin K)) : classIds q u μ ∈ constIds K P :=
  vertexIds_mem hq (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨μ, mem_classList μ, rfl⟩)))

theorem coordIds_mem {q : ℕ} (hq : q ≤ P.length) {u : Finset (Option (Fin K))}
    {c : Fin K ⊕ Fin K} {e : Ident K} (he : e ∈ coordIds q u c) : e ∈ constIds K P :=
  vertexIds_mem hq (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, mem_coordList c, he⟩)))

theorem transferIds_mem {q : ℕ} (hq : q ≤ P.length) {u : Finset (Option (Fin K))} {i : Fin K}
    {e : Ident K} (he : e ∈ transferIds q u i) : e ∈ constIds K P :=
  vertexIds_mem hq (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩))

theorem bracketIds_mem (β : Fin K ⊕ Fin K → Fin 3) {q q' : ℕ} (hq : q ≤ P.length)
    (hq' : q' ≤ P.length) (u u' : Finset (Option (Fin K))) :
    (.conj (xT q' u') (brT β (xT q u)), brT β (xT q u)) ∈ constIds K P :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨β, mem_exponentList β, List.mem_flatMap.mpr ⟨(q, u),
      mem_indexList hq u, List.mem_map.mpr ⟨(q', u'), mem_indexList hq' u', rfl⟩⟩⟩)))

theorem programIds_mem {e : Ident K} (he : e ∈ programIds K P) : e ∈ constIds K P :=
  List.mem_append_left _ (List.mem_append_right _ he)

theorem halt_mem : (XT 0, (.one : Term K)) ∈ constIds K P :=
  programIds_mem List.mem_cons_self

theorem instrIds_mem {q : ℕ} {ins : Instr} (h : P[q]? = some ins) {e : Ident K}
    (he : e ∈ instrIds q ins) : e ∈ constIds K P := by
  refine programIds_mem (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, ?_, ?_⟩))
  · exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1
  · rw [h]
    exact he

theorem start_mem : ((.base (y 0) : Term K), XT 1) ∈ constIds K P :=
  List.mem_append_right _ List.mem_cons_self

theorem const_mem_machineIds {i : Fin K} {n : ℕ} {e : Ident K} (he : e ∈ constIds K P) :
    e ∈ machineIds K P i n :=
  List.mem_append_left _ (List.mem_append_left _ he)

theorem chainStep_mem {i : Fin K} {n k : ℕ} (hk : k < n) : chainStep i k ∈ machineIds K P i n :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem designated_mem {i : Fin K} {n : ℕ} :
    (designatedT n, designatedT n) ∈ machineIds K P i n :=
  List.mem_append_right _ List.mem_cons_self

end Membership

end MachineLetter

end B0127.Groups
