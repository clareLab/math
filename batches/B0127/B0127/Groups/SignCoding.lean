module

public import B0127.Groups.SignSystem
public import B0127.Groups.TripleHardness

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements DoubleLetter

def tripleMap {α β : Type*} (f : α → β) (t : α × α × α × Bool) : β × β × β × Bool :=
  (f t.1, f t.2.1, f t.2.2.1, t.2.2.2)

section Codes

variable {K : ℕ}

def doubleCode : DoubleLetter (Fin K) → ℕ
  | .inl g => 6 * g.val + 1
  | .inr (.inl g) => 6 * g.val + 2
  | .inr (.inr (.inl g)) => 6 * g.val + 3
  | .inr (.inr (.inr (.inl g))) => 6 * g.val + 4
  | .inr (.inr (.inr (.inr (.inl p)))) => 6 * Nat.pair p.1.val p.2.val + 5
  | .inr (.inr (.inr (.inr (.inr _)))) => 6

def optionCode : Option (DoubleLetter (Fin K)) → ℕ
  | none => 0
  | some d => doubleCode d

theorem doubleCode_pos (d : DoubleLetter (Fin K)) : 0 < doubleCode d := by
  rcases d with g | g | g | g | p | u <;> simp [doubleCode]

theorem doubleCode_injective : Function.Injective (doubleCode (K := K)) := by
  intro d d' h
  rcases d with g | g | g | g | ⟨g, k⟩ | u <;> rcases d' with g' | g' | g' | g' | ⟨g', k'⟩ | u' <;>
    simp only [doubleCode] at h <;> first
      | omega
      | (obtain rfl : g = g' := Fin.ext (by omega); rfl)
      | (obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.mp
          (show Nat.pair g.val k.val = Nat.pair g'.val k'.val by omega)
         obtain rfl := Fin.ext e₁
         obtain rfl := Fin.ext e₂
         rfl)
      | rfl

theorem optionCode_injective : Function.Injective (optionCode (K := K)) := by
  intro o o' h
  rcases o with _ | d <;> rcases o' with _ | d'
  · rfl
  · exact absurd h (Nat.ne_of_lt (doubleCode_pos d'))
  · exact absurd h (Nat.ne_of_gt (doubleCode_pos d))
  · exact congrArg some (doubleCode_injective h)

def letterCode {W : Type} (𝓡 : RelSystem W) (f : W → ℕ) : 𝓡.Letter → ℕ
  | .inl w => 2 * f w
  | .inr (κ, l) => 2 * (7 * κ.val + l.val) + 1

theorem letterCode_injective {W : Type} (𝓡 : RelSystem W) {f : W → ℕ} (hf : Function.Injective f) :
    Function.Injective (letterCode 𝓡 f) := by
  intro w w' h
  rcases w with w | ⟨κ, l⟩ <;> rcases w' with w' | ⟨κ', l'⟩ <;> simp only [letterCode] at h
  · exact congrArg Sum.inl (hf (by omega))
  · omega
  · omega
  · have h₁ := l.isLt
    have h₂ := l'.isLt
    have hl : l.val = l'.val := by omega
    have hκ : κ.val = κ'.val := by omega
    rw [Fin.ext hl, Fin.ext hκ]

end Codes

section Data

def finLetter (K : ℕ) (n : ℕ) : Fin (K + 1) := ⟨n % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩

def relOfData (K : ℕ) (par conj : TripleList) : RelSystem (Fin (K + 1)) where
  par := par.map (tripleMap (finLetter K))
  conj := conj.map (tripleMap (finLetter K))

def natPar (K : ℕ) (par : TripleList) : TripleList :=
  par.map (fun t => (6 * t.1 + 1, 6 * t.2.1 + 1, 6 * t.2.2.1 + 1, t.2.2.2)) ++
    (List.range (K + 1)).map (fun g => (6 * g + 1, 6 * g + 2, 6 * g + 3, false)) ++
    (List.range (K + 1)).map (fun g => (6 * g + 3, 6, 6 * g + 4, false)) ++
    (List.range (K + 1)).flatMap (fun g =>
      (List.range (K + 1)).map fun h => (6 * g + 1, 6 * h + 2, 6 * Nat.pair g h + 5, false))

def natConj (K : ℕ) (conj : TripleList) (a : ℕ) : TripleList :=
  (List.range (K + 1)).map (fun g => (6, 6 * g + 1, 6 * g + 2, false)) ++
    conj.map (fun t => (6 * t.1 + 4, 6 * t.2.1 + 2, 6 * t.2.2.1 + 1, t.2.2.2)) ++
    [(0, 6 * a + 1, 6 * a + 1, true)]

def natEncoding (C : TripleList) (κ : ℕ) : TripleList :=
  [(2 * (7 * κ + 0) + 1, 2 * (7 * κ + 1) + 1, 2 * (C.getI κ).1, false),
    (2 * (7 * κ + 1) + 1, 2 * (7 * κ + 2) + 1, 2 * (C.getI κ).2.1, false),
    (2 * (7 * κ + 2) + 1, 2 * (7 * κ + 4) + 1, 2 * (7 * κ + 3) + 1, false),
    (2 * (7 * κ + 4) + 1, 2 * (7 * κ + 5) + 1, 2 * (C.getI κ).1, false),
    (2 * (7 * κ + 0) + 1, 2 * (7 * κ + 3) + 1, 2 * (7 * κ + 6) + 1, false),
    (2 * (7 * κ + 6) + 1, 2 * (7 * κ + 5) + 1, 2 * (C.getI κ).2.2.1, (C.getI κ).2.2.2)]

def natTriples (K : ℕ) (par conj : TripleList) (a : ℕ) : TripleList :=
  (natPar K par).map (fun t => (2 * t.1, 2 * t.2.1, 2 * t.2.2.1, t.2.2.2)) ++
    (List.range (natConj K conj a).length).flatMap (natEncoding (natConj K conj a))

def Bounded (K : ℕ) (T : TripleList) : Prop := ∀ t ∈ T, t.1 ≤ K ∧ t.2.1 ≤ K ∧ t.2.2.1 ≤ K

variable {K : ℕ} {par conj : TripleList} {a : ℕ}

theorem finLetter_val {n : ℕ} (h : n ≤ K) : (finLetter K n).val = n :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

theorem map_finRange_val {β : Type*} (F : ℕ → β) :
    (List.finRange (K + 1)).map (fun g => F g.val) = (List.range (K + 1)).map F := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem flatMap_finRange_val {β : Type*} (G : ℕ → List β) :
    (List.finRange (K + 1)).flatMap (fun g => G g.val) = (List.range (K + 1)).flatMap G := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem map_signSystem_par (hp : Bounded K par) :
    ((relOfData K par conj).signSystem (List.finRange (K + 1)) (finLetter K a)).par.map
      (tripleMap optionCode) = natPar K par := by
  simp only [RelSystem.signSystem, RelSystem.double, relOfData, List.map_append, List.map_map,
    List.map_flatMap, natPar]
  congr 1
  · congr 1
    · congr 1
      · refine List.map_congr_left fun t ht => ?_
        obtain ⟨h1, h2, h3⟩ := hp t ht
        simp [tripleMap, RelSystem.liftTriple, optionCode, doubleCode, X, finLetter_val h1,
          finLetter_val h2, finLetter_val h3]
      · exact map_finRange_val (fun g => (6 * g + 1, 6 * g + 2, 6 * g + 3, false))
    · exact map_finRange_val (fun g => (6 * g + 3, 6, 6 * g + 4, false))
  · rw [← flatMap_finRange_val]
    congr 1
    funext g
    exact map_finRange_val (fun h => (6 * g.val + 1, 6 * h + 2, 6 * Nat.pair g.val h + 5, false))

theorem map_signSystem_conj (hc : Bounded K conj) (ha : a ≤ K) :
    ((relOfData K par conj).signSystem (List.finRange (K + 1)) (finLetter K a)).conj.map
      (tripleMap optionCode) = natConj K conj a := by
  simp only [RelSystem.signSystem, RelSystem.double, relOfData, List.map_append, List.map_map,
    natConj, List.map_cons, List.map_nil]
  congr 1
  · congr 1
    · exact map_finRange_val (fun g => (6, 6 * g + 1, 6 * g + 2, false))
    · refine List.map_congr_left fun t ht => ?_
      obtain ⟨h1, h2, h3⟩ := hc t ht
      simp [tripleMap, RelSystem.liftTriple, optionCode, doubleCode, X, Y, H,
        finLetter_val h1, finLetter_val h2, finLetter_val h3]
  · simp [tripleMap, optionCode, doubleCode, X, finLetter_val ha]

theorem map_triples_signSystem (hp : Bounded K par) (hc : Bounded K conj) (ha : a ≤ K) :
    ((relOfData K par conj).signSystem (List.finRange (K + 1)) (finLetter K a)).triples.map
      (tripleMap (letterCode ((relOfData K par conj).signSystem (List.finRange (K + 1))
        (finLetter K a)) optionCode)) = natTriples K par conj a := by
  set 𝓢 := (relOfData K par conj).signSystem (List.finRange (K + 1)) (finLetter K a)
  have hP := map_signSystem_par (conj := conj) (a := a) hp
  have hC := map_signSystem_conj (par := par) hc ha
  have hlen : 𝓢.conj.length = (natConj K conj a).length := by
    rw [← hC, List.length_map]
  unfold RelSystem.triples natTriples
  rw [List.map_append]
  congr 1
  · rw [← hP, List.map_map, List.map_map]
    rfl
  · rw [List.map_flatMap, ← hlen, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    congr 1
    funext κ
    have hg : (natConj K conj a).getI κ.val = tripleMap optionCode (𝓢.conj.get κ) := by
      rw [← hC, List.getI_eq_getElem _ (by rw [List.length_map]; exact κ.2), List.getElem_map]
      rfl
    rw [natEncoding, hg]
    rfl

end Data

end B0127.Groups
