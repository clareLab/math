module

public import B0053.Pullback
public import B0053.Rounds

@[expose] public section

namespace B0053

variable {n n' : ℕ}

theorem operator_mono (k : ℕ) {S T : Family n} (h : Subfamily S T) :
    Subfamily (operator k S) (operator k T) := by
  rintro C s ⟨hs, he, hf⟩
  refine ⟨h C s hs, integerExtendable_mono h he, fun hC x => ?_⟩
  obtain ⟨s', hs', e⟩ := hf hC x
  exact ⟨s', h _ s' hs', e⟩

theorem operator_iterate_sub (F : CNF n) (k : ℕ) :
    ∀ r, Subfamily ((operator k)^[r] (partialSolutions F k)) (partialSolutions F k)
  | 0 => fun _ _ h => h
  | r + 1 => fun U s h => by
    rw [Function.iterate_succ_apply'] at h
    exact operator_iterate_sub F k r U s h.1

theorem rounds_sub_operator_iterate (F : CNF n) (k : ℕ) :
    ∀ r, Subfamily (rounds F k r) ((operator k)^[r] (partialSolutions F k))
  | 0 => fun U s h => closure_sub k _ U s h
  | r + 1 => fun C s h => by
    rw [Function.iterate_succ_apply']
    have ih := rounds_sub_operator_iterate F k r
    have h1 := closure_sub k _ C s h
    refine ⟨ih C s h1.1, integerExtendable_mono ih h1.2, fun hC x => ?_⟩
    obtain ⟨s', hs', e⟩ := (rounds_consistent F k (r + 1)).2 C s h hC x
    exact ⟨s', ih _ s' (rounds_antitone F k r _ s' hs'), e⟩

theorem family_transport {W W' : Finset (Fin n)} (h : W' = W) {S : Family n} {s : Partial W}
    (hs : S W s) : S W' (fun y => s ⟨y.1, h ▸ y.2⟩) := by
  subst h
  exact hs

theorem pullSystem_pinned (e : Fin n ↪ Fin n') {r : System n'} {U : Finset (Fin n)}
    {s : Partial (U.map e)} (hp : ∀ t, r (U.map e) t = if t = s then 1 else 0) :
    ∀ t, pullSystem e r U t = if t = pull e U s then 1 else 0 := by
  intro t
  unfold pullSystem push
  simp only [hp]
  rw [Finset.sum_eq_single s]
  · by_cases h : pull e U s = t
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [hb]
  · simp

theorem pullback_operator (e : Fin n ↪ Fin n') (k : ℕ) (S : Family n') :
    Subfamily (pullback e (operator k S)) (operator k (pullback e S)) := by
  rintro U s ⟨s', ⟨hs', he, hf⟩, rfl⟩
  refine ⟨⟨s', hs', rfl⟩, ?_, fun hU x => ?_⟩
  · obtain ⟨r, hr, hp, hc⟩ := exists_compatible_of_integerExtendable he
    exact integerExtendable_of_inclusions (pullSystem e r) (pullSystem_supported e hr)
      (pullSystem_pinned e hp) (pullSystem_compatible e hc)
  · have hUe : (U.map e).card < k := by rw [Finset.card_map]; exact hU
    obtain ⟨s'', hs'', hr⟩ := hf hUe (e x)
    have h : (insert x U).map e = insert (e x) (U.map e) := Finset.map_insert e x U
    refine ⟨pull e (insert x U) (fun y => s'' ⟨y.1, h ▸ y.2⟩),
      ⟨_, family_transport h hs'', rfl⟩, ?_⟩
    funext y
    have hy : e y.1 ∈ U.map e := Finset.mem_map_of_mem e y.2
    exact congrFun hr ⟨e y.1, hy⟩

theorem pullback_operator_iterate (e : Fin n ↪ Fin n') {F : CNF n} {F' : CNF n'} (k : ℕ)
    (hF : ∀ c ∈ F, c.map (fun l => (e l.1, l.2)) ∈ F') :
    ∀ r, Subfamily (pullback e ((operator k)^[r] (partialSolutions F' k)))
      ((operator k)^[r] (partialSolutions F k))
  | 0 => pullback_partialSolutions e hF
  | r + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact fun U s h => operator_mono k (pullback_operator_iterate e k hF r) U s
      (pullback_operator e k _ U s h)

end B0053
