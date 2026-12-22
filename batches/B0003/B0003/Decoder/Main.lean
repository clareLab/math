import B0003.Decoder.Round

namespace B0003

open Statements

theorem rounds_spec (n M D L : ℕ) (query : (Fin n → Bool) → (Fin n → Bool) → CNF)
    (compress : (Fin M → Bool) → Fin D → Bool) (hD : 1 ≤ D) (O : Oracle) :
    ∀ (ks done : List (Fin n)) (keep : List (Fin n → Bool)) (log : List QueryAnswer),
      ks.Nodup → (∀ k ∈ ks, k ∉ done) → keep.Nodup →
      (∀ v ∈ keep, ∀ i, v i = true → i ∈ done) → keep.length ≤ 2 * D ^ 2 →
      (∃ e, ((rounds n M D L query compress ks keep).run O log).2 = log ++ e ∧
          e.length ≤ ks.length * (256 * D ^ 4) ∧
          ∀ ex ∈ e, ex.1 = M ∧ ∃ p q, ex.2.1 = query p q) ∧
      ∀ (x : Fin n → Bool) (good : QueryAnswer → Prop)
        (Ttrue : (Fin n → Bool) → (Fin n → Bool) → Fin D → Bool),
        (∀ p q (j : Fin D), ¬(L ≤ j.val ∧ j.val < 2 * L) →
          Ttrue p q j = (dot p x ^^ Ttrue (fun _ => false) q j)) →
        (∀ p q (j : Fin D), (L ≤ j.val ∧ j.val < 2 * L) →
          Ttrue p q j = (dot q x ^^ Ttrue p (fun _ => false) j)) →
        (∀ p q (y : Fin M → Bool), good ⟨M, query p q, y⟩ →
          1 ≤ ∑ j, sgn (compress y j) * sgn (Ttrue p q j)) →
        (∀ ex ∈ ((rounds n M D L query compress ks keep).run O log).2, good ex) →
        prefixOf done x ∈ keep →
        prefixOf (ks ++ done) x ∈ ((rounds n M D L query compress ks keep).run O log).1 := by
  intro ks
  induction ks with
  | nil =>
    intro done keep log _ _ _ _ _
    exact ⟨⟨[], by simp [rounds, Prog.run], by simp, by simp⟩,
      fun x good Ttrue _ _ _ _ hpre => by simpa [rounds, Prog.run] using hpre⟩
  | cons k ks ih =>
    intro done keep log hks hdisj hnd hsupp hlen
    obtain ⟨⟨e1, he1, hel1, hq1⟩, hnd1, hsupp1, hlen1, hcor1⟩ := round_spec n M D L query compress
      k keep done O log hD (hdisj k List.mem_cons_self) hnd hsupp hlen
    generalize hr1 : (round n M D L query compress k keep).run O log = r1
      at he1 hnd1 hsupp1 hlen1 hcor1
    have hrun : (rounds n M D L query compress (k :: ks) keep).run O log =
        (rounds n M D L query compress ks r1.1).run O r1.2 := by
      simp only [rounds]; rw [run_bind, hr1]
    obtain ⟨⟨e2, he2, hel2, hq2⟩, hcor2⟩ := ih (k :: done) r1.1 r1.2 (List.nodup_cons.mp hks).2
      (fun k' hk' hm => (List.mem_cons.1 hm).elim (fun h => (List.nodup_cons.1 hks).1 (h ▸ hk'))
        (hdisj k' (.tail _ hk'))) hnd1 hsupp1 hlen1
    rw [hrun]
    refine ⟨⟨e1 ++ e2, by rw [he2, he1, List.append_assoc], by simp; nlinarith,
      fun ex hex => (List.mem_append.1 hex).elim (hq1 ex) (hq2 ex)⟩,
      fun x good Ttrue hl hr hg hlog hpre => ?_⟩
    convert hcor2 x good Ttrue hl hr hg hlog (hcor1 x good Ttrue hl hr hg
      (fun ex hex => hlog ex (by rw [he2]; exact List.mem_append_left _ hex)) hpre) using 1
    funext i; simp [prefixOf, or_left_comm]

theorem decodeWith_spec (n M D L : ℕ) (F : CNF) (query : (Fin n → Bool) → (Fin n → Bool) → CNF)
    (compress : (Fin M → Bool) → Fin D → Bool) (hD : 1 ≤ D) (O : Oracle) :
    ((decodeWith n M D L F query compress).run O []).2.length ≤ n * (256 * D ^ 4) ∧
    (∀ ex ∈ ((decodeWith n M D L F query compress).run O []).2,
      ex.1 = M ∧ ∃ p q, ex.2.1 = query p q) ∧
    (∀ y, ((decodeWith n M D L F query compress).run O []).1 = some y →
      holds (ext y) F = true) ∧
    ∀ (x : Fin n → Bool) (good : QueryAnswer → Prop)
      (Ttrue : (Fin n → Bool) → (Fin n → Bool) → Fin D → Bool),
      UniqueSolution n F x →
      (∀ p q (j : Fin D), ¬(L ≤ j.val ∧ j.val < 2 * L) →
        Ttrue p q j = (dot p x ^^ Ttrue (fun _ => false) q j)) →
      (∀ p q (j : Fin D), (L ≤ j.val ∧ j.val < 2 * L) →
        Ttrue p q j = (dot q x ^^ Ttrue p (fun _ => false) j)) →
      (∀ p q (y : Fin M → Bool), good ⟨M, query p q, y⟩ →
        1 ≤ ∑ j, sgn (compress y j) * sgn (Ttrue p q j)) →
      (∀ ex ∈ ((decodeWith n M D L F query compress).run O []).2, good ex) →
      ((decodeWith n M D L F query compress).run O []).1 = some x := by
  obtain ⟨⟨e, he, hel, hq⟩, hcor⟩ := rounds_spec n M D L query compress hD O (List.finRange n) []
    [fun _ => false] [] (List.nodup_finRange n) (fun k _ h => by simp at h)
    (List.nodup_singleton _) (fun v hv i hi => by simp at hv; subst hv; simp at hi)
    (by simp; nlinarith [Nat.one_le_pow 2 D hD])
  simp only [decodeWith, run_bind, Prog.run]
  refine ⟨by simpa [he] using hel, fun ex hex => hq ex (by simpa [he] using hex),
    fun y hy => (List.find?_some hy :), fun x good Ttrue hx hl hr hg hlog => ?_⟩
  have hmem := hcor x good Ttrue hl hr hg hlog (List.mem_singleton.2 rfl)
  rw [show prefixOf (List.finRange n ++ []) x = x from funext fun i => by simp [prefixOf]] at hmem
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun v => holds (ext v) F)).2 ⟨x, hmem, hx.1⟩)
  rw [hy, hx.2 y (List.find?_some hy :)]

end B0003
