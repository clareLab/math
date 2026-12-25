module

public import B0015.Registers.Pack

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

theorem Ex.Bd_mono : ∀ (e : Ex) (L : ℕ → List ℕ) (X Y : ℕ) (β : List ℕ), e.Bd L X β → X ≤ Y →
    e.Bd L Y β
  | .num _, _, _, _, _, h, hXY => le_trans h hXY
  | .bv _, _, _, _, _, h, hXY => le_trans h hXY
  | .bin _ a b, L, X, Y, β, h, hXY =>
      ⟨Ex.Bd_mono a L X Y β h.1 hXY, Ex.Bd_mono b L X Y β h.2.1 hXY, le_trans h.2.2 hXY⟩
  | .ifz c a b, L, X, Y, β, h, hXY => by
      refine ⟨Ex.Bd_mono c L X Y β h.1 hXY, ?_⟩
      have h2 := h.2
      split_ifs at h2 ⊢
      · exact Ex.Bd_mono a L X Y β h2 hXY
      · exact Ex.Bd_mono b L X Y β h2 hXY
  | .get _ a, L, X, Y, β, h, hXY => ⟨Ex.Bd_mono a L X Y β h.1 hXY, le_trans h.2 hXY⟩
  | .idx _ a, L, X, Y, β, h, hXY => ⟨Ex.Bd_mono a L X Y β h.1 hXY, le_trans h.2 hXY⟩
  | .len _, _, _, _, _, h, hXY => le_trans h hXY
  | .fold n z f, L, X, Y, β, h, hXY => by
      obtain ⟨hn, hz, I, h0, hI, hf⟩ := h
      exact ⟨Ex.Bd_mono n L X Y β hn hXY, Ex.Bd_mono z L X Y β hz hXY, I, h0,
        fun i a ha => le_trans (hI i a ha) hXY,
        fun i hi a ha => ⟨Ex.Bd_mono f L X Y _ (hf i hi a ha).1 hXY, (hf i hi a ha).2⟩⟩

theorem Gen.Bd_mono : ∀ (g : Gen) (L : ℕ → List ℕ) (X Y : ℕ) (β : List ℕ), g.Bd L X β →
    X ≤ Y → g.Bd L Y β
  | .nil, _, _, _, _, _, _ => trivial
  | .push a, L, X, Y, β, h, hXY => Ex.Bd_mono a L X Y β h hXY
  | .app g h, L, X, Y, β, hb, hXY =>
      ⟨Gen.Bd_mono g L X Y β hb.1 hXY, Gen.Bd_mono h L X Y β hb.2 hXY⟩
  | .loop n g, L, X, Y, β, h, hXY =>
      ⟨Ex.Bd_mono n L X Y β h.1 hXY, fun i hi => Gen.Bd_mono g L X Y _ (h.2 i hi) hXY⟩
  | .ifz c g h, L, X, Y, β, hb, hXY => by
      refine ⟨Ex.Bd_mono c L X Y β hb.1 hXY, ?_⟩
      have h2 := hb.2
      split_ifs at h2 ⊢
      · exact Gen.Bd_mono g L X Y β h2 hXY
      · exact Gen.Bd_mono h L X Y β h2 hXY
  | .lett a g, L, X, Y, β, h, hXY =>
      ⟨Ex.Bd_mono a L X Y β h.1 hXY, Gen.Bd_mono g L X Y _ h.2 hXY⟩

def EnvBound (β : List ℕ) (V : ℕ) : Prop := ∀ x ∈ β, x ≤ V

def ListBound (L : ℕ → List ℕ) (V : ℕ) : Prop := ∀ q, (encNats (L q)).length ≤ V

def Ex.Good (e : Ex) (p : Polynomial ℕ) : Prop :=
  ∀ V L β, EnvBound β V → ListBound L V → e.Bd L (p.eval V) β

def Gen.Good (g : Gen) (p : Polynomial ℕ) : Prop :=
  ∀ V L β, EnvBound β V → ListBound L V → g.Bd L (p.eval V) β

theorem pmono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y :=
  Comp.eval_mono_nat p h

theorem EnvBound.mono {β : List ℕ} {V W : ℕ} (h : EnvBound β V) (hVW : V ≤ W) : EnvBound β W :=
  fun x hx => le_trans (h x hx) hVW

theorem ListBound.mono {L : ℕ → List ℕ} {V W : ℕ} (h : ListBound L V) (hVW : V ≤
    W) : ListBound L W :=
  fun q => le_trans (h q) hVW

theorem EnvBound.cons {β : List ℕ} {V x : ℕ} (h : EnvBound β V) (hx : x ≤ V) : EnvBound
    (x :: β) V := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact h y hy

theorem EnvBound.getD {β : List ℕ} {V : ℕ} (h : EnvBound β V) (i : ℕ) : β.getD i 0 ≤ V := by
  rw [List.getD_eq_getElem?_getD]
  cases e : β[i]? with
  | none => simp
  | some v => exact h v (List.mem_of_getElem? e)

theorem Ex.Good.mono {e : Ex} {p q : Polynomial ℕ} (h : e.Good p) (hpq : ∀ V, p.eval V ≤ q.eval V) :
    e.Good q :=
  fun V L β hβ hL => Ex.Bd_mono e L _ _ β (h V L β hβ hL) (hpq V)

theorem Gen.Good.mono {g : Gen} {p q : Polynomial ℕ} (h : g.Good p)
    (hpq : ∀ V, p.eval V ≤ q.eval V) : g.Good q :=
  fun V L β hβ hL => Gen.Bd_mono g L _ _ β (h V L β hβ hL) (hpq V)

theorem Ex.Good.sem_le {e : Ex} {p : Polynomial ℕ} (h : e.Good p) {V : ℕ} {L : ℕ → List ℕ}
    {β : List ℕ} (hβ : EnvBound β V) (hL : ListBound L V) : e.sem L β ≤ p.eval V :=
  Ex.sem_le e L _ β (h V L β hβ hL)

theorem good_num (c : ℕ) : (Ex.num c).Good (C c) := fun _ _ _ _ _ => by
  simp [Ex.Bd]

theorem good_bv (i : ℕ) : (Ex.bv i).Good X := fun V _ β hβ _ => by
  simpa [Ex.Bd] using hβ.getD i

theorem pair_le (x y : ℕ) : Nat.pair x y ≤ (x + y + 1) ^ 2 := by
  unfold Nat.pair
  split_ifs <;> nlinarith

noncomputable def opP (pa pb : Polynomial ℕ) : Polynomial ℕ := pa + pb + pa * pb + (pa + pb + 1) ^ 2

theorem good_bin (o : Op) {a b : Ex} {pa pb : Polynomial ℕ} (ha : a.Good pa) (hb : b.Good pb) :
    (Ex.bin o a b).Good (opP pa pb) := by
  intro V L β hβ hL
  have h1 := ha V L β hβ hL
  have h2 := hb V L β hβ hL
  have v1 := Ex.sem_le a L _ β h1
  have v2 := Ex.sem_le b L _ β h2
  have e : (opP pa pb).eval V = pa.eval V + pb.eval V + pa.eval V * pb.eval V +
      (pa.eval V + pb.eval V + 1) ^ 2 := by simp [opP]
  refine ⟨Ex.Bd_mono a L _ _ β h1 (by rw [e]; omega), Ex.Bd_mono b L _ _ β h2 (by rw [e]; omega),
    ?_⟩
  rw [e]
  have m1 : a.sem L β * b.sem L β ≤ pa.eval V * pb.eval V := Nat.mul_le_mul v1 v2
  have m2 := pair_le (a.sem L β) (b.sem L β)
  have m3 : (a.sem L β + b.sem L β + 1) ^ 2 ≤ (pa.eval V + pb.eval V + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  cases o <;> simp only [Op.ap] <;> omega

theorem good_ifz {c a b : Ex} {pc pa pb : Polynomial ℕ} (hc : c.Good pc) (ha : a.Good pa)
    (hb : b.Good pb) : (Ex.ifz c a b).Good (pc + pa + pb) := by
  intro V L β hβ hL
  refine ⟨Ex.Bd_mono c L _ _ β (hc V L β hβ hL) (by simp only [eval_add]; omega), ?_⟩
  split_ifs
  · exact Ex.Bd_mono a L _ _ β (ha V L β hβ hL) (by simp only [eval_add]; omega)
  · exact Ex.Bd_mono b L _ _ β (hb V L β hβ hL) (by simp only [eval_add]; omega)

theorem good_get (q : ℕ) {a : Ex} {pa : Polynomial ℕ} (ha : a.Good pa) :
    (Ex.get q a).Good (pa + X) := by
  intro V L β hβ hL
  exact ⟨Ex.Bd_mono a L _ _ β (ha V L β hβ hL) (by simp), le_trans (hL q) (by simp)⟩

theorem good_idx (q : ℕ) {a : Ex} {pa : Polynomial ℕ} (ha : a.Good pa) :
    (Ex.idx q a).Good (pa + X) := by
  intro V L β hβ hL
  exact ⟨Ex.Bd_mono a L _ _ β (ha V L β hβ hL) (by simp), le_trans (hL q) (by simp)⟩

theorem good_len (q : ℕ) : (Ex.len q).Good X := fun V L _ _ hL => by
  simpa [Ex.Bd] using hL q

theorem good_fold {n z f : Ex} {pn pz pf : Polynomial ℕ} (hn : n.Good pn) (hz : z.Good pz)
    (hf : f.Good pf) (B : Polynomial ℕ)
    (hinv : ∀ V L β, EnvBound β V → ListBound L V → ∃ I : ℕ → ℕ → Prop, I (n.sem L β) (z.sem L β) ∧
      (∀ i a, I i a → a ≤ B.eval V) ∧
      ∀ i < n.sem L β, ∀ a, I (i + 1) a → I i (f.sem L (i :: a :: β))) :
    (Ex.fold n z f).Good (pn + pz + B + pf.comp (X + pn + B)) := by
  intro V L β hβ hL
  obtain ⟨I, h0, hI, hs⟩ := hinv V L β hβ hL
  have e : (pn + pz + B + pf.comp (X + pn + B)).eval V =
      pn.eval V + pz.eval V + B.eval V + pf.eval (V + pn.eval V + B.eval V) := by
    simp [eval_comp]
  have h1 := hn V L β hβ hL
  have vn := Ex.sem_le n L _ β h1
  refine ⟨Ex.Bd_mono n L _ _ β h1 (by rw [e]; omega),
    Ex.Bd_mono z L _ _ β (hz V L β hβ hL) (by rw [e]; omega), I, h0,
    fun i a ha => le_trans (hI i a ha) (by rw [e]; omega), fun i hi a ha => ⟨?_, hs i hi a ha⟩⟩
  have ha' := hI _ a ha
  have hV : V ≤ V + pn.eval V + B.eval V := by omega
  refine Ex.Bd_mono f L _ _ _ (hf (V + pn.eval V + B.eval V) L _ ?_ (hL.mono hV))
    (by rw [e]; omega)
  exact ((hβ.mono hV).cons (by omega)).cons (by omega)

theorem ggood_nil : Gen.nil.Good 0 := fun _ _ _ _ _ => trivial

theorem ggood_push {a : Ex} {pa : Polynomial ℕ} (ha : a.Good pa) : (Gen.push a).Good pa := ha

theorem ggood_app {g h : Gen} {pg ph : Polynomial ℕ} (hg : g.Good pg) (hh : h.Good ph) :
    (Gen.app g h).Good (pg + ph) := fun V L β hβ hL =>
  ⟨Gen.Bd_mono g L _ _ β (hg V L β hβ hL) (by simp),
    Gen.Bd_mono h L _ _ β (hh V L β hβ hL) (by simp)⟩

theorem ggood_loop {n : Ex} {g : Gen} {pn pg : Polynomial ℕ} (hn : n.Good pn) (hg : g.Good pg) :
    (Gen.loop n g).Good (pn + pg.comp (X + pn)) := by
  intro V L β hβ hL
  have h1 := hn V L β hβ hL
  have vn := Ex.sem_le n L _ β h1
  refine ⟨Ex.Bd_mono n L _ _ β h1 (by simp), fun i hi => ?_⟩
  have hV : V ≤ V + pn.eval V := by omega
  refine Gen.Bd_mono g L _ _ _ (hg (V + pn.eval V) L _ ((hβ.mono hV).cons (by omega))
    (hL.mono hV)) (by simp [eval_comp])

theorem ggood_ifz {c : Ex} {g h : Gen} {pc pg ph : Polynomial ℕ} (hc : c.Good pc)
    (hg : g.Good pg) (hh : h.Good ph) : (Gen.ifz c g h).Good (pc + pg + ph) := by
  intro V L β hβ hL
  refine ⟨Ex.Bd_mono c L _ _ β (hc V L β hβ hL) (by simp only [eval_add]; omega), ?_⟩
  split_ifs
  · exact Gen.Bd_mono g L _ _ β (hg V L β hβ hL) (by simp only [eval_add]; omega)
  · exact Gen.Bd_mono h L _ _ β (hh V L β hβ hL) (by simp only [eval_add]; omega)

theorem ggood_lett {a : Ex} {g : Gen} {pa pg : Polynomial ℕ} (ha : a.Good pa) (hg : g.Good pg) :
    (Gen.lett a g).Good (pa + pg.comp (X + pa)) := by
  intro V L β hβ hL
  have h1 := ha V L β hβ hL
  have va := Ex.sem_le a L _ β h1
  refine ⟨Ex.Bd_mono a L _ _ β h1 (by simp), ?_⟩
  have hV : V ≤ V + pa.eval V := by omega
  refine Gen.Bd_mono g L _ _ _ (hg (V + pa.eval V) L _ ((hβ.mono hV).cons (by omega))
    (hL.mono hV)) (by simp [eval_comp])

theorem PolyMap.of_good {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (g : Gen) (p : Polynomial ℕ) (hg : g.Good p)
    (hf : ∀ x, g.sem (inL (sx x)) [] = sy (f x)) : PolyMap sx sy f := by
  refine PolyMap.of_gen g p (fun l => hg _ _ [] (fun _ h => by simp at h) (fun q => ?_)) hf
  simp only [inL]
  split_ifs
  · exact le_rfl
  · simp [encNats_nil]

end B0015.Poly
