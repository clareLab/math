module

public import B0198.Moment.Cube.GlobalInterpolant

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

theorem residueMap_one_of_mem {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {x : Residue D T n}
    (hx : x ∈ powerMultiples (Residue D T n) r) : residueMap D T n 1 x = 0 := by
  obtain ⟨y, rfl⟩ := mem_powerMultiples.mp hx
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  change residueMapHom (T := T) hn _ = 0
  rw [map_nsmul, pow_succ, mul_smul, two_nsmul, residue_add_self, smul_zero]

theorem residue_zero_smul' (x : Residue D T 1) : (0 : ZMod 2) • x = 0 := zero_nsmul x

theorem residue_one_smul' (x : Residue D T 1) : (1 : ZMod 2) • x = x := one_nsmul x

theorem prefix_zero_smul' (s : PrefixRing D T k) : (0 : ZMod 2) • s = 0 :=
  funext fun e => residue_zero_smul' (s e)

theorem prefix_one_smul' (s : PrefixRing D T k) : (1 : ZMod 2) • s = s :=
  funext fun e => residue_one_smul' (s e)

theorem residueMap_one_twisted (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {n : ℕ} (hn : 1 ≤ n)
    (a : SquareClass D.F) (g : Gal(D.L/D.F)) (z : Residue D T n) :
    residueMap D T n 1 (twistedAction D T n a g z) =
      residueAction D T 1 g (residueMap D T n 1 z) := by
  rw [residueMap_twistedAction hT hn]
  unfold twistedAction
  rcases Int.units_eq_one_or (quadraticCharacter D.L a g) with h | h <;> rw [h]
  · simp
  · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact neg_eq_self_one _

theorem zmod_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmod_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

theorem eq_of_sub_eq_double {x y z : Residue D T 1} (h : x - y = z + z) : x = y :=
  sub_eq_zero.mp (h.trans (residue_add_self z))

theorem coefficient_sliceSum (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {n : ℕ} (hn : 1 ≤ n)
    (a₀ : SquareClass D.F) (w : Local.CubeGroup k) (g : Gal(D.L/D.F))
    (x : Local.GroupRing D T k n) (e : Fin k → ZMod 2) :
    residueMap D T n 1 (sliceSum (Local.groupRingAction a₀ w g x) e) =
      residueAction D T 1 g (residueMap D T n 1 (sliceSum x (e + w.1))) := by
  obtain ⟨w₁, wa, wb⟩ := w
  have ra := residueMap_add (T := T) hn
  have rt := residueMap_one_twisted hT hn a₀ g
  have sa := residueAction_add hT 1 g
  rcases zmod_two_cases wa with rfl | rfl <;> rcases zmod_two_cases wb with rfl | rfl <;>
    simp only [sliceSum, Local.groupRingAction, Prod.mk_add_mk, add_zero, zero_add,
      zmod_one_add_one, ra, rt, sa] <;> abel

theorem coefficient_sliceA (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {n : ℕ} (hn : 1 ≤ n)
    (a₀ : SquareClass D.F) (w : Local.CubeGroup k) (g : Gal(D.L/D.F))
    (x : Local.GroupRing D T k n) (e : Fin k → ZMod 2) :
    residueMap D T n 1 (sliceA (Local.groupRingAction a₀ w g x) e) =
      if w.2.1 = 1 then residueAction D T 1 g (residueMap D T n 1 (sliceSum x (e + w.1))) -
        residueAction D T 1 g (residueMap D T n 1 (sliceA x (e + w.1)))
      else residueAction D T 1 g (residueMap D T n 1 (sliceA x (e + w.1))) := by
  obtain ⟨w₁, wa, wb⟩ := w
  have ra := residueMap_add (T := T) hn
  have rt := residueMap_one_twisted hT hn a₀ g
  have sa := residueAction_add hT 1 g
  rcases zmod_two_cases wa with rfl | rfl <;> rcases zmod_two_cases wb with rfl | rfl <;>
    simp only [sliceA, sliceSum, Local.groupRingAction, Prod.mk_add_mk, add_zero, zero_add,
      zmod_one_add_one, ra, rt, sa, zmod_zero_ne_one, ↓reduceIte] <;> abel

theorem coefficient_sliceB (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {n : ℕ} (hn : 1 ≤ n)
    (a₀ : SquareClass D.F) (w : Local.CubeGroup k) (g : Gal(D.L/D.F))
    (x : Local.GroupRing D T k n) (e : Fin k → ZMod 2) :
    residueMap D T n 1 (sliceB (Local.groupRingAction a₀ w g x) e) =
      if w.2.2 = 1 then residueAction D T 1 g (residueMap D T n 1 (sliceSum x (e + w.1))) -
        residueAction D T 1 g (residueMap D T n 1 (sliceB x (e + w.1)))
      else residueAction D T 1 g (residueMap D T n 1 (sliceB x (e + w.1))) := by
  obtain ⟨w₁, wa, wb⟩ := w
  have ra := residueMap_add (T := T) hn
  have rt := residueMap_one_twisted hT hn a₀ g
  have sa := residueAction_add hT 1 g
  rcases zmod_two_cases wa with rfl | rfl <;> rcases zmod_two_cases wb with rfl | rfl <;>
    simp only [sliceB, sliceSum, Local.groupRingAction, Prod.mk_add_mk, add_zero, zero_add,
      zmod_one_add_one, ra, rt, sa, zmod_zero_ne_one, ↓reduceIte] <;> abel

theorem ite_sub_eq_add (u : ZMod 2) (x y : Residue D T 1) :
    (if u = 1 then x - y else y) = y + u • x := by
  rcases zmod_two_cases u with rfl | rfl
  · rw [ite_eq_right zmod_zero_ne_one, residue_zero_smul', add_zero]
  · rw [ite_eq_left rfl, residue_one_smul', sub_eq_add_neg, neg_eq_self_one, add_comm]

theorem sliceSum_add_sub {n : ℕ} (x y z : Local.GroupRing D T k n) (e : Fin k → ZMod 2) :
    sliceSum (x + y - z) e = sliceSum x e + sliceSum y e - sliceSum z e := by
  simp only [sliceSum, Pi.add_apply, Pi.sub_apply]
  abel

theorem sliceA_add_sub {n : ℕ} (x y z : Local.GroupRing D T k n) (e : Fin k → ZMod 2) :
    sliceA (x + y - z) e = sliceA x e + sliceA y e - sliceA z e := by
  simp only [sliceA, Pi.add_apply, Pi.sub_apply]
  abel

theorem sliceB_add_sub {n : ℕ} (x y z : Local.GroupRing D T k n) (e : Fin k → ZMod 2) :
    sliceB (x + y - z) e = sliceB x e + sliceB y e - sliceB z e := by
  simp only [sliceB, Pi.add_apply, Pi.sub_apply]
  abel

theorem prefixAction_add' (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (g : Gal(D.L/D.F)) (s t : PrefixRing D T k) :
    prefixAction D T η g (s + t) = prefixAction D T η g s + prefixAction D T η g t := by
  funext e
  exact residueAction_add hT 1 g _ _

theorem prefixAction_smul' (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (g : Gal(D.L/D.F)) (u : ZMod 2) (s : PrefixRing D T k) :
    prefixAction D T η g (u • s) = u • prefixAction D T η g s := by
  rcases zmod_two_cases u with rfl | rfl
  · rw [prefix_zero_smul', prefix_zero_smul']
    funext e
    exact (map_zero (residueHom hT 1 g) : _)
  · rw [prefix_one_smul', prefix_one_smul']

theorem monomialCoefficient_smul' (I : Finset (Fin k)) (u : ZMod 2) (s : PrefixRing D T k) :
    monomialCoefficient I (u • s) = u • monomialCoefficient I s := by
  rcases zmod_two_cases u with rfl | rfl
  · rw [prefix_zero_smul', residue_zero_smul']
    unfold monomialCoefficient
    simp
  · rw [prefix_one_smul', residue_one_smul']

theorem coefficient_target_crossed (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (d : LowDatum D)
    (hd : d.lattice = T) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (Z : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)) (g h : Gal(D.L/D.F))
    (hf : f (g * h) = f g + prefixAction D d.lattice η g (f h))
    (hZ : Z (g * h) = Z g + extensionAction d η f g (Z h)) :
    (Z (g * h)).2.1 + (Z (g * h)).2.2 • f (g * h) =
      ((Z g).2.1 + (Z g).2.2 • f g) +
        prefixAction D d.lattice η g ((Z h).2.1 + (Z h).2.2 • f h) +
          (Z g).2.2 • prefixAction D d.lattice η g (f h) := by
  subst hd
  have h1 : (Z (g * h)).2.1 =
      (Z g).2.1 + (prefixAction D d.lattice η g (Z h).2.1 + (Z h).2.2 • f g) := by
    rw [hZ]
    rfl
  have h2 : (Z (g * h)).2.2 = (Z g).2.2 + (Z h).2.2 := by
    rw [hZ]
    rfl
  rw [h1, h2, hf, prefixAction_add' hT, prefixAction_smul' hT]
  generalize (Z g).2.1 = A
  generalize prefixAction D d.lattice η g (Z h).2.1 = B
  generalize f g = F
  generalize prefixAction D d.lattice η g (f h) = P
  generalize (Z g).2.2 = u
  generalize (Z h).2.2 = v
  rcases zmod_two_cases u with rfl | rfl <;> rcases zmod_two_cases v with rfl | rfl <;>
    simp only [prefix_zero_smul', prefix_one_smul', add_zero, zero_add, zmod_one_add_one]
  · funext e
    simp only [Pi.add_apply]
    exact eq_of_sub_eq_double (z := F e) (by abel)
  · abel
  · funext e
    simp only [Pi.add_apply]
    exact eq_of_sub_eq_double (z := -P e) (by abel)

end B0198.Moment.Cube
