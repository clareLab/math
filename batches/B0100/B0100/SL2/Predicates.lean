module

public import B0100.SL2.Data

@[expose] public section

namespace B0100

def identityCode : Nat := matCode 1 0 0 1

def xCode : Nat := matCode 0 1 28 0

def yCode : Nat := matCode 1 5 11 27

def elementCode (i : Nat) : Nat := entry elementCodes 20 i

def elementIndex (c : Nat) : Nat := entry indexTable 7 (c % indexModulus)

def memH1 (c : Nat) : Bool :=
  Nat.blt (elementIndex c) 120 && Nat.beq (elementCode (elementIndex c)) c

def memH2 (c : Nat) : Bool := memH1 (diagAutInvCode c)

def treeParent (i : Nat) : Nat := entry treeParents 7 i

def treeLetter (i : Nat) : Nat := cond (Nat.beq (entry treeLetters 1 i) 0) xCode yCode

def subgroupMask (j : Nat) : Nat := entry subgroupMasks 120 j

def inMask (j i : Nat) : Bool := Nat.beq (entry (subgroupMask j) 1 i) 1

def memSubgroup (j c : Nat) : Bool := memH1 c && inMask j (elementIndex c)

def subgroupGenerator (j t : Nat) : Nat := entry subgroupGenerators 7 (2 * j + t)

def treeEntry (j i : Nat) : Nat := entry subgroupTrees 15 (120 * j + i)

def depth (j i : Nat) : Nat := treeEntry j i / 256

def coverEntry (j i : Nat) : Nat := entry doubleCosetCover 21 (120 * j + i)

def representativeOffset (j : Nat) : Nat := entry representativeOffsets 11 j

def representativeCount (j : Nat) : Nat := representativeOffset (j + 1) - representativeOffset j

def representative (q : Nat) : Nat := entry representatives 7 q

def representativeTarget (q : Nat) : Nat := entry representativeTargets 7 q

def wordLetter (q t u : Nat) : Nat := entry (entry representativeWords 84 (2 * q + t)) 7 u

def letterCode (h l : Nat) : Nat :=
  cond (Nat.beq l 126) h (cond (Nat.beq l 127) identityCode (elementCode l))

def letterAllowed (j l : Nat) : Bool := Nat.beq l 126 || Nat.beq l 127 || inMask j l

noncomputable def wordProduct (q t h : Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) identityCode
    (fun u r => mulCode r (letterCode h (wordLetter q t u))) n

def conjugator (j : Nat) : Nat := entry conjugators 20 j

def commutatorFactor (u : Nat) : Nat := elementCode (entry commutatorFactors 7 u)

def doubleCosetRep (l : Nat) : Nat :=
  cond (Nat.beq l 0) identityCode
    (cond (Nat.beq l 1) (matCode 0 1 28 7)
      (cond (Nat.beq l 2) (matCode 0 1 28 11) (matCode 0 3 19 27)))

def rightStart (b : Nat) : Nat := cond (Nat.beq b 0) 0 (cond (Nat.beq b 1) 6 11)

def rightBlock (t : Nat) : Nat := cond (Nat.blt t 6) 0 1

def rightRep (t : Nat) : Nat :=
  mulCode (elementCode (entry rightCosetReps 7 t)) (invCode (doubleCosetRep (3 * rightBlock t)))

def leftStart (b : Nat) : Nat :=
  cond (Nat.beq b 0) 0 (cond (Nat.beq b 1) 6 (cond (Nat.beq b 2) 26 (cond (Nat.beq b 3) 36 41)))

def leftBlock (s : Nat) : Nat :=
  cond (Nat.blt s 6) 0 (cond (Nat.blt s 26) 1 (cond (Nat.blt s 36) 2 3))

def leftRep (s : Nat) : Nat :=
  mulCode (diagAutCode (elementCode (entry leftCosetReps 7 s))) (doubleCosetRep (leftBlock s))

def rightSign (t : Nat) : Int := cond (Nat.blt t 6) 1 (-1)

def leftSign (s : Nat) : Int := cond (Nat.blt s 6 || Nat.ble 26 s) 1 (-1)

def leftClassRep (b : Nat) : Nat := entry leftClassReps 20 b

def leftClass (t s : Nat) : Nat := entry leftClasses 9 (41 * t + s)

def rightClassRep (b : Nat) : Nat := entry rightClassReps 20 b

def rightClass (t s : Nat) : Nat := entry rightClasses 9 (41 * t + s)

noncomputable def elementsValid : Bool := allBelow (fun i => codeValid (elementCode i)) 120

noncomputable def indexCorrect : Bool :=
  allBelow (fun i => Nat.beq (elementIndex (elementCode i)) i) 120

noncomputable def treeCorrect : Bool :=
  Nat.beq (elementCode 0) identityCode &&
    allBelow (fun i => Nat.beq i 0 || (Nat.blt (treeParent i) i &&
      Nat.beq (mulCode (elementCode (treeParent i)) (treeLetter i)) (elementCode i))) 120

noncomputable def generatorClosed : Bool :=
  allBelow (fun i => memH1 (mulCode (elementCode i) xCode) &&
    memH1 (mulCode (elementCode i) (invCode xCode)) &&
    memH1 (mulCode (elementCode i) yCode) &&
    memH1 (mulCode (elementCode i) (invCode yCode))) 120

def nonConjugateAt (c : Nat) : Bool :=
  !codeValid c || !(memH2 (conjCode c xCode) && memH2 (conjCode c yCode))

noncomputable def nonConjugateRange (d : Nat) : Bool :=
  allBelow (fun c => nonConjugateAt (c + 24389 * d)) 24389

def treeStep (j i : Nat) : Bool :=
  inMask j (treeEntry j i % 128) && Nat.blt (depth j (treeEntry j i % 128)) (depth j i) &&
    Nat.blt (subgroupGenerator j (treeEntry j i / 128 % 2)) 120 &&
    Nat.beq (mulCode (elementCode (treeEntry j i % 128))
      (elementCode (subgroupGenerator j (treeEntry j i / 128 % 2)))) (elementCode i)

noncomputable def subgroupTreesCorrect : Bool :=
  allBelow (fun j => allBelow (fun i => !inMask j i || Nat.beq i 0 || treeStep j i) 120) 76

def coverStep (j i : Nat) : Bool :=
  Nat.blt (coverEntry j i % 128) (representativeCount j) &&
    inMask j (coverEntry j i / 128 % 128) && inMask j (coverEntry j i / 16384) &&
    Nat.beq (mulCode (mulCode (elementCode (coverEntry j i / 128 % 128))
      (elementCode (representative (representativeOffset j + coverEntry j i % 128))))
      (elementCode (coverEntry j i / 16384))) (elementCode i)

noncomputable def coverCorrect : Bool :=
  allBelow (fun j => allBelow (fun i => inMask j i || coverStep j i) 120) 75

noncomputable def wordCorrect (j q t k : Nat) : Bool :=
  Nat.ble 120 (subgroupGenerator k t) ||
    (allBelow (fun u => letterAllowed j (wordLetter q t u)) 12 &&
      Nat.beq (wordProduct q t (elementCode (representative q)) 12)
        (elementCode (subgroupGenerator k t)))

noncomputable def representativeStep (j q : Nat) : Bool :=
  Nat.blt (representative q) 120 && Nat.blt j (representativeTarget q) &&
    Nat.blt (representativeTarget q) 76 && wordCorrect j q 0 (representativeTarget q) &&
    wordCorrect j q 1 (representativeTarget q)

noncomputable def representativesCorrect : Bool :=
  allBelow (fun j => allBelow (fun r => representativeStep j (representativeOffset j + r))
    (representativeCount j)) 75

noncomputable def conjugatorsCorrect : Bool :=
  allBelow (fun j => codeValid (conjugator j) && allBelow (fun t =>
    Nat.ble 120 (subgroupGenerator j t) ||
      memSubgroup j
        (diagAutInvCode (conjCode (conjugator j) (elementCode (subgroupGenerator j t)))))
    2) 75

def generatorsCorrect : Bool :=
  Nat.ble 120 (subgroupGenerator 0 0) && Nat.ble 120 (subgroupGenerator 0 1) &&
    Nat.beq (elementCode (subgroupGenerator 75 0)) xCode &&
    Nat.beq (elementCode (subgroupGenerator 75 1)) yCode &&
    Nat.blt (subgroupGenerator 75 0) 120 && Nat.blt (subgroupGenerator 75 1) 120

noncomputable def commutatorsCorrect : Bool :=
  Nat.beq (mulCode (commCode (commutatorFactor 0) (commutatorFactor 1))
    (commCode (commutatorFactor 2) (commutatorFactor 3))) xCode &&
  Nat.beq (mulCode (commCode (commutatorFactor 4) (commutatorFactor 5))
    (commCode (commutatorFactor 6) (commutatorFactor 7))) yCode &&
  allBelow (fun u => Nat.blt (entry commutatorFactors 7 u) 120) 8

noncomputable def rightCoverCorrect : Bool :=
  allBelow (fun b => allBelow (fun i =>
    Nat.blt (entry rightCosetCover 3 (120 * b + i)) (rightStart (b + 1) - rightStart b) &&
      memH2 (mulCode (invCode (rightRep (rightStart b + entry rightCosetCover 3 (120 * b + i))))
        (mulCode (elementCode i) (invCode (doubleCosetRep (3 * b)))))) 120) 2

noncomputable def rightDistinct : Bool :=
  allBelow (fun t => Nat.blt (entry rightCosetReps 7 t) 120 && allBelow (fun t' =>
    Nat.beq t t' || !memH2 (mulCode (invCode (rightRep t)) (rightRep t'))) 11) 11

noncomputable def leftCoverCorrect : Bool :=
  allBelow (fun b => allBelow (fun i =>
    Nat.blt (entry leftCosetCover 5 (120 * b + i)) (leftStart (b + 1) - leftStart b) &&
      memH1 (mulCode (invCode (leftRep (leftStart b + entry leftCosetCover 5 (120 * b + i))))
        (mulCode (diagAutCode (elementCode i)) (doubleCosetRep b)))) 120) 4

noncomputable def leftDistinct : Bool :=
  allBelow (fun s => Nat.blt (entry leftCosetReps 7 s) 120 && allBelow (fun s' =>
    Nat.beq s s' || !memH1 (mulCode (invCode (leftRep s)) (leftRep s'))) 41) 41

noncomputable def leftClassesCorrect : Bool :=
  Nat.beq (leftClassRep 0) identityCode &&
    allBelow (fun t => allBelow (fun s => Nat.blt (leftClass t s) leftClassCount &&
      memH1 (mulCode (invCode (mulCode (rightRep t) (leftRep s))) (leftClassRep (leftClass t s))))
      41) 11

noncomputable def leftCoefficients : Bool :=
  allBelow (fun b => decide (sumBelow (fun t => sumBelow (fun s =>
    cond (Nat.beq (leftClass t s) b) (rightSign t * leftSign s) 0) 41) 11 =
      cond (Nat.beq b 0) 1 0)) leftClassCount

noncomputable def rightClassesCorrect : Bool :=
  Nat.beq (rightClassRep 0) identityCode &&
    allBelow (fun t => allBelow (fun s => Nat.blt (rightClass t s) rightClassCount &&
      memH2 (mulCode (invCode (mulCode (leftRep s) (rightRep t)))
        (rightClassRep (rightClass t s)))) 41) 11

noncomputable def rightCoefficients : Bool :=
  allBelow (fun b => decide (sumBelow (fun t => sumBelow (fun s =>
    cond (Nat.beq (rightClass t s) b) (rightSign t * leftSign s) 0) 41) 11 =
      cond (Nat.beq b 0) 1 0)) rightClassCount

noncomputable def representativesValid : Bool :=
  allBelow (fun l => codeValid (doubleCosetRep l)) 4 &&
    allBelow (fun b => codeValid (leftClassRep b)) leftClassCount &&
    allBelow (fun b => codeValid (rightClassRep b)) rightClassCount

end B0100
