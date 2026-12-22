module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent27648 : Window (ConsistentMod acceptor dfa residue 3 30590) 27648 27672 :=
  window (by decide +kernel)

theorem consistent27672 : Window (ConsistentMod acceptor dfa residue 3 30590) 27672 27696 :=
  window (by decide +kernel)

theorem consistent27696 : Window (ConsistentMod acceptor dfa residue 3 30590) 27696 27720 :=
  window (by decide +kernel)

theorem consistent27720 : Window (ConsistentMod acceptor dfa residue 3 30590) 27720 27744 :=
  window (by decide +kernel)

theorem consistent27744 : Window (ConsistentMod acceptor dfa residue 3 30590) 27744 27768 :=
  window (by decide +kernel)

theorem consistent27768 : Window (ConsistentMod acceptor dfa residue 3 30590) 27768 27792 :=
  window (by decide +kernel)

theorem consistent27792 : Window (ConsistentMod acceptor dfa residue 3 30590) 27792 27816 :=
  window (by decide +kernel)

theorem consistent27816 : Window (ConsistentMod acceptor dfa residue 3 30590) 27816 27840 :=
  window (by decide +kernel)

theorem consistent27840 : Window (ConsistentMod acceptor dfa residue 3 30590) 27840 27864 :=
  window (by decide +kernel)

theorem consistent27864 : Window (ConsistentMod acceptor dfa residue 3 30590) 27864 27888 :=
  window (by decide +kernel)

theorem consistent27888 : Window (ConsistentMod acceptor dfa residue 3 30590) 27888 27912 :=
  window (by decide +kernel)

theorem consistent27912 : Window (ConsistentMod acceptor dfa residue 3 30590) 27912 27936 :=
  window (by decide +kernel)

theorem consistent27936 : Window (ConsistentMod acceptor dfa residue 3 30590) 27936 27960 :=
  window (by decide +kernel)

theorem consistent27960 : Window (ConsistentMod acceptor dfa residue 3 30590) 27960 27984 :=
  window (by decide +kernel)

theorem consistent27984 : Window (ConsistentMod acceptor dfa residue 3 30590) 27984 28008 :=
  window (by decide +kernel)

theorem consistent28008 : Window (ConsistentMod acceptor dfa residue 3 30590) 28008 28032 :=
  window (by decide +kernel)

theorem consistent28032 : Window (ConsistentMod acceptor dfa residue 3 30590) 28032 28056 :=
  window (by decide +kernel)

theorem consistent28056 : Window (ConsistentMod acceptor dfa residue 3 30590) 28056 28080 :=
  window (by decide +kernel)

theorem consistent28080 : Window (ConsistentMod acceptor dfa residue 3 30590) 28080 28104 :=
  window (by decide +kernel)

theorem consistent28104 : Window (ConsistentMod acceptor dfa residue 3 30590) 28104 28128 :=
  window (by decide +kernel)

theorem consistent28128 : Window (ConsistentMod acceptor dfa residue 3 30590) 28128 28152 :=
  window (by decide +kernel)

theorem consistent28152 : Window (ConsistentMod acceptor dfa residue 3 30590) 28152 28176 :=
  window (by decide +kernel)

theorem consistent28176 : Window (ConsistentMod acceptor dfa residue 3 30590) 28176 28200 :=
  window (by decide +kernel)

theorem consistent28200 : Window (ConsistentMod acceptor dfa residue 3 30590) 28200 28224 :=
  window (by decide +kernel)

theorem consistent28224 : Window (ConsistentMod acceptor dfa residue 3 30590) 28224 28248 :=
  window (by decide +kernel)

theorem consistent28248 : Window (ConsistentMod acceptor dfa residue 3 30590) 28248 28272 :=
  window (by decide +kernel)

theorem consistent28272 : Window (ConsistentMod acceptor dfa residue 3 30590) 28272 28296 :=
  window (by decide +kernel)

theorem consistent28296 : Window (ConsistentMod acceptor dfa residue 3 30590) 28296 28320 :=
  window (by decide +kernel)

theorem consistent28320 : Window (ConsistentMod acceptor dfa residue 3 30590) 28320 28344 :=
  window (by decide +kernel)

theorem consistent28344 : Window (ConsistentMod acceptor dfa residue 3 30590) 28344 28368 :=
  window (by decide +kernel)

theorem consistent28368 : Window (ConsistentMod acceptor dfa residue 3 30590) 28368 28392 :=
  window (by decide +kernel)

theorem consistent28392 : Window (ConsistentMod acceptor dfa residue 3 30590) 28392 28416 :=
  window (by decide +kernel)

theorem consistent_from27648 : Window (ConsistentMod acceptor dfa residue 3 30590) 27648 28416 :=
  (consistent27648
    |>.append consistent27672
    |>.append consistent27696
    |>.append consistent27720
    |>.append consistent27744
    |>.append consistent27768
    |>.append consistent27792
    |>.append consistent27816
    |>.append consistent27840
    |>.append consistent27864
    |>.append consistent27888
    |>.append consistent27912
    |>.append consistent27936
    |>.append consistent27960
    |>.append consistent27984
    |>.append consistent28008
    |>.append consistent28032
    |>.append consistent28056
    |>.append consistent28080
    |>.append consistent28104
    |>.append consistent28128
    |>.append consistent28152
    |>.append consistent28176
    |>.append consistent28200
    |>.append consistent28224
    |>.append consistent28248
    |>.append consistent28272
    |>.append consistent28296
    |>.append consistent28320
    |>.append consistent28344
    |>.append consistent28368
    |>.append consistent28392)

end B0029.Words.Three
