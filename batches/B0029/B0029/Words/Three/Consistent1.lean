module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent768 : Window (ConsistentMod acceptor dfa residue 3 30590) 768 792 :=
  window (by decide +kernel)

theorem consistent792 : Window (ConsistentMod acceptor dfa residue 3 30590) 792 816 :=
  window (by decide +kernel)

theorem consistent816 : Window (ConsistentMod acceptor dfa residue 3 30590) 816 840 :=
  window (by decide +kernel)

theorem consistent840 : Window (ConsistentMod acceptor dfa residue 3 30590) 840 864 :=
  window (by decide +kernel)

theorem consistent864 : Window (ConsistentMod acceptor dfa residue 3 30590) 864 888 :=
  window (by decide +kernel)

theorem consistent888 : Window (ConsistentMod acceptor dfa residue 3 30590) 888 912 :=
  window (by decide +kernel)

theorem consistent912 : Window (ConsistentMod acceptor dfa residue 3 30590) 912 936 :=
  window (by decide +kernel)

theorem consistent936 : Window (ConsistentMod acceptor dfa residue 3 30590) 936 960 :=
  window (by decide +kernel)

theorem consistent960 : Window (ConsistentMod acceptor dfa residue 3 30590) 960 984 :=
  window (by decide +kernel)

theorem consistent984 : Window (ConsistentMod acceptor dfa residue 3 30590) 984 1008 :=
  window (by decide +kernel)

theorem consistent1008 : Window (ConsistentMod acceptor dfa residue 3 30590) 1008 1032 :=
  window (by decide +kernel)

theorem consistent1032 : Window (ConsistentMod acceptor dfa residue 3 30590) 1032 1056 :=
  window (by decide +kernel)

theorem consistent1056 : Window (ConsistentMod acceptor dfa residue 3 30590) 1056 1080 :=
  window (by decide +kernel)

theorem consistent1080 : Window (ConsistentMod acceptor dfa residue 3 30590) 1080 1104 :=
  window (by decide +kernel)

theorem consistent1104 : Window (ConsistentMod acceptor dfa residue 3 30590) 1104 1128 :=
  window (by decide +kernel)

theorem consistent1128 : Window (ConsistentMod acceptor dfa residue 3 30590) 1128 1152 :=
  window (by decide +kernel)

theorem consistent1152 : Window (ConsistentMod acceptor dfa residue 3 30590) 1152 1176 :=
  window (by decide +kernel)

theorem consistent1176 : Window (ConsistentMod acceptor dfa residue 3 30590) 1176 1200 :=
  window (by decide +kernel)

theorem consistent1200 : Window (ConsistentMod acceptor dfa residue 3 30590) 1200 1224 :=
  window (by decide +kernel)

theorem consistent1224 : Window (ConsistentMod acceptor dfa residue 3 30590) 1224 1248 :=
  window (by decide +kernel)

theorem consistent1248 : Window (ConsistentMod acceptor dfa residue 3 30590) 1248 1272 :=
  window (by decide +kernel)

theorem consistent1272 : Window (ConsistentMod acceptor dfa residue 3 30590) 1272 1296 :=
  window (by decide +kernel)

theorem consistent1296 : Window (ConsistentMod acceptor dfa residue 3 30590) 1296 1320 :=
  window (by decide +kernel)

theorem consistent1320 : Window (ConsistentMod acceptor dfa residue 3 30590) 1320 1344 :=
  window (by decide +kernel)

theorem consistent1344 : Window (ConsistentMod acceptor dfa residue 3 30590) 1344 1368 :=
  window (by decide +kernel)

theorem consistent1368 : Window (ConsistentMod acceptor dfa residue 3 30590) 1368 1392 :=
  window (by decide +kernel)

theorem consistent1392 : Window (ConsistentMod acceptor dfa residue 3 30590) 1392 1416 :=
  window (by decide +kernel)

theorem consistent1416 : Window (ConsistentMod acceptor dfa residue 3 30590) 1416 1440 :=
  window (by decide +kernel)

theorem consistent1440 : Window (ConsistentMod acceptor dfa residue 3 30590) 1440 1464 :=
  window (by decide +kernel)

theorem consistent1464 : Window (ConsistentMod acceptor dfa residue 3 30590) 1464 1488 :=
  window (by decide +kernel)

theorem consistent1488 : Window (ConsistentMod acceptor dfa residue 3 30590) 1488 1512 :=
  window (by decide +kernel)

theorem consistent1512 : Window (ConsistentMod acceptor dfa residue 3 30590) 1512 1536 :=
  window (by decide +kernel)

theorem consistent_from768 : Window (ConsistentMod acceptor dfa residue 3 30590) 768 1536 :=
  (consistent768
    |>.append consistent792
    |>.append consistent816
    |>.append consistent840
    |>.append consistent864
    |>.append consistent888
    |>.append consistent912
    |>.append consistent936
    |>.append consistent960
    |>.append consistent984
    |>.append consistent1008
    |>.append consistent1032
    |>.append consistent1056
    |>.append consistent1080
    |>.append consistent1104
    |>.append consistent1128
    |>.append consistent1152
    |>.append consistent1176
    |>.append consistent1200
    |>.append consistent1224
    |>.append consistent1248
    |>.append consistent1272
    |>.append consistent1296
    |>.append consistent1320
    |>.append consistent1344
    |>.append consistent1368
    |>.append consistent1392
    |>.append consistent1416
    |>.append consistent1440
    |>.append consistent1464
    |>.append consistent1488
    |>.append consistent1512)

end B0029.Words.Three
