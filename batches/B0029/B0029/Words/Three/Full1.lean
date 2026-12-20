module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full768 : Window (AtPhase acceptor counter phase 3 30590) 768 792 :=
  window (by decide +kernel)

theorem full792 : Window (AtPhase acceptor counter phase 3 30590) 792 816 :=
  window (by decide +kernel)

theorem full816 : Window (AtPhase acceptor counter phase 3 30590) 816 840 :=
  window (by decide +kernel)

theorem full840 : Window (AtPhase acceptor counter phase 3 30590) 840 864 :=
  window (by decide +kernel)

theorem full864 : Window (AtPhase acceptor counter phase 3 30590) 864 888 :=
  window (by decide +kernel)

theorem full888 : Window (AtPhase acceptor counter phase 3 30590) 888 912 :=
  window (by decide +kernel)

theorem full912 : Window (AtPhase acceptor counter phase 3 30590) 912 936 :=
  window (by decide +kernel)

theorem full936 : Window (AtPhase acceptor counter phase 3 30590) 936 960 :=
  window (by decide +kernel)

theorem full960 : Window (AtPhase acceptor counter phase 3 30590) 960 984 :=
  window (by decide +kernel)

theorem full984 : Window (AtPhase acceptor counter phase 3 30590) 984 1008 :=
  window (by decide +kernel)

theorem full1008 : Window (AtPhase acceptor counter phase 3 30590) 1008 1032 :=
  window (by decide +kernel)

theorem full1032 : Window (AtPhase acceptor counter phase 3 30590) 1032 1056 :=
  window (by decide +kernel)

theorem full1056 : Window (AtPhase acceptor counter phase 3 30590) 1056 1080 :=
  window (by decide +kernel)

theorem full1080 : Window (AtPhase acceptor counter phase 3 30590) 1080 1104 :=
  window (by decide +kernel)

theorem full1104 : Window (AtPhase acceptor counter phase 3 30590) 1104 1128 :=
  window (by decide +kernel)

theorem full1128 : Window (AtPhase acceptor counter phase 3 30590) 1128 1152 :=
  window (by decide +kernel)

theorem full1152 : Window (AtPhase acceptor counter phase 3 30590) 1152 1176 :=
  window (by decide +kernel)

theorem full1176 : Window (AtPhase acceptor counter phase 3 30590) 1176 1200 :=
  window (by decide +kernel)

theorem full1200 : Window (AtPhase acceptor counter phase 3 30590) 1200 1224 :=
  window (by decide +kernel)

theorem full1224 : Window (AtPhase acceptor counter phase 3 30590) 1224 1248 :=
  window (by decide +kernel)

theorem full1248 : Window (AtPhase acceptor counter phase 3 30590) 1248 1272 :=
  window (by decide +kernel)

theorem full1272 : Window (AtPhase acceptor counter phase 3 30590) 1272 1296 :=
  window (by decide +kernel)

theorem full1296 : Window (AtPhase acceptor counter phase 3 30590) 1296 1320 :=
  window (by decide +kernel)

theorem full1320 : Window (AtPhase acceptor counter phase 3 30590) 1320 1344 :=
  window (by decide +kernel)

theorem full1344 : Window (AtPhase acceptor counter phase 3 30590) 1344 1368 :=
  window (by decide +kernel)

theorem full1368 : Window (AtPhase acceptor counter phase 3 30590) 1368 1392 :=
  window (by decide +kernel)

theorem full1392 : Window (AtPhase acceptor counter phase 3 30590) 1392 1416 :=
  window (by decide +kernel)

theorem full1416 : Window (AtPhase acceptor counter phase 3 30590) 1416 1440 :=
  window (by decide +kernel)

theorem full1440 : Window (AtPhase acceptor counter phase 3 30590) 1440 1464 :=
  window (by decide +kernel)

theorem full1464 : Window (AtPhase acceptor counter phase 3 30590) 1464 1488 :=
  window (by decide +kernel)

theorem full1488 : Window (AtPhase acceptor counter phase 3 30590) 1488 1512 :=
  window (by decide +kernel)

theorem full1512 : Window (AtPhase acceptor counter phase 3 30590) 1512 1536 :=
  window (by decide +kernel)

theorem full_from768 : Window (AtPhase acceptor counter phase 3 30590) 768 1536 :=
  (full768
    |>.append full792
    |>.append full816
    |>.append full840
    |>.append full864
    |>.append full888
    |>.append full912
    |>.append full936
    |>.append full960
    |>.append full984
    |>.append full1008
    |>.append full1032
    |>.append full1056
    |>.append full1080
    |>.append full1104
    |>.append full1128
    |>.append full1152
    |>.append full1176
    |>.append full1200
    |>.append full1224
    |>.append full1248
    |>.append full1272
    |>.append full1296
    |>.append full1320
    |>.append full1344
    |>.append full1368
    |>.append full1392
    |>.append full1416
    |>.append full1440
    |>.append full1464
    |>.append full1488
    |>.append full1512)

end B0029.Words.Three
