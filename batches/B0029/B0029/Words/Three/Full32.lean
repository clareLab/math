module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full24576 : Window (AtPhase acceptor counter phase 3 30590) 24576 24600 :=
  window (by decide +kernel)

theorem full24600 : Window (AtPhase acceptor counter phase 3 30590) 24600 24624 :=
  window (by decide +kernel)

theorem full24624 : Window (AtPhase acceptor counter phase 3 30590) 24624 24648 :=
  window (by decide +kernel)

theorem full24648 : Window (AtPhase acceptor counter phase 3 30590) 24648 24672 :=
  window (by decide +kernel)

theorem full24672 : Window (AtPhase acceptor counter phase 3 30590) 24672 24696 :=
  window (by decide +kernel)

theorem full24696 : Window (AtPhase acceptor counter phase 3 30590) 24696 24720 :=
  window (by decide +kernel)

theorem full24720 : Window (AtPhase acceptor counter phase 3 30590) 24720 24744 :=
  window (by decide +kernel)

theorem full24744 : Window (AtPhase acceptor counter phase 3 30590) 24744 24768 :=
  window (by decide +kernel)

theorem full24768 : Window (AtPhase acceptor counter phase 3 30590) 24768 24792 :=
  window (by decide +kernel)

theorem full24792 : Window (AtPhase acceptor counter phase 3 30590) 24792 24816 :=
  window (by decide +kernel)

theorem full24816 : Window (AtPhase acceptor counter phase 3 30590) 24816 24840 :=
  window (by decide +kernel)

theorem full24840 : Window (AtPhase acceptor counter phase 3 30590) 24840 24864 :=
  window (by decide +kernel)

theorem full24864 : Window (AtPhase acceptor counter phase 3 30590) 24864 24888 :=
  window (by decide +kernel)

theorem full24888 : Window (AtPhase acceptor counter phase 3 30590) 24888 24912 :=
  window (by decide +kernel)

theorem full24912 : Window (AtPhase acceptor counter phase 3 30590) 24912 24936 :=
  window (by decide +kernel)

theorem full24936 : Window (AtPhase acceptor counter phase 3 30590) 24936 24960 :=
  window (by decide +kernel)

theorem full24960 : Window (AtPhase acceptor counter phase 3 30590) 24960 24984 :=
  window (by decide +kernel)

theorem full24984 : Window (AtPhase acceptor counter phase 3 30590) 24984 25008 :=
  window (by decide +kernel)

theorem full25008 : Window (AtPhase acceptor counter phase 3 30590) 25008 25032 :=
  window (by decide +kernel)

theorem full25032 : Window (AtPhase acceptor counter phase 3 30590) 25032 25056 :=
  window (by decide +kernel)

theorem full25056 : Window (AtPhase acceptor counter phase 3 30590) 25056 25080 :=
  window (by decide +kernel)

theorem full25080 : Window (AtPhase acceptor counter phase 3 30590) 25080 25104 :=
  window (by decide +kernel)

theorem full25104 : Window (AtPhase acceptor counter phase 3 30590) 25104 25128 :=
  window (by decide +kernel)

theorem full25128 : Window (AtPhase acceptor counter phase 3 30590) 25128 25152 :=
  window (by decide +kernel)

theorem full25152 : Window (AtPhase acceptor counter phase 3 30590) 25152 25176 :=
  window (by decide +kernel)

theorem full25176 : Window (AtPhase acceptor counter phase 3 30590) 25176 25200 :=
  window (by decide +kernel)

theorem full25200 : Window (AtPhase acceptor counter phase 3 30590) 25200 25224 :=
  window (by decide +kernel)

theorem full25224 : Window (AtPhase acceptor counter phase 3 30590) 25224 25248 :=
  window (by decide +kernel)

theorem full25248 : Window (AtPhase acceptor counter phase 3 30590) 25248 25272 :=
  window (by decide +kernel)

theorem full25272 : Window (AtPhase acceptor counter phase 3 30590) 25272 25296 :=
  window (by decide +kernel)

theorem full25296 : Window (AtPhase acceptor counter phase 3 30590) 25296 25320 :=
  window (by decide +kernel)

theorem full25320 : Window (AtPhase acceptor counter phase 3 30590) 25320 25344 :=
  window (by decide +kernel)

theorem full_from24576 : Window (AtPhase acceptor counter phase 3 30590) 24576 25344 :=
  (full24576
    |>.append full24600
    |>.append full24624
    |>.append full24648
    |>.append full24672
    |>.append full24696
    |>.append full24720
    |>.append full24744
    |>.append full24768
    |>.append full24792
    |>.append full24816
    |>.append full24840
    |>.append full24864
    |>.append full24888
    |>.append full24912
    |>.append full24936
    |>.append full24960
    |>.append full24984
    |>.append full25008
    |>.append full25032
    |>.append full25056
    |>.append full25080
    |>.append full25104
    |>.append full25128
    |>.append full25152
    |>.append full25176
    |>.append full25200
    |>.append full25224
    |>.append full25248
    |>.append full25272
    |>.append full25296
    |>.append full25320)

end B0029.Words.Three
