module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full15360 : Window (AtPhase acceptor counter phase 3 30590) 15360 15384 :=
  window (by decide +kernel)

theorem full15384 : Window (AtPhase acceptor counter phase 3 30590) 15384 15408 :=
  window (by decide +kernel)

theorem full15408 : Window (AtPhase acceptor counter phase 3 30590) 15408 15432 :=
  window (by decide +kernel)

theorem full15432 : Window (AtPhase acceptor counter phase 3 30590) 15432 15456 :=
  window (by decide +kernel)

theorem full15456 : Window (AtPhase acceptor counter phase 3 30590) 15456 15480 :=
  window (by decide +kernel)

theorem full15480 : Window (AtPhase acceptor counter phase 3 30590) 15480 15504 :=
  window (by decide +kernel)

theorem full15504 : Window (AtPhase acceptor counter phase 3 30590) 15504 15528 :=
  window (by decide +kernel)

theorem full15528 : Window (AtPhase acceptor counter phase 3 30590) 15528 15552 :=
  window (by decide +kernel)

theorem full15552 : Window (AtPhase acceptor counter phase 3 30590) 15552 15576 :=
  window (by decide +kernel)

theorem full15576 : Window (AtPhase acceptor counter phase 3 30590) 15576 15600 :=
  window (by decide +kernel)

theorem full15600 : Window (AtPhase acceptor counter phase 3 30590) 15600 15624 :=
  window (by decide +kernel)

theorem full15624 : Window (AtPhase acceptor counter phase 3 30590) 15624 15648 :=
  window (by decide +kernel)

theorem full15648 : Window (AtPhase acceptor counter phase 3 30590) 15648 15672 :=
  window (by decide +kernel)

theorem full15672 : Window (AtPhase acceptor counter phase 3 30590) 15672 15696 :=
  window (by decide +kernel)

theorem full15696 : Window (AtPhase acceptor counter phase 3 30590) 15696 15720 :=
  window (by decide +kernel)

theorem full15720 : Window (AtPhase acceptor counter phase 3 30590) 15720 15744 :=
  window (by decide +kernel)

theorem full15744 : Window (AtPhase acceptor counter phase 3 30590) 15744 15768 :=
  window (by decide +kernel)

theorem full15768 : Window (AtPhase acceptor counter phase 3 30590) 15768 15792 :=
  window (by decide +kernel)

theorem full15792 : Window (AtPhase acceptor counter phase 3 30590) 15792 15816 :=
  window (by decide +kernel)

theorem full15816 : Window (AtPhase acceptor counter phase 3 30590) 15816 15840 :=
  window (by decide +kernel)

theorem full15840 : Window (AtPhase acceptor counter phase 3 30590) 15840 15864 :=
  window (by decide +kernel)

theorem full15864 : Window (AtPhase acceptor counter phase 3 30590) 15864 15888 :=
  window (by decide +kernel)

theorem full15888 : Window (AtPhase acceptor counter phase 3 30590) 15888 15912 :=
  window (by decide +kernel)

theorem full15912 : Window (AtPhase acceptor counter phase 3 30590) 15912 15936 :=
  window (by decide +kernel)

theorem full15936 : Window (AtPhase acceptor counter phase 3 30590) 15936 15960 :=
  window (by decide +kernel)

theorem full15960 : Window (AtPhase acceptor counter phase 3 30590) 15960 15984 :=
  window (by decide +kernel)

theorem full15984 : Window (AtPhase acceptor counter phase 3 30590) 15984 16008 :=
  window (by decide +kernel)

theorem full16008 : Window (AtPhase acceptor counter phase 3 30590) 16008 16032 :=
  window (by decide +kernel)

theorem full16032 : Window (AtPhase acceptor counter phase 3 30590) 16032 16056 :=
  window (by decide +kernel)

theorem full16056 : Window (AtPhase acceptor counter phase 3 30590) 16056 16080 :=
  window (by decide +kernel)

theorem full16080 : Window (AtPhase acceptor counter phase 3 30590) 16080 16104 :=
  window (by decide +kernel)

theorem full16104 : Window (AtPhase acceptor counter phase 3 30590) 16104 16128 :=
  window (by decide +kernel)

theorem full_from15360 : Window (AtPhase acceptor counter phase 3 30590) 15360 16128 :=
  (full15360
    |>.append full15384
    |>.append full15408
    |>.append full15432
    |>.append full15456
    |>.append full15480
    |>.append full15504
    |>.append full15528
    |>.append full15552
    |>.append full15576
    |>.append full15600
    |>.append full15624
    |>.append full15648
    |>.append full15672
    |>.append full15696
    |>.append full15720
    |>.append full15744
    |>.append full15768
    |>.append full15792
    |>.append full15816
    |>.append full15840
    |>.append full15864
    |>.append full15888
    |>.append full15912
    |>.append full15936
    |>.append full15960
    |>.append full15984
    |>.append full16008
    |>.append full16032
    |>.append full16056
    |>.append full16080
    |>.append full16104)

end B0029.Words.Three
