module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full0 : Window (AtPhase acceptor counter phase 3 30590) 0 24 :=
  window (by decide +kernel)

theorem full24 : Window (AtPhase acceptor counter phase 3 30590) 24 48 :=
  window (by decide +kernel)

theorem full48 : Window (AtPhase acceptor counter phase 3 30590) 48 72 :=
  window (by decide +kernel)

theorem full72 : Window (AtPhase acceptor counter phase 3 30590) 72 96 :=
  window (by decide +kernel)

theorem full96 : Window (AtPhase acceptor counter phase 3 30590) 96 120 :=
  window (by decide +kernel)

theorem full120 : Window (AtPhase acceptor counter phase 3 30590) 120 144 :=
  window (by decide +kernel)

theorem full144 : Window (AtPhase acceptor counter phase 3 30590) 144 168 :=
  window (by decide +kernel)

theorem full168 : Window (AtPhase acceptor counter phase 3 30590) 168 192 :=
  window (by decide +kernel)

theorem full192 : Window (AtPhase acceptor counter phase 3 30590) 192 216 :=
  window (by decide +kernel)

theorem full216 : Window (AtPhase acceptor counter phase 3 30590) 216 240 :=
  window (by decide +kernel)

theorem full240 : Window (AtPhase acceptor counter phase 3 30590) 240 264 :=
  window (by decide +kernel)

theorem full264 : Window (AtPhase acceptor counter phase 3 30590) 264 288 :=
  window (by decide +kernel)

theorem full288 : Window (AtPhase acceptor counter phase 3 30590) 288 312 :=
  window (by decide +kernel)

theorem full312 : Window (AtPhase acceptor counter phase 3 30590) 312 336 :=
  window (by decide +kernel)

theorem full336 : Window (AtPhase acceptor counter phase 3 30590) 336 360 :=
  window (by decide +kernel)

theorem full360 : Window (AtPhase acceptor counter phase 3 30590) 360 384 :=
  window (by decide +kernel)

theorem full384 : Window (AtPhase acceptor counter phase 3 30590) 384 408 :=
  window (by decide +kernel)

theorem full408 : Window (AtPhase acceptor counter phase 3 30590) 408 432 :=
  window (by decide +kernel)

theorem full432 : Window (AtPhase acceptor counter phase 3 30590) 432 456 :=
  window (by decide +kernel)

theorem full456 : Window (AtPhase acceptor counter phase 3 30590) 456 480 :=
  window (by decide +kernel)

theorem full480 : Window (AtPhase acceptor counter phase 3 30590) 480 504 :=
  window (by decide +kernel)

theorem full504 : Window (AtPhase acceptor counter phase 3 30590) 504 528 :=
  window (by decide +kernel)

theorem full528 : Window (AtPhase acceptor counter phase 3 30590) 528 552 :=
  window (by decide +kernel)

theorem full552 : Window (AtPhase acceptor counter phase 3 30590) 552 576 :=
  window (by decide +kernel)

theorem full576 : Window (AtPhase acceptor counter phase 3 30590) 576 600 :=
  window (by decide +kernel)

theorem full600 : Window (AtPhase acceptor counter phase 3 30590) 600 624 :=
  window (by decide +kernel)

theorem full624 : Window (AtPhase acceptor counter phase 3 30590) 624 648 :=
  window (by decide +kernel)

theorem full648 : Window (AtPhase acceptor counter phase 3 30590) 648 672 :=
  window (by decide +kernel)

theorem full672 : Window (AtPhase acceptor counter phase 3 30590) 672 696 :=
  window (by decide +kernel)

theorem full696 : Window (AtPhase acceptor counter phase 3 30590) 696 720 :=
  window (by decide +kernel)

theorem full720 : Window (AtPhase acceptor counter phase 3 30590) 720 744 :=
  window (by decide +kernel)

theorem full744 : Window (AtPhase acceptor counter phase 3 30590) 744 768 :=
  window (by decide +kernel)

theorem full_from0 : Window (AtPhase acceptor counter phase 3 30590) 0 768 :=
  (full0
    |>.append full24
    |>.append full48
    |>.append full72
    |>.append full96
    |>.append full120
    |>.append full144
    |>.append full168
    |>.append full192
    |>.append full216
    |>.append full240
    |>.append full264
    |>.append full288
    |>.append full312
    |>.append full336
    |>.append full360
    |>.append full384
    |>.append full408
    |>.append full432
    |>.append full456
    |>.append full480
    |>.append full504
    |>.append full528
    |>.append full552
    |>.append full576
    |>.append full600
    |>.append full624
    |>.append full648
    |>.append full672
    |>.append full696
    |>.append full720
    |>.append full744)

end B0029.Words.Three
