module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full3072 : Window (AtPhase acceptor counter phase 3 30590) 3072 3096 :=
  window (by decide +kernel)

theorem full3096 : Window (AtPhase acceptor counter phase 3 30590) 3096 3120 :=
  window (by decide +kernel)

theorem full3120 : Window (AtPhase acceptor counter phase 3 30590) 3120 3144 :=
  window (by decide +kernel)

theorem full3144 : Window (AtPhase acceptor counter phase 3 30590) 3144 3168 :=
  window (by decide +kernel)

theorem full3168 : Window (AtPhase acceptor counter phase 3 30590) 3168 3192 :=
  window (by decide +kernel)

theorem full3192 : Window (AtPhase acceptor counter phase 3 30590) 3192 3216 :=
  window (by decide +kernel)

theorem full3216 : Window (AtPhase acceptor counter phase 3 30590) 3216 3240 :=
  window (by decide +kernel)

theorem full3240 : Window (AtPhase acceptor counter phase 3 30590) 3240 3264 :=
  window (by decide +kernel)

theorem full3264 : Window (AtPhase acceptor counter phase 3 30590) 3264 3288 :=
  window (by decide +kernel)

theorem full3288 : Window (AtPhase acceptor counter phase 3 30590) 3288 3312 :=
  window (by decide +kernel)

theorem full3312 : Window (AtPhase acceptor counter phase 3 30590) 3312 3336 :=
  window (by decide +kernel)

theorem full3336 : Window (AtPhase acceptor counter phase 3 30590) 3336 3360 :=
  window (by decide +kernel)

theorem full3360 : Window (AtPhase acceptor counter phase 3 30590) 3360 3384 :=
  window (by decide +kernel)

theorem full3384 : Window (AtPhase acceptor counter phase 3 30590) 3384 3408 :=
  window (by decide +kernel)

theorem full3408 : Window (AtPhase acceptor counter phase 3 30590) 3408 3432 :=
  window (by decide +kernel)

theorem full3432 : Window (AtPhase acceptor counter phase 3 30590) 3432 3456 :=
  window (by decide +kernel)

theorem full3456 : Window (AtPhase acceptor counter phase 3 30590) 3456 3480 :=
  window (by decide +kernel)

theorem full3480 : Window (AtPhase acceptor counter phase 3 30590) 3480 3504 :=
  window (by decide +kernel)

theorem full3504 : Window (AtPhase acceptor counter phase 3 30590) 3504 3528 :=
  window (by decide +kernel)

theorem full3528 : Window (AtPhase acceptor counter phase 3 30590) 3528 3552 :=
  window (by decide +kernel)

theorem full3552 : Window (AtPhase acceptor counter phase 3 30590) 3552 3576 :=
  window (by decide +kernel)

theorem full3576 : Window (AtPhase acceptor counter phase 3 30590) 3576 3600 :=
  window (by decide +kernel)

theorem full3600 : Window (AtPhase acceptor counter phase 3 30590) 3600 3624 :=
  window (by decide +kernel)

theorem full3624 : Window (AtPhase acceptor counter phase 3 30590) 3624 3648 :=
  window (by decide +kernel)

theorem full3648 : Window (AtPhase acceptor counter phase 3 30590) 3648 3672 :=
  window (by decide +kernel)

theorem full3672 : Window (AtPhase acceptor counter phase 3 30590) 3672 3696 :=
  window (by decide +kernel)

theorem full3696 : Window (AtPhase acceptor counter phase 3 30590) 3696 3720 :=
  window (by decide +kernel)

theorem full3720 : Window (AtPhase acceptor counter phase 3 30590) 3720 3744 :=
  window (by decide +kernel)

theorem full3744 : Window (AtPhase acceptor counter phase 3 30590) 3744 3768 :=
  window (by decide +kernel)

theorem full3768 : Window (AtPhase acceptor counter phase 3 30590) 3768 3792 :=
  window (by decide +kernel)

theorem full3792 : Window (AtPhase acceptor counter phase 3 30590) 3792 3816 :=
  window (by decide +kernel)

theorem full3816 : Window (AtPhase acceptor counter phase 3 30590) 3816 3840 :=
  window (by decide +kernel)

theorem full_from3072 : Window (AtPhase acceptor counter phase 3 30590) 3072 3840 :=
  (full3072
    |>.append full3096
    |>.append full3120
    |>.append full3144
    |>.append full3168
    |>.append full3192
    |>.append full3216
    |>.append full3240
    |>.append full3264
    |>.append full3288
    |>.append full3312
    |>.append full3336
    |>.append full3360
    |>.append full3384
    |>.append full3408
    |>.append full3432
    |>.append full3456
    |>.append full3480
    |>.append full3504
    |>.append full3528
    |>.append full3552
    |>.append full3576
    |>.append full3600
    |>.append full3624
    |>.append full3648
    |>.append full3672
    |>.append full3696
    |>.append full3720
    |>.append full3744
    |>.append full3768
    |>.append full3792
    |>.append full3816)

end B0029.Words.Three
