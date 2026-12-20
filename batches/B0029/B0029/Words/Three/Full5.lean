module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full3840 : Window (AtPhase acceptor counter phase 3 30590) 3840 3864 :=
  window (by decide +kernel)

theorem full3864 : Window (AtPhase acceptor counter phase 3 30590) 3864 3888 :=
  window (by decide +kernel)

theorem full3888 : Window (AtPhase acceptor counter phase 3 30590) 3888 3912 :=
  window (by decide +kernel)

theorem full3912 : Window (AtPhase acceptor counter phase 3 30590) 3912 3936 :=
  window (by decide +kernel)

theorem full3936 : Window (AtPhase acceptor counter phase 3 30590) 3936 3960 :=
  window (by decide +kernel)

theorem full3960 : Window (AtPhase acceptor counter phase 3 30590) 3960 3984 :=
  window (by decide +kernel)

theorem full3984 : Window (AtPhase acceptor counter phase 3 30590) 3984 4008 :=
  window (by decide +kernel)

theorem full4008 : Window (AtPhase acceptor counter phase 3 30590) 4008 4032 :=
  window (by decide +kernel)

theorem full4032 : Window (AtPhase acceptor counter phase 3 30590) 4032 4056 :=
  window (by decide +kernel)

theorem full4056 : Window (AtPhase acceptor counter phase 3 30590) 4056 4080 :=
  window (by decide +kernel)

theorem full4080 : Window (AtPhase acceptor counter phase 3 30590) 4080 4104 :=
  window (by decide +kernel)

theorem full4104 : Window (AtPhase acceptor counter phase 3 30590) 4104 4128 :=
  window (by decide +kernel)

theorem full4128 : Window (AtPhase acceptor counter phase 3 30590) 4128 4152 :=
  window (by decide +kernel)

theorem full4152 : Window (AtPhase acceptor counter phase 3 30590) 4152 4176 :=
  window (by decide +kernel)

theorem full4176 : Window (AtPhase acceptor counter phase 3 30590) 4176 4200 :=
  window (by decide +kernel)

theorem full4200 : Window (AtPhase acceptor counter phase 3 30590) 4200 4224 :=
  window (by decide +kernel)

theorem full4224 : Window (AtPhase acceptor counter phase 3 30590) 4224 4248 :=
  window (by decide +kernel)

theorem full4248 : Window (AtPhase acceptor counter phase 3 30590) 4248 4272 :=
  window (by decide +kernel)

theorem full4272 : Window (AtPhase acceptor counter phase 3 30590) 4272 4296 :=
  window (by decide +kernel)

theorem full4296 : Window (AtPhase acceptor counter phase 3 30590) 4296 4320 :=
  window (by decide +kernel)

theorem full4320 : Window (AtPhase acceptor counter phase 3 30590) 4320 4344 :=
  window (by decide +kernel)

theorem full4344 : Window (AtPhase acceptor counter phase 3 30590) 4344 4368 :=
  window (by decide +kernel)

theorem full4368 : Window (AtPhase acceptor counter phase 3 30590) 4368 4392 :=
  window (by decide +kernel)

theorem full4392 : Window (AtPhase acceptor counter phase 3 30590) 4392 4416 :=
  window (by decide +kernel)

theorem full4416 : Window (AtPhase acceptor counter phase 3 30590) 4416 4440 :=
  window (by decide +kernel)

theorem full4440 : Window (AtPhase acceptor counter phase 3 30590) 4440 4464 :=
  window (by decide +kernel)

theorem full4464 : Window (AtPhase acceptor counter phase 3 30590) 4464 4488 :=
  window (by decide +kernel)

theorem full4488 : Window (AtPhase acceptor counter phase 3 30590) 4488 4512 :=
  window (by decide +kernel)

theorem full4512 : Window (AtPhase acceptor counter phase 3 30590) 4512 4536 :=
  window (by decide +kernel)

theorem full4536 : Window (AtPhase acceptor counter phase 3 30590) 4536 4560 :=
  window (by decide +kernel)

theorem full4560 : Window (AtPhase acceptor counter phase 3 30590) 4560 4584 :=
  window (by decide +kernel)

theorem full4584 : Window (AtPhase acceptor counter phase 3 30590) 4584 4608 :=
  window (by decide +kernel)

theorem full_from3840 : Window (AtPhase acceptor counter phase 3 30590) 3840 4608 :=
  (full3840
    |>.append full3864
    |>.append full3888
    |>.append full3912
    |>.append full3936
    |>.append full3960
    |>.append full3984
    |>.append full4008
    |>.append full4032
    |>.append full4056
    |>.append full4080
    |>.append full4104
    |>.append full4128
    |>.append full4152
    |>.append full4176
    |>.append full4200
    |>.append full4224
    |>.append full4248
    |>.append full4272
    |>.append full4296
    |>.append full4320
    |>.append full4344
    |>.append full4368
    |>.append full4392
    |>.append full4416
    |>.append full4440
    |>.append full4464
    |>.append full4488
    |>.append full4512
    |>.append full4536
    |>.append full4560
    |>.append full4584)

end B0029.Words.Three
