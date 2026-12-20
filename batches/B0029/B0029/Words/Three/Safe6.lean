module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe12672 : Window (Safe acceptor 3 21278 3) 12672 12768 :=
  window (by decide +kernel)

theorem safe12768 : Window (Safe acceptor 3 21278 3) 12768 12864 :=
  window (by decide +kernel)

theorem safe12864 : Window (Safe acceptor 3 21278 3) 12864 12960 :=
  window (by decide +kernel)

theorem safe12960 : Window (Safe acceptor 3 21278 3) 12960 13056 :=
  window (by decide +kernel)

theorem safe13056 : Window (Safe acceptor 3 21278 3) 13056 13152 :=
  window (by decide +kernel)

theorem safe13152 : Window (Safe acceptor 3 21278 3) 13152 13248 :=
  window (by decide +kernel)

theorem safe13248 : Window (Safe acceptor 3 21278 3) 13248 13344 :=
  window (by decide +kernel)

theorem safe13344 : Window (Safe acceptor 3 21278 3) 13344 13440 :=
  window (by decide +kernel)

theorem safe13440 : Window (Safe acceptor 3 21278 3) 13440 13536 :=
  window (by decide +kernel)

theorem safe13536 : Window (Safe acceptor 3 21278 3) 13536 13632 :=
  window (by decide +kernel)

theorem safe13632 : Window (Safe acceptor 3 21278 3) 13632 13728 :=
  window (by decide +kernel)

theorem safe13728 : Window (Safe acceptor 3 21278 3) 13728 13824 :=
  window (by decide +kernel)

theorem safe13824 : Window (Safe acceptor 3 21278 3) 13824 13920 :=
  window (by decide +kernel)

theorem safe13920 : Window (Safe acceptor 3 21278 3) 13920 14016 :=
  window (by decide +kernel)

theorem safe14016 : Window (Safe acceptor 3 21278 3) 14016 14112 :=
  window (by decide +kernel)

theorem safe14112 : Window (Safe acceptor 3 21278 3) 14112 14208 :=
  window (by decide +kernel)

theorem safe14208 : Window (Safe acceptor 3 21278 3) 14208 14304 :=
  window (by decide +kernel)

theorem safe14304 : Window (Safe acceptor 3 21278 3) 14304 14400 :=
  window (by decide +kernel)

theorem safe14400 : Window (Safe acceptor 3 21278 3) 14400 14496 :=
  window (by decide +kernel)

theorem safe14496 : Window (Safe acceptor 3 21278 3) 14496 14592 :=
  window (by decide +kernel)

theorem safe14592 : Window (Safe acceptor 3 21278 3) 14592 14688 :=
  window (by decide +kernel)

theorem safe14688 : Window (Safe acceptor 3 21278 3) 14688 14784 :=
  window (by decide +kernel)

theorem safe_from12672 : Window (Safe acceptor 3 21278 3) 12672 14784 :=
  (safe12672
    |>.append safe12768
    |>.append safe12864
    |>.append safe12960
    |>.append safe13056
    |>.append safe13152
    |>.append safe13248
    |>.append safe13344
    |>.append safe13440
    |>.append safe13536
    |>.append safe13632
    |>.append safe13728
    |>.append safe13824
    |>.append safe13920
    |>.append safe14016
    |>.append safe14112
    |>.append safe14208
    |>.append safe14304
    |>.append safe14400
    |>.append safe14496
    |>.append safe14592
    |>.append safe14688)

end B0029.Words.Three
