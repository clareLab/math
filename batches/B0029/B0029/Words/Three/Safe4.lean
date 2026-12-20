module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe8448 : Window (Safe acceptor 3 21278 3) 8448 8544 :=
  window (by decide +kernel)

theorem safe8544 : Window (Safe acceptor 3 21278 3) 8544 8640 :=
  window (by decide +kernel)

theorem safe8640 : Window (Safe acceptor 3 21278 3) 8640 8736 :=
  window (by decide +kernel)

theorem safe8736 : Window (Safe acceptor 3 21278 3) 8736 8832 :=
  window (by decide +kernel)

theorem safe8832 : Window (Safe acceptor 3 21278 3) 8832 8928 :=
  window (by decide +kernel)

theorem safe8928 : Window (Safe acceptor 3 21278 3) 8928 9024 :=
  window (by decide +kernel)

theorem safe9024 : Window (Safe acceptor 3 21278 3) 9024 9120 :=
  window (by decide +kernel)

theorem safe9120 : Window (Safe acceptor 3 21278 3) 9120 9216 :=
  window (by decide +kernel)

theorem safe9216 : Window (Safe acceptor 3 21278 3) 9216 9312 :=
  window (by decide +kernel)

theorem safe9312 : Window (Safe acceptor 3 21278 3) 9312 9408 :=
  window (by decide +kernel)

theorem safe9408 : Window (Safe acceptor 3 21278 3) 9408 9504 :=
  window (by decide +kernel)

theorem safe9504 : Window (Safe acceptor 3 21278 3) 9504 9600 :=
  window (by decide +kernel)

theorem safe9600 : Window (Safe acceptor 3 21278 3) 9600 9696 :=
  window (by decide +kernel)

theorem safe9696 : Window (Safe acceptor 3 21278 3) 9696 9792 :=
  window (by decide +kernel)

theorem safe9792 : Window (Safe acceptor 3 21278 3) 9792 9888 :=
  window (by decide +kernel)

theorem safe9888 : Window (Safe acceptor 3 21278 3) 9888 9984 :=
  window (by decide +kernel)

theorem safe9984 : Window (Safe acceptor 3 21278 3) 9984 10080 :=
  window (by decide +kernel)

theorem safe10080 : Window (Safe acceptor 3 21278 3) 10080 10176 :=
  window (by decide +kernel)

theorem safe10176 : Window (Safe acceptor 3 21278 3) 10176 10272 :=
  window (by decide +kernel)

theorem safe10272 : Window (Safe acceptor 3 21278 3) 10272 10368 :=
  window (by decide +kernel)

theorem safe10368 : Window (Safe acceptor 3 21278 3) 10368 10464 :=
  window (by decide +kernel)

theorem safe10464 : Window (Safe acceptor 3 21278 3) 10464 10560 :=
  window (by decide +kernel)

theorem safe_from8448 : Window (Safe acceptor 3 21278 3) 8448 10560 :=
  (safe8448
    |>.append safe8544
    |>.append safe8640
    |>.append safe8736
    |>.append safe8832
    |>.append safe8928
    |>.append safe9024
    |>.append safe9120
    |>.append safe9216
    |>.append safe9312
    |>.append safe9408
    |>.append safe9504
    |>.append safe9600
    |>.append safe9696
    |>.append safe9792
    |>.append safe9888
    |>.append safe9984
    |>.append safe10080
    |>.append safe10176
    |>.append safe10272
    |>.append safe10368
    |>.append safe10464)

end B0029.Words.Three
