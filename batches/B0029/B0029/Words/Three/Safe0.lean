module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe0 : Window (Safe acceptor 3 21278 3) 0 96 :=
  window (by decide +kernel)

theorem safe96 : Window (Safe acceptor 3 21278 3) 96 192 :=
  window (by decide +kernel)

theorem safe192 : Window (Safe acceptor 3 21278 3) 192 288 :=
  window (by decide +kernel)

theorem safe288 : Window (Safe acceptor 3 21278 3) 288 384 :=
  window (by decide +kernel)

theorem safe384 : Window (Safe acceptor 3 21278 3) 384 480 :=
  window (by decide +kernel)

theorem safe480 : Window (Safe acceptor 3 21278 3) 480 576 :=
  window (by decide +kernel)

theorem safe576 : Window (Safe acceptor 3 21278 3) 576 672 :=
  window (by decide +kernel)

theorem safe672 : Window (Safe acceptor 3 21278 3) 672 768 :=
  window (by decide +kernel)

theorem safe768 : Window (Safe acceptor 3 21278 3) 768 864 :=
  window (by decide +kernel)

theorem safe864 : Window (Safe acceptor 3 21278 3) 864 960 :=
  window (by decide +kernel)

theorem safe960 : Window (Safe acceptor 3 21278 3) 960 1056 :=
  window (by decide +kernel)

theorem safe1056 : Window (Safe acceptor 3 21278 3) 1056 1152 :=
  window (by decide +kernel)

theorem safe1152 : Window (Safe acceptor 3 21278 3) 1152 1248 :=
  window (by decide +kernel)

theorem safe1248 : Window (Safe acceptor 3 21278 3) 1248 1344 :=
  window (by decide +kernel)

theorem safe1344 : Window (Safe acceptor 3 21278 3) 1344 1440 :=
  window (by decide +kernel)

theorem safe1440 : Window (Safe acceptor 3 21278 3) 1440 1536 :=
  window (by decide +kernel)

theorem safe1536 : Window (Safe acceptor 3 21278 3) 1536 1632 :=
  window (by decide +kernel)

theorem safe1632 : Window (Safe acceptor 3 21278 3) 1632 1728 :=
  window (by decide +kernel)

theorem safe1728 : Window (Safe acceptor 3 21278 3) 1728 1824 :=
  window (by decide +kernel)

theorem safe1824 : Window (Safe acceptor 3 21278 3) 1824 1920 :=
  window (by decide +kernel)

theorem safe1920 : Window (Safe acceptor 3 21278 3) 1920 2016 :=
  window (by decide +kernel)

theorem safe2016 : Window (Safe acceptor 3 21278 3) 2016 2112 :=
  window (by decide +kernel)

theorem safe_from0 : Window (Safe acceptor 3 21278 3) 0 2112 :=
  (safe0
    |>.append safe96
    |>.append safe192
    |>.append safe288
    |>.append safe384
    |>.append safe480
    |>.append safe576
    |>.append safe672
    |>.append safe768
    |>.append safe864
    |>.append safe960
    |>.append safe1056
    |>.append safe1152
    |>.append safe1248
    |>.append safe1344
    |>.append safe1440
    |>.append safe1536
    |>.append safe1632
    |>.append safe1728
    |>.append safe1824
    |>.append safe1920
    |>.append safe2016)

end B0029.Words.Three
