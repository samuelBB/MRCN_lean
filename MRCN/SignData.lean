import MRCN.Example
set_option autoImplicit false
namespace MRCN.Table

/-- Negative increasing triples, indexed from 0 through 8. -/
def neg (k : ℕ) : Bool :=
    k == 123 ||
    k == 124 ||
    k == 125 ||
    k == 126 ||
    k == 128 ||
    k == 156 ||
    k == 158 ||
    k == 178 ||
    k == 278 ||
    k == 356 ||
    k == 358 ||
    k == 378 ||
    k == 456 ||
    k == 457 ||
    k == 458 ||
    k == 467 ||
    k == 468 ||
    k == 478 ||
    k == 578 ||
    k == 678

/-- A 1 bit represents +. The low bit is column 0 (infinity). -/
def bits (v : ℕ) : ℕ := match v with
  | 0 => 511 -- +++++++++
  | 1 => 1 -- +--------
  | 2 => 257 -- +-------+
  | 3 => 505 -- +--++++++
  | 4 => 453 -- +-+---+++
  | 5 => 165 -- +-+--+-+-
  | 6 => 131 -- ++-----+-
  | 7 => 503 -- +++-+++++
  | 8 => 143 -- ++++---+-
  | 9 => 431 -- ++++-+-++
  | 10 => 111 -- ++++-++--
  | 11 => 31 -- +++++----
  | _ => 0
end MRCN.Table
