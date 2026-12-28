import MRCN.CapSigns
import MRCN.CapTableData
import MRCN.Signs
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace MRCN.Example.Witness
def port (i : I) (a : Bool) : Block := ⟨i.val + (if a then 0 else 8), by split <;> omega⟩
def reader (v : V) : Block := ⟨16 + v.val, by omega⟩

theorem cap_flag : ∀ p a : Block, p.val < 16 → p ≠ a → flag p a = true := by decide +kernel

theorem different : ∀ p a b : Block, p ≠ a → p ≠ b → a ≠ b → rank p a ≠ rank p b :=
  fun p a b h k l => (valid p a b h k l).1

theorem cyclic : ∀ p a b : Block, p ≠ a → p ≠ b → a ≠ b → base a b p = base p a b :=
  fun p a b h k l => (valid p a b h k l).2

theorem diameter : ∀ i : I, ∀ v : V,
    base (port i true) (port i false) (reader v) = Table.sign v.val (i.val + 1) :=
  by decide +kernel

theorem alternate : ∀ i j : I, i ≠ j → ∀ a : Bool,
    base (port i true) (port i false) (port j a) = (decide (j < i) == a) :=
  by decide +kernel

end MRCN.Example.Witness
