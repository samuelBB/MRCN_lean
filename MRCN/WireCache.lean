import MRCN.WireNP

/-! # Materialize the verifier's table before the nested scans
Read at most the prescribed prefix. Pad missing bits with false as in
unpack. Both verdict and declared visit count agree for every bit list.
-/
set_option autoImplicit false
namespace MRCN.Split.Pseudolinear.Wire
variable {n m : ℕ}

def cells (n : ℕ) (w : List Bool) : Array ℕ :=
  let bits := (w.take (width n)).toArray
  Array.ofFn fun j : Fin (slots n) =>
    ∑ i : Fin ((n+1)^2),
      if bits[(address n ((position n).symm j,i)).val]?.getD false then 1 else 0

def lookup (n : ℕ) (data : Array ℕ) : Table n :=
  fun a => data[(position n a).val]?.getD 0

theorem decode_cells (n : ℕ) (w : List Bool) :
    lookup n (cells n w) = unpack n w := by
  funext a
  simp only [lookup,cells,Array.getElem?_ofFn,(position n a).isLt,dif_pos,
    Fin.eta,Equiv.symm_apply_apply,Option.getD_some,unpack]
  apply Finset.sum_congr rfl
  intro i _
  simp [List.getD_eq_getElem?_getD,(address n (a,i)).isLt]

def cached (G : Fin m → Row n) (k : ℕ) (w : List Bool) : Check :=
  let data := cells n w
  both (true,width n) (both (graphCheck G) (run G k (lookup n data)))

theorem cached_eq (G : Fin m → Row n) (k : ℕ) (w : List Bool) :
    cached G k w = verify G k w := by
  simp only [cached,decode_cells,verify]

end MRCN.Split.Pseudolinear.Wire
