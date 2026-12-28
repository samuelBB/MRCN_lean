import MRCN.StraightChart
import MRCN.CrossCompletion

/-! # Comparing arc counts with straight and abstract order optima
The lower example uses a uniform XMono configuration. The upper bound
allows any marked XCross extension, including collinear vertices when
distinct graph edges still have distinct supports.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MRCN.Split.Pseudolinear
variable {I X Q : Type}

/-- Strictly monotone differences give the required change of sign. -/
def XMono.toCross (M : XMono X) : XCross X where
  pt := M.pt
  x_inj := M.x_inj
  fn := M.fn
  swap := M.swap
  through := M.through
  cross e f ne := by
    obtain ⟨u,eq⟩ := M.meet e f ne
    have zero : M.fn f u - M.fn e u = 0 := sub_eq_zero.mpr eq.symm
    rcases M.mono e f ne with inc|dec
    · refine ⟨u,1,eq,fun x h => ?_⟩
      rw [one_mul]
      rcases lt_or_gt_of_ne h with l|l
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr l) (lt_of_lt_of_eq (inc l) zero)
      · exact mul_pos (sub_pos.mpr l) (lt_of_eq_of_lt zero.symm (inc l))
    · refine ⟨u,-1,eq,fun x h => ?_⟩
      rw [neg_one_mul,neg_sub]
      rcases lt_or_gt_of_ne h with l|l
      · exact mul_pos (sub_pos.mpr l) (lt_of_eq_of_lt zero.symm (dec l))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr l) (lt_of_lt_of_eq (dec l) zero)

/-- An injective placement of open edge images on marked joins. -/
def markedCross (G : I → Pair X) (a : I → unitInterval → Q) :=
  ∃ M : XCross X, Nonempty (CrossExtension G a M.chart)

variable {G : I → Pair X}

theorem drawn.cross {a : I → unitInterval → Pt} (h : drawn G a) : crossDrawn G a := by
  obtain ⟨M,u,rfl⟩ := h
  exact ⟨M.toCross,u,rfl⟩

theorem crossDrawn.marked (simple : Graph.Simple G) {a : I → unitInterval → Pt}
    (h : crossDrawn G a) : markedCross G a := by
  obtain ⟨M,u,rfl⟩ := h
  exact ⟨M,M.extension G simple u⟩

variable [Fintype I] [Fintype X]

theorem drawn.attains (simple : Graph.Simple G) :
    ∃ a, drawn G a ∧ arcTotal G a (fun _ => 1) = (opt straight G : ℝ) := by
  obtain ⟨d,g,hit,_⟩ := straight_opt G
  obtain ⟨a,ok,P,top,A,⟨ext⟩,c,u⟩ := StraightChart.realizes g G simple
  rw [counted] at hit
  exact ⟨a,ok,by rw [arc_value ext c u,(Turns.of_gp g.gp).test,hit]⟩

theorem markedCross.upper {a : I → unitInterval → Q} (h : markedCross G a) :
    arcTotal G a (fun _ => 1) ≤ (opt abstractOrders G : ℝ) := by
  obtain ⟨M,⟨ext⟩⟩ := h
  obtain ⟨t,c,ac⟩ := M.completion
  rw [cross_arcCount ext]
  apply Nat.cast_le.mpr
  refine le_trans ?_ (le_opt abstractOrders G (R:=t.cross) ⟨t,ac,trivial,rfl⟩)
  exact Nat.div_le_div_right (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    mono (CrossChart.preserved c _ _))

/-- Whenever the straight and abstract bounds agree, all intermediate
arc families attain that value. -/
theorem arc_greatest (simple : Graph.Simple G)
    (allowed : (I → unitInterval → Pt) → Prop)
    (lower : ∀ a, drawn G a → allowed a)
    (upper : ∀ a, allowed a → markedCross G a)
    (eq : opt straight G = opt abstractOrders G) :
    IsGreatest {v : ℝ | ∃ a, allowed a ∧ arcTotal G a (fun _ => 1) = v}
      (opt straight G : ℝ) := by
  obtain ⟨a,h,e⟩ := drawn.attains simple
  refine ⟨⟨a,lower a h,e⟩,?_⟩
  rintro _ ⟨b,k,rfl⟩
  rw [eq]
  exact (upper b k).upper

end MRCN.Split.Pseudolinear
