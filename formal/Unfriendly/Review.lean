import Unfriendly.Boards
import Unfriendly.Parity
import Unfriendly.Widths
namespace Seven

/-- The finite width table also certifies each eventual lower bound. -/
theorem width_minima (co : List ℚ) (N : Nat) (narrow : Smaller.Case)
    (h : narrow = Smaller.width3 ∨ narrow = Smaller.width4 ∨
         narrow = Smaller.width5 ∨ narrow = Smaller.width6)
    (rec : ∀ n, N ≤ n → ((strip narrow.height).count (n+co.length) : ℚ) =
      linQ co (fun j => ((strip narrow.height).count j : ℚ)) n) :
    narrow.d ≤ co.length := by
  apply Smaller.min_order _ co N rec
  rcases h with rfl | rfl | rfl | rfl
  · exact Smaller.checked3
  · exact Smaller.checked4
  · exact Smaller.checked5
  · exact Smaller.checked6

#print axioms Seven.mem_boards_iff
#print axioms Seven.boards_nodup
#print axioms Seven.generating_function
#print axioms Seven.actual_last_residual
#print axioms Seven.least_eventual_order
#print axioms Seven.period
#print axioms Seven.period_divides
#print axioms Seven.first_exception
#print axioms Seven.all_populations
#print axioms Seven.Smaller.coefficient_identity
#print axioms Seven.width_minima
#print axioms Seven.Smaller.checked3
#print axioms Seven.Smaller.checked4
#print axioms Seven.Smaller.checked5
#print axioms Seven.Smaller.checked6
end Seven
