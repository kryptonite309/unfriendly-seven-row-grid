import Unfriendly.Linear
import Unfriendly.Recurrence
namespace Seven
set_option maxRecDepth 20000

def rational (xs : List Int) : List ℚ := xs.map (fun x : Int => (x : ℚ))
theorem cast_lin (xs : List Int) (f : Nat → Int) (k : Nat) :
    ((lin xs f k : Int) : ℚ) = linQ (rational xs) (fun n => (f n : ℚ)) k := by
  induction xs generalizing k with
  | nil => simp [rational, linQ, lin]
  | cons a xs ih => simp only [lin, Int.cast_add, Int.cast_mul, ih,
      rational, List.map_cons, linQ]
def sRat (k : Nat) : ℚ := samples k
theorem delta_window (i : Nat) (hi : i < 248) :
    linQ (rational separating) sRat i = if i=247 then (scale : ℚ) else 0 := by
  rw [show linQ (rational separating) sRat i = (lin separating samples i : ℚ)
    from (cast_lin _ _ _).symm]
  have h := lin_congr separating samples known i i (fun j hj =>
    sample_known _ (by rw [separating_length] at hj; omega))
  rw [h, separator_check ⟨i,hi⟩]; split <;> simp_all

/-- Any rational homogeneous recurrence satisfied after any starting index
    has at least 248 preceding coefficients. -/
theorem least_eventual_order (co : List ℚ) (N : Nat)
    (h : ∀ n, N ≤ n → (count (n+co.length) : ℚ) =
      linQ co (fun j => (count j : ℚ)) n) : 248 ≤ co.length := by
  have rel (n : Nat) : linQ ((-49152)::rational coeffs.tail) sRat n = 0 := by
    have e := congrArg (fun t : Int => (t : ℚ)) (tail_recurrence n)
    change ((lin coeffs samples n : Int) : ℚ) = 0 at e
    rw [cast_lin] at e
    conv at e => lhs; arg 1; rw [first_coeff]; simp only [rational, List.map_cons]
    exact e
  refine delta_lower_bound sRat (-49152) (rational coeffs.tail) (rational separating) co
    247 co.length N (by norm_num) rel ?_ ?_ rfl ?_
  · intro i hi; rw [delta_window i (by omega), if_neg (by omega)]
  · rw [delta_window 247 (by decide), if_pos rfl]
    exact_mod_cast scale_ne
  · intro n hn
    have e := h (n+2) (by omega)
    have shift : linQ co sRat n = linQ co (fun j => (count j : ℚ)) (n+2) := by
      have eqf : sRat = fun j => (count (j+2) : ℚ) := by
        funext j; rw [count_eq]; rfl
      rw [eqf]; exact linQ_shift co (fun j => (count j : ℚ)) 2 n
    rw [shift, ← e, show n+2+co.length = (n+co.length)+2 by omega, count_eq]; rfl
end Seven
