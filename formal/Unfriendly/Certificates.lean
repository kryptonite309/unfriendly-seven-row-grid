import Unfriendly.Grid
import Unfriendly.Data
namespace Seven
set_option maxRecDepth 20000
set_option maxHeartbeats 0

@[irreducible] def witness := poly coeffs terminal
theorem grid_certificate :
    observe witness = 0 ∧ observe (op witness) = 0 ∧ op (op witness) = zeroV := by
  native_decide
theorem trace_certificate : trace 495 terminal = initial := by native_decide
theorem width_one : count 1 = 8 := by native_decide
theorem weights_length : weights.length = 248 := by native_decide
theorem coeffs_length : coeffs.length = 249 := by native_decide
theorem first_coeff : coeffs = (-49152) :: coeffs.tail := by native_decide
theorem separating_length : separating.length = 248 := by native_decide
def known (n : Nat) : Int := (initial[n]?).getD 0
def givenNum (n : Nat) : Int := (numerator[n]?).getD 0
def knownCount : Nat → Int
  | 0 => 0
  | 1 => 8
  | k+2 => known k
def convolution (f : Nat → Int) (n : Nat) :=
  lin coeffs (fun j => if 248 ≤ n+j then f (n+j-248) else 0) 0
theorem small_coefficients : ∀ i : Fin 250, convolution knownCount i.val = givenNum i.val := by
  native_decide
theorem numerator_length : numerator.length = 250 := by native_decide
theorem last_residual : givenNum 249 = -327680 := by native_decide
theorem separator_check : ∀ i : Fin 248,
    lin separating known i.val = (if i.val = 247 then scale else 0) := by native_decide
theorem scale_ne : scale ≠ 0 := by native_decide

def wave (n : Nat) : Int := if cycleBits.testBit (n % 3066) then 1 else 0
theorem wave_initial : ∀ i : Fin 248, known i.val % 2 = wave i.val := by native_decide
theorem wave_recurrence : ∀ i : Fin 3066,
    (lin weights wave i.val + wave (i.val+248)) % 2 = 0 := by native_decide
def mismatch (i : Nat) : Nat :=
  ((List.range 32).find? (fun j => wave j != wave (j+i))).getD 0
theorem wave_distinguishes : ∀ i : Fin 3066, i.val = 0 ∨
    wave (mismatch i.val) ≠ wave (mismatch i.val+i.val) := by native_decide
theorem wave_population : ((List.range 3066).map wave).sum = 1556 := by native_decide
theorem wave_last : wave 3065 = 1 := by native_decide
end Seven
