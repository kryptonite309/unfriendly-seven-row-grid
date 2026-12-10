import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Seven

def linQ : List ℚ → (Nat → ℚ) → Nat → ℚ
  | [], _, _ => 0
  | a::cs, f, n => a * f n + linQ cs f (n+1)

theorem linQ_zero_window (cs : List ℚ) (f : Nat → ℚ) (n : Nat)
    (h : ∀ i, i < cs.length → f (n+i) = 0) : linQ cs f n = 0 := by
  induction cs generalizing n with
  | nil => rfl
  | cons a cs ih =>
    have h₀ := h 0 (by simp)
    simp only [Nat.add_zero] at h₀
    rw [linQ, h₀, mul_zero, zero_add]
    apply ih; intro i hi
    simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h (i+1) (by simpa using hi)
theorem linQ_shift (cs : List ℚ) (f : Nat → ℚ) (d n : Nat) :
    linQ cs (fun k => f (k+d)) n = linQ cs f (n+d) := by
  induction cs generalizing n with
  | nil => rfl
  | cons a cs ih => simp only [linQ, ih, Nat.add_assoc]; rw [Nat.add_comm 1 d]
theorem linQ_add (cs : List ℚ) (f g : Nat → ℚ) (n : Nat) :
    linQ cs (fun k => f k + g k) n = linQ cs f n + linQ cs g n := by
  induction cs generalizing n with
  | nil => simp [linQ]
  | cons a cs ih => simp only [linQ, ih]; ring
theorem linQ_sub (cs : List ℚ) (f g : Nat → ℚ) (n : Nat) :
    linQ cs (fun k => f k - g k) n = linQ cs f n - linQ cs g n := by
  induction cs generalizing n with
  | nil => simp [linQ]
  | cons a cs ih => simp only [linQ, ih]; ring
theorem linQ_mul (cs : List ℚ) (a : ℚ) (f : Nat → ℚ) (n : Nat) :
    linQ cs (fun k => a * f k) n = a * linQ cs f n := by
  induction cs generalizing n with
  | nil => simp [linQ]
  | cons b cs ih => simp only [linQ, ih]; ring
theorem linQ_comm (u v : List ℚ) (f : Nat → ℚ) (n : Nat) :
    linQ u (linQ v f) n = linQ v (linQ u f) n := by
  induction u generalizing n with
  | nil =>
    change 0 = linQ v (fun _ => 0) n
    exact (linQ_zero_window _ _ _ (by simp)).symm
  | cons a u ih =>
    change a * linQ v f n + linQ u (linQ v f) (n+1) =
      linQ v (fun t => a * f t + linQ u f (t+1)) n
    rw [linQ_add, linQ_mul, linQ_shift, ih]

/-- An annihilating recurrence with a nonzero oldest coefficient propagates
    a zero tail backwards to the beginning of the sequence. -/
theorem backward_zero (a : ℚ) (cs : List ℚ) (f : Nat → ℚ) (ha : a ≠ 0)
    (rel : ∀ n, linQ (a::cs) f n = 0) (N : Nat) (event : ∀ n, N ≤ n → f n = 0) :
    ∀ n, f n = 0 := by
  induction N with
  | zero => exact fun n => event n (Nat.zero_le _)
  | succ N ih =>
    apply ih
    intro n hn
    by_cases h : N < n
    · exact event n h
    · have e : n = N := by omega
      subst n
      have z := linQ_zero_window cs f (N+1) (fun i _ => event _ (by omega))
      have r := rel N
      simp only [linQ, z, add_zero, mul_eq_zero] at r
      exact r.resolve_left ha

/-- A delta in the first d observations of a shift-combination certifies
    minimal order even for a relation required only on an arbitrary tail. -/
theorem delta_lower_bound (s : Nat → ℚ) (a : ℚ) (c b co : List ℚ) (D K N : Nat)
    (ha : a ≠ 0) (rel : ∀ n, linQ (a::c) s n = 0)
    (zeros : ∀ i, i < D → linQ b s i = 0) (pivot : linQ b s D ≠ 0)
    (hlen : co.length = K) (candidate : ∀ n, N ≤ n → s (n+K) = linQ co s n) :
    D < K := by
  let r := fun n => s (n+K) - linQ co s n
  have annih (n : Nat) : linQ (a::c) r n = 0 := by
    dsimp only [r]
    rw [linQ_sub, linQ_shift, rel, linQ_comm]
    have h := linQ_zero_window co (linQ (a::c) s) n (fun i _ => rel (n+i))
    rw [h, sub_zero]
  have allZero := backward_zero a c r ha annih N (fun n hn => sub_eq_zero.mpr (candidate n hn))
  by_contra! small
  let t := D-K
  have ht : t + K = D := by dsimp only [t]; omega
  have h := linQ_zero_window b r t (fun i _ => allZero (t+i))
  dsimp only [r] at h
  rw [linQ_sub, linQ_shift, linQ_comm b co, ht] at h
  have z := linQ_zero_window co (linQ b s) t (fun i hi => zeros _ (by rw [hlen] at hi; omega))
  rw [z, sub_zero] at h
  exact pivot h
end Seven
