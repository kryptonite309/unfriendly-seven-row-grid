import Unfriendly.Certificates
namespace Seven
set_option maxRecDepth 20000

theorem lin_congr (cs : List Int) (f g : Nat → Int) (n m : Nat)
    (h : ∀ i, i < cs.length → f (n+i) = g (m+i)) : lin cs f n = lin cs g m := by
  induction cs generalizing n m with
  | nil => rfl
  | cons a cs ih =>
    have first := h 0 (by simp)
    simp only [Nat.add_zero] at first
    simp only [lin, first]
    congr 1
    apply ih
    intro i hi
    simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h (i+1) (by simpa using hi)

theorem tail_recurrence (k : Nat) : lin coeffs samples k = 0 := by
  rw [show lin coeffs samples k = observe (iter k witness) by
    unfold samples witness; exact (observe_poly _ _ _).symm]
  obtain ⟨h₀,h₁,h₂⟩ := grid_certificate
  cases k with
  | zero => exact h₀
  | succ k =>
    cases k with
    | zero => exact h₁
    | succ k => rw [iter_succ', iter_succ', h₂, iter_zero]; exact total_zero _

theorem lin_last (cs : List Int) (f : Nat → Int) (k : Nat) :
    lin (cs ++ [1]) f k = lin cs f k + f (k+cs.length) := by
  induction cs generalizing k with
  | nil => simp [lin]
  | cons a cs ih =>
    simp only [List.cons_append, lin, ih, List.length_cons, Nat.add_assoc]
    rw [Nat.add_comm 1 cs.length, Int.add_assoc]

theorem recurrence (k : Nat) : lin weights samples k + samples (k+248) = 0 := by
  simpa only [coeffs, lin_last, weights_length] using tail_recurrence k
theorem sample_known (n : Nat) (h : n < 495) : samples n = known n := by
  have e := trace_get 495 terminal n h
  rw [trace_certificate] at e
  simp only [known, e, Option.getD_some]; rfl
theorem count_known (n : Nat) (h : n < 497) : count n = knownCount n := by
  match n with
  | 0 => rfl
  | 1 => exact width_one
  | k+2 => rw [count_eq]; exact sample_known k (by omega)

/-- Coefficientwise equality of Q(x) times the actual counting series with N(x). -/
theorem generating_function (n : Nat) : convolution count n = givenNum n := by
  by_cases hn : n < 250
  · rw [← small_coefficients ⟨n,hn⟩]
    apply lin_congr
    intro i hi
    rw [coeffs_length] at hi
    simp only [Nat.zero_add]; split
    · apply count_known; omega
    · rfl
  · obtain ⟨k,rfl⟩ : ∃ k, n = k + 250 := ⟨n-250, by omega⟩
    have h : convolution count (k+250) = lin coeffs samples k := by
      apply lin_congr; intro i hi
      simp only [Nat.zero_add, show 248 ≤ k+250+i by omega, if_true]
      rw [show k+250+i-248 = (k+i)+2 by omega, count_eq]; rfl
    rw [h, tail_recurrence]
    simp only [givenNum, List.getElem?_eq_none (show numerator.length ≤ k+250 by rw [numerator_length]; omega)]
    rfl
theorem actual_last_residual : convolution count 249 = -327680 :=
  (generating_function 249).trans last_residual
end Seven
