import Unfriendly.Recurrence
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace Seven
set_option maxRecDepth 20000

theorem wave_mod (k : Nat) : wave k % 2 = wave k := by
  unfold wave; split <;> decide
theorem wave_residue (k j : Nat) : wave (k%3066+j) = wave (k+j) := by
  simp only [wave, Nat.mod_add_mod]
theorem wave_step (k : Nat) : (lin weights wave k + wave (k+248)) % 2 = 0 := by
  let i : Fin 3066 := ⟨k%3066, Nat.mod_lt _ (by decide)⟩
  have h := wave_recurrence i
  have terms : lin weights wave i.val = lin weights wave k :=
    lin_congr _ _ _ _ _ (fun j _ => wave_residue k j)
  rw [terms, show wave (i.val+248) = wave (k+248) from wave_residue k 248] at h
  exact h

theorem lin_congr_mod (cs : List Int) (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < cs.length → f (n+i) % 2 = g (n+i) % 2) :
    lin cs f n % 2 = lin cs g n % 2 := by
  induction cs generalizing n with
  | nil => rfl
  | cons a cs ih =>
    have first := h 0 (by simp)
    simp only [Nat.add_zero] at first
    have rest := ih (n+1) (fun i hi => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h (i+1) (by simpa using hi))
    have prod : a * f n % 2 = a * g n % 2 := by
      rw [Int.mul_emod, first, ← Int.mul_emod]
    calc
      _ = ((a*f n)%2 + lin cs f (n+1)%2)%2 := Int.add_emod _ _ _
      _ = ((a*g n)%2 + lin cs g (n+1)%2)%2 := by rw [prod, rest]
      _ = _ := (Int.add_emod _ _ _).symm

theorem sample_parity (n : Nat) : samples n % 2 = wave n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hi : n < 248
    · rw [sample_known n (by omega)]; exact wave_initial ⟨n,hi⟩
    · let k := n-248
      have e : k+248=n := by dsimp only [k]; omega
      have h := lin_congr_mod weights samples wave k (fun i hi' => by
        rw [weights_length] at hi'; rw [ih (k+i) (by omega), wave_mod])
      have r := recurrence k
      have w := wave_step k
      rw [e] at r w
      have z := wave_mod n
      omega

theorem exact_parity (n : Nat) : count (n+2) % 2 = wave n := by
  rw [count_eq]; exact sample_parity n
theorem wave_period (n : Nat) : wave (n+3066) = wave n := by simp [wave]
theorem period (n : Nat) (hn : 2 ≤ n) : count (n+3066) % 2 = count n % 2 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2, by omega⟩
  rw [show k+2+3066=(k+3066)+2 by omega, exact_parity, exact_parity, wave_period]
theorem wave_multiple (n t : Nat) : wave (n+3066*t) = wave n := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, wave_period, ih]

/-- Every eventual period is a multiple of 3066, with an arbitrary onset. -/
theorem period_divides (p N : Nat) (hp : ∀ n, N ≤ n → count (n+p)%2 = count n%2) :
    3066 ∣ p := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra nz
  let j := mismatch (p%3066)
  have hj := (wave_distinguishes ⟨p%3066, Nat.mod_lt _ (by decide)⟩).resolve_left nz
  let k := j+3066*N
  have h := hp (k+2) (by dsimp only [k]; omega)
  rw [show k+2+p=(k+p)+2 by omega, exact_parity, exact_parity] at h
  have e : k+p=(j+p)+3066*N := by dsimp only [k]; omega
  rw [e, wave_multiple, show wave k = wave j from wave_multiple _ _] at h
  apply hj
  simpa only [wave, Nat.add_mod_mod] using h.symm
theorem first_exception : count 1 % 2 ≠ count 3067 % 2 := by
  rw [width_one, show 3067=3065+2 by decide, exact_parity, wave_last]; decide
theorem population : ((List.range 3066).map (fun k => count (k+2)%2)).sum = 1556 := by
  simp only [exact_parity, wave_population]

def block (f : Nat → Int) : Nat → Nat → Int
  | 0,_ => 0
  | k+1,j => f j + block f k (j+1)
theorem block_roll (f : Nat → Int) (k j : Nat) :
    block f k (j+1) + f j = block f k j + f (j+k) := by
  induction k generalizing j with
  | zero => simp [block]
  | succ k ih =>
    have t := ih (j+1)
    rw [show j+1+k=j+(k+1) by omega] at t
    simp only [block]; omega
theorem block_list (f : Nat → Int) (k j : Nat) :
    block f k j = ((List.range k).map (fun i => f (j+i))).sum := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, ← ih, block]
    have t := block_roll f k j; omega
theorem all_populations (j : Nat) :
    ((List.range 3066).map (fun i => count ((j+i)+2)%2)).sum = 1556 := by
  simp only [exact_parity, ← block_list]
  induction j with
  | zero => simpa only [block_list, Nat.zero_add] using wave_population
  | succ j =>
    have t := block_roll wave 3066 j
    rw [wave_period, ‹block wave 3066 j = 1556›] at t; omega
end Seven
