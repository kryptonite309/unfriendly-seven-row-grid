import Unfriendly.MinOrder
namespace Seven
namespace Smaller
set_option maxRecDepth 20000

structure Case where
  height : Nat
  d : Nat
  skip : Nat
  one : Int
  q : List Int
  num : List Int
  init : List Int
  sep : List Int
  pivot : Int
abbrev M (c : Case) := strip c.height
def window (c : Case) (i : Nat) : Int := (c.init[i]?).getD 0
def predCount (c : Case) : Nat → Int
  | 0 => 0
  | 1 => c.one
  | n+2 => window c n
def res (c : Case) (f : Nat → Int) (n : Nat) :=
  lin c.q (fun j => if c.d ≤ n+j then f (n+j-c.d) else 0) 0
def numAt (c : Case) (n : Nat) : Int := (c.num[n]?).getD 0
def w (c : Case) := (M c).poly c.q (M c).terminal
def seq (c : Case) (n : Nat) := (M c).samples (n+c.skip)
def start (c : Case) := c.d+c.skip+2
def look (c : Case) := 2*c.d+c.skip+2
def oldest (c : Case) := c.q.headD 0
structure Checks (c : Case) : Prop where
  pos : 0 < c.d
  degree : c.q.length = c.d+1
  unit : c.q.getLast? = some 1
  head : c.q = oldest c :: c.q.tail
  nonzero : oldest c ≠ 0
  numeratorSize : c.num.length ≤ start c
  single : (M c).count 1 = c.one
  observations : (M c).trace (look c) (M c).terminal = c.init
  residue : ∀ i : Fin 9, c.skip ≤ i.val → (M c).observe ((M c).iter i.val (w c)) = 0
  killed : (M c).iter 9 (w c) = zeroV
  early : ∀ i : Fin (start c), res c (predCount c) i.val = numAt c i.val
  sepLen : c.sep.length = c.d
  delta : ∀ i : Fin c.d, lin c.sep (fun j => window c (j+c.skip)) i.val =
      if i.val=c.d-1 then c.pivot else 0
  pivot_ne : c.pivot ≠ 0

theorem iter_add (M : Diagram) (a b : Nat) (v : Vec) :
    M.iter (a+b) v = M.iter a (M.iter b v) := by
  induction a with
  | zero => simp [Diagram.iter]
  | succ a ih => rw [Nat.succ_add]; exact congrArg M.op ih
theorem raw_rel {c : Case} (H : Checks c) (k : Nat) (hk : c.skip ≤ k) :
    lin c.q (M c).samples k = 0 := by
  have e := (M c).observe_poly c.q (M c).terminal k
  change (M c).observe ((M c).iter k (w c)) = lin c.q (M c).samples k at e
  rw [← e]
  by_cases h : k < 9
  · exact H.residue ⟨k,h⟩ hk
  · obtain ⟨n,rfl⟩ : ∃ n, k=n+9 := ⟨k-9, by omega⟩
    rw [iter_add, H.killed, Diagram.iter_zero]; exact total_zero _
theorem win_correct {c : Case} (H : Checks c) (n : Nat) (hn : n < look c) :
    (M c).samples n = window c n := by
  have e := (M c).trace_get (look c) (M c).terminal n hn
  rw [H.observations] at e
  simp [window, e, Diagram.samples]
theorem count_correct {c : Case} (H : Checks c) (n : Nat) (hn : n < look c+2) :
    (M c).count n = predCount c n := by
  match n with
  | 0 => rfl
  | 1 => exact H.single
  | k+2 => rw [Diagram.count_eq]; exact win_correct H _ (by omega)

theorem coefficient_identity {c : Case} (H : Checks c) (n : Nat) :
    res c (M c).count n = numAt c n := by
  by_cases h : n < start c
  · rw [← H.early ⟨n,h⟩]; apply lin_congr; intro i hi
    rw [H.degree] at hi
    simp only [Nat.zero_add]; split
    · apply count_correct H; unfold start at h; unfold look; omega
    · rfl
  · obtain ⟨k,hk⟩ : ∃ k, n=k+c.d+2 ∧ c.skip≤k := by
      refine ⟨n-c.d-2, ?_⟩; unfold start at h; omega
    have h' : res c (M c).count n = lin c.q (M c).samples k := by
      apply lin_congr; intro i _
      simp only [Nat.zero_add, show c.d ≤ n+i by omega, if_true]
      rw [show n+i-c.d=(k+i)+2 by omega, Diagram.count_eq]; rfl
    rw [h', raw_rel H _ hk.2]
    simp [numAt, List.getElem?_eq_none (by have := H.numeratorSize; omega : c.num.length ≤ n)]

theorem min_order {c : Case} (H : Checks c) (co : List ℚ) (N : Nat)
    (cand : ∀ n, N ≤ n → ((M c).count (n+co.length) : ℚ) =
      linQ co (fun j => ((M c).count j : ℚ)) n) : c.d ≤ co.length := by
  let s := fun j => (seq c j : ℚ)
  have sCount : s = fun j => ((M c).count (j+(c.skip+2)) : ℚ) := by
    funext j; rw [← Nat.add_assoc, Diagram.count_eq]; rfl
  have rel (n : Nat) : linQ ((oldest c : ℚ)::rational c.q.tail) s n = 0 := by
    have eqf : lin c.q (seq c) n = lin c.q (M c).samples (n+c.skip) :=
      lin_congr _ _ _ _ _ (fun i _ => by unfold seq; rw [show n+i+c.skip=n+c.skip+i by omega])
    have e : ((lin c.q (seq c) n : Int) : ℚ) = 0 := by rw [eqf, raw_rel H _ (by omega)]; simp
    rw [cast_lin] at e
    conv at e => lhs; arg 1; rw [H.head]; simp only [rational, List.map_cons]
    exact e
  have delta (i : Nat) (hi : i<c.d) :
      linQ (rational c.sep) s i = if i=c.d-1 then (c.pivot : ℚ) else 0 := by
    rw [show linQ (rational c.sep) s i = (lin c.sep (seq c) i : ℚ) from (cast_lin _ _ _).symm]
    have e : lin c.sep (seq c) i = lin c.sep (fun j => window c (j+c.skip)) i :=
      lin_congr _ _ _ _ _ (fun j hj => by
        rw [H.sepLen] at hj; apply win_correct H; unfold look; omega)
    rw [e,H.delta ⟨i,hi⟩]; split <;> simp_all
  have lb := delta_lower_bound s (oldest c) (rational c.q.tail) (rational c.sep) co
    (c.d-1) co.length N (by exact_mod_cast H.nonzero) rel
    (fun i hi => by rw [delta _ (by omega), if_neg (by omega)]) (by
      rw [delta _ (by have := H.pos; omega), if_pos rfl]; exact_mod_cast H.pivot_ne) rfl (by
      intro n hn; rw [sCount, linQ_shift co (fun j => ((M c).count j : ℚ))]
      dsimp only
      rw [show n+co.length+(c.skip+2)=n+(c.skip+2)+co.length by omega]
      exact cand _ (by omega))
  omega
end Smaller
end Seven
