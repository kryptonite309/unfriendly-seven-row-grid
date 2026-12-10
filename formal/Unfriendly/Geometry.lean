import Std

/-! Free-boundary grid strips of height at most seven, without symmetry reduction. -/
namespace Seven
set_option maxRecDepth 20000

abbrev Col := Fin 128
abbrev State := Fin (128 * 128)
abbrev Vec := Vector Int (128 * 128)
abbrev atS {α : Type} (v : Vector α (128 * 128)) (s : State) := v[s.val]
/- Keep executable tables opaque to definitional reduction. The stored equality
   supplies their full specification without expanding a 16,384-entry table. -/
structure Frozen {α : Type} (x : α) where
  val : α
  spec : val = x
opaque freeze {α : Type} (x : α) : Frozen x := ⟨x,rfl⟩
def tab {α : Type} {n : Nat} (f : Fin n → α) := (freeze (Vector.ofFn f)).val
@[simp] theorem tab_get {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (hi : i<n) :
  (tab f)[i] = f ⟨i,hi⟩ := by rw [tab, (freeze _).spec, Vector.getElem_ofFn]
def pair (a b : Col) : State :=
  ⟨a.val * 128 + b.val, by have := a.isLt; have := b.isLt; omega⟩
def left (s : State) : Col := ⟨s.val / 128, by have := s.isLt; omega⟩
def right (s : State) : Col := ⟨s.val % 128, Nat.mod_lt _ (by decide)⟩
@[simp] theorem unpack_left (a b : Col) : left (pair a b) = a := by
  apply Fin.ext; simp only [left, pair]; have := b.isLt; omega
@[simp] theorem unpack_right (a b : Col) : right (pair a b) = b := by
  apply Fin.ext; simp only [right, pair]; have := b.isLt; omega


def admissible (h : Nat) (c : Col) : Bool := decide (c.val < 2^h)
def columns (h : Nat) := (List.finRange 128).filter (admissible h)
def states := List.finRange (128 * 128)
def bit (c : Col) (i : Nat) := c.val.testBit i
def localOK (h : Nat) (l : Option Col) (b : Col) (r : Option Col) (i : Nat) : Bool := Id.run do
  let neighbours := (if i > 0 then [bit b (i-1)] else [])
                 ++ (if i+1 < h then [bit b (i+1)] else [])
                 ++ (l.map (fun a => bit a i)).toList
                 ++ (r.map (fun c => bit c i)).toList
  return decide (2 * neighbours.count (bit b i) ≤ neighbours.length)
def valid (h : Nat) (l : Option Col) (b : Col) (r : Option Col) : Bool :=
  (List.range h).all (localOK h l b r)


structure Diagram where
  rows : Vector (List State) (128 * 128)
  starts : List State
  finish : State → Bool
  singletons : List Col

def nextAt (h : Nat) (s : State) : List State :=
  if admissible h (left s) && admissible h (right s) then
    ((columns h).filter (fun c => valid h (some (left s)) (right s) (some c))).map (pair (right s))
  else []
def strip (h : Nat) : Diagram where
  rows := tab (nextAt h)
  starts := (freeze (states.filter (fun s => admissible h (left s) && admissible h (right s)
    && !(bit (left s) 0) && valid h none (left s) (some (right s))))).val
  finish := fun s => admissible h (left s) && admissible h (right s)
    && valid h (some (left s)) (right s) none
  singletons := (columns h).filter (fun b => !(bit b 0) && valid h none b none)

theorem count_flat {α β : Type} (xs : List α) (f : α → List β) :
    ((xs.flatMap f).length : Int) = (xs.map (fun a => ((f a).length : Int))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, Int.natCast_add,
      List.map_cons, List.sum_cons, ih]


def total (xs : List State) (v : Vec) : Int := (xs.map (atS v)).sum

def zeroV : Vec := tab (fun _ => 0)
def mix (a : Int) (v w : Vec) : Vec := tab (fun s => a * atS v s + atS w s)
theorem total_mix (xs : List State) (a : Int) (v w : Vec) :
    total xs (mix a v w) = a * total xs v + total xs w := by
  induction xs with
  | nil => simp [total]
  | cons s xs ih =>
    change atS (mix a v w) s + total xs (mix a v w) =
      a * (atS v s + total xs v) + (atS w s + total xs w)
    rw [ih]; simp only [mix, atS, tab_get, Int.mul_add]; omega

theorem total_zero (xs : List State) : total xs zeroV = 0 := by
  induction xs with
  | nil => rfl
  | cons s xs ih => change atS zeroV s + total xs zeroV = 0; rw [ih]; simp [zeroV, atS]

/-- Coefficients run from the oldest to the newest observation. -/
def lin : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | a::cs, f, k => a * f k + lin cs f (k+1)

namespace Diagram
variable (M : Diagram)
/-- Legal suffixes, after a pair of columns whose left column has already been checked.
    Each appended column checks the middle column. The empty suffix checks the end. -/
def tails : Nat → State → List (List Col)
  | 0, s => if M.finish s then [[]] else []
  | k+1, s => (atS M.rows s).flatMap (fun t => (tails k t).map (right t :: ·))

def boards : Nat → List (List Col)
  | 0 => []
  | 1 => M.singletons.map ([·])
  | k+2 => M.starts.flatMap (fun s => (M.tails k s).map (fun tail => left s :: right s :: tail))
def count (n : Nat) : Int := (M.boards n).length

def op (v : Vec) : Vec := tab (fun s => total (atS M.rows s) v)
def observe (v : Vec) : Int := total M.starts v
def terminal : Vec := tab (fun s => if M.finish s then 1 else 0)
def iter : Nat → Vec → Vec
  | 0, v => v
  | k+1, v => M.op (iter k v)
theorem iter_succ' (k : Nat) (v : Vec) : M.iter (k+1) v = M.iter k (M.op v) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg M.op ih

theorem tail_count (k : Nat) (s : State) : ((M.tails k s).length : Int) = atS (M.iter k M.terminal) s := by
  induction k generalizing s with
  | zero =>
    simp only [tails, iter, terminal, atS, tab_get]; split <;> rfl
  | succ k ih =>
    simp only [tails, count_flat, List.length_map, ih, iter, op, total, atS, tab_get]

theorem count_eq (k : Nat) : M.count (k+2) = M.observe (M.iter k M.terminal) := by
  simp only [count, boards, count_flat, List.length_map, tail_count, observe, total]

theorem op_mix (a : Int) (v w : Vec) : M.op (mix a v w) = mix a (M.op v) (M.op w) := by
  apply Vector.ext; intro i hi
  simp only [op, mix, atS, tab_get]
  exact total_mix (atS M.rows ⟨i,hi⟩) a v w
theorem iter_mix (k : Nat) (a : Int) (v w : Vec) :
    M.iter k (mix a v w) = mix a (M.iter k v) (M.iter k w) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, ih, op_mix]
theorem op_zero : M.op zeroV = zeroV := by
  apply Vector.ext; intro i hi
  simp only [op, zeroV, tab_get]
  exact total_zero (atS M.rows ⟨i,hi⟩)
theorem iter_zero (k : Nat) : M.iter k zeroV = zeroV := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, ih, op_zero]

def poly : List Int → Vec → Vec
  | [], _ => zeroV
  | a::cs, v => mix a v (M.op (poly cs v))
def samples (k : Nat) := M.observe (M.iter k M.terminal)
theorem observe_poly (cs : List Int) (v : Vec) (k : Nat) :
    M.observe (M.iter k (M.poly cs v)) = lin cs (fun n => M.observe (M.iter n v)) k := by
  induction cs generalizing k with
  | nil => simp only [poly, iter_zero, observe, total_zero, lin]
  | cons a cs ih =>
    rw [poly, M.iter_mix, show M.observe (mix a (M.iter k v) (M.iter k (M.op (M.poly cs v)))) =
      a * M.observe (M.iter k v) + M.observe (M.iter k (M.op (M.poly cs v))) from total_mix _ _ _ _,
      ← M.iter_succ', ih]; rfl

def trace : Nat → Vec → List Int
  | 0, _ => []
  | k+1, v => M.observe v :: trace k (M.op v)
theorem trace_get (k : Nat) (v : Vec) (i : Nat) (hi : i < k) :
    (M.trace k v)[i]? = some (M.observe (M.iter i v)) := by
  induction k generalizing i v with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [trace, List.getElem?_cons_succ, iter_succ']; exact ih _ _ (by omega)
end Diagram
end Seven
