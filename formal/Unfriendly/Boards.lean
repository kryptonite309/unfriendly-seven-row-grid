import Unfriendly.Geometry
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
namespace Seven
set_option maxRecDepth 20000

/-- The literal predicate reads a given list of columns without enumerating successors. -/
def goodTail (h : Nat) (a b : Col) : List Col → Bool
  | [] => valid h (some a) b none
  | c::cs => admissible h c && valid h (some a) b (some c) && goodTail h b c cs
def legal (h : Nat) : List Col → Bool
  | [] => false
  | [a] => admissible h a && !(bit a 0) && valid h none a none
  | a::b::cs => admissible h a && admissible h b && !(bit a 0)
    && valid h none a (some b) && goodTail h a b cs

theorem repack (s : State) : pair (left s) (right s) = s := by
  apply Fin.ext
  simp only [pair, left, right]
  omega
theorem mem_columns (h : Nat) (c : Col) : c ∈ columns h ↔ admissible h c = true := by
  simp [columns, List.mem_finRange]
theorem mem_starts (h : Nat) (s : State) : s ∈ (strip h).starts ↔
    admissible h (left s) = true ∧ admissible h (right s) = true ∧
    bit (left s) 0 = false ∧ valid h none (left s) (some (right s)) = true := by
  simp [strip, (freeze _).spec, states, List.mem_finRange, and_assoc]

theorem expand_tail (h k : Nat) (s : State) (ha : admissible h (left s) = true)
    (hb : admissible h (right s) = true) :
    (strip h).tails (k+1) s = ((columns h).filter
    (fun c => valid h (some (left s)) (right s) (some c))).flatMap
    (fun c => ((strip h).tails k (pair (right s) c)).map (c :: ·)) := by
  rw [Diagram.tails]
  simp only [strip, atS, tab_get, nextAt, ha, hb, Bool.and_self, if_true,
    List.flatMap_map, Function.comp_def, unpack_right]

theorem mem_tails_iff (h k : Nat) (s : State) (cs : List Col)
    (ha : admissible h (left s) = true) (hb : admissible h (right s) = true) :
    cs ∈ (strip h).tails k s ↔ cs.length = k ∧ goodTail h (left s) (right s) cs = true := by
  induction k generalizing s cs with
  | zero =>
    cases cs with
    | nil => simp [Diagram.tails, strip, ha, hb, goodTail]
    | cons c cs => simp [Diagram.tails, strip, ha, hb]
  | succ k ih =>
    rw [expand_tail h k s ha hb]
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.mem_flatMap, List.mem_filter, mem_columns, List.mem_map,
        List.cons.injEq, List.length_cons, Nat.succ.injEq, goodTail, Bool.and_eq_true]
      constructor
      · rintro ⟨d, ⟨hd,hv⟩, rest, hr, rfl, rfl⟩
        obtain ⟨hl,hg⟩ := (ih (pair (right s) d) rest (by simpa using hb) (by simpa using hd)).1 hr
        exact ⟨hl, ⟨hd,hv⟩, by simpa using hg⟩
      · rintro ⟨hl, ⟨hc,hv⟩, hg⟩
        exact ⟨c, ⟨hc,hv⟩, cs,
          (ih (pair (right s) c) cs (by simpa using hb) (by simpa using hc)).2
            ⟨hl, by simpa using hg⟩, rfl, rfl⟩

theorem mem_boards_iff (h n : Nat) (xs : List Col) :
    xs ∈ (strip h).boards n ↔ xs.length = n ∧ legal h xs = true := by
  match n, xs with
  | 0, [] => simp [Diagram.boards, legal]
  | 0, _::_ => simp [Diagram.boards]
  | 1, [] => simp [Diagram.boards, legal]
  | 1, [a] => simp [Diagram.boards, strip, legal, mem_columns, and_assoc]
  | 1, _::_::_ => simp [Diagram.boards]
  | k+2, [] => simp [Diagram.boards, legal]
  | k+2, [_] => simp [Diagram.boards]
  | k+2, a::b::cs =>
    simp only [Diagram.boards, List.mem_flatMap, List.mem_map, List.cons.injEq,
      List.length_cons, Nat.succ.injEq, legal, Bool.and_eq_true, Bool.not_eq_true',
      mem_starts]
    constructor
    · rintro ⟨s,⟨ha,hb,hc,hv⟩,z,hz,rfl,rfl,rfl⟩
      obtain ⟨hl,hg⟩ := (mem_tails_iff h k s z ha hb).1 hz
      exact ⟨hl, ⟨⟨⟨ha,hb⟩,hc⟩,hv⟩,hg⟩
    · rintro ⟨hl, ⟨⟨⟨ha,hb⟩,hc⟩,hv⟩,hg⟩
      refine ⟨pair a b, by simpa using And.intro ha ⟨hb,hc,hv⟩, cs, ?_, by simp⟩
      exact (mem_tails_iff h k _ _ (by simpa using ha) (by simpa using hb)).2 ⟨hl,by simpa using hg⟩

theorem tails_nodup (h k : Nat) (s : State) (ha : admissible h (left s) = true)
    (hb : admissible h (right s) = true) : ((strip h).tails k s).Nodup := by
  induction k generalizing s with
  | zero => simp only [Diagram.tails]; split <;> simp
  | succ k ih =>
    rw [expand_tail h k s ha hb, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro c hc
      have hcol := (mem_columns h c).1 (List.mem_filter.1 hc).1
      exact (ih (pair (right s) c) (by simpa using hb) (by simpa using hcol)).map
        (fun _ _ e => (List.cons.inj e).2)
    · have nd := ((List.nodup_finRange 128).filter (admissible h)).filter
          (fun c => valid h (some (left s)) (right s) (some c))
      apply nd.imp; intro a b ne x hx hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.1 hx
      obtain ⟨v,_,e⟩ := List.mem_map.1 hy
      exact ne (List.cons.inj e).1.symm

theorem boards_nodup (h n : Nat) : ((strip h).boards n).Nodup := by
  match n with
  | 0 => simp [Diagram.boards]
  | 1 =>
    apply List.Nodup.map (fun _ _ e => (List.cons.inj e).1)
    exact ((List.nodup_finRange 128).filter (admissible h)).filter _
  | k+2 =>
    rw [Diagram.boards, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro s hs
      obtain ⟨ha,hb,_,_⟩ := (mem_starts h s).1 hs
      exact (tails_nodup h k s ha hb).map (fun _ _ e => (List.cons.inj (List.cons.inj e).2).2)
    · have nd : (strip h).starts.Nodup := by
        simp only [strip, (freeze _).spec]; exact (List.nodup_finRange _).filter _
      apply nd.imp; intro s t ne x hx hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.1 hx
      obtain ⟨v,_,e⟩ := List.mem_map.1 hy
      have ab := List.cons.inj e
      apply ne
      rw [← repack s, ← repack t, ab.1, (List.cons.inj ab.2).1]
end Seven
