import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1

-- Credit: @a458312
-- Source: https://github.com/alchemist2014/left-to-solve-research/releases/tag/unique-sums-and-sidon-sets-v1

/-!
Proof of the upper bound in M_{2,2}(4)=14, from Jamar Johnson's
*Finite tests for uniquely represented sums* (18 December 2026).

Parametrize three positive singleton sums a < b < c by the gaps
a, b-a, c-b, padding above N if necessary. A split compares two
positive parameters and covers both strict orders and the equality
case. The kernel checks all 629 leaves. Each certificate lists the
linear forms of the positive marks, a cutoff and an obstruction.
Pairs of identical forms cancel modulo two for every specialization.
After verifying the parity recurrence this way, either a sum has
three representations, or the marks have stopped. In both cases
the prefix contains at most thirteen positive marks.
-/

namespace PrefixFifteen
open OMA.S_infinitely_many_unique_sums_in_an_infinite_b2_two_set Finset
noncomputable section
open scoped Classical

lemma lower_count (A : Set ℕ) (n : ℕ) :
    r A n = ((Icc 0 (n / 2)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  unfold r
  refine Set.ncard_congr (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a,b⟩ ⟨ha,hb,hle,he⟩
    change a ≤ b at hle
    change a + b = n at he
    change a ∈ (Icc 0 (n / 2)).filter (fun i => i ∈ A ∧ n - i ∈ A)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ha, by rwa [show n-a=b by omega]⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ ⟨_,_,_,ha⟩ ⟨_,_,_,hx⟩ h
    change a + b = n at ha
    change x + y = n at hx
    change a = x at h
    exact Prod.ext h (show b=y by omega)
  · intro a ha
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp ha
    obtain ⟨_,hle⟩ := mem_Icc.mp hl
    exact ⟨(a,n-a), ⟨ha,hb,show a ≤ n-a by omega,show a+(n-a) = n by omega⟩,rfl⟩

lemma rep (A : Set ℕ) (h0 : 0 ∈ A) (n : ℕ) :
    r A n = ((Icc 1 (n / 2)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card +
      if n ∈ A then 1 else 0 := by
  have hh : Icc 0 (n / 2) = insert 0 (Icc 1 (n / 2)) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  rw [lower_count, hh, filter_insert]
  simp only [h0, Nat.sub_zero, true_and]
  split <;> simp

lemma split_mem {A : Set ℕ} (h0 : 0 ∈ A) {n : ℕ} (hn : n ∈ A) (hr : r A n ≠ 1) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a < n ∧ b < n ∧ a+b=n := by
  rw [rep A h0, if_pos hn] at hr
  have hpos : 0 < ((Icc 1 (n / 2)).filter (fun a => a ∈ A ∧ n-a ∈ A)).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hpos
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp ha
  obtain ⟨hl,hh⟩ := mem_Icc.mp hl
  exact ⟨a,n-a,ha,hb,by omega,by omega,by omega⟩

def cnt (s : Finset ℕ) (n : ℕ) :=
  (s.filter (fun a => 1 ≤ a ∧ a ≤ n / 2 ∧ n-a ∈ s)).card

lemma run_lower {A : Set ℕ} (h0 : 0 ∈ A) {s : Finset ℕ}
    (hs : ∀ a ∈ s, a ∈ A) (n : ℕ) :
    cnt s n + (if n ∈ s then 1 else 0) ≤ r A n := by
  rw [rep A h0]
  apply Nat.add_le_add
  · apply card_le_card
    intro a ha
    obtain ⟨ha,hl,hh,hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hh⟩,hs a ha,hs _ hb⟩
  · split
    · rename_i h; rw [if_pos (hs n h)]
    · exact Nat.zero_le _

namespace Three
/-- Unordered pairs of entries in a list, including repetitions of an index. -/
def totals {α : Type} [Add α] : List α → List α
  | [] => []
  | a::l => ((a::l).map (a+·)) ++ totals l

lemma map_totals {α : Type} [Add α] (f : α → ℕ) (h : ∀ a b, f (a+b) = f a+f b)
    (l : List α) : (totals l).map f = totals (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [totals,List.map_map,Function.comp_def,h,ih]

lemma count_bit {l : List ℕ} (h : l.Nodup) (n : ℕ) :
    l.count n = if n ∈ l.toFinset then 1 else 0 := by
  by_cases hn : n ∈ l
  · rw [if_pos (List.mem_toFinset.mpr hn),List.count_eq_one_of_mem h hn]
  · rw [if_neg (mt List.mem_toFinset.mp hn),List.count_eq_zero_of_not_mem hn]

def choices (X : Finset ℕ) (n : ℕ) :=
  X.filter fun x => 1 ≤ x ∧ x ≤ n/2 ∧ n-x ∈ X

lemma count_totals {l : List ℕ} (hs : l.Pairwise (· < ·))
    (hpos : ∀ a ∈ l, 0 < a) (n : ℕ) :
    (totals l).count n = (choices l.toFinset n).card := by
  induction l with
  | nil => simp [totals,choices]
  | cons a l ih =>
    obtain ⟨hl,hh⟩ := List.pairwise_cons.mp hs
    have ha := hpos a (by simp)
    specialize ih hh (fun b hb => hpos b (List.mem_cons_of_mem _ hb))
    have less (x : ℕ) (hx : x ∈ l.toFinset) : a < x := hl x (List.mem_toFinset.mp hx)
    have he : l.toFinset.filter (fun x => 1 ≤ x ∧ x ≤ n/2 ∧ n-x ∈ insert a l.toFinset) =
        choices l.toFinset n := by
      ext x
      simp only [choices,mem_filter,mem_insert]
      by_cases hx : x ∈ l.toFinset
      · have := less x hx
        have hne (hle : x ≤ n/2) : n-x ≠ a := by omega
        grind
      · simp [hx]
    have hn : a ∉ choices l.toFinset n := fun h =>
      (lt_irrefl a) (less a (mem_filter.mp h).1)
    have hc : ((a::l).map (a+·)).count n =
        if (1 ≤ a ∧ a ≤ n/2 ∧ n-a ∈ insert a l.toFinset) then 1 else 0 := by
      have hin : n ∈ (a::l).map (a+·) ↔
          (1 ≤ a ∧ a ≤ n/2 ∧ n-a ∈ insert a l.toFinset) := by
        rw [List.mem_map]
        constructor
        · rintro ⟨x,hx,rfl⟩
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ⟨by omega,by omega,mem_insert.mpr (.inl (by omega))⟩
          · have := hl x hx
            exact ⟨by omega,by omega,mem_insert.mpr (.inr (by simpa using hx))⟩
        · rintro ⟨_,h₂,h₃⟩
          exact ⟨n-a,by simpa using h₃,by omega⟩
      have nod : ((a::l).map (a+·)).Nodup :=
        (List.pairwise_cons.mpr ⟨hl,hh⟩).nodup.map (by intro x y heq; exact Nat.add_left_cancel heq)
      rw [count_bit nod]
      simp only [List.mem_toFinset,hin]
    rw [totals,List.count_append,hc,ih,List.toFinset_cons]
    conv => rhs; unfold choices; rw [filter_insert, he]
    split <;> simp [hn,add_comm]
end Three

namespace Three
/-- An explicit finite certificate. At most thirteen positive marks precede
the last stage. A collision, or no remaining positive events, ends the run. -/
def Stops (E : Finset ℕ) : Prop :=
  ∃ (t : ℕ) (s : Finset ℕ),
    (∀ a ∈ s, 0 < a ∧ a ≤ t) ∧
    (∀ j : ℕ, 0 < j → j ≤ t → (j ∈ s ↔
      (choices s j).card % 2 = if j ∈ E then 0 else 1)) ∧
    ((∃ n : ℕ, n ≤ 2*t ∧ 2 < (choices s n).card + (if n ∈ s then 1 else 0)) ∨
       ((∀ e ∈ E, e ≤ t) ∧ (∀ b ∈ s, 2*b ≤ t))) ∧
    (s.filter (· < t)).card ≤ 13

/-- It suffices to cancel all terms through t in a list containing the
labels, marks and the sums of unordered pairs of marks. -/
lemma stop_of_list (e l : List ℕ) (t : ℕ)
    (hne : e.Nodup) (hs : l.Pairwise (· < ·))
    (hb : ∀ a ∈ l, 0 < a ∧ a ≤ t)
    (hlen : l.length ≤ 13 ∨ (l.length ≤ 14 ∧ t ∈ l))
    (cancel : ∀ n : ℕ, n ≤ t → (e ++ (l ++ totals l)).count n % 2 = 0)
    (done : (∃ n : ℕ, n ≤ 2*t ∧ 2 < (l ++ totals l).count n) ∨
        ((∀ a ∈ e, a ≤ t) ∧ (∀ b ∈ l, 2*b ≤ t))) :
    Stops e.toFinset := by
  refine ⟨t,l.toFinset,fun a ha => hb a (List.mem_toFinset.mp ha),?_,?_,?_⟩
  · intro j _ hj
    have hh := cancel j hj
    rw [List.count_append,List.count_append,count_bit hne,count_bit hs.nodup,
      count_totals hs (fun a ha => (hb a ha).1)] at hh
    clear hlen cancel done
    by_cases h : j ∈ l.toFinset <;> by_cases he : j ∈ e.toFinset <;>
      simp only [h,he,if_true,if_false,true_iff,false_iff] at hh ⊢ <;> omega
  · rcases done with ⟨n,hn,hh⟩|⟨hp,hq⟩
    · rw [List.count_append,count_bit hs.nodup,count_totals hs (fun a ha => (hb a ha).1),
        add_comm] at hh
      exact Or.inl ⟨n,hn,hh⟩
    · exact Or.inr ⟨fun a ha => hp a (List.mem_toFinset.mp ha),
        fun b hb => hq b (List.mem_toFinset.mp hb)⟩
  · rcases hlen with h|⟨h,ht⟩
    · exact le_trans (card_filter_le _ _) (l.toFinset_card_le.trans h)
    · have hsub : l.toFinset.filter (· < t) ⊆ l.toFinset.erase t := by
        intro a ha
        obtain ⟨ha,lt⟩ := mem_filter.mp ha
        exact mem_erase.mpr ⟨lt.ne,ha⟩
      have hh := card_le_card hsub
      rw [card_erase_of_mem (List.mem_toFinset.mpr ht)] at hh
      have := l.toFinset_card_le
      omega
end Three

namespace Three
/-- Linear forms in three strictly positive variables.
Only strict inequalities valid throughout the whole cone are used. -/
abbrev V := ℕ × ℕ × ℕ

def dot (p a : V) : ℕ := a.1*p.1 + a.2.1*p.2.1 + a.2.2*p.2.2
def pos (p : V) : Prop := 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2
def below (a b : V) : Bool :=
  decide (a.1 ≤ b.1) && decide (a.2.1 ≤ b.2.1) && decide (a.2.2 ≤ b.2.2)
def earlier (a b : V) : Bool := below a b && !(a == b)

lemma dot_add (p a b : V) : dot p (a+b) = dot p a + dot p b := by
  simp [dot,add_mul]
  omega

lemma dot_le {a b : V} (p : V) (h : below a b) : dot p a ≤ dot p b := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1.1)
    (Nat.mul_le_mul_right _ h.1.2)) (Nat.mul_le_mul_right _ h.2)

lemma dot_lt {a b p : V} (hp : pos p) (h : earlier a b) : dot p a < dot p b := by
  simp only [earlier,Bool.and_eq_true] at h
  have ab : a ≠ b := by intro hl; subst b; simpa using h.2
  have hh := h.1
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hlt : a.1 < b.1 ∨ a.2.1 < b.2.1 ∨ a.2.2 < b.2.2 := by
    by_contra ht
    exact ab (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  have ha := Nat.mul_le_mul_right p.1 hh.1.1
  have hb := Nat.mul_le_mul_right p.2.1 hh.1.2
  have hc := Nat.mul_le_mul_right p.2.2 hh.2
  unfold dot
  rcases hlt with l|l|l
  · have := Nat.mul_lt_mul_of_pos_right l hp.1; omega
  · have := Nat.mul_lt_mul_of_pos_right l hp.2.1; omega
  · have := Nat.mul_lt_mul_of_pos_right l hp.2.2; omega

/-- Cancel identical forms in pairs. A later evaluation can turn even more
forms into equal numbers, which does not affect the parity argument. -/
def toggle (a : V) : List V → List V
  | [] => [a]
  | b::l => if a == b then l else b :: toggle a l

def unmatched (t : V) : List V → List V
  | [] => []
  | a::l => if earlier t a then unmatched t l else toggle a (unmatched t l)

lemma toggle_count (f : V → ℕ) (j : ℕ) (a : V) (l : List V) :
    ((toggle a l).map f).count j % 2 = ((a::l).map f).count j % 2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [toggle]
    split
    · rename_i h
      rw [beq_iff_eq] at h
      subst b
      simp only [List.map_cons,List.count_cons]
      split <;> omega
    · simp only [List.map_cons,List.count_cons] at ih ⊢
      omega

lemma unmatched_count {p : V} (hp : pos p) (t : V) (l : List V)
    (j : ℕ) (hj : j ≤ dot p t) :
    ((unmatched t l).map (dot p)).count j % 2 = (l.map (dot p)).count j % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [unmatched]
    split
    · rename_i h
      have hh := dot_lt hp h
      rw [List.map_cons,List.count_cons_of_ne (by omega : dot p a ≠ j)]
      exact ih
    · rw [toggle_count]
      simp only [List.map_cons,List.count_cons]
      omega
end Three

namespace Three
def within (t lo : V) : List V → Bool
  | [] => true
  | a::l => earlier lo a && below a t && within t a l

lemma all_inside {p t lo : V} (hp : pos p) {l : List V} (h : within t lo l) :
    (l.map (dot p)).Pairwise (· < ·) ∧
    ∀ x ∈ l.map (dot p), dot p lo < x ∧ x ≤ dot p t := by
  induction l generalizing lo with
  | nil => simp
  | cons a l ih =>
    simp only [within,Bool.and_eq_true] at h
    obtain ⟨hl,hu⟩ := ih h.2
    have hh := dot_lt hp h.1.1
    have hb := dot_le p h.1.2
    rw [List.map_cons]
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (hu x hx).1,hl⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hs
    · exact ⟨hh,hb⟩
    · exact ⟨hh.trans (hu x hs).1,(hu x hs).2⟩

def works (e l : List V) (t n : V) : Bool :=
  let v := l ++ totals l
  within t (0,0,0) l &&
  (decide (l.length ≤ 13) || (decide (l.length ≤ 14) && l.contains t)) &&
  (unmatched t (e ++ v)).isEmpty &&
  ((below n (t+t) && decide (2 < v.count n)) ||
    (e.all (fun a => below a t) && l.all (fun a => below (a+a) t)))

def Covered (e : List V) : Prop :=
  ∀ p : V, pos p → (e.map (dot p)).Nodup → Stops (e.map (dot p)).toFinset

/-- A witness works for an entire positive cone. -/
lemma leaf (e l : List V) (t n : V) (ok : works e l t n) : Covered e := by
  intro p hp hne
  simp only [works,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    List.contains_iff_mem,List.all_eq_true] at ok
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := ok
  obtain ⟨hs,hu⟩ := all_inside hp ha
  have he : (l ++ totals l).map (dot p) =
      l.map (dot p) ++ totals (l.map (dot p)) := by
    rw [List.map_append,map_totals _ (dot_add p)]
  refine stop_of_list _ (l.map (dot p)) (dot p t) hne hs ?_ ?_ ?_ ?_
  · simpa [dot] using hu
  · rw [List.length_map]
    exact hb.imp_right (fun h => ⟨h.1,List.mem_map.mpr ⟨t,h.2,rfl⟩⟩)
  · intro j hj
    have hh := unmatched_count hp t (e ++ (l ++ totals l)) j hj
    rw [hc,List.map_append,he] at hh
    exact hh.symm
  · rcases hd with ⟨hle,hlt⟩|⟨heq,hl⟩
    · have h₁ := dot_le p hle
      rw [dot_add] at h₁
      have h₂ := List.count_le_count_map (l := l ++ totals l) (x := n) (f := dot p)
      rw [he] at h₂
      exact Or.inl ⟨dot p n,by omega,hlt.trans_le h₂⟩
    · refine Or.inr ⟨?_,?_⟩
      · intro x hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        exact dot_le p (heq a ha)
      · intro x hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        have := dot_le p (hl a ha)
        rw [dot_add] at this
        omega
end Three

namespace Three
inductive Axis where
  | xyz | yxz | xzy | zxy | yzx | zyx

def reorder (d : Axis) (u : V) : V :=
  match d with
  | .xyz => u
  | .yxz => (u.2.1,u.1,u.2.2)
  | .xzy => (u.1,u.2.2,u.2.1)
  | .zxy => (u.2.2,u.1,u.2.1)
  | .yzx => (u.2.1,u.2.2,u.1)
  | .zyx => (u.2.2,u.2.1,u.1)

def sideA (u : V) : V := (u.1+u.2.1,u.1,u.2.2)
def sideB (u : V) : V := (u.1+u.2.1,0,u.2.2)
def sideC (u : V) : V := (u.1+u.2.1,u.2.1,u.2.2)

lemma transfer {e : List V} (f : V → V) (q : V)
    (h : Covered (e.map f)) (hq : pos q)
    {p : V} (he : ∀ a, dot q (f a) = dot p a)
    (hn : (e.map (dot p)).Nodup) : Stops (e.map (dot p)).toFinset := by
  have hh : (e.map f).map (dot q) = e.map (dot p) := by
    rw [List.map_map]
    exact List.map_congr_left (fun a _ => he a)
  have := h q hq
  rw [hh] at this
  exact this hn

lemma rotate (e : List V) (d : Axis) (h : Covered (e.map (reorder d))) :
    Covered e := by
  intro p hp hh
  refine transfer (reorder d) (reorder d p) h ?_ ?_ hh
  · cases d <;> simp only [pos,reorder] at * <;> tauto
  · intro a
    cases d <;> simp only [dot,reorder] <;> omega

/-- Split the first two variables by strict order, retaining the equality
face. Each new description uses strictly positive integral variables. -/
lemma fork (e : List V) (ha : Covered (e.map sideA)) (hb : Covered (e.map sideB))
    (hc : Covered (e.map sideC)) : Covered e := by
  rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩ hn
  change 0 < x at hx
  change 0 < y at hy
  change 0 < z at hz
  rcases lt_trichotomy y x with h|h|h
  · refine transfer sideA (y,x-y,z) ha ⟨hy,show 0<x-y by omega,hz⟩ ?_ hn
    intro w
    simp only [dot,sideA]
    have := congrArg (w.1 * ·) (show y+(x-y)=x by omega)
    rw [Nat.mul_add] at this
    rw [add_mul]
    omega
  · refine transfer sideB (x,1,z) hb ⟨hx,Nat.zero_lt_one,hz⟩ ?_ hn
    intro w
    simp [dot,sideB,h,add_mul]
  · refine transfer sideC (x,y-x,z) hc ⟨hx,show 0<y-x by omega,hz⟩ ?_ hn
    intro w
    simp only [dot,sideC]
    have := congrArg (w.2.1 * ·) (show x+(y-x)=y by omega)
    rw [Nat.mul_add] at this
    rw [add_mul]
    omega

inductive Tree where
  | tip (l : List V) (t n : V)
  | branch (d : Axis) (a b c : Tree)

def checkTree : Tree → List V → Bool
  | .tip l t n, e => works e l t n
  | .branch d a b c, e =>
    let f := e.map (reorder d)
    checkTree a (f.map sideA) && checkTree b (f.map sideB) && checkTree c (f.map sideC)

lemma sound (w : Tree) (e : List V) (h : checkTree w e) : Covered e := by
  induction w generalizing e with
  | tip l t n => exact leaf e l t n h
  | branch d a b c ia ib ic =>
    simp only [checkTree,Bool.and_eq_true] at h
    exact rotate e d (fork _ (ia _ h.1.1) (ib _ h.1.2) (ic _ h.2))
end Three

namespace Three

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region1 : Covered [(2,2,1),(5,5,3),(13,12,7)] :=
  sound (.tip [(2,2,1),(4,4,2),(5,5,3),(6,6,3),(7,7,4),(10,10,5),(10,10,6),(13,12,7),(13,13,7),(14,14,7),(15,14,8),(15,15,9),(16,16,9)] (16,16,9) (20,20,11)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region2 : Covered [(2,0,1),(5,0,3),(13,0,7)] :=
  sound (.tip [(2,0,1),(4,0,2),(5,0,3),(6,0,3),(7,0,4),(10,0,5),(10,0,6),(14,0,7),(15,0,8),(15,0,9),(16,0,9)] (16,0,9) (20,0,11)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region3 : Covered [(2,0,1),(5,0,3),(13,1,7)] :=
  sound (.branch .xyz
    (.branch .xzy
      (.tip [(3,2,2),(6,4,4),(8,5,5),(9,6,6),(11,7,7),(15,10,10),(16,10,10),(20,13,13),(21,14,13),(21,14,14),(24,15,15),(24,16,15),(25,16,16)] (25,16,16) (31,20,20))
      (.tip [(3,0,2),(6,0,4),(8,0,5),(9,0,6),(11,0,7),(15,0,10),(16,0,10),(20,0,13),(21,0,13),(21,0,14),(25,0,16)] (25,0,16) (31,0,20))
      (.tip [(3,1,2),(6,2,4),(8,3,5),(9,3,6),(11,4,7),(15,5,10),(16,6,10),(20,7,13),(21,7,13),(21,7,14),(24,8,15),(24,9,15),(25,9,16)] (25,9,16) (31,11,20)))
    (.branch .xzy
      (.tip [(3,2,0),(6,4,0),(8,5,0),(9,6,0),(11,7,0),(15,10,0),(16,10,0),(20,13,0),(24,15,0),(24,16,0),(25,16,0)] (25,16,0) (31,20,0))
      (.tip [(3,0,0),(6,0,0),(8,0,0),(9,0,0),(11,0,0),(15,0,0),(16,0,0),(20,0,0),(25,0,0)] (25,0,0) (31,0,0))
      (.tip [(3,1,0),(6,2,0),(8,3,0),(9,3,0),(11,4,0),(15,5,0),(16,6,0),(20,7,0),(24,8,0),(24,9,0),(25,9,0)] (25,9,0) (31,11,0)))
    (.branch .yzx
      (.branch .yxz
        (.branch .zyx
          (.tip [(2,2,1),(4,4,2),(5,5,3),(6,6,3),(7,7,4),(10,10,5),(10,10,6),(13,13,7),(14,14,7),(15,14,9),(15,15,9),(16,16,9)] (16,16,9) (20,20,11))
          (.tip [(2,0,1),(4,0,2),(5,0,3),(6,0,3),(7,0,4),(10,0,5),(10,0,6),(13,0,7),(14,0,7),(16,0,9)] (16,0,9) (20,0,11))
          (.branch .xyz
            (.tip [(2,2,1),(4,4,2),(5,5,3),(6,6,3),(7,7,4),(10,10,5),(10,10,6),(13,13,7),(14,14,7),(15,15,9),(16,15,9),(16,16,9)] (16,16,9) (20,20,11))
            (.tip [(2,0,1),(4,0,2),(5,0,3),(6,0,3),(7,0,4),(10,0,5),(10,0,6),(13,0,7),(14,0,7),(15,0,9),(18,0,9)] (18,0,9) (20,0,10))
            (.tip [(2,0,1),(4,0,2),(5,0,3),(6,0,3),(7,0,4),(10,0,5),(10,0,6),(13,0,7),(14,0,7),(15,0,9),(16,0,9)] (16,0,9) (20,0,11))))
        (.tip [(1,0,2),(2,0,4),(3,0,5),(3,0,6),(4,0,7),(5,0,10),(6,0,10),(7,0,13),(7,0,14),(9,0,14),(9,0,15)] (9,0,15) (12,0,20))
        (.tip [(1,1,2),(2,2,4),(3,3,5),(3,3,6),(4,4,7),(5,5,10),(6,6,10),(7,7,13),(7,7,14),(9,8,14),(9,9,15),(9,9,16)] (9,9,16) (11,11,20)))
      (.tip [(1,0,2),(2,0,4),(3,0,5),(3,0,6),(4,0,7),(5,0,10),(6,0,10),(7,0,13),(7,0,14),(8,0,14)] (8,0,14) (8,0,14))
      (.branch .zyx
        (.tip [(3,2,1),(6,4,2),(8,5,3),(9,6,3),(11,7,4),(15,10,5),(16,10,6),(20,13,7),(21,14,7),(21,14,8),(24,15,9),(24,16,9),(25,16,9)] (25,16,9) (31,20,11))
        (.tip [(3,0,1),(6,0,2),(8,0,3),(9,0,3),(11,0,4),(15,0,5),(16,0,6),(20,0,7),(21,0,7),(21,0,8),(25,0,9)] (25,0,9) (31,0,11))
        (.tip [(3,1,1),(6,2,2),(8,3,3),(9,3,3),(11,4,4),(15,5,5),(16,6,6),(20,7,7),(21,7,7),(21,7,8),(24,8,9),(24,9,9),(25,9,9)] (25,9,9) (31,11,11))))) _ (by decide +kernel)

lemma region4 : Covered [(1,0,2),(3,0,5),(7,1,12)] :=
  rotate _ .zyx (fork _ region1 region2 region3)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region5 : Covered [(1,0,2),(3,0,5),(7,0,12)] :=
  sound (.tip [(1,0,2),(2,0,4),(3,0,5),(3,0,6),(4,0,7),(5,0,10),(6,0,10),(7,0,12)] (7,0,12) (7,0,12)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region6 : Covered [(1,1,2),(3,3,5),(7,6,12)] :=
  sound (.tip [(1,1,2),(2,2,4),(3,3,5),(3,3,6),(4,4,7),(5,5,10),(6,6,10),(7,6,12),(7,7,13),(7,7,14),(8,7,14),(9,9,15),(9,9,16)] (9,9,16) (11,11,20)) _ (by decide +kernel)

lemma region7 : Covered [(2,0,1),(5,0,3),(12,1,6)] :=
  rotate _ .yzx (fork _ region4 region5 region6)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region8 : Covered [(2,0,1),(5,0,3),(12,0,6)] :=
  sound (.tip [(2,0,1),(4,0,2),(5,0,3),(6,0,3),(7,0,4),(10,0,5),(10,0,6),(12,0,6)] (12,0,6) (12,0,6)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region9 : Covered [(2,2,1),(5,5,3),(12,11,6)] :=
  sound (.tip [(2,2,1),(4,4,2),(5,5,3),(6,6,3),(7,7,4),(10,10,5),(10,10,6),(12,11,6),(13,13,7),(14,13,7),(14,14,7),(15,15,9),(16,16,9)] (16,16,9) (20,20,11)) _ (by decide +kernel)

lemma region10 : Covered [(2,0,1),(5,0,3),(11,1,6)] :=
  rotate _ .yxz (fork _ region7 region8 region9)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region11 : Covered [(2,0,1),(5,0,3),(11,0,6)] :=
  sound (.tip [(2,0,1),(4,0,2),(5,0,3),(6,0,3),(7,0,4),(10,0,5),(10,0,6),(11,0,6)] (11,0,6) (11,0,6)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region12 : Covered [(2,2,1),(5,5,3),(11,10,6)] :=
  sound (.tip [(2,2,1),(4,4,2),(5,5,3),(6,6,3),(7,7,4),(10,10,5),(10,10,6),(11,10,6),(13,12,7),(13,13,7),(14,14,7),(15,15,9),(16,15,9)] (16,15,9) (18,17,10)) _ (by decide +kernel)

lemma region13 : Covered [(2,1,0),(5,3,0),(10,6,1)] :=
  rotate _ .zxy (fork _ region10 region11 region12)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region14 : Covered [(3,2,0),(7,5,0),(21,15,1)] :=
  sound (.branch .zxy
    (.branch .yzx
      (.branch .zyx
        (.tip [(3,3,2),(6,6,4),(7,7,5),(9,9,6),(10,10,7),(14,14,10),(15,15,10),(19,19,13),(21,21,14),(21,21,15),(23,22,16),(23,23,16)] (23,23,16) (29,29,20))
        (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,10),(15,0,10),(19,0,13),(21,0,14),(21,0,15),(26,0,18)] (26,0,18) (29,0,20))
        (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,10),(15,0,10),(19,0,13),(21,0,14),(21,0,15),(23,0,16)] (23,0,16) (29,0,20)))
      (.tip [(2,0,3),(4,0,6),(5,0,7),(6,0,9),(7,0,10),(10,0,14),(10,0,15),(13,0,19),(14,0,21),(15,0,21),(16,0,22)] (16,0,22) (20,0,28))
      (.tip [(2,2,3),(4,4,6),(5,5,7),(6,6,9),(7,7,10),(10,10,14),(10,10,15),(13,13,19),(14,14,21),(15,15,21),(16,15,22),(16,16,23)] (16,16,23) (20,20,29)))
    (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,10),(15,0,10),(19,0,13),(21,0,14),(21,0,15),(22,0,15)] (22,0,15) (22,0,15))
    (.tip [(3,3,2),(6,6,4),(7,7,5),(9,9,6),(10,10,7),(14,14,10),(15,15,10),(19,19,13),(21,21,14),(21,21,15),(22,21,15),(23,23,16)] (23,23,16) (29,29,20))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region15 : Covered [(3,0,0),(7,0,0),(21,0,1)] :=
  sound (.branch .zxy
    (.branch .yxz
      (.tip [(3,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(14,0,0),(15,0,0),(19,0,0),(23,0,0)] (23,0,0) (29,0,0))
      (.tip [(3,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(14,0,0),(15,0,0),(19,0,0),(26,0,0)] (26,0,0) (29,0,0))
      (.tip [(3,3,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(14,14,0),(15,15,0),(19,19,0),(23,22,0),(23,23,0)] (23,23,0) (29,29,0)))
    (.tip [(3,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(14,0,0),(15,0,0),(19,0,0),(22,0,0)] (22,0,0) (22,0,0))
    (.tip [(3,3,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(14,14,0),(15,15,0),(19,19,0),(22,21,0),(23,23,0)] (23,23,0) (29,29,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region16 : Covered [(3,1,0),(7,2,0),(21,6,1)] :=
  sound (.branch .zyx
    (.branch .yzx
      (.branch .yxz
        (.tip [(3,0,1),(6,0,2),(7,0,2),(9,0,3),(10,0,3),(14,0,4),(15,0,5),(19,0,6),(21,0,6),(21,0,7),(23,0,7)] (23,0,7) (29,0,9))
        (.tip [(3,0,1),(6,0,2),(7,0,2),(9,0,3),(10,0,3),(14,0,4),(15,0,5),(19,0,6),(21,0,6),(21,0,7),(26,0,8)] (26,0,8) (29,0,9))
        (.tip [(3,3,1),(6,6,2),(7,7,2),(9,9,3),(10,10,3),(14,14,4),(15,15,5),(19,19,6),(21,21,6),(21,21,7),(23,22,7),(23,23,7)] (23,23,7) (29,29,9)))
      (.tip [(3,0,1),(6,0,2),(7,0,2),(9,0,3),(10,0,3),(14,0,4),(15,0,5),(19,0,6),(21,0,6),(21,0,7),(22,0,7)] (22,0,7) (22,0,7))
      (.tip [(3,3,1),(6,6,2),(7,7,2),(9,9,3),(10,10,3),(14,14,4),(15,15,5),(19,19,6),(21,21,6),(21,21,7),(22,21,7),(23,23,7)] (23,23,7) (29,29,9)))
    (.tip [(1,0,3),(2,0,6),(2,0,7),(3,0,9),(3,0,10),(4,0,14),(5,0,15),(6,0,19),(6,0,21),(7,0,23)] (7,0,23) (9,0,29))
    (.tip [(1,1,3),(2,2,6),(2,2,7),(3,3,9),(3,3,10),(4,4,14),(5,5,15),(6,6,19),(6,6,21),(7,6,21),(7,7,21),(7,7,23)] (7,7,23) (9,9,29))) _ (by decide +kernel)

lemma region17 : Covered [(2,0,1),(5,0,2),(15,1,6)] :=
  rotate _ .xzy (fork _ region14 region15 region16)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region18 : Covered [(2,0,1),(5,0,2),(15,0,6)] :=
  sound (.tip [(2,0,1),(4,0,2),(5,0,2),(6,0,3),(7,0,3),(10,0,4),(10,0,5),(13,0,6),(14,0,7),(16,0,7)] (16,0,7) (20,0,9)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region19 : Covered [(2,2,1),(5,5,2),(15,14,6)] :=
  sound (.branch .xzy
    (.tip [(3,2,2),(6,4,4),(7,5,5),(9,6,6),(10,7,7),(14,10,10),(15,10,10),(19,13,13),(21,14,14),(21,15,14),(21,15,15),(23,16,16)] (23,16,16) (29,20,20))
    (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,10),(15,0,10),(19,0,13),(21,0,15),(23,0,16)] (23,0,16) (29,0,20))
    (.branch .zyx
      (.tip [(3,2,3),(6,4,6),(7,5,7),(9,6,9),(10,7,10),(14,10,14),(15,10,15),(19,13,19),(20,14,21),(21,14,21),(21,15,21),(23,16,23)] (23,16,23) (29,20,29))
      (.tip [(3,0,3),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(14,0,14),(15,0,15),(19,0,19),(20,0,21),(23,0,23)] (23,0,23) (29,0,29))
      (.tip [(3,1,3),(6,2,6),(7,2,7),(9,3,9),(10,3,10),(14,4,14),(15,5,15),(19,6,19),(20,6,21),(21,6,21),(21,7,21),(23,7,23)] (23,7,23) (29,9,29)))) _ (by decide +kernel)

lemma region20 : Covered [(2,0,1),(5,0,2),(14,1,6)] :=
  rotate _ .yxz (fork _ region17 region18 region19)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region21 : Covered [(2,0,1),(5,0,2),(14,0,6)] :=
  sound (.tip [(2,0,1),(4,0,2),(5,0,2),(6,0,3),(7,0,3),(10,0,4),(10,0,5),(13,0,6),(14,0,6)] (14,0,6) (14,0,6)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region22 : Covered [(2,2,1),(5,5,2),(14,13,6)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.tip [(3,2,3),(6,4,6),(7,5,7),(9,6,9),(10,7,10),(14,10,14),(15,10,15),(19,13,19),(19,13,20),(21,14,21),(21,15,21),(22,15,23),(23,16,23)] (23,16,23) (29,20,29))
      (.tip [(3,0,3),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(14,0,14),(15,0,15),(19,0,19),(19,0,20),(22,0,23),(23,0,23)] (23,0,23) (29,0,29))
      (.tip [(3,1,3),(6,2,6),(7,2,7),(9,3,9),(10,3,10),(14,4,14),(15,5,15),(19,6,19),(19,6,20),(21,6,21),(21,7,21),(22,7,23),(23,7,23)] (23,7,23) (29,9,29)))
    (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,10),(15,0,10),(19,0,13),(20,0,13),(21,0,14)] (21,0,14) (30,0,20))
    (.tip [(3,2,2),(6,4,4),(7,5,5),(9,6,6),(10,7,7),(14,10,10),(15,10,10),(19,13,13),(20,14,13),(21,14,14),(21,15,15),(23,16,15),(23,16,16)] (23,16,16) (29,20,20))) _ (by decide +kernel)

lemma region23 : Covered [(2,0,1),(5,0,2),(13,1,6)] :=
  rotate _ .yxz (fork _ region20 region21 region22)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region24 : Covered [(2,2,1),(5,5,2),(13,12,6)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(3,2,3),(6,4,6),(7,5,7),(9,6,9),(10,7,10),(14,10,14),(15,10,15),(19,13,18),(19,13,19),(21,14,21),(21,15,21),(22,15,21),(23,16,23)] (23,16,23) (29,20,29))
      (.tip [(3,0,3),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(14,0,14),(15,0,15),(19,0,18),(19,0,19),(22,0,21),(23,0,23)] (23,0,23) (29,0,29))
      (.tip [(3,1,3),(6,2,6),(7,2,7),(9,3,9),(10,3,10),(14,4,14),(15,5,15),(19,6,18),(19,6,19),(21,6,21),(21,7,21),(22,7,21),(23,7,23)] (23,7,23) (29,9,29)))
    (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,10),(15,0,10),(18,0,13),(19,0,13),(21,0,14),(23,0,16)] (23,0,16) (29,0,20))
    (.tip [(3,2,2),(6,4,4),(7,5,5),(9,6,6),(10,7,7),(14,10,10),(15,10,10),(18,12,13),(19,13,13),(21,14,14),(21,14,15),(21,15,15),(23,16,16)] (23,16,16) (29,20,20))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region25 : Covered [(2,0,1),(5,0,2),(13,0,6)] :=
  sound (.branch .xzy
    (.tip [(3,2,0),(6,4,0),(7,5,0),(9,6,0),(10,7,0),(14,10,0),(15,10,0),(21,14,0),(21,15,0),(22,15,0),(23,16,0)] (23,16,0) (29,20,0))
    (.tip [(3,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(14,0,0),(15,0,0),(22,0,0),(23,0,0)] (23,0,0) (29,0,0))
    (.tip [(3,1,0),(6,2,0),(7,2,0),(9,3,0),(10,3,0),(14,4,0),(15,5,0),(21,6,0),(21,7,0),(22,7,0),(23,7,0)] (23,7,0) (29,9,0))) _ (by decide +kernel)

lemma region26 : Covered [(1,0,2),(2,0,5),(6,1,12)] :=
  rotate _ .zyx (fork _ region24 region25 region23)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region27 : Covered [(1,0,2),(2,0,5),(6,0,12)] :=
  sound (.tip [(1,0,2),(2,0,4),(2,0,5),(3,0,6),(3,0,7),(4,0,10),(5,0,10),(6,0,12)] (6,0,12) (6,0,12)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region28 : Covered [(1,1,2),(2,2,5),(6,5,12)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.tip [(3,1,3),(6,2,6),(7,2,7),(9,3,9),(10,3,10),(14,4,14),(15,5,15),(17,5,18),(19,6,19),(20,6,21),(21,6,21),(21,7,21),(23,7,23)] (23,7,23) (29,9,29))
      (.tip [(3,0,3),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(14,0,14),(15,0,15),(17,0,18),(19,0,19),(20,0,21),(23,0,23)] (23,0,23) (29,0,29))
      (.tip [(3,2,3),(6,4,6),(7,5,7),(9,6,9),(10,7,10),(14,10,14),(15,10,15),(17,12,18),(19,13,19),(20,14,21),(21,14,21),(21,15,21),(23,16,23)] (23,16,23) (29,20,29)))
    (.tip [(3,0,1),(6,0,2),(7,0,2),(9,0,3),(10,0,3),(14,0,4),(15,0,5),(18,0,5),(19,0,6),(21,0,7),(23,0,7)] (23,0,7) (29,0,9))
    (.tip [(3,1,1),(6,2,2),(7,2,2),(9,3,3),(10,3,3),(14,4,4),(15,5,5),(18,6,5),(19,6,6),(21,6,6),(21,7,6),(21,7,7),(23,7,7)] (23,7,7) (29,9,9))) _ (by decide +kernel)

lemma region29 : Covered [(2,0,1),(5,0,2),(12,1,5)] :=
  rotate _ .yzx (fork _ region26 region27 region28)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region30 : Covered [(2,0,1),(5,0,2),(12,0,5)] :=
  sound (.tip [(2,0,1),(4,0,2),(5,0,2),(6,0,3),(7,0,3),(10,0,4),(10,0,5),(12,0,5)] (12,0,5) (12,0,5)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region31 : Covered [(2,2,1),(5,5,2),(12,11,5)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(3,2,3),(6,4,6),(7,5,7),(9,6,9),(10,7,10),(14,10,14),(15,10,15),(17,12,16),(19,13,19),(20,14,19),(21,14,21),(21,15,21),(23,16,23)] (23,16,23) (29,20,29))
      (.tip [(3,0,3),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(14,0,14),(15,0,15),(17,0,16),(19,0,19),(20,0,19),(23,0,23)] (23,0,23) (29,0,29))
      (.tip [(3,1,3),(6,2,6),(7,2,7),(9,3,9),(10,3,10),(14,4,14),(15,5,15),(17,5,16),(19,6,19),(20,6,19),(21,6,21),(21,7,21),(23,7,23)] (23,7,23) (29,9,29)))
    (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,10),(15,0,10),(16,0,12),(19,0,13),(19,0,14),(21,0,14),(21,0,15)] (21,0,15) (28,0,20))
    (.tip [(3,2,2),(6,4,4),(7,5,5),(9,6,6),(10,7,7),(14,10,10),(15,10,10),(16,11,12),(19,13,13),(19,13,14),(21,14,14),(21,15,15),(23,16,16)] (23,16,16) (29,20,20))) _ (by decide +kernel)

lemma region32 : Covered [(2,0,1),(5,0,2),(11,1,5)] :=
  rotate _ .yxz (fork _ region29 region30 region31)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region33 : Covered [(2,0,1),(5,0,2),(11,0,5)] :=
  sound (.tip [(2,0,1),(4,0,2),(5,0,2),(6,0,3),(7,0,3),(10,0,4),(10,0,5),(11,0,5)] (11,0,5) (11,0,5)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region34 : Covered [(2,2,1),(5,5,2),(11,10,5)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.tip [(3,2,3),(6,4,6),(7,5,7),(9,6,9),(10,7,10),(14,10,14),(15,10,15),(15,10,16),(18,12,19),(19,13,19),(21,14,21),(21,15,21),(22,15,23)] (22,15,23) (25,17,26))
      (.tip [(3,0,3),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(14,0,14),(15,0,15),(15,0,16),(18,0,19),(19,0,19),(22,0,23)] (22,0,23) (25,0,26))
      (.tip [(3,1,3),(6,2,6),(7,2,7),(9,3,9),(10,3,10),(14,4,14),(15,5,15),(15,5,16),(18,6,19),(19,6,19),(21,6,21),(21,7,21),(22,7,23)] (22,7,23) (25,8,26)))
    (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,10),(15,0,10),(16,0,10),(19,0,12),(19,0,13),(21,0,14)] (21,0,14) (30,0,20))
    (.tip [(3,2,2),(6,4,4),(7,5,5),(9,6,6),(10,7,7),(14,10,10),(15,10,10),(16,11,10),(19,13,12),(19,13,13),(21,14,14),(21,15,15),(23,16,15)] (23,16,15) (26,18,17))) _ (by decide +kernel)

lemma region35 : Covered [(1,0,2),(2,0,5),(5,1,10)] :=
  rotate _ .yzx (fork _ region32 region33 region34)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region36 : Covered [(1,0,2),(2,0,5),(5,0,10)] :=
  sound (.branch .zxy
    (.tip [(3,2,0),(6,4,0),(7,5,0),(9,6,0),(10,7,0),(14,10,0),(18,12,0),(19,13,0),(21,14,0)] (21,14,0) (28,19,0))
    (.tip [(3,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(14,0,0),(18,0,0),(19,0,0)] (19,0,0) (28,0,0))
    (.tip [(3,1,0),(6,2,0),(7,2,0),(9,3,0),(10,3,0),(14,4,0),(18,6,0),(19,6,0),(21,6,0),(21,7,0)] (21,7,0) (28,9,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region37 : Covered [(1,1,2),(2,2,5),(5,4,10)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(3,1,3),(6,2,6),(7,2,7),(9,3,9),(10,3,10),(14,4,14),(15,5,14),(15,5,15),(18,6,17),(19,6,19),(21,6,21),(21,7,21),(22,7,21)] (22,7,21) (25,8,24))
      (.tip [(3,0,3),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(14,0,14),(15,0,14),(15,0,15),(18,0,17),(19,0,19),(22,0,21)] (22,0,21) (25,0,24))
      (.tip [(3,2,3),(6,4,6),(7,5,7),(9,6,9),(10,7,10),(14,10,14),(15,10,14),(15,10,15),(18,12,17),(19,13,19),(21,14,21),(21,15,21),(22,15,21)] (22,15,21) (25,17,24)))
    (.tip [(3,0,1),(6,0,2),(7,0,2),(9,0,3),(10,0,3),(14,0,4),(14,0,5),(15,0,5),(17,0,6)] (17,0,6) (24,0,8))
    (.tip [(3,1,1),(6,2,2),(7,2,2),(9,3,3),(10,3,3),(14,4,4),(14,4,5),(15,5,5),(17,5,6),(19,6,6),(21,6,6),(21,6,7)] (21,6,7) (24,7,8))) _ (by decide +kernel)

lemma region38 : Covered [(2,1,0),(5,2,0),(10,4,1)] :=
  rotate _ .zyx (fork _ region35 region36 region37)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region39 : Covered [(2,0,0),(5,0,0),(10,0,1)] :=
  sound (.branch .zxy
    (.branch .yxz
      (.branch .xyz
        (.tip [(2,2,0),(4,4,0),(5,5,0),(6,6,0),(7,7,0),(13,12,0),(13,13,0),(14,14,0),(15,14,0),(15,15,0)] (15,15,0) (19,19,0))
        (.tip [(2,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),(14,0,0),(16,0,0),(19,0,0)] (19,0,0) (21,0,0))
        (.branch .xyz
          (.tip [(2,2,0),(4,4,0),(5,5,0),(6,6,0),(7,7,0),(13,13,0),(14,13,0),(14,14,0),(15,15,0)] (15,15,0) (19,19,0))
          (.tip [(2,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),(13,0,0),(15,0,0),(18,0,0)] (18,0,0) (20,0,0))
          (.branch .xyz
            (.tip [(2,2,0),(4,4,0),(5,5,0),(6,6,0),(7,7,0),(13,13,0),(14,14,0),(15,14,0),(15,15,0)] (15,15,0) (19,19,0))
            (.tip [(2,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),(13,0,0),(14,0,0),(16,0,0)] (16,0,0) (18,0,0))
            (.tip [(2,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),(13,0,0),(14,0,0),(15,0,0)] (15,0,0) (19,0,0)))))
      (.tip [(2,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),(12,0,0)] (12,0,0) (12,0,0))
      (.tip [(2,2,0),(4,4,0),(5,5,0),(6,6,0),(7,7,0),(12,11,0),(13,13,0),(14,13,0),(14,14,0),(15,15,0)] (15,15,0) (19,19,0)))
    (.tip [(2,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),(11,0,0)] (11,0,0) (11,0,0))
    (.tip [(2,2,0),(4,4,0),(5,5,0),(6,6,0),(7,7,0),(11,10,0),(13,12,0),(13,13,0),(14,14,0),(15,15,0)] (15,15,0) (19,19,0))) _ (by decide +kernel)

lemma region40 : Covered [(1,0,1),(3,0,2),(6,1,4)] :=
  rotate _ .xzy (fork _ region13 region39 region38)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region41 : Covered [(1,1,1),(3,3,2),(6,5,4)] :=
  sound (.branch .xzy
    (.tip [(2,1,1),(4,2,2),(5,3,3),(6,3,3),(7,4,4),(10,5,5),(10,6,5),(10,6,6),(12,7,6),(13,7,7),(14,7,7),(15,9,8)] (15,9,8) (17,10,9))
    (.tip [(2,0,1),(4,0,2),(5,0,3),(6,0,3),(7,0,4),(10,0,6),(12,0,6),(13,0,7),(14,0,7)] (14,0,7) (19,0,10))
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(5,3,5),(6,3,6),(7,4,7),(9,5,10),(10,5,10),(10,6,10),(11,6,12),(13,7,13),(14,7,14),(14,8,15)] (14,8,15) (16,9,17))
      (.tip [(2,0,2),(4,0,4),(5,0,5),(6,0,6),(7,0,7),(9,0,10),(11,0,12),(13,0,13),(14,0,14),(14,0,15)] (14,0,15) (16,0,17))
      (.branch .zyx
        (.tip [(3,2,2),(6,4,4),(7,5,5),(9,6,6),(10,7,7),(14,10,9),(14,10,10),(15,10,10),(17,12,11),(19,13,13),(21,14,14),(21,15,14)] (21,15,14) (24,17,16))
        (.tip [(3,0,2),(6,0,4),(7,0,5),(9,0,6),(10,0,7),(14,0,9),(14,0,10),(15,0,10),(17,0,11)] (17,0,11) (24,0,16))
        (.tip [(3,1,2),(6,2,4),(7,2,5),(9,3,6),(10,3,7),(14,4,9),(14,4,10),(15,5,10),(17,5,11),(19,6,13),(21,6,14)] (21,6,14) (24,7,16))))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region42 : Covered [(1,0,1),(3,0,2),(6,0,4)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,2),(3,0,3),(4,0,3),(5,0,5),(7,0,5),(7,0,6),(7,0,7),(9,0,7)] (9,0,7) (10,0,8)) _ (by decide +kernel)

lemma region43 : Covered [(1,0,1),(3,0,2),(5,1,4)] :=
  rotate _ .xyz (fork _ region41 region42 region40)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region44 : Covered [(1,0,1),(3,0,2),(5,0,4)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,2),(3,0,3),(4,0,3),(5,0,4)] (5,0,4) (5,0,4)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region45 : Covered [(1,1,1),(3,3,2),(5,4,4)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.branch .yzx
        (.tip [(3,1,2),(6,2,4),(8,3,5),(9,3,6),(11,4,7),(13,5,9),(15,5,10),(16,6,10),(16,6,11),(20,7,13),(21,7,14),(21,8,14)] (21,8,14) (24,9,16))
        (.tip [(3,0,2),(6,0,4),(8,0,5),(9,0,6),(11,0,7),(13,0,9),(15,0,10),(16,0,10),(16,0,11)] (16,0,11) (24,0,16))
        (.tip [(3,2,2),(6,4,4),(8,5,5),(9,6,6),(11,7,7),(13,8,9),(15,10,10),(16,10,10),(16,10,11),(20,13,13),(21,13,14)] (21,13,14) (24,15,16)))
      (.tip [(2,0,2),(4,0,4),(5,0,5),(6,0,6),(7,0,7),(9,0,8),(11,0,10),(13,0,13),(14,0,13)] (14,0,13) (16,0,15))
      (.tip [(2,1,2),(4,2,4),(5,2,5),(6,3,6),(7,3,7),(9,4,8),(10,4,10),(10,5,10),(11,5,10),(13,6,13),(14,6,13)] (14,6,13) (16,7,15)))
    (.branch .zxy
      (.branch .xyz
        (.tip [(4,3,0),(8,6,0),(11,8,0),(12,9,0),(15,11,0),(18,13,0),(20,15,0),(27,20,0),(28,21,0),(29,21,0),(36,26,0),(36,27,0)] (36,27,0) (40,30,0))
        (.tip [(4,0,0),(8,0,0),(11,0,0),(12,0,0),(15,0,0),(18,0,0),(20,0,0),(27,0,0),(28,0,0),(29,0,0)] (29,0,0) (40,0,0))
        (.tip [(4,1,0),(8,2,0),(11,3,0),(12,3,0),(15,4,0),(18,5,0),(20,5,0),(27,7,0),(28,7,0),(29,8,0),(36,9,0)] (36,9,0) (40,10,0)))
      (.tip [(3,0,0),(6,0,0),(8,0,0),(9,0,0),(11,0,0),(13,0,0),(15,0,0),(20,0,0)] (20,0,0) (26,0,0))
      (.tip [(3,2,0),(6,4,0),(8,5,0),(9,6,0),(11,7,0),(13,8,0),(15,10,0),(20,13,0),(21,13,0),(21,14,0),(26,16,0),(27,17,0),(27,18,0)] (27,18,0) (30,20,0)))
    (.branch .zxy
      (.tip [(3,1,1),(6,2,2),(8,3,3),(9,3,3),(11,4,4),(13,5,4),(15,5,5),(16,6,5),(16,6,6),(20,7,7),(21,7,7),(21,8,7)] (21,8,7) (24,9,8))
      (.tip [(3,0,1),(6,0,2),(8,0,3),(9,0,3),(11,0,4),(13,0,4),(15,0,5),(16,0,5)] (16,0,5) (24,0,8))
      (.tip [(3,2,1),(6,4,2),(8,5,3),(9,6,3),(11,7,4),(13,8,4),(15,10,5),(16,10,5),(16,10,6),(20,13,7),(21,13,7)] (21,13,7) (24,15,8)))) _ (by decide +kernel)

lemma region46 : Covered [(1,0,1),(2,0,3),(4,1,4)] :=
  rotate _ .yzx (fork _ region43 region44 region45)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region47 : Covered [(1,0,1),(2,0,3),(4,0,4)] :=
  sound (.tip [(1,0,1),(2,0,2),(2,0,3),(3,0,3),(3,0,4),(4,0,4)] (4,0,4) (4,0,4)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region48 : Covered [(1,1,1),(2,2,3),(4,3,4)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(5,2,5),(6,3,6),(7,3,7),(7,3,8),(9,4,10),(10,4,10),(10,5,10),(12,5,13)] (12,5,13) (14,6,15))
      (.tip [(2,0,2),(4,0,4),(5,0,5),(6,0,6),(7,0,7),(7,0,8),(9,0,10),(12,0,13)] (12,0,13) (14,0,15))
      (.tip [(2,1,2),(4,2,4),(5,3,5),(6,3,6),(7,4,7),(7,4,8),(9,5,10),(10,5,10),(10,6,10),(12,7,13)] (12,7,13) (14,8,15)))
    (.branch .zxy
      (.branch .xyz
        (.tip [(4,3,0),(8,6,0),(9,7,0),(12,9,0),(13,10,0),(14,11,0),(20,15,0),(23,18,0),(25,19,0),(28,21,0),(28,22,0),(31,24,0),(36,27,0)] (36,27,0) (40,30,0))
        (.tip [(4,0,0),(8,0,0),(9,0,0),(12,0,0),(13,0,0),(14,0,0),(20,0,0),(23,0,0),(25,0,0),(31,0,0),(36,0,0)] (36,0,0) (40,0,0))
        (.tip [(4,1,0),(8,2,0),(9,2,0),(12,3,0),(13,3,0),(14,3,0),(20,5,0),(23,5,0),(25,6,0),(28,6,0),(28,7,0),(31,7,0),(36,9,0)] (36,9,0) (40,10,0)))
      (.tip [(3,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(11,0,0),(15,0,0)] (15,0,0) (18,0,0))
      (.tip [(3,2,0),(6,4,0),(7,5,0),(9,6,0),(10,7,0),(11,8,0),(15,10,0),(18,13,0),(19,13,0),(21,14,0),(22,16,0),(24,17,0),(27,18,0)] (27,18,0) (30,20,0)))
    (.tip [(2,1,1),(4,2,2),(5,2,2),(6,3,3),(7,3,3),(8,4,3),(10,4,4),(10,5,4),(10,5,5),(13,6,5)] (13,6,5) (15,7,6))) _ (by decide +kernel)

lemma region49 : Covered [(1,0,1),(3,0,2),(4,1,3)] :=
  rotate _ .yzx (fork _ region46 region47 region48)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region50 : Covered [(1,1,1),(3,3,2),(4,3,3)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(5,3,5),(6,3,6),(7,4,6),(7,4,7),(9,5,8),(10,5,10),(10,6,10),(12,7,11)] (12,7,11) (14,8,13))
      (.tip [(2,0,2),(4,0,4),(5,0,5),(6,0,6),(7,0,6),(7,0,7),(9,0,8),(12,0,11)] (12,0,11) (14,0,13))
      (.tip [(2,1,2),(4,2,4),(5,2,5),(6,3,6),(7,3,6),(7,3,7),(9,4,8),(10,4,10),(10,5,10),(12,5,11)] (12,5,11) (14,6,13)))
    (.tip [(2,0,1),(4,0,2),(5,0,3),(6,0,3),(6,0,4),(7,0,4),(8,0,5)] (8,0,5) (10,0,6))
    (.tip [(2,1,1),(4,2,2),(5,3,3),(6,3,3),(6,3,4),(7,4,4),(8,4,5),(10,5,5),(10,6,6),(11,6,7)] (11,6,7) (13,7,8))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region51 : Covered [(1,0,1),(3,0,2),(4,0,3)] :=
  sound (.branch .zxy
    (.tip [(2,1,0),(4,2,0),(5,2,0),(6,3,0),(9,4,0),(10,4,0),(10,5,0),(12,5,0)] (12,5,0) (14,6,0))
    (.tip [(2,0,0),(4,0,0),(5,0,0),(6,0,0),(9,0,0),(12,0,0),(13,0,0)] (13,0,0) (18,0,0))
    (.tip [(2,1,0),(4,2,0),(5,3,0),(6,3,0),(9,5,0),(10,5,0),(10,6,0),(12,7,0)] (12,7,0) (14,8,0))) _ (by decide +kernel)

lemma region52 : Covered [(1,0,1),(2,0,3),(3,1,3)] :=
  rotate _ .zyx (fork _ region50 region51 region49)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region53 : Covered [(1,0,1),(2,0,3),(3,0,3)] :=
  sound (.branch .xzy
    (.tip [(2,1,0),(4,2,0),(5,2,0),(7,3,0),(8,4,0),(10,4,0),(10,5,0),(11,5,0)] (11,5,0) (15,7,0))
    (.tip [(2,0,0),(4,0,0),(5,0,0),(7,0,0),(8,0,0),(11,0,0),(14,0,0)] (14,0,0) (16,0,0))
    (.tip [(2,1,0),(4,2,0),(5,3,0),(7,4,0),(8,4,0),(10,5,0),(10,6,0),(11,6,0)] (11,6,0) (15,8,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region54 : Covered [(1,1,1),(2,2,3),(3,2,3)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(5,2,5),(6,3,5),(6,3,6),(7,3,7),(8,4,7),(10,4,10),(10,5,10),(11,5,10)] (11,5,10) (13,6,12))
      (.tip [(2,0,2),(4,0,4),(5,0,5),(6,0,5),(6,0,6),(7,0,7),(8,0,7),(11,0,10)] (11,0,10) (13,0,12))
      (.tip [(2,1,2),(4,2,4),(5,3,5),(6,3,5),(6,3,6),(7,4,7),(8,4,7),(10,5,10),(10,6,10),(11,6,10)] (11,6,10) (13,7,12)))
    (.tip [(2,0,1),(4,0,2),(5,0,2),(5,0,3),(6,0,3),(7,0,3),(7,0,4)] (7,0,4) (12,0,6))
    (.tip [(2,1,1),(4,2,2),(5,2,2),(5,2,3),(6,3,3),(7,3,3),(7,3,4),(10,4,4),(10,4,5)] (10,4,5) (12,5,6))) _ (by decide +kernel)

lemma region55 : Covered [(1,1,0),(3,2,0),(3,2,1)] :=
  rotate _ .zyx (fork _ region52 region53 region54)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region56 : Covered [(1,0,0),(3,0,0),(8,1,0)] :=
  sound (.branch .yxz
    (.branch .xyz
      (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(10,9,0),(10,10,0),(11,10,0),(13,12,0)] (13,12,0) (15,14,0))
      (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(11,0,0),(13,0,0),(16,0,0)] (16,0,0) (18,0,0))
      (.branch .yxz
        (.branch .yxz
          (.branch .yxz
            (.branch .yxz
              (.branch .xyz
                (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(10,10,0),(15,14,0),(15,15,0),(16,15,0),(16,16,0)] (16,16,0) (17,17,0))
                (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(10,0,0),(17,0,0),(18,0,0),(21,0,0)] (21,0,0) (22,0,0))
                (.branch .xyz
                  (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(10,10,0),(15,15,0),(16,15,0),(16,16,0)] (16,16,0) (17,17,0))
                  (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(10,0,0),(15,0,0),(19,0,0)] (19,0,0) (20,0,0))
                  (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(10,0,0),(15,0,0),(16,0,0)] (16,0,0) (17,0,0))))
              (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(10,0,0),(14,0,0)] (14,0,0) (14,0,0))
              (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(10,10,0),(14,13,0),(15,14,0),(15,15,0),(16,16,0)] (16,16,0) (17,17,0)))
            (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(10,0,0),(13,0,0)] (13,0,0) (14,0,0))
            (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(10,10,0),(13,12,0),(14,13,0),(15,15,0),(16,15,0)] (16,15,0) (18,17,0)))
          (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(10,0,0),(12,0,0)] (12,0,0) (12,0,0))
          (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(10,10,0),(12,11,0),(13,12,0),(15,14,0)] (15,14,0) (17,16,0)))
        (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(10,0,0),(11,0,0)] (11,0,0) (11,0,0))
        (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(10,10,0),(11,10,0),(12,11,0),(14,13,0)] (14,13,0) (16,15,0))))
    (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(9,0,0)] (9,0,0) (9,0,0))
    (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(9,8,0),(10,9,0),(10,10,0),(12,11,0)] (12,11,0) (14,13,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region57 : Covered [(1,0,0),(3,0,0),(8,0,0)] :=
  sound (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(7,0,0),(8,0,0)] (8,0,0) (8,0,0)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region58 : Covered [(1,1,0),(3,3,0),(8,7,0)] :=
  sound (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,7,0),(8,7,0),(9,8,0),(10,10,0),(11,10,0)] (11,10,0) (13,12,0)) _ (by decide +kernel)

lemma region59 : Covered [(1,0,0),(3,0,0),(7,1,0)] :=
  rotate _ .yxz (fork _ region56 region57 region58)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region60 : Covered [(1,0,0),(3,0,0),(7,0,0)] :=
  sound (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(8,0,0),(12,0,0),(14,0,0)] (14,0,0) (16,0,0)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region61 : Covered [(1,1,0),(3,3,0),(7,6,0)] :=
  sound (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(7,6,0),(7,7,0),(8,7,0),(10,9,0)] (10,9,0) (12,11,0)) _ (by decide +kernel)

lemma region62 : Covered [(1,0,0),(3,0,0),(6,1,0)] :=
  rotate _ .yxz (fork _ region59 region60 region61)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region63 : Covered [(1,0,0),(3,0,0),(6,0,0)] :=
  sound (.tip [(1,0,0),(2,0,0),(4,0,0),(5,0,0),(6,0,0)] (6,0,0) (6,0,0)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region64 : Covered [(1,1,0),(3,3,0),(6,5,0)] :=
  sound (.tip [(1,1,0),(2,2,0),(4,4,0),(5,5,0),(6,5,0),(7,6,0),(7,7,0),(9,8,0)] (9,8,0) (11,10,0)) _ (by decide +kernel)

lemma region65 : Covered [(1,0,0),(3,0,0),(5,1,0)] :=
  rotate _ .yxz (fork _ region62 region63 region64)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region66 : Covered [(1,1,0),(3,3,0),(5,4,0)] :=
  sound (.tip [(1,1,0),(2,2,0),(4,4,0),(5,4,0),(5,5,0),(6,5,0),(7,7,0),(8,7,0)] (8,7,0) (10,9,0)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region67 : Covered [(1,0,0),(3,0,0),(5,0,0)] :=
  sound (.tip [(1,0,0),(2,0,0),(4,0,0),(6,0,0),(7,0,0)] (7,0,0) (8,0,0)) _ (by decide +kernel)

lemma region68 : Covered [(1,0,0),(3,0,0),(4,1,0)] :=
  rotate _ .xyz (fork _ region66 region67 region65)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region69 : Covered [(1,0,0),(3,0,0),(4,0,0)] :=
  sound (.tip [(1,0,0),(2,0,0)] (4,0,0) (0,0,0)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region70 : Covered [(1,1,0),(3,3,0),(4,3,0)] :=
  sound (.tip [(1,1,0),(2,2,0),(4,3,0),(4,4,0),(5,4,0),(5,5,0),(7,6,0)] (7,6,0) (9,8,0)) _ (by decide +kernel)

lemma region71 : Covered [(1,0,0),(3,0,0),(3,0,1)] :=
  rotate _ .zxy (fork _ region68 region69 region70)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region72 : Covered [(1,0,0),(8,1,0),(8,1,1)] :=
  sound (.branch .yxz
    (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(7,0,0),(9,0,0)] (9,0,0) (10,0,0))
    (.branch .zxy
      (.branch .yxz
        (.branch .yxz
          (.branch .xyz
            (.tip [(1,1,0),(2,2,0),(3,3,0),(5,5,0),(7,7,0),(12,12,0),(13,12,0),(13,13,0)] (13,13,0) (14,14,0))
            (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(7,0,0),(12,0,0),(15,0,0),(16,0,0)] (16,0,0) (17,0,0))
            (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(7,0,0),(12,0,0),(13,0,0)] (13,0,0) (14,0,0)))
          (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(7,0,0),(14,0,0),(15,0,0),(18,0,0),(22,0,0),(24,0,0)] (24,0,0) (25,0,0))
          (.tip [(1,1,0),(2,2,0),(3,3,0),(5,5,0),(7,7,0),(12,11,0),(12,12,0),(13,12,0),(13,13,0)] (13,13,0) (14,14,0)))
        (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(7,0,0),(11,0,0),(13,0,0)] (13,0,0) (14,0,0))
        (.tip [(1,1,0),(2,2,0),(3,3,0),(5,5,0),(7,7,0),(11,10,0),(12,11,0),(12,12,0),(13,13,0)] (13,13,0) (14,14,0)))
      (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(7,0,0),(10,0,0)] (10,0,0) (10,0,0))
      (.tip [(1,1,0),(2,2,0),(3,3,0),(5,5,0),(7,7,0),(10,9,0),(11,10,0),(12,12,0),(13,13,0)] (13,13,0) (14,14,0)))
    (.branch .zyx
      (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(7,0,7),(8,0,9),(9,0,9)] (9,0,9) (10,0,10))
      (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(7,0,7),(8,0,9),(9,0,10),(12,0,12),(12,0,13),(13,0,13)] (13,0,13) (14,0,14))
      (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(7,7,7),(8,8,9),(9,8,9),(9,9,9)] (9,9,9) (10,10,10)))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region73 : Covered [(1,0,0),(8,0,0),(8,0,1)] :=
  sound (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(7,0,0),(8,0,0)] (8,0,0) (8,0,0)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region74 : Covered [(1,1,0),(8,7,0),(8,7,1)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.branch .zyx
        (.tip [(2,1,1),(4,2,2),(6,3,3),(10,5,5),(14,7,7),(15,8,7),(16,9,8),(17,9,8),(18,9,9)] (18,9,9) (20,10,10))
        (.tip [(2,0,1),(4,0,2),(6,0,3),(10,0,5),(14,0,7),(15,0,7),(16,0,8)] (16,0,8) (16,0,8))
        (.tip [(2,1,1),(4,2,2),(6,3,3),(10,5,5),(14,7,7),(15,7,7),(16,7,8),(17,8,8),(18,8,9),(18,9,9)] (18,9,9) (20,10,10)))
      (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(7,0,7),(7,0,8),(9,0,9)] (9,0,9) (10,0,10))
      (.branch .xyz
        (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(7,7,7),(7,7,8),(8,8,9),(9,8,9),(9,9,9)] (9,9,9) (10,10,10))
        (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(7,0,7),(7,0,8),(8,0,9),(11,0,12),(12,0,12),(13,0,13)] (13,0,13) (14,0,14))
        (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(7,0,7),(7,0,8),(8,0,9),(9,0,9)] (9,0,9) (10,0,10))))
    (.branch .xzy
      (.tip [(2,1,0),(4,2,0),(6,3,0),(10,5,0),(14,7,0),(15,8,0),(16,9,0),(17,9,0),(18,9,0)] (18,9,0) (20,10,0))
      (.tip [(2,0,0),(4,0,0),(6,0,0),(10,0,0),(14,0,0),(15,0,0),(16,0,0)] (16,0,0) (16,0,0))
      (.tip [(2,1,0),(4,2,0),(6,3,0),(10,5,0),(14,7,0),(15,7,0),(16,7,0),(17,8,0),(18,8,0),(18,9,0)] (18,9,0) (20,10,0)))
    (.branch .xzy
      (.tip [(2,1,1),(4,2,2),(6,3,3),(10,5,5),(14,7,7),(15,8,8),(16,9,8),(17,9,9),(18,9,9)] (18,9,9) (20,10,10))
      (.tip [(2,0,1),(4,0,2),(6,0,3),(10,0,5),(14,0,7),(15,0,8),(16,0,8)] (16,0,8) (16,0,8))
      (.tip [(2,1,1),(4,2,2),(6,3,3),(10,5,5),(14,7,7),(15,7,8),(16,7,8),(17,8,9),(18,8,9),(18,9,9)] (18,9,9) (20,10,10)))) _ (by decide +kernel)

lemma region75 : Covered [(1,0,0),(7,1,0),(7,1,1)] :=
  rotate _ .yxz (fork _ region72 region73 region74)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region76 : Covered [(1,0,0),(7,0,0),(7,0,1)] :=
  sound (.branch .zxy
    (.branch .xyz
      (.tip [(1,1,0),(2,2,0),(3,3,0),(5,5,0),(8,8,0),(9,8,0),(9,9,0)] (9,9,0) (10,10,0))
      (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(8,0,0),(11,0,0),(12,0,0)] (12,0,0) (13,0,0))
      (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(8,0,0),(9,0,0)] (9,0,0) (10,0,0)))
    (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(10,0,0),(11,0,0),(14,0,0),(17,0,0),(18,0,0)] (18,0,0) (19,0,0))
    (.tip [(1,1,0),(2,2,0),(3,3,0),(5,5,0),(8,7,0),(8,8,0),(9,8,0),(9,9,0)] (9,9,0) (10,10,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region77 : Covered [(1,1,0),(7,6,0),(7,6,1)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(7,7,6),(7,7,7),(8,7,7),(8,8,7),(9,8,8),(9,9,9)] (9,9,9) (10,10,10))
      (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(7,0,6),(7,0,7),(9,0,8),(9,0,9)] (9,0,9) (10,0,10))
      (.branch .yzx
        (.branch .yxz
          (.branch .zyx
            (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(7,7,6),(7,7,7),(8,8,7),(9,8,9),(9,9,9)] (9,9,9) (10,10,10))
            (.branch .zxy
              (.tip [(2,1,0),(4,2,0),(6,3,0),(10,5,0),(13,6,0),(14,7,0),(15,7,0),(21,10,0),(24,12,0),(26,12,0),(26,13,0)] (26,13,0) (28,14,0))
              (.tip [(2,0,0),(4,0,0),(6,0,0),(10,0,0),(13,0,0),(14,0,0),(15,0,0),(21,0,0),(24,0,0)] (24,0,0) (28,0,0))
              (.tip [(2,1,0),(4,2,0),(6,3,0),(10,5,0),(13,7,0),(14,7,0),(15,8,0),(21,11,0),(24,12,0),(26,13,0)] (26,13,0) (28,14,0)))
            (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(7,0,6),(7,0,7),(8,0,7),(9,0,9)] (9,0,9) (10,0,10)))
          (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(6,0,7),(7,0,7),(7,0,8),(9,0,8),(9,0,9)] (9,0,9) (10,0,10))
          (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(6,6,7),(7,7,7),(7,7,8),(9,8,8),(9,9,9)] (9,9,9) (10,10,10)))
        (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(6,0,7),(7,0,7),(7,0,8),(8,0,8)] (8,0,8) (8,0,8))
        (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(6,6,7),(7,7,7),(7,7,8),(8,7,8),(9,8,9),(9,9,9)] (9,9,9) (10,10,10))))
    (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(6,0,7),(7,0,8),(8,0,8),(9,0,9)] (9,0,9) (10,0,10))
    (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(6,6,7),(7,6,7),(7,7,7),(7,7,8),(8,7,8),(9,9,9)] (9,9,9) (10,10,10))) _ (by decide +kernel)

lemma region78 : Covered [(1,0,0),(6,1,0),(6,1,1)] :=
  rotate _ .yxz (fork _ region75 region76 region77)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region79 : Covered [(1,0,1),(6,0,5),(7,1,5)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,1),(4,2,2),(6,3,3),(10,5,5),(11,6,5),(12,7,6),(13,7,6),(14,7,7),(14,8,7),(18,9,9)] (18,9,9) (20,10,10))
      (.tip [(2,0,1),(4,0,2),(6,0,3),(10,0,5),(11,0,5),(12,0,6)] (12,0,6) (12,0,6))
      (.tip [(2,1,1),(4,2,2),(6,3,3),(10,5,5),(11,5,5),(12,5,6),(13,6,6),(14,6,7),(14,7,7),(18,9,9)] (18,9,9) (20,10,10)))
    (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(5,0,6),(7,0,7),(7,0,8),(9,0,9)] (9,0,9) (10,0,10))
    (.branch .xyz
      (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(5,5,6),(6,6,7),(7,6,7),(7,7,7),(8,7,8),(9,9,9)] (9,9,9) (10,10,10))
      (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(5,0,6),(6,0,7),(8,0,8),(9,0,9)] (9,0,9) (10,0,10))
      (.branch .yxz
        (.branch .yzx
          (.branch .yzx
            (.branch .zyx
              (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(6,6,5),(7,7,6),(7,7,7),(9,8,9),(9,9,9)] (9,9,9) (10,10,10))
              (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(6,0,5),(7,0,6),(7,0,7),(10,0,9),(12,0,10),(12,0,12),(13,0,13)] (13,0,13) (14,0,14))
              (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(6,0,5),(7,0,6),(7,0,7),(9,0,9)] (9,0,9) (10,0,10)))
            (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(5,0,6),(6,0,7),(7,0,7),(9,0,8),(9,0,9)] (9,0,9) (10,0,10))
            (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(5,5,6),(6,6,7),(7,7,7),(9,8,8),(9,9,9)] (9,9,9) (10,10,10)))
          (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(6,0,5),(7,0,6),(7,0,7),(8,0,8)] (8,0,8) (8,0,8))
          (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(6,6,5),(7,7,6),(7,7,7),(8,7,8),(9,8,9),(9,9,9)] (9,9,9) (10,10,10)))
        (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,5),(5,0,6),(6,0,7),(7,0,7),(8,0,7),(9,0,8)] (9,0,8) (14,0,14))
        (.tip [(1,1,1),(2,2,2),(3,3,3),(5,5,5),(5,5,6),(6,6,7),(7,7,7),(8,7,7),(9,8,8),(9,9,9)] (9,9,9) (10,10,10))))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region80 : Covered [(1,0,1),(6,0,5),(7,0,5)] :=
  sound (.branch .xzy
    (.tip [(2,1,0),(4,2,0),(6,3,0),(10,5,0),(11,6,0),(12,7,0),(13,7,0),(14,7,0),(14,8,0),(18,9,0)] (18,9,0) (20,10,0))
    (.tip [(2,0,0),(4,0,0),(6,0,0),(10,0,0),(11,0,0),(12,0,0)] (12,0,0) (12,0,0))
    (.tip [(2,1,0),(4,2,0),(6,3,0),(10,5,0),(11,5,0),(12,5,0),(13,6,0),(14,6,0),(14,7,0),(18,9,0)] (18,9,0) (20,10,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region81 : Covered [(1,1,1),(6,6,5),(7,6,5)] :=
  sound (.branch .xzy
    (.tip [(2,1,1),(4,2,2),(6,3,3),(10,5,5),(11,6,6),(12,7,6),(13,7,7),(14,7,7),(14,8,7),(18,9,9)] (18,9,9) (20,10,10))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(10,0,5),(11,0,6),(12,0,6)] (12,0,6) (12,0,6))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(10,5,5),(11,5,6),(12,5,6),(13,6,7),(14,6,7),(14,7,7),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

lemma region82 : Covered [(1,1,0),(6,5,0),(6,5,1)] :=
  rotate _ .zxy (fork _ region79 region80 region81)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region83 : Covered [(1,0,0),(6,0,0),(6,0,1)] :=
  sound (.tip [(1,0,0),(2,0,0),(3,0,0),(5,0,0),(6,0,0)] (6,0,0) (6,0,0)) _ (by decide +kernel)

lemma region84 : Covered [(1,0,0),(5,1,0),(5,1,1)] :=
  rotate _ .yxz (fork _ region78 region83 region82)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region85 : Covered [(1,0,1),(5,0,4),(9,1,7)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.branch .zyx
        (.tip [(2,1,2),(4,2,4),(6,3,6),(9,4,9),(10,5,10),(11,5,11),(14,7,14),(17,8,16),(17,8,17),(18,8,18),(18,9,18)] (18,9,18) (20,10,20))
        (.tip [(2,0,2),(4,0,4),(6,0,6),(9,0,9),(10,0,10),(11,0,11),(14,0,14)] (14,0,14) (20,0,20))
        (.tip [(2,1,2),(4,2,4),(6,3,6),(9,5,9),(10,5,10),(11,6,11),(14,7,14),(17,9,16),(17,9,17),(18,9,18)] (18,9,18) (20,10,20)))
      (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,4),(10,0,5),(11,0,5),(14,0,7),(16,0,8)] (16,0,8) (16,0,8))
      (.tip [(2,1,1),(4,2,2),(6,3,3),(9,4,4),(10,5,5),(11,5,5),(14,7,7),(16,7,8),(17,8,8),(18,8,8),(18,8,9),(18,9,9)] (18,9,9) (20,10,10)))
    (.branch .xzy
      (.tip [(2,1,0),(4,2,0),(6,3,0),(9,4,0),(10,5,0),(11,5,0),(14,7,0),(18,8,0),(18,9,0)] (18,9,0) (20,10,0))
      (.tip [(2,0,0),(4,0,0),(6,0,0),(9,0,0),(10,0,0),(11,0,0),(14,0,0)] (14,0,0) (20,0,0))
      (.tip [(2,1,0),(4,2,0),(6,3,0),(9,5,0),(10,5,0),(11,6,0),(14,7,0),(18,9,0)] (18,9,0) (20,10,0)))
    (.branch .xzy
      (.branch .xzy
        (.tip [(2,2,1),(4,4,2),(6,6,3),(9,9,4),(10,10,5),(11,11,5),(14,14,7),(17,17,8),(18,17,8),(18,18,8),(18,18,9)] (18,18,9) (20,20,10))
        (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,4),(10,0,5),(11,0,5),(14,0,7),(17,0,8),(18,0,9)] (18,0,9) (20,0,10))
        (.branch .zyx
          (.tip [(1,1,2),(2,2,4),(3,3,6),(4,4,9),(5,5,10),(5,5,11),(7,7,14),(8,8,17),(8,8,18),(9,8,18),(9,9,18)] (9,9,18) (10,10,20))
          (.tip [(1,0,2),(2,0,4),(3,0,6),(4,0,9),(5,0,10),(5,0,11),(7,0,14),(8,0,17),(8,0,18),(11,0,24)] (11,0,24) (13,0,28))
          (.tip [(1,0,2),(2,0,4),(3,0,6),(4,0,9),(5,0,10),(5,0,11),(7,0,14),(8,0,17),(8,0,18),(9,0,18)] (9,0,18) (10,0,20))))
      (.tip [(2,0,0),(4,0,0),(6,0,0),(9,0,0),(10,0,0),(11,0,0),(14,0,0)] (14,0,0) (20,0,0))
      (.branch .xzy
        (.tip [(2,2,1),(4,4,2),(6,6,3),(9,9,5),(10,10,5),(11,11,6),(14,14,7),(17,17,9),(18,17,9),(18,18,9)] (18,18,9) (20,20,10))
        (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,5),(10,0,5),(11,0,6),(14,0,7),(17,0,9),(18,0,10),(24,0,12),(24,0,13)] (24,0,13) (28,0,15))
        (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,5),(10,0,5),(11,0,6),(14,0,7),(17,0,9),(18,0,9)] (18,0,9) (20,0,10))))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region86 : Covered [(1,0,1),(5,0,4),(9,0,7)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,4),(5,0,5),(6,0,5),(7,0,7),(9,0,7),(9,0,8),(9,0,9)] (9,0,9) (10,0,10)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region87 : Covered [(1,1,1),(5,5,4),(9,8,7)] :=
  sound (.branch .zxy
    (.branch .yzx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,4,9),(10,5,10),(11,5,11),(14,7,14),(15,7,16),(17,8,17),(17,8,18),(18,8,18),(18,9,18)] (18,9,18) (20,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(9,0,9),(10,0,10),(11,0,11),(14,0,14)] (14,0,14) (20,0,20))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,5,9),(10,5,10),(11,6,11),(14,7,14),(15,8,16),(17,9,17),(17,9,18),(18,9,18)] (18,9,18) (20,10,20)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,5),(10,0,5),(11,0,6),(14,0,7),(16,0,8)] (16,0,8) (16,0,8))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(9,5,5),(10,5,5),(11,6,6),(14,7,7),(16,9,8),(17,9,9),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

lemma region88 : Covered [(1,0,1),(5,0,4),(8,1,7)] :=
  rotate _ .yxz (fork _ region85 region86 region87)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region89 : Covered [(1,0,1),(5,0,4),(8,0,7)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,4),(5,0,5),(6,0,5),(7,0,7),(8,0,7)] (8,0,7) (8,0,7)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region90 : Covered [(1,1,1),(5,5,4),(8,7,7)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,5,9),(10,5,10),(11,6,11),(14,7,14),(14,7,15),(16,8,17),(17,9,17),(18,9,18)] (18,9,18) (20,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(9,0,9),(10,0,10),(11,0,11),(14,0,14)] (14,0,14) (20,0,20))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,4,9),(10,5,10),(11,5,11),(14,7,14),(14,7,15),(16,8,17),(17,8,17),(18,8,18),(18,9,18)] (18,9,18) (20,10,20)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,5),(10,0,5),(11,0,6),(14,0,7),(15,0,7),(17,0,8),(17,0,9),(18,0,9)] (18,0,9) (20,0,10))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(9,5,5),(10,5,5),(11,6,6),(14,7,7),(15,8,7),(17,9,8),(17,9,9),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

lemma region91 : Covered [(1,0,1),(5,0,4),(7,1,7)] :=
  rotate _ .yxz (fork _ region88 region89 region90)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region92 : Covered [(1,1,1),(5,5,4),(7,6,7)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,5,9),(10,5,10),(11,6,11),(14,7,13),(14,7,14),(16,8,15),(17,9,17),(18,9,18)] (18,9,18) (20,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(9,0,9),(10,0,10),(11,0,11),(14,0,13),(14,0,14)] (14,0,14) (20,0,20))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,4,9),(10,5,10),(11,5,11),(14,7,13),(14,7,14),(16,8,15),(17,8,17),(18,8,18),(18,9,18)] (18,9,18) (20,10,20)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,5),(10,0,5),(11,0,6),(13,0,7)] (13,0,7) (13,0,7))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(9,5,5),(10,5,5),(11,6,6),(13,6,7),(14,7,7),(15,7,8),(17,9,9),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region93 : Covered [(1,0,1),(5,0,4),(7,0,7)] :=
  sound (.branch .zxy
    (.tip [(2,1,0),(4,2,0),(6,3,0),(9,4,0),(10,5,0),(11,5,0),(16,8,0),(17,8,0),(18,8,0),(18,9,0)] (18,9,0) (20,10,0))
    (.tip [(2,0,0),(4,0,0),(6,0,0),(9,0,0),(10,0,0),(11,0,0),(16,0,0)] (16,0,0) (20,0,0))
    (.tip [(2,1,0),(4,2,0),(6,3,0),(9,5,0),(10,5,0),(11,6,0),(16,8,0),(17,9,0),(18,9,0)] (18,9,0) (20,10,0))) _ (by decide +kernel)

lemma region94 : Covered [(1,0,1),(4,0,5),(7,1,6)] :=
  rotate _ .zyx (fork _ region92 region93 region91)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region95 : Covered [(1,0,1),(4,0,5),(7,0,6)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(4,0,5),(5,0,5),(5,0,6),(7,0,6),(7,0,7),(8,0,7)] (8,0,7) (12,0,12)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region96 : Covered [(1,1,1),(4,4,5),(7,6,6)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,4,9),(10,5,10),(11,5,11),(13,7,12),(14,7,14),(15,8,14),(17,8,17),(18,8,18),(18,9,18)] (18,9,18) (20,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(9,0,9),(10,0,10),(11,0,11),(13,0,12),(14,0,14)] (14,0,14) (20,0,20))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,5,9),(10,5,10),(11,6,11),(13,6,12),(14,7,14),(15,7,14),(17,9,17),(18,9,18)] (18,9,18) (20,10,20)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,4),(10,0,5),(11,0,5),(12,0,7),(14,0,7),(14,0,8),(17,0,8),(18,0,8),(18,0,9)] (18,0,9) (20,0,10))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(9,4,4),(10,5,5),(11,5,5),(12,6,7),(14,7,7),(14,7,8),(17,8,8),(18,8,8),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

lemma region97 : Covered [(1,0,1),(4,0,5),(6,1,6)] :=
  rotate _ .yxz (fork _ region94 region95 region96)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region98 : Covered [(1,0,1),(4,0,5),(6,0,6)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(4,0,5),(5,0,5),(5,0,6),(6,0,6)] (6,0,6) (6,0,6)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region99 : Covered [(1,1,1),(4,4,5),(6,5,6)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,4,9),(10,5,10),(11,5,11),(11,5,12),(13,6,14),(14,7,14),(17,8,17),(18,8,18),(18,9,18)] (18,9,18) (20,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(9,0,9),(10,0,10),(11,0,11),(11,0,12),(13,0,14),(14,0,14)] (14,0,14) (20,0,20))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,5,9),(10,5,10),(11,6,11),(11,6,12),(13,7,14),(14,7,14),(17,9,17),(18,9,18)] (18,9,18) (20,10,20)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,4),(10,0,5),(11,0,5),(12,0,5),(14,0,6)] (14,0,6) (18,0,8))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(9,4,4),(10,5,5),(11,5,5),(12,6,5),(14,7,6),(14,7,7),(17,8,8),(18,8,8),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

lemma region100 : Covered [(1,0,1),(5,0,4),(6,1,5)] :=
  rotate _ .yzx (fork _ region97 region98 region99)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region101 : Covered [(1,1,1),(5,5,4),(6,5,5)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,5,9),(10,5,10),(11,6,10),(11,6,11),(13,7,12),(14,7,14),(17,9,17),(18,9,18)] (18,9,18) (20,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(9,0,9),(10,0,10),(11,0,10),(11,0,11),(13,0,12),(14,0,14)] (14,0,14) (20,0,20))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,4,9),(10,5,10),(11,5,10),(11,5,11),(13,6,12),(14,7,14),(17,8,17),(18,8,18),(18,9,18)] (18,9,18) (20,10,20)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(9,0,5),(10,0,5),(10,0,6),(11,0,6),(12,0,7),(14,0,7),(17,0,9),(18,0,9)] (18,0,9) (20,0,10))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(9,5,5),(10,5,5),(10,5,6),(11,6,6),(12,6,7),(14,7,7),(17,9,9),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region102 : Covered [(1,0,1),(5,0,4),(6,0,5)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(5,0,4),(5,0,5),(7,0,6),(7,0,7),(9,0,8)] (9,0,8) (10,0,9)) _ (by decide +kernel)

lemma region103 : Covered [(1,0,1),(4,0,5),(5,1,5)] :=
  rotate _ .zyx (fork _ region101 region102 region100)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region104 : Covered [(1,0,1),(4,0,5),(5,0,5)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(4,0,5),(5,0,6),(6,0,6),(7,0,7),(8,0,9)] (8,0,9) (11,0,12)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region105 : Covered [(1,1,1),(4,4,5),(5,4,5)] :=
  sound (.branch .xzy
    (.branch .xzy
      (.tip [(3,2,1),(6,4,2),(9,6,3),(13,9,4),(14,10,5),(15,10,5),(16,11,5),(17,12,6),(21,14,7),(25,17,8),(26,18,8),(26,18,9),(27,18,9)] (27,18,9) (30,20,10))
      (.tip [(3,0,1),(6,0,2),(9,0,3),(13,0,4),(14,0,5),(15,0,5),(16,0,5),(17,0,6)] (17,0,6) (30,0,10))
      (.tip [(3,1,1),(6,2,2),(9,3,3),(13,4,4),(14,4,5),(15,5,5),(16,5,5),(17,5,6),(21,7,7),(25,8,8),(26,8,8),(26,8,9),(27,8,9)] (27,8,9) (30,9,10)))
    (.branch .xzy
      (.tip [(3,2,0),(6,4,0),(9,6,0),(13,9,0),(14,10,0),(15,10,0),(16,11,0),(17,12,0),(21,14,0),(25,17,0),(27,18,0)] (27,18,0) (30,20,0))
      (.tip [(3,0,0),(6,0,0),(9,0,0),(13,0,0),(14,0,0),(15,0,0),(16,0,0),(17,0,0)] (17,0,0) (30,0,0))
      (.tip [(3,1,0),(6,2,0),(9,3,0),(13,4,0),(14,4,0),(15,5,0),(16,5,0),(17,5,0),(21,7,0),(25,8,0),(27,8,0)] (27,8,0) (30,9,0)))
    (.branch .yzx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(9,5,9),(9,5,10),(10,5,10),(11,6,11),(11,6,12),(14,7,14),(17,9,17),(17,9,18),(18,9,18)] (18,9,18) (20,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(9,0,9),(9,0,10),(10,0,10),(11,0,11),(11,0,12),(14,0,14)] (14,0,14) (20,0,20))
      (.branch .zyx
        (.tip [(3,2,2),(6,4,4),(9,6,6),(13,9,9),(14,10,9),(15,10,10),(16,11,11),(17,12,11),(21,14,14),(25,17,17),(26,18,17),(26,18,18),(27,18,18)] (27,18,18) (30,20,20))
        (.tip [(3,0,2),(6,0,4),(9,0,6),(13,0,9),(14,0,9),(15,0,10),(16,0,11),(17,0,11)] (17,0,11) (30,0,20))
        (.tip [(3,1,2),(6,2,4),(9,3,6),(13,4,9),(14,4,9),(15,5,10),(16,5,11),(17,5,11),(21,7,14),(25,8,17),(26,8,17),(26,8,18),(27,8,18)] (27,8,18) (30,9,20))))) _ (by decide +kernel)

lemma region106 : Covered [(1,1,0),(5,4,0),(5,4,1)] :=
  rotate _ .zyx (fork _ region103 region104 region105)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region107 : Covered [(1,0,0),(5,0,0),(5,0,1)] :=
  sound (.branch .zxy
    (.branch .xyz
      (.tip [(1,1,0),(2,2,0),(3,3,0),(6,6,0),(7,6,0),(7,7,0),(8,7,0),(10,10,0),(11,10,0)] (11,10,0) (14,13,0))
      (.tip [(1,0,0),(2,0,0),(3,0,0),(6,0,0),(8,0,0),(10,0,0),(13,0,0)] (13,0,0) (16,0,0))
      (.branch .yxz
        (.branch .yxz
          (.branch .xyz
            (.tip [(1,1,0),(2,2,0),(3,3,0),(6,6,0),(7,7,0),(10,9,0),(10,10,0),(11,10,0),(11,11,0)] (11,11,0) (12,12,0))
            (.tip [(1,0,0),(2,0,0),(3,0,0),(6,0,0),(7,0,0),(12,0,0),(15,0,0),(16,0,0)] (16,0,0) (18,0,0))
            (.branch .xyz
              (.tip [(1,1,0),(2,2,0),(3,3,0),(6,6,0),(7,7,0),(10,10,0),(11,10,0),(11,11,0)] (11,11,0) (12,12,0))
              (.tip [(1,0,0),(2,0,0),(3,0,0),(6,0,0),(7,0,0),(10,0,0),(14,0,0),(15,0,0)] (15,0,0) (16,0,0))
              (.tip [(1,0,0),(2,0,0),(3,0,0),(6,0,0),(7,0,0),(10,0,0),(11,0,0)] (11,0,0) (12,0,0))))
          (.tip [(1,0,0),(2,0,0),(3,0,0),(6,0,0),(7,0,0),(9,0,0)] (9,0,0) (9,0,0))
          (.tip [(1,1,0),(2,2,0),(3,3,0),(6,6,0),(7,7,0),(9,8,0),(10,9,0),(10,10,0),(11,11,0)] (11,11,0) (12,12,0)))
        (.tip [(1,0,0),(2,0,0),(3,0,0),(6,0,0),(7,0,0),(8,0,0)] (8,0,0) (8,0,0))
        (.tip [(1,1,0),(2,2,0),(3,3,0),(6,6,0),(7,7,0),(8,7,0),(9,8,0),(10,10,0),(11,11,0)] (11,11,0) (12,12,0))))
    (.tip [(1,0,0),(2,0,0),(3,0,0)] (6,0,0) (0,0,0))
    (.tip [(1,1,0),(2,2,0),(3,3,0),(6,5,0),(6,6,0),(7,6,0),(7,7,0),(10,9,0)] (10,9,0) (13,12,0))) _ (by decide +kernel)

lemma region108 : Covered [(1,0,0),(4,1,0),(4,1,1)] :=
  rotate _ .yxz (fork _ region84 region107 region106)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region109 : Covered [(2,2,1),(7,7,3),(15,14,7)] :=
  sound (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,3),(9,9,4),(10,10,5),(14,14,6),(14,14,7),(15,14,7),(15,15,7),(17,16,8),(18,18,9)] (18,18,9) (20,20,10)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region110 : Covered [(2,0,1),(7,0,3),(15,0,7)] :=
  sound (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,3),(9,0,4),(10,0,5),(14,0,6),(14,0,7),(17,0,8),(18,0,9)] (18,0,9) (20,0,10)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region111 : Covered [(2,0,1),(7,0,3),(15,1,7)] :=
  sound (.branch .yxz
    (.branch .yxz
      (.branch .yzx
        (.branch .yxz
          (.branch .zyx
            (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,3),(9,9,4),(10,10,5),(14,14,6),(14,14,7),(15,15,7),(18,17,9),(18,18,9)] (18,18,9) (20,20,10))
            (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,3),(9,0,4),(10,0,5),(14,0,6),(14,0,7),(15,0,7),(20,0,9)] (20,0,9) (24,0,11))
            (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,3),(9,0,4),(10,0,5),(14,0,6),(14,0,7),(15,0,7),(18,0,9)] (18,0,9) (20,0,10)))
          (.tip [(1,0,2),(2,0,4),(3,0,6),(3,0,7),(4,0,9),(5,0,10),(6,0,14),(7,0,14),(7,0,15),(9,0,17),(9,0,18)] (9,0,18) (10,0,20))
          (.tip [(1,1,2),(2,2,4),(3,3,6),(3,3,7),(4,4,9),(5,5,10),(6,6,14),(7,7,14),(7,7,15),(9,8,17),(9,9,18)] (9,9,18) (10,10,20)))
        (.tip [(1,0,2),(2,0,4),(3,0,6),(3,0,7),(4,0,9),(5,0,10),(6,0,14),(7,0,14),(7,0,15),(8,0,17)] (8,0,17) (8,0,17))
        (.branch .zyx
          (.tip [(3,2,1),(6,4,2),(9,6,3),(10,7,3),(13,9,4),(15,10,5),(20,14,6),(21,14,7),(22,15,7),(24,17,8),(27,18,9)] (27,18,9) (30,20,10))
          (.tip [(3,0,1),(6,0,2),(9,0,3),(10,0,3),(13,0,4),(15,0,5),(20,0,6),(21,0,7),(22,0,7),(24,0,8)] (24,0,8) (24,0,8))
          (.tip [(3,1,1),(6,2,2),(9,3,3),(10,3,3),(13,4,4),(15,5,5),(20,6,6),(21,7,7),(22,7,7),(24,7,8),(27,8,9),(27,9,9)] (27,9,9) (30,10,10))))
      (.branch .xzy
        (.tip [(3,2,0),(6,4,0),(9,6,0),(10,7,0),(13,9,0),(15,10,0),(20,14,0),(21,14,0),(22,15,0),(24,17,0),(27,18,0)] (27,18,0) (30,20,0))
        (.tip [(3,0,0),(6,0,0),(9,0,0),(10,0,0),(13,0,0),(15,0,0),(20,0,0),(21,0,0)] (21,0,0) (30,0,0))
        (.tip [(3,1,0),(6,2,0),(9,3,0),(10,3,0),(13,4,0),(15,5,0),(20,6,0),(21,7,0),(22,7,0),(24,7,0),(27,8,0)] (27,8,0) (30,9,0)))
      (.branch .xzy
        (.tip [(3,2,2),(6,4,4),(9,6,6),(10,7,7),(13,9,9),(15,10,10),(20,14,14),(21,14,14),(22,15,15),(24,17,16),(27,18,18)] (27,18,18) (30,20,20))
        (.tip [(3,0,2),(6,0,4),(9,0,6),(10,0,7),(13,0,9),(15,0,10),(20,0,14),(21,0,14),(22,0,15),(24,0,16)] (24,0,16) (24,0,16))
        (.tip [(3,1,2),(6,2,4),(9,3,6),(10,3,7),(13,4,9),(15,5,10),(20,6,14),(21,7,14),(22,7,15),(24,7,16),(27,8,18),(27,9,18)] (27,9,18) (30,10,20))))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,3),(9,0,4),(10,0,5),(14,0,6),(14,0,7),(15,0,7),(16,0,7)] (16,0,7) (16,0,7))
    (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,3),(9,9,4),(10,10,5),(14,14,6),(14,14,7),(15,15,7),(16,15,7),(18,17,8),(18,18,9)] (18,18,9) (20,20,10))) _ (by decide +kernel)

lemma region112 : Covered [(1,0,2),(3,0,7),(7,1,14)] :=
  rotate _ .zyx (fork _ region109 region110 region111)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region113 : Covered [(1,1,2),(3,3,7),(7,6,14)] :=
  sound (.tip [(1,1,2),(2,2,4),(3,3,6),(3,3,7),(4,4,9),(5,5,10),(6,6,14),(7,6,14),(7,7,14),(7,7,15),(8,7,16),(9,9,18)] (9,9,18) (10,10,20)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region114 : Covered [(1,0,2),(3,0,7),(7,0,14)] :=
  sound (.tip [(1,0,2),(2,0,4),(3,0,6),(3,0,7),(4,0,9),(5,0,10),(6,0,14),(7,0,15),(8,0,16),(9,0,18)] (9,0,18) (10,0,20)) _ (by decide +kernel)

lemma region115 : Covered [(2,0,1),(7,0,3),(14,1,6)] :=
  rotate _ .zyx (fork _ region113 region114 region112)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region116 : Covered [(2,2,1),(7,7,3),(14,13,6)] :=
  sound (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,3),(9,9,4),(10,10,5),(14,13,6),(14,14,6),(14,14,7),(15,15,7),(16,15,7),(18,18,9)] (18,18,9) (20,20,10)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region117 : Covered [(2,0,1),(7,0,3),(14,0,6)] :=
  sound (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,3),(9,0,4),(10,0,5),(14,0,7),(15,0,7),(16,0,7),(18,0,9)] (18,0,9) (20,0,10)) _ (by decide +kernel)

lemma region118 : Covered [(2,1,0),(7,3,0),(13,6,1)] :=
  rotate _ .xzy (fork _ region116 region117 region115)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region119 : Covered [(2,0,0),(7,0,0),(13,0,1)] :=
  sound (.branch .zxy
    (.branch .yxz
      (.branch .yxz
        (.branch .yxz
          (.branch .xyz
            (.tip [(2,2,0),(4,4,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(15,15,0),(18,17,0),(18,18,0),(20,19,0),(21,21,0)] (21,21,0) (25,25,0))
            (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(15,0,0),(20,0,0),(21,0,0)] (21,0,0) (30,0,0))
            (.branch .yxz
              (.branch .yxz
                (.branch .xyz
                  (.tip [(2,2,0),(4,4,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(15,15,0),(18,18,0),(21,20,0),(21,21,0)] (21,21,0) (25,25,0))
                  (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(15,0,0),(18,0,0),(27,0,0),(28,0,0),(29,0,0)] (29,0,0) (33,0,0))
                  (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(15,0,0),(18,0,0),(21,0,0)] (21,0,0) (25,0,0)))
                (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(15,0,0),(18,0,0),(20,0,0)] (20,0,0) (20,0,0))
                (.tip [(2,2,0),(4,4,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(15,15,0),(18,18,0),(20,19,0),(21,21,0)] (21,21,0) (25,25,0)))
              (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(15,0,0),(18,0,0),(19,0,0)] (19,0,0) (19,0,0))
              (.tip [(2,2,0),(4,4,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(15,15,0),(18,18,0),(19,18,0),(21,20,0),(21,21,0)] (21,21,0) (25,25,0))))
          (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(15,0,0),(17,0,0)] (17,0,0) (17,0,0))
          (.tip [(2,2,0),(4,4,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(15,15,0),(17,16,0),(18,18,0),(19,18,0),(21,21,0)] (21,21,0) (25,25,0)))
        (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(15,0,0),(16,0,0)] (16,0,0) (16,0,0))
        (.tip [(2,2,0),(4,4,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(15,15,0),(16,15,0),(18,17,0),(18,18,0),(21,21,0)] (21,21,0) (25,25,0)))
      (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(17,0,0),(18,0,0),(21,0,0)] (21,0,0) (27,0,0))
      (.tip [(2,2,0),(4,4,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(15,14,0),(15,15,0),(17,16,0),(18,18,0),(21,21,0)] (21,21,0) (25,25,0)))
    (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(10,0,0),(14,0,0)] (14,0,0) (14,0,0))
    (.tip [(2,2,0),(4,4,0),(6,6,0),(7,7,0),(9,9,0),(10,10,0),(14,13,0),(15,15,0),(16,15,0),(18,18,0),(21,20,0)] (21,20,0) (23,22,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region120 : Covered [(2,1,0),(7,4,0),(13,7,1)] :=
  sound (.branch .xzy
    (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,4),(9,9,5),(10,10,5),(14,13,7),(14,14,7),(14,14,8),(15,15,8),(16,15,8),(18,18,9)] (18,18,9) (20,20,10))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(9,0,5),(10,0,5),(14,0,8),(15,0,8),(16,0,8),(18,0,9)] (18,0,9) (20,0,10))
    (.branch .zyx
      (.tip [(1,1,2),(2,2,4),(3,3,6),(4,4,7),(5,5,9),(5,5,10),(7,7,14),(8,7,14),(8,8,14),(8,8,15),(9,8,16),(9,9,18)] (9,9,18) (10,10,20))
      (.tip [(1,0,2),(2,0,4),(3,0,6),(4,0,7),(5,0,9),(5,0,10),(7,0,14),(8,0,15),(9,0,16),(9,0,18)] (9,0,18) (10,0,20))
      (.branch .zyx
        (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,4),(9,9,5),(10,10,5),(14,14,7),(14,14,8),(15,14,8),(15,15,8),(17,16,9),(18,18,9)] (18,18,9) (20,20,10))
        (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(9,0,5),(10,0,5),(14,0,7),(14,0,8),(17,0,9),(18,0,9)] (18,0,9) (20,0,10))
        (.branch .yxz
          (.branch .yxz
            (.branch .yzx
              (.branch .zyx
                (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,4),(9,9,5),(10,10,5),(14,14,7),(14,14,8),(15,15,8),(18,17,9),(18,18,9)] (18,18,9) (20,20,10))
                (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(9,0,5),(10,0,5),(14,0,7),(14,0,8),(15,0,8),(20,0,11)] (20,0,11) (24,0,13))
                (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(9,0,5),(10,0,5),(14,0,7),(14,0,8),(15,0,8),(18,0,9)] (18,0,9) (20,0,10)))
              (.tip [(1,0,2),(2,0,4),(3,0,6),(4,0,7),(5,0,9),(5,0,10),(7,0,14),(8,0,14),(8,0,15),(9,0,17)] (9,0,17) (9,0,17))
              (.tip [(1,1,2),(2,2,4),(3,3,6),(4,4,7),(5,5,9),(5,5,10),(7,7,14),(8,8,14),(8,8,15),(9,8,17),(9,9,18)] (9,9,18) (10,10,20)))
            (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(9,0,5),(10,0,5),(14,0,7),(14,0,8),(15,0,8),(17,0,8),(18,0,9)] (18,0,9) (20,0,10))
            (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,4),(9,9,5),(10,10,5),(14,14,7),(14,14,8),(15,15,8),(17,16,8),(18,18,9)] (18,18,9) (20,20,10)))
          (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(9,0,5),(10,0,5),(14,0,7),(14,0,8),(15,0,8),(16,0,8)] (16,0,8) (16,0,8))
          (.tip [(2,2,1),(4,4,2),(6,6,3),(7,7,4),(9,9,5),(10,10,5),(14,14,7),(14,14,8),(15,15,8),(16,15,8),(18,17,9),(18,18,9)] (18,18,9) (20,20,10)))))) _ (by decide +kernel)

lemma region121 : Covered [(1,0,1),(4,0,3),(7,1,6)] :=
  rotate _ .zxy (fork _ region118 region119 region120)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region122 : Covered [(1,0,1),(4,0,3),(7,0,6)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(4,0,3),(5,0,4),(5,0,5),(7,0,6)] (7,0,6) (7,0,6)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region123 : Covered [(1,1,1),(4,4,3),(7,6,6)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,4,7),(9,5,9),(10,5,10),(13,7,12),(14,7,14),(14,8,14),(15,8,14),(15,8,15),(18,9,18)] (18,9,18) (20,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(13,0,12),(15,0,14),(15,0,15),(18,0,18),(20,0,19)] (20,0,19) (22,0,21))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,3,7),(9,4,9),(10,5,10),(13,6,12),(14,6,14),(14,7,14),(15,7,14),(15,7,15),(18,9,18)] (18,9,18) (20,10,20)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(9,0,5),(10,0,5),(12,0,7),(14,0,7),(15,0,8),(18,0,9)] (18,0,9) (20,0,10))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(7,4,4),(9,5,5),(10,5,5),(12,6,7),(14,7,7),(14,7,8),(14,8,8),(15,8,8),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

lemma region124 : Covered [(1,0,1),(3,0,4),(6,1,6)] :=
  rotate _ .yzx (fork _ region121 region122 region123)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region125 : Covered [(1,0,1),(3,0,4),(6,0,6)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(3,0,4),(4,0,5),(5,0,5),(6,0,6)] (6,0,6) (6,0,6)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region126 : Covered [(1,1,1),(3,3,4),(6,5,6)] :=
  sound (.branch .xzy
    (.branch .xzy
      (.tip [(3,2,1),(6,4,2),(9,6,3),(10,7,3),(13,9,4),(15,10,5),(17,12,6),(20,14,6),(20,14,7),(21,14,7),(22,15,7),(27,18,9)] (27,18,9) (30,20,10))
      (.tip [(3,0,1),(6,0,2),(9,0,3),(10,0,3),(13,0,4),(15,0,5),(17,0,6),(20,0,6),(20,0,7)] (20,0,7) (30,0,10))
      (.tip [(3,1,1),(6,2,2),(9,3,3),(10,3,3),(13,4,4),(15,5,5),(17,5,6),(20,6,6),(20,6,7),(21,7,7),(22,7,7),(27,8,9)] (27,8,9) (30,9,10)))
    (.branch .xzy
      (.tip [(3,2,0),(6,4,0),(9,6,0),(10,7,0),(13,9,0),(15,10,0),(17,12,0),(21,14,0),(22,15,0),(27,18,0)] (27,18,0) (30,20,0))
      (.tip [(3,0,0),(6,0,0),(9,0,0),(10,0,0),(13,0,0),(15,0,0),(17,0,0),(21,0,0)] (21,0,0) (30,0,0))
      (.tip [(3,1,0),(6,2,0),(9,3,0),(10,3,0),(13,4,0),(15,5,0),(17,5,0),(21,7,0),(22,7,0),(27,8,0),(27,9,0)] (27,9,0) (30,10,0)))
    (.branch .zyx
      (.branch .zyx
        (.tip [(3,2,2),(6,4,4),(9,6,6),(10,7,7),(13,9,9),(15,10,10),(17,12,11),(20,14,13),(20,14,14),(21,14,14),(22,15,15),(27,18,18)] (27,18,18) (30,20,20))
        (.tip [(3,0,2),(6,0,4),(9,0,6),(10,0,7),(13,0,9),(15,0,10),(17,0,11),(20,0,13)] (20,0,13) (30,0,20))
        (.tip [(3,1,2),(6,2,4),(9,3,6),(10,3,7),(13,4,9),(15,5,10),(17,5,11),(20,6,13),(20,6,14),(21,7,14),(22,7,15),(27,8,18)] (27,8,18) (30,9,20)))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(11,0,12),(13,0,14),(15,0,15),(18,0,18),(18,0,19)] (18,0,19) (20,0,21))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,4,7),(9,5,9),(10,5,10),(11,6,12),(13,7,14),(14,7,14),(14,8,14),(15,8,15),(18,9,18)] (18,9,18) (20,10,20)))) _ (by decide +kernel)

lemma region127 : Covered [(1,0,1),(4,0,3),(6,1,5)] :=
  rotate _ .yzx (fork _ region124 region125 region126)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region128 : Covered [(1,0,1),(4,0,3),(6,0,5)] :=
  sound (.tip [(1,0,1),(2,0,2),(3,0,3),(4,0,3),(5,0,4),(5,0,5),(6,0,5)] (6,0,5) (6,0,5)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region129 : Covered [(1,1,1),(4,4,3),(6,5,5)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,4,7),(9,5,9),(10,5,10),(10,5,11),(12,6,13),(14,7,14),(14,8,14),(15,8,15),(17,9,18)] (17,9,18) (19,10,20))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(7,0,7),(9,0,9),(10,0,10),(10,0,11),(12,0,13),(15,0,15),(17,0,18)] (17,0,18) (19,0,20))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,3,7),(9,4,9),(10,5,10),(10,5,11),(12,6,13),(14,6,14),(14,7,14),(15,7,15),(17,8,18)] (17,8,18) (19,9,20)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(9,0,5),(10,0,5),(11,0,5),(13,0,6)] (13,0,6) (20,0,10))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(7,4,4),(9,5,5),(10,5,5),(11,6,5),(13,7,6),(14,7,7),(14,8,8),(15,8,8),(18,9,9)] (18,9,9) (20,10,10))) _ (by decide +kernel)

lemma region130 : Covered [(1,0,1),(3,0,4),(5,1,5)] :=
  rotate _ .yzx (fork _ region127 region128 region129)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region131 : Covered [(1,1,1),(3,3,4),(5,4,5)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,3,7),(9,4,9),(10,5,9),(10,5,10),(12,6,11),(14,6,14),(14,7,14),(15,7,15),(17,8,16)] (17,8,16) (19,9,18))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(7,0,7),(9,0,9),(10,0,9),(10,0,10),(12,0,11),(15,0,15),(17,0,16)] (17,0,16) (19,0,18))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,4,7),(9,5,9),(10,5,9),(10,5,10),(12,6,11),(14,7,14),(14,8,14),(15,8,15),(17,9,16)] (17,9,16) (19,10,18)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,3),(9,0,4),(9,0,5),(10,0,5),(11,0,6),(14,0,6),(14,0,7)] (14,0,7) (16,0,8))
    (.tip [(2,1,1),(4,2,2),(6,3,3),(7,3,3),(9,4,4),(9,4,5),(10,5,5),(11,5,6),(14,6,6),(14,7,7),(15,7,7),(16,7,8)] (16,7,8) (18,8,9))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region132 : Covered [(1,0,1),(3,0,4),(5,0,5)] :=
  sound (.branch .zxy
    (.tip [(2,1,0),(4,2,0),(6,3,0),(7,4,0),(9,5,0),(12,6,0),(14,7,0),(14,8,0),(15,8,0)] (15,8,0) (21,11,0))
    (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(12,0,0),(15,0,0),(17,0,0)] (17,0,0) (19,0,0))
    (.tip [(2,1,0),(4,2,0),(6,3,0),(7,3,0),(9,4,0),(12,6,0),(14,6,0),(14,7,0),(15,7,0)] (15,7,0) (21,10,0))) _ (by decide +kernel)

lemma region133 : Covered [(1,0,1),(3,0,4),(4,1,5)] :=
  rotate _ .xyz (fork _ region131 region132 region130)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region134 : Covered [(1,1,1),(3,3,4),(4,3,5)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,3,7),(9,4,8),(9,4,9),(10,5,10),(11,5,10),(14,6,14),(14,7,14),(15,7,15),(16,7,15)] (16,7,15) (18,8,17))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(7,0,7),(9,0,8),(9,0,9),(10,0,10),(11,0,10),(15,0,15),(16,0,15)] (16,0,15) (18,0,17))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,4,7),(9,5,8),(9,5,9),(10,5,10),(11,6,10),(14,7,14),(14,8,14),(15,8,15),(16,9,15)] (16,9,15) (18,10,17)))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,3),(8,0,4)] (8,0,4) (8,0,4))
    (.branch .xyz
      (.tip [(3,2,1),(6,4,2),(9,6,3),(10,7,3),(11,8,4),(13,9,4),(14,10,5),(15,10,5),(20,14,6),(21,14,7),(21,15,7)] (21,15,7) (24,17,8))
      (.tip [(3,0,1),(6,0,2),(9,0,3),(10,0,3),(11,0,4),(13,0,4),(14,0,5),(15,0,5)] (15,0,5) (24,0,8))
      (.tip [(3,1,1),(6,2,2),(9,3,3),(10,3,3),(11,3,4),(13,4,4),(14,4,5),(15,5,5),(20,6,6),(21,6,7)] (21,6,7) (24,7,8)))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region135 : Covered [(1,0,1),(3,0,4),(4,0,5)] :=
  sound (.branch .zxy
    (.tip [(2,1,0),(4,2,0),(6,3,0),(7,4,0),(10,5,0),(11,6,0),(14,7,0),(14,8,0),(15,8,0)] (15,8,0) (17,9,0))
    (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(10,0,0),(11,0,0),(15,0,0)] (15,0,0) (17,0,0))
    (.tip [(2,1,0),(4,2,0),(6,3,0),(7,3,0),(10,5,0),(11,5,0),(14,6,0),(14,7,0),(15,7,0)] (15,7,0) (17,8,0))) _ (by decide +kernel)

lemma region136 : Covered [(1,0,1),(4,0,3),(5,1,3)] :=
  rotate _ .zyx (fork _ region134 region135 region133)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region137 : Covered [(1,0,1),(4,0,3),(5,0,3)] :=
  sound (.branch .xzy
    (.tip [(2,1,0),(4,2,0),(6,3,0),(7,4,0),(8,5,0),(9,5,0),(10,5,0),(10,6,0)] (10,6,0) (14,8,0))
    (.tip [(2,0,0),(4,0,0),(6,0,0),(7,0,0),(8,0,0)] (8,0,0) (8,0,0))
    (.tip [(2,1,0),(4,2,0),(6,3,0),(7,3,0),(8,3,0),(9,4,0),(10,4,0)] (10,4,0) (14,6,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region138 : Covered [(1,1,1),(4,4,3),(5,4,3)] :=
  sound (.branch .xzy
    (.tip [(2,1,1),(4,2,2),(6,3,3),(7,4,4),(8,5,4),(9,5,5),(10,5,5),(10,6,5),(14,7,7),(14,8,8),(15,8,8),(15,9,8)] (15,9,8) (17,10,9))
    (.tip [(2,0,1),(4,0,2),(6,0,3),(7,0,4),(8,0,4)] (8,0,4) (8,0,4))
    (.branch .yzx
      (.branch .zyx
        (.tip [(3,2,2),(6,4,4),(9,6,6),(10,7,7),(11,8,7),(13,9,9),(14,10,9),(15,10,10),(20,14,14),(21,14,14),(21,15,14)] (21,15,14) (24,17,16))
        (.tip [(3,0,2),(6,0,4),(9,0,6),(10,0,7),(11,0,7),(13,0,9),(14,0,9),(15,0,10)] (15,0,10) (24,0,16))
        (.tip [(3,1,2),(6,2,4),(9,3,6),(10,3,7),(11,3,7),(13,4,9),(14,4,9),(15,5,10),(20,6,14),(21,6,14)] (21,6,14) (24,7,16)))
      (.tip [(2,0,2),(4,0,4),(6,0,6),(7,0,7),(7,0,8),(9,0,9),(9,0,10),(10,0,10),(14,0,15)] (14,0,15) (16,0,17))
      (.tip [(2,1,2),(4,2,4),(6,3,6),(7,4,7),(7,4,8),(9,5,9),(9,5,10),(10,5,10),(14,7,14),(14,8,14),(14,8,15)] (14,8,15) (16,9,17)))) _ (by decide +kernel)

lemma region139 : Covered [(1,1,0),(4,3,0),(4,3,1)] :=
  rotate _ .zxy (fork _ region136 region137 region138)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region140 : Covered [(1,0,0),(4,0,0),(4,0,1)] :=
  sound (.tip [(1,0,0),(2,0,0),(3,0,0),(4,0,0)] (4,0,0) (4,0,0)) _ (by decide +kernel)

lemma region141 : Covered [(1,0,0),(3,1,0),(3,1,1)] :=
  rotate _ .yxz (fork _ region108 region140 region139)

lemma region142 : Covered [(1,0,0),(2,1,0),(2,1,1)] :=
  rotate _ .xyz (fork _ region55 region71 region141)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region143 : Covered [(1,0,2),(1,0,3),(4,1,9)] :=
  sound (.branch .yxz
    (.branch .zyx
      (.branch .zyx
        (.tip [(3,1,2),(4,1,3),(6,2,4),(7,2,5),(8,2,6),(9,3,6),(12,3,9),(14,5,10),(15,5,10),(16,5,11),(17,5,12)] (17,5,12) (23,7,16))
        (.tip [(3,0,2),(4,0,3),(6,0,4),(7,0,5),(8,0,6),(9,0,6),(12,0,9),(14,0,10)] (14,0,10) (14,0,10))
        (.tip [(3,2,2),(4,3,3),(6,4,4),(7,5,5),(8,6,6),(9,6,6),(12,9,9),(14,9,10),(15,10,10),(16,11,11),(17,11,12),(17,12,12)] (17,12,12) (23,16,16)))
      (.branch .xzy
        (.tip [(3,2,0),(4,3,0),(6,4,0),(7,5,0),(8,6,0),(9,6,0),(12,9,0),(16,11,0),(17,12,0),(18,12,0),(18,13,0)] (18,13,0) (21,15,0))
        (.tip [(3,0,0),(4,0,0),(6,0,0),(7,0,0),(8,0,0),(9,0,0)] (9,0,0) (12,0,0))
        (.tip [(3,1,0),(4,1,0),(6,2,0),(7,2,0),(8,2,0),(9,3,0),(12,3,0),(16,5,0),(17,5,0),(18,5,0)] (18,5,0) (21,6,0)))
      (.branch .xyz
        (.tip [(2,2,1),(3,3,1),(4,4,2),(5,5,2),(6,6,2),(6,6,3),(9,9,3),(10,10,5),(11,10,5),(11,11,5),(12,12,5)] (12,12,5) (16,16,7))
        (.tip [(2,0,1),(3,0,1),(4,0,2),(5,0,2),(6,0,2),(6,0,3),(9,0,3),(10,0,5),(12,0,5),(13,0,5)] (13,0,5) (15,0,6))
        (.branch .xyz
          (.tip [(2,2,1),(3,3,1),(4,4,2),(5,5,2),(6,6,2),(6,6,3),(9,9,3),(10,10,5),(11,11,5),(12,11,5),(12,12,5)] (12,12,5) (16,16,7))
          (.branch .xzy
            (.tip [(3,2,0),(4,3,0),(6,4,0),(7,5,0),(8,6,0),(9,6,0),(12,9,0),(15,10,0),(16,11,0),(18,13,0),(19,14,0),(20,14,0)] (20,14,0) (23,16,0))
            (.tip [(3,0,0),(4,0,0),(6,0,0),(7,0,0),(8,0,0),(9,0,0)] (9,0,0) (12,0,0))
            (.tip [(3,1,0),(4,1,0),(6,2,0),(7,2,0),(8,2,0),(9,3,0),(12,3,0),(15,5,0),(16,5,0),(18,5,0),(19,5,0),(20,5,0)] (20,5,0) (26,7,0)))
          (.tip [(2,0,1),(3,0,1),(4,0,2),(5,0,2),(6,0,2),(6,0,3),(9,0,3),(10,0,5),(11,0,5),(12,0,5)] (12,0,5) (16,0,7)))))
    (.tip [(1,0,2),(1,0,3),(2,0,4),(2,0,5),(2,0,6),(3,0,6),(3,0,9),(5,0,9),(5,0,10)] (5,0,10) (6,0,12))
    (.branch .zxy
      (.tip [(3,2,1),(4,3,1),(6,4,2),(7,5,2),(8,6,2),(9,6,3),(12,9,3),(14,9,4),(15,10,5),(16,11,5),(17,11,5),(17,12,5)] (17,12,5) (23,16,7))
      (.tip [(3,0,1),(4,0,1),(6,0,2),(7,0,2),(8,0,2),(9,0,3),(12,0,3),(14,0,4)] (14,0,4) (14,0,4))
      (.tip [(3,1,1),(4,1,1),(6,2,2),(7,2,2),(8,2,2),(9,3,3),(12,3,3),(14,5,4),(15,5,5),(16,5,5),(17,5,5)] (17,5,5) (23,7,7)))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region144 : Covered [(1,0,2),(1,0,3),(4,0,9)] :=
  sound (.tip [(1,0,2),(1,0,3),(2,0,4),(2,0,5),(2,0,6),(3,0,6),(3,0,9),(4,0,9)] (4,0,9) (4,0,9)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region145 : Covered [(1,1,2),(1,1,3),(4,3,9)] :=
  sound (.branch .zyx
    (.tip [(3,2,1),(4,3,1),(6,4,2),(7,5,2),(8,6,2),(9,6,3),(12,9,3),(12,9,4),(15,10,5),(15,11,5),(16,11,5),(16,12,5)] (16,12,5) (19,14,6))
    (.tip [(3,0,1),(4,0,1),(6,0,2),(7,0,2),(8,0,2),(9,0,3),(12,0,3),(12,0,4)] (12,0,4) (12,0,4))
    (.branch .xyz
      (.tip [(4,3,1),(5,4,1),(8,6,2),(9,7,2),(10,8,2),(12,9,3),(15,12,3),(15,12,4),(19,15,5),(20,15,5),(20,16,5)] (20,16,5) (24,19,6))
      (.tip [(4,0,1),(5,0,1),(8,0,2),(9,0,2),(10,0,2),(12,0,3),(15,0,3),(15,0,4),(19,0,5)] (19,0,5) (24,0,6))
      (.tip [(4,1,1),(5,1,1),(8,2,2),(9,2,2),(10,2,2),(12,3,3),(15,3,3),(15,3,4),(19,4,5),(20,4,5)] (20,4,5) (24,5,6)))) _ (by decide +kernel)

lemma region146 : Covered [(2,0,1),(3,0,1),(9,1,3)] :=
  rotate _ .yzx (fork _ region143 region144 region145)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region147 : Covered [(2,2,1),(3,3,1),(9,8,3)] :=
  sound (.branch .xzy
    (.tip [(3,2,2),(4,3,3),(6,4,4),(7,5,5),(8,6,6),(9,6,6),(12,9,8),(12,9,9),(15,10,10),(15,11,10),(16,11,11),(16,12,11)] (16,12,11) (19,14,13))
    (.tip [(3,0,2),(4,0,3),(6,0,4),(7,0,5),(8,0,6),(9,0,6),(12,0,8)] (12,0,8) (12,0,8))
    (.branch .yzx
      (.branch .zyx
        (.tip [(4,3,3),(5,4,4),(8,6,6),(9,7,7),(10,8,8),(12,9,9),(15,12,11),(15,12,12),(19,15,14),(20,15,15),(20,16,15)] (20,16,15) (24,19,18))
        (.tip [(4,0,3),(5,0,4),(8,0,6),(9,0,7),(10,0,8),(12,0,9),(15,0,11),(15,0,12),(19,0,14)] (19,0,14) (24,0,18))
        (.tip [(4,1,3),(5,1,4),(8,2,6),(9,2,7),(10,2,8),(12,3,9),(15,3,11),(15,3,12),(19,4,14),(20,4,15)] (20,4,15) (24,5,18)))
      (.tip [(3,0,3),(4,0,4),(6,0,6),(7,0,7),(8,0,8),(9,0,9)] (9,0,9) (12,0,12))
      (.tip [(3,2,3),(4,3,4),(6,4,6),(7,5,7),(8,6,8),(9,6,9),(11,8,12),(12,9,12),(14,10,15),(15,10,15),(15,11,16)] (15,11,16) (18,13,19)))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region148 : Covered [(2,0,1),(3,0,1),(9,0,3)] :=
  sound (.branch .xzy
    (.tip [(3,2,0),(4,3,0),(6,4,0),(7,5,0),(8,6,0),(9,6,0),(15,10,0),(15,11,0),(16,11,0),(16,12,0),(17,12,0)] (17,12,0) (23,16,0))
    (.tip [(3,0,0),(4,0,0),(6,0,0),(7,0,0),(8,0,0),(9,0,0)] (9,0,0) (12,0,0))
    (.branch .xyz
      (.tip [(4,3,0),(5,4,0),(8,6,0),(9,7,0),(10,8,0),(12,9,0),(19,15,0),(20,15,0),(20,16,0),(21,16,0),(22,17,0)] (22,17,0) (30,23,0))
      (.tip [(4,0,0),(5,0,0),(8,0,0),(9,0,0),(10,0,0),(12,0,0),(19,0,0),(21,0,0),(22,0,0)] (22,0,0) (31,0,0))
      (.tip [(4,1,0),(5,1,0),(8,2,0),(9,2,0),(10,2,0),(12,3,0),(19,4,0),(20,4,0),(20,5,0),(21,5,0),(22,5,0)] (22,5,0) (30,7,0)))) _ (by decide +kernel)

lemma region149 : Covered [(2,0,1),(3,0,1),(8,1,3)] :=
  rotate _ .xyz (fork _ region147 region148 region146)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region150 : Covered [(2,0,1),(3,0,1),(8,0,3)] :=
  sound (.tip [(2,0,1),(3,0,1),(4,0,2),(5,0,2),(6,0,2),(6,0,3),(8,0,3)] (8,0,3) (8,0,3)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region151 : Covered [(2,2,1),(3,3,1),(8,7,3)] :=
  sound (.branch .xzy
    (.tip [(3,2,2),(4,3,3),(6,4,4),(7,5,5),(8,6,6),(9,6,6),(11,8,7),(12,9,9),(14,10,9),(15,10,10),(15,11,10)] (15,11,10) (18,13,12))
    (.tip [(3,0,2),(4,0,3),(6,0,4),(7,0,5),(8,0,6),(9,0,6),(11,0,7),(12,0,9),(14,0,9)] (14,0,9) (18,0,12))
    (.tip [(3,1,2),(4,1,3),(6,2,4),(7,2,5),(8,2,6),(9,3,6),(11,3,7),(12,3,9),(14,4,9),(15,4,10)] (15,4,10) (18,5,12))) _ (by decide +kernel)

lemma region152 : Covered [(2,0,1),(3,0,1),(7,1,3)] :=
  rotate _ .yxz (fork _ region149 region150 region151)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region153 : Covered [(2,0,1),(3,0,1),(7,0,3)] :=
  sound (.tip [(2,0,1),(3,0,1),(4,0,2),(5,0,2),(6,0,2),(6,0,3),(7,0,3)] (7,0,3) (7,0,3)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region154 : Covered [(2,2,1),(3,3,1),(7,6,3)] :=
  sound (.branch .yzx
    (.tip [(3,2,2),(4,3,3),(6,4,4),(7,5,5),(8,6,6),(9,6,6),(9,6,7),(12,8,9),(12,9,9),(13,9,10)] (13,9,10) (16,11,12))
    (.tip [(3,0,2),(4,0,3),(6,0,4),(7,0,5),(8,0,6),(9,0,6),(9,0,7),(13,0,10)] (13,0,10) (16,0,12))
    (.tip [(3,1,2),(4,1,3),(6,2,4),(7,2,5),(8,2,6),(9,3,6),(9,3,7),(12,3,9),(12,4,9),(13,4,10)] (13,4,10) (16,5,12))) _ (by decide +kernel)

lemma region155 : Covered [(1,0,2),(1,0,3),(3,1,6)] :=
  rotate _ .yzx (fork _ region152 region153 region154)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region156 : Covered [(1,1,2),(1,1,3),(3,2,6)] :=
  sound (.branch .zxy
    (.tip [(3,2,1),(4,3,1),(6,4,2),(7,5,2),(8,6,2),(9,6,2),(9,6,3),(12,8,3),(12,9,3),(13,9,3)] (13,9,3) (16,11,4))
    (.tip [(3,0,1),(4,0,1),(6,0,2),(7,0,2),(8,0,2),(9,0,2),(9,0,3),(13,0,3)] (13,0,3) (16,0,4))
    (.tip [(3,1,1),(4,1,1),(6,2,2),(7,2,2),(8,2,2),(9,3,2),(9,3,3),(12,3,3),(12,4,3),(13,4,3)] (13,4,3) (16,5,4))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region157 : Covered [(1,0,2),(1,0,3),(3,0,6)] :=
  sound (.branch .zxy
    (.tip [(3,2,0),(4,3,0),(6,4,0),(7,5,0),(8,6,0),(12,8,0),(12,9,0),(13,9,0),(15,10,0)] (15,10,0) (19,13,0))
    (.tip [(3,0,0),(4,0,0),(6,0,0),(7,0,0),(8,0,0),(13,0,0),(15,0,0),(17,0,0)] (17,0,0) (21,0,0))
    (.tip [(3,1,0),(4,1,0),(6,2,0),(7,2,0),(8,2,0),(12,3,0),(12,4,0),(13,4,0),(15,5,0)] (15,5,0) (19,6,0))) _ (by decide +kernel)

lemma region158 : Covered [(2,0,1),(3,0,1),(6,1,2)] :=
  rotate _ .zyx (fork _ region156 region157 region155)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region159 : Covered [(2,2,1),(3,3,1),(6,5,2)] :=
  sound (.tip [(2,2,1),(3,3,1),(4,4,2),(5,5,2),(6,5,2),(6,6,2),(6,6,3),(8,7,3),(9,8,3)] (9,8,3) (11,10,4)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region160 : Covered [(2,0,1),(3,0,1),(6,0,2)] :=
  sound (.branch .xzy
    (.tip [(3,2,0),(4,3,0),(6,4,0),(7,5,0),(9,6,0),(11,8,0),(15,10,0),(15,11,0),(16,11,0),(17,12,0)] (17,12,0) (20,14,0))
    (.tip [(3,0,0),(4,0,0),(6,0,0),(7,0,0),(9,0,0),(11,0,0),(16,0,0),(17,0,0)] (17,0,0) (20,0,0))
    (.tip [(3,1,0),(4,1,0),(6,2,0),(7,2,0),(9,3,0),(11,3,0),(15,4,0),(15,5,0),(16,5,0),(17,5,0)] (17,5,0) (20,6,0))) _ (by decide +kernel)

lemma region161 : Covered [(2,1,0),(3,1,0),(5,2,1)] :=
  rotate _ .xzy (fork _ region159 region160 region158)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region162 : Covered [(3,0,0),(5,0,0),(16,1,0)] :=
  sound (.branch .yxz
    (.branch .yxz
      (.branch .yxz
        (.branch .yxz
          (.branch .yxz
            (.branch .yxz
              (.branch .yxz
                (.branch .xyz
                  (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(17,17,0),(19,19,0),(23,23,0),(24,23,0),(24,24,0)] (24,24,0) (27,27,0))
                  (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(17,0,0),(19,0,0),(23,0,0),(31,0,0),(32,0,0)] (32,0,0) (40,0,0))
                  (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(17,0,0),(19,0,0),(23,0,0),(24,0,0)] (24,0,0) (27,0,0)))
                (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(17,0,0),(19,0,0),(24,0,0)] (24,0,0) (27,0,0))
                (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(17,17,0),(19,19,0),(23,22,0),(23,23,0),(24,24,0)] (24,24,0) (27,27,0)))
              (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(17,0,0),(19,0,0),(22,0,0)] (22,0,0) (22,0,0))
              (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(17,17,0),(19,19,0),(22,21,0),(23,23,0),(24,24,0)] (24,24,0) (27,27,0)))
            (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(17,0,0),(19,0,0),(21,0,0)] (21,0,0) (27,0,0))
            (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(17,17,0),(19,19,0),(21,20,0),(23,23,0),(24,23,0),(24,24,0)] (24,24,0) (27,27,0)))
          (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(17,0,0),(19,0,0),(20,0,0)] (20,0,0) (20,0,0))
          (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(17,17,0),(19,19,0),(20,19,0),(23,22,0),(23,23,0),(24,24,0)] (24,24,0) (27,27,0)))
        (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(17,0,0),(22,0,0),(23,0,0),(29,0,0)] (29,0,0) (32,0,0))
        (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(17,17,0),(19,18,0),(19,19,0),(22,21,0),(23,23,0),(24,23,0)] (24,23,0) (27,26,0)))
      (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(17,0,0),(18,0,0)] (18,0,0) (18,0,0))
      (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(17,17,0),(18,17,0),(19,19,0),(21,20,0),(23,22,0)] (23,22,0) (26,25,0)))
    (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(19,0,0),(20,0,0),(22,0,0)] (22,0,0) (25,0,0))
    (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(17,16,0),(17,17,0),(19,19,0),(20,19,0),(22,21,0)] (22,21,0) (25,24,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region163 : Covered [(3,0,0),(5,0,0),(16,0,0)] :=
  sound (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(16,0,0)] (16,0,0) (16,0,0)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region164 : Covered [(3,3,0),(5,5,0),(16,15,0)] :=
  sound (.tip [(3,3,0),(5,5,0),(6,6,0),(8,8,0),(9,9,0),(10,10,0),(16,15,0),(17,17,0),(19,18,0),(19,19,0),(21,20,0)] (21,20,0) (24,23,0)) _ (by decide +kernel)

lemma region165 : Covered [(3,0,0),(5,0,0),(15,0,1)] :=
  rotate _ .zxy (fork _ region162 region163 region164)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region166 : Covered [(3,1,0),(5,2,0),(15,6,1)] :=
  sound (.branch .zxy
    (.branch .yxz
      (.branch .yxz
        (.branch .yzx
          (.branch .zyx
            (.tip [(3,3,1),(5,5,2),(6,6,2),(8,8,3),(9,9,3),(10,10,4),(15,15,5),(15,15,6),(17,17,6),(19,18,7),(19,19,7)] (19,19,7) (25,25,9))
            (.tip [(3,0,1),(5,0,2),(6,0,2),(8,0,3),(9,0,3),(10,0,4),(15,0,5),(15,0,6),(17,0,6),(21,0,7),(21,0,8),(22,0,8)] (22,0,8) (25,0,9))
            (.tip [(3,0,1),(5,0,2),(6,0,2),(8,0,3),(9,0,3),(10,0,4),(15,0,5),(15,0,6),(17,0,6),(19,0,7)] (19,0,7) (25,0,9)))
          (.tip [(1,0,3),(2,0,5),(2,0,6),(3,0,8),(3,0,9),(4,0,10),(5,0,15),(6,0,15),(6,0,17),(7,0,18)] (7,0,18) (7,0,18))
          (.tip [(1,1,3),(2,2,5),(2,2,6),(3,3,8),(3,3,9),(4,4,10),(5,5,15),(6,6,15),(6,6,17),(7,6,18),(7,7,19)] (7,7,19) (9,9,25)))
        (.tip [(3,0,1),(5,0,2),(6,0,2),(8,0,3),(9,0,3),(10,0,4),(15,0,5),(15,0,6),(17,0,6),(18,0,6)] (18,0,6) (18,0,6))
        (.tip [(3,3,1),(5,5,2),(6,6,2),(8,8,3),(9,9,3),(10,10,4),(15,15,5),(15,15,6),(17,17,6),(18,17,6),(19,19,7)] (19,19,7) (25,25,9)))
      (.tip [(3,0,1),(5,0,2),(6,0,2),(8,0,3),(9,0,3),(10,0,4),(15,0,5),(15,0,6),(19,0,7),(20,0,7)] (20,0,7) (25,0,9))
      (.tip [(3,3,1),(5,5,2),(6,6,2),(8,8,3),(9,9,3),(10,10,4),(15,15,5),(15,15,6),(17,16,6),(17,17,6),(19,19,7)] (19,19,7) (25,25,9)))
    (.tip [(3,0,1),(5,0,2),(6,0,2),(8,0,3),(9,0,3),(10,0,4),(15,0,5),(15,0,6),(16,0,6)] (16,0,6) (16,0,6))
    (.tip [(3,3,1),(5,5,2),(6,6,2),(8,8,3),(9,9,3),(10,10,4),(15,15,5),(15,15,6),(16,15,6),(17,17,6),(19,18,7),(19,19,7)] (19,19,7) (25,25,9))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region167 : Covered [(3,2,0),(5,3,0),(15,9,1)] :=
  sound (.branch .zyx
    (.branch .yzx
      (.branch .yxz
        (.branch .zyx
          (.tip [(2,2,3),(3,3,5),(4,4,6),(5,5,8),(6,6,9),(6,6,10),(9,9,15),(10,10,15),(11,10,17),(11,11,17),(12,12,19)] (12,12,19) (16,16,25))
          (.tip [(2,0,3),(3,0,5),(4,0,6),(5,0,8),(6,0,9),(6,0,10),(9,0,15),(10,0,15),(12,0,19),(13,0,20)] (13,0,20) (16,0,25))
          (.branch .yzx
            (.branch .yxz
              (.branch .zyx
                (.tip [(2,2,3),(3,3,5),(4,4,6),(5,5,8),(6,6,9),(6,6,10),(9,9,15),(10,10,15),(11,11,17),(12,11,19),(12,12,19)] (12,12,19) (16,16,25))
                (.tip [(2,0,3),(3,0,5),(4,0,6),(5,0,8),(6,0,9),(6,0,10),(9,0,15),(10,0,15),(11,0,17),(13,0,21),(14,0,21),(14,0,22)] (14,0,22) (16,0,25))
                (.tip [(2,0,3),(3,0,5),(4,0,6),(5,0,8),(6,0,9),(6,0,10),(9,0,15),(10,0,15),(11,0,17),(12,0,19)] (12,0,19) (16,0,25)))
              (.tip [(3,0,2),(5,0,3),(6,0,4),(8,0,5),(9,0,6),(10,0,6),(15,0,9),(15,0,10),(17,0,11),(19,0,11),(19,0,12)] (19,0,12) (25,0,16))
              (.tip [(3,3,2),(5,5,3),(6,6,4),(8,8,5),(9,9,6),(10,10,6),(15,15,9),(15,15,10),(17,17,11),(19,18,11),(19,19,12)] (19,19,12) (25,25,16)))
            (.tip [(3,0,2),(5,0,3),(6,0,4),(8,0,5),(9,0,6),(10,0,6),(15,0,9),(15,0,10),(17,0,11),(18,0,11)] (18,0,11) (18,0,11))
            (.tip [(3,3,2),(5,5,3),(6,6,4),(8,8,5),(9,9,6),(10,10,6),(15,15,9),(15,15,10),(17,17,11),(18,17,11),(19,19,12)] (19,19,12) (25,25,16))))
        (.tip [(3,0,2),(5,0,3),(6,0,4),(8,0,5),(9,0,6),(10,0,6),(15,0,9),(15,0,10),(17,0,10)] (17,0,10) (20,0,12))
        (.tip [(3,3,2),(5,5,3),(6,6,4),(8,8,5),(9,9,6),(10,10,6),(15,15,9),(15,15,10),(17,16,10),(17,17,11),(19,19,12)] (19,19,12) (25,25,16)))
      (.tip [(3,0,2),(5,0,3),(6,0,4),(8,0,5),(9,0,6),(10,0,6),(15,0,9),(15,0,10),(16,0,10)] (16,0,10) (16,0,10))
      (.tip [(3,3,2),(5,5,3),(6,6,4),(8,8,5),(9,9,6),(10,10,6),(15,15,9),(15,15,10),(16,15,10),(17,17,11),(19,18,12),(19,19,12)] (19,19,12) (25,25,16)))
    (.tip [(2,0,3),(3,0,5),(4,0,6),(5,0,8),(6,0,9),(6,0,10),(9,0,15),(11,0,17),(12,0,18),(12,0,19),(13,0,20)] (13,0,20) (15,0,23))
    (.tip [(2,2,3),(3,3,5),(4,4,6),(5,5,8),(6,6,9),(6,6,10),(9,9,15),(10,9,15),(10,10,15),(11,11,17),(12,11,18),(12,12,19)] (12,12,19) (16,16,25))) _ (by decide +kernel)

lemma region168 : Covered [(1,0,2),(2,0,3),(6,1,9)] :=
  rotate _ .xzy (fork _ region166 region165 region167)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region169 : Covered [(1,1,2),(2,2,3),(6,5,9)] :=
  sound (.branch .xzy
    (.tip [(3,1,1),(5,2,2),(6,2,2),(8,3,3),(9,3,3),(10,4,4),(15,5,5),(15,6,5),(15,6,6),(17,6,6),(18,7,6),(19,7,7)] (19,7,7) (25,9,9))
    (.tip [(3,0,1),(5,0,2),(6,0,2),(8,0,3),(9,0,3),(10,0,4),(15,0,6),(17,0,6),(18,0,6),(19,0,7),(20,0,7)] (20,0,7) (23,0,8))
    (.branch .zyx
      (.tip [(3,1,3),(5,2,5),(6,2,6),(8,3,8),(9,3,9),(10,4,10),(14,5,15),(15,5,15),(15,6,15),(17,6,17),(17,6,18),(19,7,19)] (19,7,19) (25,9,25))
      (.tip [(3,0,3),(5,0,5),(6,0,6),(8,0,8),(9,0,9),(10,0,10),(14,0,15),(17,0,17),(17,0,18),(19,0,19),(19,0,20)] (19,0,20) (22,0,23))
      (.tip [(3,2,3),(5,3,5),(6,4,6),(8,5,8),(9,6,9),(10,6,10),(14,9,15),(15,9,15),(15,10,15),(17,11,17),(17,11,18),(19,12,19)] (19,12,19) (25,16,25)))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region170 : Covered [(1,0,2),(2,0,3),(6,0,9)] :=
  sound (.tip [(1,0,2),(2,0,3),(2,0,4),(3,0,5),(3,0,6),(4,0,6),(5,0,10),(6,0,11),(7,0,11),(7,0,12)] (7,0,12) (9,0,16)) _ (by decide +kernel)

lemma region171 : Covered [(1,0,2),(2,0,3),(5,1,9)] :=
  rotate _ .xyz (fork _ region169 region170 region168)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region172 : Covered [(1,0,2),(2,0,3),(5,0,9)] :=
  sound (.tip [(1,0,2),(2,0,3),(2,0,4),(3,0,5),(3,0,6),(4,0,6),(5,0,9)] (5,0,9) (5,0,9)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region173 : Covered [(1,1,2),(2,2,3),(5,4,9)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(3,1,3),(5,2,5),(6,2,6),(8,3,8),(9,3,9),(10,4,10),(14,5,13),(15,5,15),(15,6,15),(17,6,16),(17,6,17),(19,7,18)] (19,7,18) (22,8,21))
      (.tip [(3,0,3),(5,0,5),(6,0,6),(8,0,8),(9,0,9),(10,0,10),(14,0,13),(17,0,16),(17,0,17),(19,0,18)] (19,0,18) (22,0,21))
      (.tip [(3,2,3),(5,3,5),(6,4,6),(8,5,8),(9,6,9),(10,6,10),(14,9,13),(15,9,15),(15,10,15),(17,11,16),(17,11,17),(19,12,18)] (19,12,18) (22,14,21)))
    (.tip [(3,0,1),(5,0,2),(6,0,2),(8,0,3),(9,0,3),(10,0,4),(13,0,5)] (13,0,5) (13,0,5))
    (.branch .yxz
      (.tip [(4,1,1),(7,2,2),(8,2,2),(11,3,3),(12,3,3),(14,4,4),(17,4,5),(20,5,5),(21,5,6),(21,6,6),(23,6,6),(24,6,7)] (24,6,7) (28,7,8))
      (.tip [(4,0,1),(7,0,2),(8,0,2),(11,0,3),(12,0,3),(14,0,4),(17,0,5),(20,0,5),(23,0,6),(24,0,7)] (24,0,7) (28,0,8))
      (.tip [(4,3,1),(7,5,2),(8,6,2),(11,8,3),(12,9,3),(14,10,4),(17,13,5),(20,15,5),(21,15,6),(21,16,6),(23,17,6),(24,18,7)] (24,18,7) (28,21,8)))) _ (by decide +kernel)

lemma region174 : Covered [(2,0,1),(3,0,2),(9,1,4)] :=
  rotate _ .yzx (fork _ region171 region172 region173)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region175 : Covered [(2,0,1),(3,0,2),(9,0,4)] :=
  sound (.branch .zxy
    (.tip [(3,1,0),(5,2,0),(6,2,0),(8,3,0),(9,3,0),(10,4,0),(13,4,0),(15,5,0)] (15,5,0) (18,6,0))
    (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(10,0,0),(13,0,0)] (13,0,0) (13,0,0))
    (.tip [(3,2,0),(5,3,0),(6,4,0),(8,5,0),(9,6,0),(10,6,0),(13,9,0),(15,9,0),(15,10,0)] (15,10,0) (18,12,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region176 : Covered [(2,2,1),(3,3,2),(9,8,4)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.tip [(3,2,3),(5,3,5),(6,4,6),(8,5,8),(9,6,9),(10,6,10),(12,8,13),(15,9,15),(15,10,15),(15,10,16),(17,11,17),(17,11,18)] (17,11,18) (20,13,21))
      (.tip [(3,0,3),(5,0,5),(6,0,6),(8,0,8),(9,0,9),(10,0,10),(12,0,13),(15,0,16),(17,0,17),(17,0,18)] (17,0,18) (20,0,21))
      (.branch .zyx
        (.tip [(4,3,3),(7,5,5),(8,6,6),(11,8,8),(12,9,9),(14,10,10),(17,13,12),(20,15,15),(21,15,15),(21,16,15),(23,17,17),(24,18,17)] (24,18,17) (28,21,20))
        (.tip [(4,0,3),(7,0,5),(8,0,6),(11,0,8),(12,0,9),(14,0,10),(17,0,12),(20,0,15),(23,0,17),(24,0,17)] (24,0,17) (28,0,20))
        (.tip [(4,1,3),(7,2,5),(8,2,6),(11,3,8),(12,3,9),(14,4,10),(17,4,12),(20,5,15),(21,5,15),(21,6,15),(23,6,17),(24,6,17)] (24,6,17) (28,7,20))))
    (.tip [(3,0,2),(5,0,3),(6,0,4),(8,0,5),(9,0,6),(10,0,6),(13,0,8)] (13,0,8) (13,0,8))
    (.tip [(3,2,2),(5,3,3),(6,4,4),(8,5,5),(9,6,6),(10,6,6),(13,9,8),(15,9,9),(15,10,10),(16,11,10),(17,11,11),(18,12,11)] (18,12,11) (21,14,13))) _ (by decide +kernel)

lemma region177 : Covered [(2,0,1),(3,0,2),(8,1,4)] :=
  rotate _ .yxz (fork _ region174 region175 region176)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region178 : Covered [(2,0,1),(3,0,2),(8,0,4)] :=
  sound (.tip [(2,0,1),(3,0,2),(4,0,2),(5,0,3),(6,0,3),(6,0,4),(8,0,4)] (8,0,4) (8,0,4)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region179 : Covered [(2,2,1),(3,3,2),(8,7,4)] :=
  sound (.branch .xzy
    (.tip [(3,2,2),(5,3,3),(6,4,4),(8,5,5),(9,6,6),(10,6,6),(12,8,7),(15,9,9),(15,10,9),(15,10,10),(17,11,10)] (17,11,10) (20,13,12))
    (.tip [(3,0,2),(5,0,3),(6,0,4),(8,0,5),(9,0,6),(10,0,6),(12,0,7),(15,0,10),(17,0,10)] (17,0,10) (20,0,12))
    (.branch .yzx
      (.tip [(3,1,3),(5,2,5),(6,2,6),(8,3,8),(9,3,9),(10,4,10),(11,4,12),(14,5,15),(15,5,15),(15,6,15),(16,6,17)] (16,6,17) (19,7,20))
      (.tip [(3,0,3),(5,0,5),(6,0,6),(8,0,8),(9,0,9),(10,0,10),(11,0,12),(14,0,15),(16,0,17)] (16,0,17) (19,0,20))
      (.tip [(3,2,3),(5,3,5),(6,4,6),(8,5,8),(9,6,9),(10,6,10),(11,7,12),(14,9,15),(15,9,15),(15,10,15),(16,10,17)] (16,10,17) (19,12,20)))) _ (by decide +kernel)

lemma region180 : Covered [(2,0,1),(3,0,2),(7,1,4)] :=
  rotate _ .yxz (fork _ region177 region178 region179)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region181 : Covered [(2,0,1),(3,0,2),(7,0,4)] :=
  sound (.tip [(2,0,1),(3,0,2),(4,0,2),(5,0,3),(6,0,3),(6,0,4),(7,0,4)] (7,0,4) (7,0,4)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region182 : Covered [(2,2,1),(3,3,2),(7,6,4)] :=
  sound (.branch .zxy
    (.branch .zyx
      (.branch .zyx
        (.tip [(5,3,3),(8,5,5),(10,6,6),(13,8,8),(15,9,9),(16,10,10),(17,11,10),(22,14,13),(24,15,15),(25,15,15),(25,16,15)] (25,16,15) (30,19,18))
        (.tip [(5,0,3),(8,0,5),(10,0,6),(13,0,8),(15,0,9),(16,0,10),(17,0,10),(22,0,13)] (22,0,13) (30,0,18))
        (.tip [(5,2,3),(8,3,5),(10,4,6),(13,5,8),(15,6,9),(16,6,10),(17,6,10),(22,8,13),(24,9,15),(25,9,15)] (25,9,15) (30,11,18)))
      (.tip [(3,0,3),(5,0,5),(6,0,6),(8,0,8),(9,0,9),(10,0,10),(10,0,11),(13,0,14),(15,0,16)] (15,0,16) (18,0,19))
      (.tip [(3,1,3),(5,2,5),(6,2,6),(8,3,8),(9,3,9),(10,4,10),(10,4,11),(13,5,14),(15,5,15),(15,6,15),(15,6,16)] (15,6,16) (18,7,19)))
    (.tip [(3,0,2),(5,0,3),(6,0,4),(8,0,5),(9,0,6),(10,0,6),(11,0,6),(14,0,8)] (14,0,8) (20,0,12))
    (.branch .zxy
      (.tip [(5,2,2),(8,3,3),(10,4,4),(13,5,5),(15,6,6),(16,6,6),(17,6,7),(22,8,9),(24,9,9),(25,9,10)] (25,9,10) (30,11,12))
      (.tip [(5,0,2),(8,0,3),(10,0,4),(13,0,5),(15,0,6),(16,0,6),(17,0,7),(22,0,9)] (22,0,9) (30,0,12))
      (.tip [(5,3,2),(8,5,3),(10,6,4),(13,8,5),(15,9,6),(16,10,6),(17,11,7),(22,14,9),(24,15,9),(25,15,10),(25,16,10)] (25,16,10) (30,19,12)))) _ (by decide +kernel)

lemma region183 : Covered [(1,0,2),(2,0,3),(4,1,6)] :=
  rotate _ .yzx (fork _ region180 region181 region182)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region184 : Covered [(1,1,2),(2,2,3),(4,3,6)] :=
  sound (.branch .zxy
    (.tip [(3,2,1),(5,3,2),(6,4,2),(8,5,3),(9,6,3),(10,6,3),(10,6,4),(13,8,4),(15,9,5)] (15,9,5) (18,11,6))
    (.tip [(3,0,1),(5,0,2),(6,0,2),(8,0,3),(9,0,3),(10,0,3),(10,0,4),(13,0,4)] (13,0,4) (18,0,6))
    (.tip [(3,1,1),(5,2,2),(6,2,2),(8,3,3),(9,3,3),(10,4,3),(10,4,4),(13,5,4),(15,5,5),(15,6,5)] (15,6,5) (18,7,6))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region185 : Covered [(1,0,2),(2,0,3),(4,0,6)] :=
  sound (.tip [(1,0,2),(2,0,3),(2,0,4),(3,0,5),(3,0,6),(5,0,8),(5,0,10),(6,0,11),(7,0,11),(7,0,12)] (7,0,12) (8,0,14)) _ (by decide +kernel)

lemma region186 : Covered [(2,0,1),(3,0,2),(6,1,3)] :=
  rotate _ .zyx (fork _ region184 region185 region183)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region187 : Covered [(2,2,1),(3,3,2),(6,5,3)] :=
  sound (.tip [(2,2,1),(3,3,2),(4,4,2),(5,5,3),(6,5,3),(6,6,3),(6,6,4),(8,7,4),(9,8,5)] (9,8,5) (11,10,6)) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region188 : Covered [(2,0,1),(3,0,2),(6,0,3)] :=
  sound (.branch .xzy
    (.tip [(3,2,0),(5,3,0),(6,4,0),(8,5,0),(10,6,0),(12,8,0),(14,9,0),(15,9,0),(15,10,0)] (15,10,0) (20,13,0))
    (.tip [(3,0,0),(5,0,0),(6,0,0),(8,0,0),(10,0,0),(12,0,0),(14,0,0)] (14,0,0) (20,0,0))
    (.tip [(3,1,0),(5,2,0),(6,2,0),(8,3,0),(10,4,0),(12,4,0),(14,5,0),(15,5,0)] (15,5,0) (20,7,0))) _ (by decide +kernel)

lemma region189 : Covered [(2,1,0),(3,2,0),(5,3,1)] :=
  rotate _ .xzy (fork _ region187 region188 region186)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region190 : Covered [(2,0,0),(3,0,0),(5,0,1)] :=
  sound (.branch .zxy
    (.branch .yxz
      (.branch .yxz
        (.branch .yxz
          (.branch .xyz
            (.tip [(2,2,0),(3,3,0),(4,4,0),(5,5,0),(9,9,0),(10,9,0),(10,10,0),(11,11,0)] (11,11,0) (13,13,0))
            (.tip [(2,0,0),(3,0,0),(4,0,0),(5,0,0),(9,0,0),(11,0,0),(12,0,0)] (12,0,0) (14,0,0))
            (.branch .xyz
              (.tip [(2,2,0),(3,3,0),(4,4,0),(5,5,0),(9,9,0),(10,10,0),(11,10,0),(11,11,0)] (11,11,0) (13,13,0))
              (.tip [(2,0,0),(3,0,0),(4,0,0),(5,0,0),(9,0,0),(10,0,0),(15,0,0),(17,0,0)] (17,0,0) (19,0,0))
              (.tip [(2,0,0),(3,0,0),(4,0,0),(5,0,0),(9,0,0),(10,0,0),(11,0,0)] (11,0,0) (13,0,0))))
          (.tip [(2,0,0),(3,0,0),(4,0,0),(5,0,0),(10,0,0),(12,0,0),(13,0,0)] (13,0,0) (15,0,0))
          (.tip [(2,2,0),(3,3,0),(4,4,0),(5,5,0),(9,8,0),(9,9,0),(10,10,0),(11,10,0),(11,11,0)] (11,11,0) (13,13,0)))
        (.tip [(2,0,0),(3,0,0),(4,0,0),(5,0,0),(8,0,0)] (8,0,0) (8,0,0))
        (.tip [(2,2,0),(3,3,0),(4,4,0),(5,5,0),(8,7,0),(9,9,0),(10,9,0),(10,10,0),(11,10,0)] (11,10,0) (13,12,0)))
      (.tip [(2,0,0),(3,0,0),(4,0,0),(5,0,0),(7,0,0)] (7,0,0) (7,0,0))
      (.tip [(2,2,0),(3,3,0),(4,4,0),(5,5,0),(7,6,0),(9,8,0),(9,9,0),(10,9,0)] (10,9,0) (12,11,0)))
    (.tip [(2,0,0),(3,0,0),(4,0,0),(5,0,0),(6,0,0)] (6,0,0) (6,0,0))
    (.tip [(2,2,0),(3,3,0),(4,4,0),(5,5,0),(6,5,0),(8,7,0),(9,8,0)] (9,8,0) (11,10,0))) _ (by decide +kernel)

lemma region191 : Covered [(1,0,1),(2,0,1),(3,1,2)] :=
  rotate _ .zxy (fork _ region161 region190 region189)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region192 : Covered [(1,1,1),(2,2,1),(3,2,2)] :=
  sound (.branch .zyx
    (.branch .zyx
      (.tip [(2,1,2),(3,2,3),(4,2,4),(5,3,4),(5,3,5),(6,3,6),(6,4,6),(7,4,6),(8,5,7)] (8,5,7) (10,6,9))
      (.tip [(2,0,2),(3,0,3),(4,0,4),(5,0,4),(5,0,5),(7,0,6),(8,0,7)] (8,0,7) (10,0,9))
      (.tip [(2,1,2),(3,1,3),(4,2,4),(5,2,4),(5,2,5),(6,2,6),(6,3,6),(7,3,6),(8,3,7)] (8,3,7) (10,4,9)))
    (.branch .zxy
      (.branch .yxz
        (.tip [(4,1,0),(7,2,0),(8,2,0),(10,3,0),(11,3,0),(12,3,0),(17,5,0),(20,5,0),(20,6,0),(23,6,0),(25,7,0),(28,7,0),(30,9,0),(31,9,0)] (31,9,0) (42,12,0))
        (.tip [(4,0,0),(7,0,0),(8,0,0),(10,0,0),(11,0,0),(12,0,0),(17,0,0),(23,0,0),(25,0,0),(28,0,0)] (28,0,0) (35,0,0))
        (.tip [(4,3,0),(7,5,0),(8,6,0),(10,7,0),(11,8,0),(12,9,0),(17,12,0),(20,14,0),(20,15,0),(23,17,0),(25,18,0),(28,21,0),(30,21,0),(31,22,0)] (31,22,0) (42,30,0)))
      (.tip [(3,0,0),(5,0,0),(6,0,0),(7,0,0),(8,0,0),(9,0,0)] (9,0,0) (12,0,0))
      (.branch .yxz
        (.tip [(5,2,0),(8,3,0),(10,4,0),(11,4,0),(13,5,0),(15,6,0),(19,7,0),(22,8,0),(25,10,0),(28,11,0),(29,11,0),(33,12,0),(35,13,0)] (35,13,0) (48,18,0))
        (.tip [(5,0,0),(8,0,0),(10,0,0),(11,0,0),(13,0,0),(15,0,0),(19,0,0),(22,0,0)] (22,0,0) (30,0,0))
        (.tip [(5,3,0),(8,5,0),(10,6,0),(11,7,0),(13,8,0),(15,9,0),(19,12,0),(22,14,0),(25,15,0),(28,17,0),(29,18,0),(33,21,0),(35,21,0),(35,22,0)] (35,22,0) (48,30,0))))
    (.tip [(2,1,1),(3,2,2),(4,2,2),(4,2,3),(5,3,3),(6,3,3),(6,3,4),(6,4,4),(7,4,5)] (7,4,5) (9,5,6))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region193 : Covered [(1,0,1),(2,0,1),(3,0,2)] :=
  sound (.branch .zxy
    (.tip [(2,1,0),(3,1,0),(4,2,0),(6,2,0),(6,3,0),(7,3,0),(8,3,0)] (8,3,0) (10,4,0))
    (.tip [(2,0,0),(3,0,0),(4,0,0),(7,0,0),(8,0,0),(9,0,0)] (9,0,0) (11,0,0))
    (.tip [(2,1,0),(3,2,0),(4,2,0),(6,3,0),(6,4,0),(7,4,0),(8,5,0)] (8,5,0) (10,6,0))) _ (by decide +kernel)

lemma region194 : Covered [(1,0,1),(1,0,2),(2,1,2)] :=
  rotate _ .zyx (fork _ region192 region193 region191)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region195 : Covered [(1,0,1),(1,0,2),(2,0,2)] :=
  sound (.branch .xzy
    (.tip [(2,1,0),(3,1,0),(5,2,0),(6,2,0),(7,3,0),(9,3,0),(9,4,0),(11,5,0)] (11,5,0) (14,6,0))
    (.tip [(2,0,0),(3,0,0),(5,0,0),(6,0,0),(7,0,0),(11,0,0),(16,0,0),(17,0,0)] (17,0,0) (22,0,0))
    (.tip [(2,1,0),(3,2,0),(5,3,0),(6,4,0),(7,4,0),(9,5,0),(9,6,0),(11,6,0)] (11,6,0) (14,8,0))) _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region196 : Covered [(1,1,1),(1,1,2),(2,1,2)] :=
  sound (.branch .xzy
    (.branch .xzy
      (.tip [(3,2,1),(4,3,1),(5,4,2),(6,4,2),(7,5,2),(8,6,2),(8,6,3),(9,6,3),(9,7,3)] (9,7,3) (12,9,4))
      (.tip [(3,0,1),(4,0,1),(5,0,2),(6,0,2),(7,0,2),(8,0,2),(8,0,3)] (8,0,3) (12,0,4))
      (.tip [(3,1,1),(4,1,1),(5,1,2),(6,2,2),(7,2,2),(8,2,2),(8,2,3),(9,2,3)] (9,2,3) (12,3,4)))
    (.branch .xzy
      (.branch .xyz
        (.tip [(5,3,0),(7,4,0),(9,5,0),(10,6,0),(12,7,0),(15,9,0),(16,9,0),(18,10,0),(25,15,0),(26,15,0),(27,15,0),(27,16,0),(30,17,0)] (30,17,0) (42,24,0))
        (.tip [(5,0,0),(7,0,0),(9,0,0),(10,0,0),(12,0,0),(15,0,0),(16,0,0),(18,0,0)] (18,0,0) (25,0,0))
        (.tip [(5,2,0),(7,3,0),(9,4,0),(10,4,0),(12,5,0),(15,6,0),(16,7,0),(18,8,0),(25,10,0),(26,11,0),(27,11,0),(27,12,0),(30,13,0)] (30,13,0) (42,18,0)))
      (.tip [(3,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0)] (7,0,0) (10,0,0))
      (.branch .xyz
        (.tip [(4,3,0),(5,4,0),(6,5,0),(8,6,0),(9,7,0),(11,9,0),(12,9,0),(12,10,0),(18,15,0),(19,15,0),(20,15,0),(21,16,0),(21,17,0)] (21,17,0) (30,24,0))
        (.tip [(4,0,0),(5,0,0),(6,0,0),(8,0,0),(9,0,0),(11,0,0),(18,0,0),(19,0,0),(20,0,0)] (20,0,0) (24,0,0))
        (.branch .xyz
          (.tip [(5,4,0),(6,5,0),(7,6,0),(10,8,0),(11,9,0),(13,11,0),(14,12,0),(15,12,0),(21,18,0),(23,19,0),(25,20,0),(25,21,0)] (25,21,0) (36,30,0))
          (.tip [(5,0,0),(6,0,0),(7,0,0),(10,0,0),(11,0,0),(13,0,0),(14,0,0)] (14,0,0) (20,0,0))
          (.tip [(5,1,0),(6,1,0),(7,1,0),(10,2,0),(11,2,0),(13,2,0),(14,2,0),(15,3,0),(21,3,0),(23,4,0),(25,4,0)] (25,4,0) (36,6,0)))))
    (.branch .yzx
      (.tip [(2,1,2),(3,2,3),(3,2,4),(4,2,4),(5,3,5),(5,3,6),(6,3,6),(6,4,6),(6,4,7)] (6,4,7) (8,5,9))
      (.tip [(2,0,2),(3,0,3),(3,0,4),(4,0,4),(5,0,5),(5,0,6),(6,0,7)] (6,0,7) (8,0,9))
      (.branch .zyx
        (.tip [(3,2,2),(4,3,3),(5,4,3),(6,4,4),(7,5,5),(8,6,5),(8,6,6),(9,6,6),(9,7,6)] (9,7,6) (12,9,8))
        (.tip [(3,0,2),(4,0,3),(5,0,3),(6,0,4),(7,0,5),(8,0,5)] (8,0,5) (12,0,8))
        (.tip [(3,1,2),(4,1,3),(5,1,3),(6,2,4),(7,2,5),(8,2,5),(8,2,6),(9,2,6)] (9,2,6) (12,3,8))))) _ (by decide +kernel)

lemma region197 : Covered [(1,1,0),(2,1,0),(2,1,1)] :=
  rotate _ .zyx (fork _ region194 region195 region196)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma region198 : Covered [(1,0,0),(2,0,0),(2,0,1)] :=
  sound (.branch .zxy
    (.branch .xyz
      (.tip [(1,1,0),(4,3,0),(5,4,0),(6,5,0),(7,6,0),(8,6,0),(8,7,0)] (8,7,0) (12,10,0))
      (.tip [(1,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),(9,0,0)] (9,0,0) (10,0,0))
      (.tip [(1,0,0),(4,1,0),(5,1,0),(6,1,0),(7,1,0),(8,1,0)] (8,1,0) (12,2,0)))
    (.tip [(1,0,0),(3,0,0),(4,0,0),(5,0,0),(7,0,0)] (7,0,0) (8,0,0))
    (.tip [(1,1,0),(3,2,0),(4,3,0),(5,4,0),(6,4,0),(6,5,0),(7,6,0)] (7,6,0) (10,8,0))) _ (by decide +kernel)

lemma region199 : Covered [(1,0,0),(1,1,0),(1,1,1)] :=
  rotate _ .yxz (fork _ region142 region198 region197)
end Three

namespace Three
theorem ordered {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : b < c) :
    Stops {a,b,c} := by
  let p : V := (a,b-a,c-b)
  have he : [(1,0,0),(1,1,0),(1,1,1)].map (dot p) = [a,b,c] := by
    simp [p,dot]
    omega
  have hh := region199 p (show pos p from ⟨ha,show 0<b-a by omega,show 0<c-b by omega⟩)
  rw [he] at hh
  have hd : [a,b,c].Nodup := by simp; omega
  simpa only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq] using hh hd

theorem triple (e : Finset ℕ) (h : e.card = 3) (hp : ∀ a ∈ e, 0 < a) : Stops e := by
  obtain ⟨a,b,c,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp h
  have ha := hp a (by simp)
  have hb := hp b (by simp)
  have hc := hp c (by simp)
  have aux (i j k : ℕ) (hi : 0 < i) (hij : i < j) (hjk : j < k)
      (he : ({a,b,c} : Finset ℕ) = {i,j,k}) : Stops {a,b,c} :=
    he.symm ▸ ordered hi hij hjk
  rcases lt_or_gt_of_ne h₁ with hab|hab
  · rcases lt_or_gt_of_ne h₃ with hbc|hbc
    · exact ordered ha hab hbc
    rcases lt_or_gt_of_ne h₂ with hac|hac
    · exact aux a c b ha hac hbc (by ext; simp; tauto)
    · exact aux c a b hc hac hab (by ext; simp; tauto)
  · rcases lt_or_gt_of_ne h₂ with hac|hac
    · exact aux b a c hb hab hac (by ext; simp; tauto)
    rcases lt_or_gt_of_ne h₃ with hbc|hbc
    · exact aux b c a hb hbc hac (by ext; simp; tauto)
    · exact aux c b a hc hbc hab (by ext; simp; tauto)

/-- Padding uses only labels beyond the specified range. -/
lemma pad (N : ℕ) (s : Finset ℕ) (h : s.card ≤ 3) (hp : ∀ x ∈ s, 0<x) :
    ∃ e : Finset ℕ, Stops e ∧ ∀ x : ℕ, x ≤ N → (x ∈ e ↔ x ∈ s) := by
  let u := Icc (N+1) (N+3)
  have su : s ⊆ s ∪ u := subset_union_left
  have bd : 3 ≤ (s∪u).card :=
    le_trans (show 3 ≤ u.card by simp [u,Nat.card_Icc]) (card_le_card subset_union_right)
  obtain ⟨e,hse,heu,he⟩ := exists_subsuperset_card_eq su h bd
  refine ⟨e,triple e he ?_,?_⟩
  · intro x hx
    rcases mem_union.mp (heu hx) with hs|hu
    · exact hp x hs
    · have := mem_Icc.mp hu; omega
  · intro x hx
    refine ⟨fun h => ?_,fun h => hse h⟩
    rcases mem_union.mp (heu h) with hs|hu
    · exact hs
    · have := mem_Icc.mp hu; omega
end Three

namespace Three
lemma same_bits {B : Set ℕ} {E : Finset ℕ} {N t : ℕ} {s : Finset ℕ}
    (h0 : 0 ∈ B) (cap : ∀ n : ℕ, r B n ≤ 2)
    (hE : ∀ n : ℕ, 0 < n → n ≤ N → (n ∈ E ↔ r B n = 1))
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ t)
    (bits : ∀ j : ℕ, 0 < j → j ≤ t → (j ∈ s ↔
      (choices s j).card % 2 = if j ∈ E then 0 else 1)) :
    ∀ j : ℕ, j ≤ N → j ≤ t → (j ∈ s ↔ 0 < j ∧ j ∈ B) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hN hu
    by_cases hz : 0 < j
    · have hh : (Icc 1 (j / 2)).filter (fun a => a ∈ B ∧ j-a ∈ B) = choices s j := by
        ext a
        simp only [choices,mem_filter,mem_Icc]
        by_cases ha : 1 ≤ a ∧ a ≤ j/2
        · rw [ih a (by omega) (by omega) (by omega),ih (j-a) (by omega) (by omega) (by omega)]
          simp only [ha.1,ha.2,show 0<a by omega,show 0<j-a by omega,true_and]
        · tauto
      have hc := rep B h0 j
      rw [hh] at hc
      have hb := cap j
      have hr := hE j hz hN
      rw [bits j hz hu,and_iff_right hz]
      by_cases he : j ∈ E
      · rw [if_pos he]
        have hr' := hr.mp he
        by_cases ha : j ∈ B <;> simp only [ha, if_true, if_false, iff_true, iff_false] at hc ⊢ <;> omega
      · rw [if_neg he]
        have hr' := mt hr.mpr he
        by_cases ha : j ∈ B <;> simp only [ha, if_true, if_false, iff_true, iff_false] at hc ⊢ <;> omega
    · exact iff_of_false (fun h => hz (hs j h).1) (fun h => hz h.1)

theorem at_most_thirteen {A : Set ℕ} (h0 : 0 ∈ A) (cap : ∀ n : ℕ, r A n ≤ 2)
    (N : ℕ) (few : ((Icc 1 N).filter (fun i => r A i=1)).card ≤ 3) :
    ((Icc 1 N).filter (fun i => i ∈ A)).card ≤ 13 := by
  obtain ⟨E,⟨t,s,hs,hb,finish,bd⟩,agree⟩ :=
    pad N _ few fun x hx => (mem_Icc.mp (mem_filter.mp hx).1).1
  have lab (i : ℕ) (hi : 0 < i) (hN : i ≤ N) : i ∈ E ↔ r A i=1 := by
    rw [agree i hN,mem_filter,mem_Icc]
    exact and_iff_right ⟨hi,hN⟩
  have same := same_bits h0 cap lab hs hb
  apply le_trans _ bd
  apply card_le_card
  intro x hx
  obtain ⟨hx,hA⟩ := mem_filter.mp hx
  obtain ⟨xl,xh⟩ := mem_Icc.mp hx
  by_cases h : N < t
  · exact mem_filter.mpr ⟨(same x xh (by omega)).mpr ⟨xl,hA⟩,by omega⟩
  have sub (a : ℕ) (ha : a ∈ s) : a ∈ A :=
    ((same a ((hs a ha).2.trans (by omega)) (hs a ha).2).mp ha).2
  rcases finish with ⟨n,_,hn⟩|⟨hle,small⟩
  · exact False.elim ((not_lt_of_ge ((run_lower h0 sub n).trans (cap n))) hn)
  have last (i : ℕ) (hiN : i ≤ N) (hi : i ∈ A) : 2*i ≤ t := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hu : i ≤ t
      · by_cases hz : 0 < i
        · exact small i ((same i hiN hu).mpr ⟨hz,hi⟩)
        · omega
      have hne : r A i ≠ 1 := fun hh => hu (hle i ((lab i (by omega) hiN).mpr hh))
      obtain ⟨a,b,ha,hb,hla,hlb,hadd⟩ := split_mem h0 hi hne
      have := ih a hla (by omega) ha
      have := ih b hlb (by omega) hb
      omega
  have := last x xh hA
  exact mem_filter.mpr ⟨(same x xh (by omega)).mpr ⟨xl,hA⟩,by omega⟩

/-- At the fifteenth mark including zero, at least four strictly positive
targets up to that mark have exactly one representation. -/
theorem fifteenth {A : Set ℕ} (h0 : 0 ∈ A) (cap : ∀ n : ℕ, r A n ≤ 2)
    (N : ℕ) (many : 14 ≤ ((Icc 1 N).filter (fun i => i ∈ A)).card) :
    4 ≤ ((Icc 1 N).filter (fun i => r A i=1)).card := by
  by_contra! h
  have := at_most_thirteen h0 cap N (by omega)
  omega
end Three

end
end PrefixFifteen

theorem OMA.solution : OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1.H1 :=
  fun _ h0 cap => PrefixFifteen.Three.fifteenth h0 cap
