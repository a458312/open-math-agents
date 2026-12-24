import OMAReductions.R_oeis_a261725_R2_H2_R1

-- Credit: @a458312

namespace Decimal
open OMA.S_oeis_a261725 Finset
noncomputable section
open scoped Classical

/-!
A finite certificate for all offsets from zero through 108 in A261725.
The list records pairs of a starting vertex and a number of steps.
Candidate trails are generated in Lean. Each step is then independently
checked against every possible competing decimal digit move. Two bit
sets record the visited vertices and the list of starts. The proof
checks both the coverage and closure under child visits.
-/

/-- Parent relation: x is the least neighbor of y and is lower than y. -/
def Child (x y : ℕ) : Prop :=
  x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z

def Hit (f : ℕ → ℕ) (L m : ℕ) : Prop := ∃ i ≤ L, f i = m

/-- A finite prefix. It need not get stuck at its last step. -/
structure Trail (B : ℕ) (f : ℕ → ℕ) (L : ℕ) : Prop where
  inside : ∀ i ≤ L, f i < B
  unique : ∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j
  edge : ∀ i < L, Adj (f i) (f (i+1))
  rule : ∀ i < L, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y

/-- A single list of starts may certify a whole interval. -/
def Band (B N : ℕ) (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ ∀ x ∈ A, ∃ f b, Trail B f b ∧ f 0 = x ∧
    (∀ m < N, Hit f b m) ∧ ∀ i < b, Child x (f i) → f i ∈ A

namespace Check

/-- All arithmetic in the certificate checker is over naturals. -/
def edgeAt (x z k : ℕ) : Bool :=
  let p := 10^k
  (z == x+p && x/p%10 != 9) || (x == z+p && z/p%10 != 9)

lemma edgeAt_iff (x z k : ℕ) :
    edgeAt x z k = true ↔
      (z = x+10^k ∧ x / 10^k % 10 ≠ 9) ∨ (x = z+10^k ∧ z / 10^k % 10 ≠ 9) := by
  simp [edgeAt]

def safe (s x y k z : ℕ) : Bool :=
  decide (y ≤ z) || s.testBit z || !edgeAt x z k

def valid (d s x y : ℕ) : Bool :=
  decide (y < 10^d) && !s.testBit y &&
    (List.range d).any (edgeAt x y) &&
    (List.range d).all fun k =>
      safe s x y k (x-10^k) && safe s x y k (x+10^k)

lemma safe_le {s x y k z : ℕ} (h : safe s x y k z = true)
    (hu : s.testBit z = false) (he : edgeAt x z k = true) : y ≤ z := by
  simpa [safe,hu,he] using h

theorem valid_spec {d s x y : ℕ} (hx : x < 10^d) (hv : valid d s x y = true) :
    y < 10^d ∧ s.testBit y = false ∧ Adj x y ∧
      ∀ z, Adj x z → s.testBit z = false → y ≤ z := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_true,
    List.all_eq_true,List.mem_range] at hv
  obtain ⟨⟨⟨hy,hu⟩,k,_,he⟩,hl⟩ := hv
  refine ⟨hy,hu,⟨k,(edgeAt_iff ..).mp he⟩,?_⟩
  intro z hz hfree
  by_cases h : y ≤ z
  · exact h
  obtain ⟨j,hj⟩ := hz
  have hlt : j < d := by
    by_contra! hle
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hle
    rcases hj with ⟨e,_⟩|⟨e,_⟩ <;> omega
  have ok := (edgeAt_iff ..).mpr hj
  have hs : safe s x y j z = true := by
    rcases hj with ⟨e,_⟩|⟨e,_⟩
    · rw [e]
      exact (hl j hlt).2
    rw [show z = x - 10^j by omega]
    exact (hl j hlt).1
  exact safe_le hs hfree ok

/-- The immediate child test uses the leading power. -/
def tracked (A x y : ℕ) : Bool :=
  (x != y-10^(Nat.log 10 y)) || A.testBit y

lemma parent_eq {x y : ℕ} (hc : Child x y) : x = y - 10^(Nat.log 10 y) := by
  have hl := Nat.pow_log_le_self 10 (show y ≠ 0 from (Nat.zero_lt_of_lt hc.1).ne')
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 10) y
  let p := 10^(Nat.log 10 y)
  have he : Adj y (y-p) := by
    refine ⟨Nat.log 10 y,Or.inr ⟨(Nat.sub_add_cancel hl).symm,?_⟩⟩
    have h : (y-p) / p < 9 := by
      apply (Nat.div_lt_iff_lt_mul (by unfold p; positivity)).mpr
      rw [pow_succ] at hu
      unfold p
      omega
    change (y-p) / p % 10 ≠ 9
    rw [Nat.mod_eq_of_lt (h.trans (by decide : 9 < 10))]
    exact h.ne
  have hx := hc.2.2 _ he
  rcases hc.2.1 with ⟨j,⟨e,_⟩|⟨e,_⟩⟩
  · exact (hc.1.not_ge (e.symm ▸ Nat.le_add_right y (10^j) : y ≤ x)).elim
  have hj : j ≤ Nat.log 10 y := Nat.le_log_of_pow_le (by decide) (by omega)
  have := Nat.pow_le_pow_right (by decide : 0 < 10) hj
  unfold p at hx
  omega

lemma tracked_ok {A x y : ℕ} (h : tracked A x y = true) (hc : Child x y) :
    A.testBit y = true := by
  simpa [tracked,parent_eq hc] using h

end Check

namespace Check

/-- A trace can be checked left to right with two finite bit sets,
one for previously visited vertices, one for listed starts. -/
def run (d N A x : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,s,[] => (s &&& (2^N-1)) == 2^N-1
  | z,s,y::ys => tracked A x z && valid d s z y &&
      run d N A x y (s ||| 2^y) ys

def row (d N A x : ℕ) (ys : List ℕ) : Bool :=
  decide (x < 10^d) && run d N A x x (2^x) ys

/-- Invariant after checking one initial segment. -/
def State (d A x z s : ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (b : ℕ), Trail (10^d) f b ∧ f 0 = x ∧ f b = z ∧
    (∀ m, s.testBit m = true ↔ Hit f b m) ∧
    ∀ i < b, Child x (f i) → A.testBit (f i) = true

lemma initial {d x : ℕ} (A : ℕ) (hx : x < 10^d) : State d A x x (2^x) := by
  refine ⟨fun _ => x,0,⟨fun _ _ => hx,?_,?_,?_⟩,rfl,rfl,?_,?_⟩
  · intro i hi j hj _
    omega
  · intro i hi
    omega
  · intro i hi
    omega
  · intro m
    simp [Hit,Nat.testBit_two_pow]
  intro i hi
  omega

lemma extend {d A x z s y : ℕ} (hs : State d A x z s)
    (ht : tracked A x z = true) (hv : valid d s z y = true) :
    State d A x y (s ||| 2^y) := by
  obtain ⟨f,b,hf,hx,rfl,hseen,ha⟩ := hs
  obtain ⟨hy,hu,he,hmin⟩ := valid_spec (hf.inside b le_rfl) hv
  have fresh : ∀ i ≤ b, f i ≠ y := by
    intro i hi eq
    have := (hseen y).mpr ⟨i,hi,eq⟩
    simp [hu] at this
  let g := fun i => if i ≤ b then f i else y
  have old : ∀ i ≤ b, g i = f i := fun i h => if_pos h
  have en : g (b+1) = y := if_neg (by omega)
  refine ⟨g,b+1,⟨?_,?_,?_,?_⟩,(old 0 (by omega)).trans hx,en,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ b
    · rw [old i h]
      exact hf.inside i h
    rwa [show i = b+1 by omega,en]
  · intro i hi j hj eq
    by_cases h : i ≤ b
    · rw [old i h] at eq
      by_cases k : j ≤ b
      · exact hf.unique i h j k (eq.trans (old j k))
      rw [show j = b+1 by omega,en] at eq
      exact (fresh i h eq).elim
    by_cases k : j ≤ b
    · rw [show i = b+1 by omega,en,old j k] at eq
      exact (fresh j k eq.symm).elim
    omega
  · intro i hi
    rw [old i (by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · rw [old (i+1) l]
      exact hf.edge i l
    rwa [en]
  · intro i hi m had hm
    rw [old i (by omega)] at had
    have h : ∀ j ≤ i, f j ≠ m := by
      intro j hj
      rw [← old j (by omega)]
      exact hm j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · rw [old (i+1) l]
      exact hf.rule i l m had h
    rw [en]
    apply hmin m had
    rw [← Bool.not_eq_true,hseen]
    rintro ⟨j,hj,e⟩
    exact h j hj e
  · intro m
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,hseen,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi,eq⟩|eq)
      · exact ⟨i,by omega,(old i hi).trans eq⟩
      exact ⟨b+1,le_rfl,en.trans eq⟩
    rintro ⟨i,hi,eq⟩
    rcases lt_or_eq_of_le hi with l|rfl
    · exact Or.inl ⟨i,by omega,(old i (by omega)).symm.trans eq⟩
    exact Or.inr (en.symm.trans eq)
  intro i hi
  rw [old i (by omega)]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
  · exact ha i l
  exact tracked_ok ht

end Check

namespace Check

def Witness (d N A x : ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (b : ℕ), Trail (10^d) f b ∧ f 0 = x ∧
    (∀ m < N, Hit f b m) ∧ ∀ i < b, Child x (f i) → A.testBit (f i) = true

theorem sound {d N A x z s : ℕ} {ys : List ℕ}
    (hs : State d A x z s) (hr : run d N A x z s ys = true) :
    Witness d N A x := by
  induction ys generalizing z s with
  | nil =>
    obtain ⟨f,b,hf,hx,_,hseen,ht⟩ := hs
    refine ⟨f,b,hf,hx,?_,ht⟩
    intro m hm
    rw [← hseen]
    simp only [run,beq_iff_eq] at hr
    have := congrArg (fun v : ℕ => v.testBit m) hr
    simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hm] using this
  | cons y ys ih =>
    simp only [run,Bool.and_eq_true] at hr
    exact ih (extend hs hr.1.1 hr.1.2) hr.2

theorem checked {d N A x : ℕ} {ys : List ℕ} (h : row d N A x ys = true) :
    Witness d N A x := by
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at h
  exact sound (initial A h.1) h.2

def mask : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| mask xs

lemma mem_mask (xs : List ℕ) (y : ℕ) :
    (mask xs).testBit y = true ↔ y ∈ xs := by
  induction xs with
  | nil => simp [mask,Nat.testBit_eq_decide_div_mod_eq]
  | cons x xs ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=x)]

/-- Check each start independently. The mask check closes the list. -/
theorem collect {d N A : ℕ} {xs : List ℕ} (hz : 0 ∈ xs)
    (he : mask xs = A) (hs : ∀ x ∈ xs, Witness d N A x) :
    Band (10^d) N xs.toFinset := by
  refine ⟨List.mem_toFinset.mpr hz,?_⟩
  intro x hx
  obtain ⟨f,b,hf,hx',ht,hc⟩ := hs x (List.mem_toFinset.mp hx)
  refine ⟨f,b,hf,hx',ht,?_⟩
  intro i hi hy
  rw [List.mem_toFinset,← mem_mask,he]
  exact hc i hi hy

def rows (d N A : ℕ) (L : List (ℕ × List ℕ)) : Bool :=
  L.all fun p => row d N A p.1 p.2

theorem collect_rows {d N A : ℕ} {L : List (ℕ × List ℕ)}
    (hz : 0 ∈ L.map Prod.fst) (he : mask (L.map Prod.fst) = A)
    (hs : rows d N A L = true) : Band (10^d) N (L.map Prod.fst).toFinset := by
  refine collect hz he ?_
  intro x hx
  obtain ⟨⟨a,l⟩,hp,rfl⟩ := List.mem_map.mp hx
  exact checked (List.all_eq_true.mp hs (a,l) hp)

end Check

namespace Check

/-- This producer is untrusted. Only the checker is used by the proof. -/
def propose3 (x s : ℕ) : ℕ :=
  if x ≥ 100 && !s.testBit (x-100) then x-100
  else if x/10%10 != 0 && !s.testBit (x-10) then x-10
  else if x%10 != 0 && !s.testBit (x-1) then x-1
  else if x%10 != 9 && !s.testBit (x+1) then x+1
  else if x/10%10 != 9 && !s.testBit (x+10) then x+10
  else x+100

def trial : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | n+1,x,s =>
    let y := propose3 x s
    y :: trial n y (s ||| 2^y)

def expand (L : List (ℕ × ℕ)) : List (ℕ × List ℕ) :=
  L.map fun p => (p.1,trial p.2 p.1 (2^p.1))

end Check

open Check
def starts : List (ℕ × ℕ) :=
  [(0,117),(1,118),(2,180),(3,118),(4,160),(5,118),(6,140),(7,118),(8,120),(9,118),(10,118),(11,117),(12,118),(13,117),(14,118),(15,180),(16,118),(17,160),(18,139),(19,140),(20,117),(21,118),(22,117),(23,118),(24,180),(25,118),(26,160),(27,118),(28,140),(29,118),(30,474),(31,117),(32,474),(33,117),(34,118),(35,117),(36,118),(37,180),(38,159),(39,160),(40,117),(41,474),(42,117),(43,118),(44,117),(45,118),(46,180),(47,118),(48,160),(49,118),(50,322),(51,117),(52,322),(53,393),(54,474),(55,117),(56,118),(57,117),(58,179),(59,180),(60,117),(61,322),(62,393),(63,474),(64,117),(65,118),(66,117),(67,118),(68,180),(69,118),(70,210),(71,117),(72,210),(73,261),(74,322),(75,393),(76,474),(77,117),(78,199),(79,117),(80,117),(81,210),(82,261),(83,322),(84,393),(85,474),(86,117),(87,118),(88,109),(89,118),(90,138),(91,169),(92,210),(93,261),(94,322),(95,393),(96,474),(97,393),(98,475),(99,117),(100,118),(101,121),(102,243),(103,121),(104,211),(105,121),(106,173),(107,121),(108,211),(109,119),(115,233),(117,195),(118,178),(119,139),(120,124),(124,249),(126,211),(128,249),(129,119),(130,143),(132,261),(137,233),(138,218),(139,157),(140,128),(141,161),(146,249),(148,160),(149,119),(150,149),(152,223),(153,242),(154,261),(158,258),(159,175),(160,132),(161,163),(162,188),(163,291),(168,180),(169,119),(170,147),(172,185),(173,204),(174,223),(175,242),(176,261),(178,298),(179,118),(180,136),(181,157),(182,168),(183,199),(184,240),(185,291),(189,119),(190,137),(191,166),(192,185),(193,216),(194,257),(195,308),(196,369),(202,322),(204,274),(206,214),(208,254),(215,298),(217,238),(218,179),(224,334),(226,274),(228,310),(232,308),(237,298),(238,219),(246,334),(252,254),(253,281),(254,308),(258,259),(263,260),(272,218),(273,245),(274,272),(275,299),(276,326),(278,299),(291,169),(292,210),(293,261),(294,322),(295,393),(296,474),(302,322),(304,274),(306,371),(308,277),(315,299),(317,239),(324,334),(326,274),(328,357),(332,293),(337,299),(346,334),(352,243),(353,268),(354,293),(363,275),(372,225),(373,254),(374,283),(375,312),(376,341),(406,370),(408,294),(428,376)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem baseCase : Band (10^3) 109 ((expand starts).map Prod.fst).toFinset := by
  apply collect_rows (A:=693168249850165000932747928476690920278751981741214165079409583446207992546162046049305960119828244978052572574487160690944507903)
  · decide +kernel
  · decide +kernel
  · decide +kernel

end
end Decimal

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R1.H2 := by
  have h := Decimal.baseCase
  refine ⟨_,h.1,?_⟩
  intro x hx
  obtain ⟨f,b,hf,hx',ht,hc⟩ := h.2 x hx
  exact ⟨f,b,⟨hf.inside,hf.unique,hf.edge,hf.rule⟩,hx',ht,hc⟩
