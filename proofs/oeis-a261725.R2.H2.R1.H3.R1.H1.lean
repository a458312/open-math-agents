import OMAReductions.R_oeis_a261725_R2_H2_R1_H3_R1

-- Credit: @a458312

namespace Decimal
open OMA.S_oeis_a261725 Finset
noncomputable section
open scoped Classical

/-!
Packing an extra common value into a certificate.
First transport every previously requested value to every larger
scan using the subtree argument. Every starting point in the new
box has a longest greedy prefix. This prefix must be a completed scan
and therefore contains the extra value as well. Use all these starts
to make the enlarged certificate.
-/

section
lemma dec (x : ℕ) (hx : 0 < x) :
    ∃ y < x, Adj x y ∧ (∀ z, Adj x z → y ≤ z) ∧
      ∀ d : ℕ, 10^d ≤ x → y % 10^d = x % 10^d := by
  let j := Nat.log 10 x
  have hl : 10^j ≤ x := Nat.pow_log_le_self _ hx.ne'
  have hu : x < 10^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hp : 0 < (10:ℕ)^j := by positivity
  refine ⟨x-10^j,by omega,⟨j,Or.inr ⟨(Nat.sub_add_cancel hl).symm,?_⟩⟩,?_,?_⟩
  · have hb : (x-10^j)/10^j < 9 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [pow_succ] at hu
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  intro z hz
  rcases hz with ⟨i,⟨e,_⟩|⟨e,_⟩⟩
  · exact (Nat.sub_le ..).trans (e.symm ▸ Nat.le_add_right x (10^i) : x ≤ z)
  have he : i ≤ j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show j+1 ≤ i by omega)
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 10) he
  omega
  intro d hd
  have dj : d ≤ j := Nat.le_log_of_pow_le (by decide) hd
  nth_rw 2 [← Nat.sub_add_cancel hl]
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 10 dj),Nat.add_zero,Nat.mod_mod]

/-- A finite greedy scan. The starting vertex is unrestricted. A scan
ends at a vertex with no unused neighbor in this box. -/
structure Scan (B : ℕ) (u : ℕ → ℕ) (L : ℕ) : Prop where
  inside : ∀ i ≤ L, u i < B
  unique : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j
  edge : ∀ i < L, Adj (u i) (u (i+1))
  rule : ∀ i ≤ L, ∀ y < B, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
    i < L ∧ u (i+1) ≤ y

/-- A common vertex of all possible scans of this box. -/
def Common (B y : ℕ) := ∀ u L, Scan B u L → ∃ j ≤ L, u j = y

/-- Parent relation: x is the least neighbor of y and is lower than y. -/
def Child (x y : ℕ) : Prop :=
  x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z

abbrev Chain := Relation.ReflTransGen Child

variable {B C L M : ℕ} {f g : ℕ → ℕ}

/-- A fresh parent must be taken immediately. -/
lemma Scan.down (hf : Scan B f L) {x i : ℕ} (hi : i ≤ L)
    (hc : Child x (f i)) (hp : ∀ j ≤ i, f j ≠ x) :
    i < L ∧ f (i+1) = x := by
  obtain ⟨hl,hu⟩ := hf.rule i hi x (hc.1.trans (hf.inside i hi)) hc.2.1 hp
  exact ⟨hl,le_antisymm hu (hc.2.2 _ (hf.edge i hl))⟩

/-- A fresh path descends through a whole chain of least neighbors. -/
theorem Scan.cascade (hg : Scan C g M) {x y z : ℕ}
    (hy : Child x y) (hz : Chain y z)
    {t : ℕ} (ht : t ≤ M) (he : g t = z) (hp : ∀ i < t, z < g i) :
    ∃ r ≤ M, t < r ∧ g r = x ∧ ∀ j, t ≤ j → j < r → Chain y (g j) := by
  induction hz generalizing t with
  | refl =>
    have h : Child x (g t) := he.symm ▸ hy
    obtain ⟨hl,ex⟩ := hg.down ht h (by
      intro i hi
      rcases lt_or_eq_of_le hi with lt|rfl
      · exact (hy.1.trans (hp i lt)).ne'
      exact h.1.ne')
    refine ⟨t+1,hl,by omega,ex,?_⟩
    intro j hj hj'
    rw [show j = t by omega,he]
  | @tail v w hv hw ih =>
    have h : Child v (g t) := he.symm ▸ hw
    have hc : ∀ i < t+1, v < g i := by
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact hw.1.trans (hp i lt)
      exact h.1
    obtain ⟨hl,ev⟩ := hg.down ht h (fun i hi => (hc i (Nat.lt_succ_of_le hi)).ne')
    obtain ⟨r,hr,tr,ex,hchain⟩ := ih hl ev hc
    refine ⟨r,hr,by omega,ex,?_⟩
    intro j hj hj'
    rcases lt_or_eq_of_le hj with hj|rfl
    · exact hchain j hj hj'
    rw [he]
    exact hv.tail hw

def Hit (f : ℕ → ℕ) (L m : ℕ) : Prop := ∃ i ≤ L, f i = m

/-- The visited set in any completed finite scan is closed under parents. -/
theorem Scan.closed (hg : Scan C g M) {x y : ℕ}
    (hy : Child x y) (hu : Hit g M y) : Hit g M x := by
  by_contra hn
  obtain ⟨j,hj,e⟩ := hu
  obtain ⟨ht,eq⟩ := hg.down hj (show Child x (g j) by rw [e]; exact hy)
    (fun i hi he => hn ⟨i,hi.trans hj,he⟩)
  exact hn ⟨j+1,ht,eq⟩

/-- A finite prefix. It need not get stuck at its last step. -/
structure Trail (B : ℕ) (f : ℕ → ℕ) (L : ℕ) : Prop where
  inside : ∀ i ≤ L, f i < B
  unique : ∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j
  edge : ∀ i < L, Adj (f i) (f (i+1))
  rule : ∀ i < L, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y

lemma Trail.down (hf : Trail B f L) {x i : ℕ} (hi : i < L)
    (hc : Child x (f i)) (hp : ∀ j ≤ i, f j ≠ x) :
    f (i+1) = x :=
  le_antisymm (hf.rule i hi x hc.2.1 hp) (hc.2.2 _ (hf.edge i hi))

/-- Reusing a prefix is sound even in a larger box, provided the old
prefix is disjoint from the initial marks in the new scan. -/
theorem Trail.replay (hf : Trail B f L) (hg : Scan C g M) (hBC : B ≤ C)
    {r b : ℕ} (hr : r ≤ M) (hb : b ≤ L) (hx : g r = f 0)
    (hd : ∀ j < r, ∀ i ≤ b, g j ≠ f i) :
    ∀ i ≤ b, r+i ≤ M ∧ g (r+i) = f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact ⟨hr,hx⟩
    | succ i =>
      have hil : i < L := hi.trans hb
      obtain ⟨hm,eq⟩ := ih i (by omega) (by omega)
      have fresh : ∀ j ≤ r+i, g j ≠ f (i+1) := by
        intro j hj
        by_cases lt : j < r
        · exact hd j lt (i+1) hi
        have hji : j-r ≤ i := by omega
        have e := (ih (j-r) (by omega) (by omega)).2
        rw [show r+(j-r) = j by omega] at e
        intro hy
        have := hf.unique (j-r) (by omega) (i+1) hil (e.symm.trans hy)
        omega
      obtain ⟨hn,hs⟩ := hg.rule (r+i) hm (f (i+1))
        ((hf.inside _ hil).trans_le hBC) (eq.symm ▸ hf.edge i hil) fresh
      have ha : Adj (f i) (g (r+i+1)) := eq ▸ hg.edge (r+i) hn
      have hu : ∀ j ≤ i, f j ≠ g (r+i+1) := by
        intro j hj h
        obtain ⟨hjM,e⟩ := ih j (by omega) (by omega)
        have := hg.unique (r+j) hjM (r+i+1) hn (e.trans h)
        omega
      have ht := hf.rule i hil _ ha hu
      exact ⟨hn,le_antisymm hs ht⟩

/-- A point that did not occur in the first prefix cannot have
descendants in it which also belong to a scan avoiding the final
element of the prefix. This removes any size condition at the end. -/
lemma Trail.no_intersection (hf : Trail B f L) (hg : Scan C g M)
    {b y : ℕ} (hb : b ≤ L) (he : ¬ Hit g M (f b))
    (hn : ∀ i ≤ b, f i ≠ y) {z : ℕ} (hz : Chain y z)
    (hzg : Hit g M z) : ∀ i ≤ b, f i ≠ z := by
  induction hz with
  | refl => exact hn
  | @tail v w _ hw ih =>
    intro i hi hfi
    have old := ih (hg.closed hw hzg)
    have hne : f b ≠ w := fun e => he (e.symm ▸ hzg)
    have before : i < b := lt_of_le_of_ne hi (fun e => hne (e ▸ hfi))
    have step : Child v (f i) := hfi.symm ▸ hw
    exact old (i+1) before (hf.down (before.trans_le hb) step
      (fun j hj => old j (hj.trans hi)))

/-- If the run from a parent reaches a given target before visiting
a particular child, the target is forced for the whole subtree of
that child, in every larger box, even if the target exceeds the child. -/
theorem Trail.prune (hf : Trail B f L) (hg : Scan C g M) (hBC : B ≤ C)
    {y b : ℕ} (hb : b ≤ L) (hy : Child (f 0) y)
    (hn : ∀ i < b, f i ≠ y) (hz : Chain y (g 0)) :
    Hit g M (f b) := by
  by_contra he
  have not_seen : ∀ i ≤ b, f i ≠ y := by
    intro i hi
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact hn i lt
    intro e
    have h : Hit g M y := by
      clear hn he e hy hb
      have hh : Hit g M (g 0) := ⟨0,Nat.zero_le _,rfl⟩
      generalize g 0 = z at hz hh
      induction hz with
      | refl => exact hh
      | tail _ h ih => exact ih (hg.closed h hh)
    exact he (e.symm ▸ h)
  obtain ⟨r,hr,_,hx,hc⟩ := hg.cascade hy hz (t:=0) (by omega) rfl (by simp)
  have hd : ∀ j < r, ∀ i ≤ b, g j ≠ f i := by
    intro j hj i hi
    exact (hf.no_intersection hg hb he not_seen (hc j (by omega) hj)
      ⟨j,by omega,rfl⟩ i hi).symm
  have ha := hf.replay hg hBC hr hb hx hd b le_rfl
  exact he ⟨r+b,ha⟩

/-- A finite list of starts. For each listed start, only record a
finite greedy trail to m. Any immediate child reached earlier than m
must itself be on the list. No terminal data and no maximal trails. -/
def Cert (B m : ℕ) (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ ∀ x ∈ A, ∃ f b, Trail B f b ∧ f 0 = x ∧ f b = m ∧
    ∀ i < b, Child x (f i) → f i ∈ A

lemma root (x : ℕ) : Chain 0 x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz : x = 0
    · rw [hz]
    obtain ⟨y,hy,ha,hm,_⟩ := dec x (by omega)
    exact (ih y hy).tail ⟨hy,ha,hm⟩

lemma last_listed {A : Finset ℕ} (h : 0 ∈ A) (z : ℕ) :
    ∃ x ∈ A, x = z ∨ ∃ y ∉ A, Child x y ∧ Chain y z := by
  let S := A.filter (fun x => Chain x z)
  have hn : S.Nonempty := ⟨0,mem_filter.mpr ⟨h,root z⟩⟩
  let x := S.max' hn
  obtain ⟨hx,hp⟩ := mem_filter.mp (S.max'_mem hn)
  refine ⟨x,hx,?_⟩
  rcases Relation.ReflTransGen.cases_head hp with e|⟨y,hy,hz⟩
  · exact Or.inl e
  refine Or.inr ⟨y,?_,hy,hz⟩
  intro hi
  exact hy.1.not_ge (S.le_max' y (mem_filter.mpr ⟨hi,hz⟩))

/-- The same certificate controls every start in every larger table. -/
theorem Cert.forces {B C m : ℕ} {A : Finset ℕ} (hc : Cert B m A)
    (hBC : B ≤ C) : Common C m := by
  intro g M hg
  obtain ⟨x,hx,h⟩ := last_listed hc.1 (g 0)
  obtain ⟨f,b,hf,e0,em,next⟩ := hc.2 x hx
  rw [← em]
  rcases h with e|⟨y,hy,hxy,hz⟩
  · have hh := hf.replay hg hBC (r:=0) (by omega) le_rfl
      (e0.trans e).symm (by simp) b le_rfl
    exact ⟨0+b,hh⟩
  refine hf.prune hg hBC le_rfl (e0.symm ▸ hxy) ?_ hz
  intro i hi ef
  apply hy
  rw [← ef]
  exact next i hi (by rw [ef]; exact hxy)

/-- A single list of starts may certify a whole interval. -/
def Band (B N : ℕ) (A : Finset ℕ) : Prop :=
  0 ∈ A ∧ ∀ x ∈ A, ∃ f b, Trail B f b ∧ f 0 = x ∧
    (∀ m < N, Hit f b m) ∧ ∀ i < b, Child x (f i) → f i ∈ A

lemma Trail.initialPart {B b i : ℕ} {f : ℕ → ℕ} (ht : Trail B f b) (hi : i ≤ b) :
    Trail B f i :=
  ⟨fun _ h => ht.inside _ (h.trans hi), fun _ h _ j => ht.unique _ (h.trans hi) _ (j.trans hi),
   fun _ h => ht.edge _ (h.trans_le hi),fun _ h => ht.rule _ (h.trans_le hi)⟩

theorem Band.individual {B N m : ℕ} {A : Finset ℕ} (hc : Band B N A) (hm : m < N) :
    Cert B m A := by
  refine ⟨hc.1,?_⟩
  intro x hx
  obtain ⟨f,b,hf,hx',hit,h⟩ := hc.2 x hx
  obtain ⟨i,hi,he⟩ := hit m hm
  exact ⟨f,i,hf.initialPart hi,hx',he,fun j hj => h j (hj.trans_le hi)⟩

lemma Scan.trail (hf : Scan B f L) {b : ℕ} (hb : b ≤ L) : Trail B f b := by
  refine ⟨fun i hi => hf.inside i (hi.trans hb),
    fun i hi j hj => hf.unique i (hi.trans hb) j (hj.trans hb),
    fun i hi => hf.edge i (hi.trans_le hb),?_⟩
  intro i hi y ha hp
  by_cases hy : y < B
  · exact (hf.rule i (by omega) y hy ha hp).2
  exact le_trans (hf.inside (i+1) (by omega)).le (by omega)
end

section
variable {B C N x b y : ℕ} {f : ℕ → ℕ}

lemma Trail.bound (hf : Trail B f b) : b < B := by
  have hc : (range (b+1)).card ≤ (range B).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      exact mem_range.mpr (hf.inside _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    intro i hi j hj
    exact hf.unique i (Nat.le_of_lt_succ (mem_range.mp hi))
      j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [card_range,card_range] at hc
  exact Nat.lt_of_succ_le hc

lemma Trail.more (hf : Trail B f b) (hy : y < B) (he : Adj (f b) y)
    (fresh : ∀ j ≤ b, f j ≠ y)
    (hmin : ∀ z, Adj (f b) z → (∀ j ≤ b, f j ≠ z) → y ≤ z) :
    ∃ g, Trail B g (b+1) ∧ ∀ j ≤ b, g j = f j := by
  let g := fun i => if i ≤ b then f i else y
  have old : ∀ i ≤ b, g i = f i := fun i h => if_pos h
  have en : g (b+1) = y := if_neg (by omega)
  refine ⟨g,⟨?_,?_,?_,?_⟩,old⟩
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
    exact hmin m had h

/-- On a finite initial segment, a maximal greedy walk from x exists. -/
theorem scan_exists (hx : x < B) : ∃ f b, Scan B f b ∧ f 0 = x := by
  let S := (range B).filter fun b => ∃ f, Trail B f b ∧ f 0 = x
  have hs : S.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.zero_le x |>.trans_lt hx),?_⟩⟩
    exact ⟨fun _ => x,⟨fun _ _ => hx, by intros; omega, by intros; omega,
      by intros; omega⟩,rfl⟩
  let b := S.max' hs
  obtain ⟨f,hf,hx'⟩ := (mem_filter.mp (S.max'_mem hs)).2
  refine ⟨f,b,⟨hf.inside,hf.unique,hf.edge,?_⟩,hx'⟩
  intro i hi z hz ha hu
  rcases lt_or_eq_of_le hi with h|h
  · exact ⟨h,hf.rule i h z ha hu⟩
  subst i
  let P := fun y => Adj (f b) y ∧ ∀ j ≤ b, f j ≠ y
  have ex : ∃ y, P y := ⟨z,ha,hu⟩
  have hm := Nat.find_spec ex
  have hy : Nat.find ex < B := (Nat.find_min' ex (show P z from ⟨ha,hu⟩)).trans_lt hz
  obtain ⟨g,hg,h0⟩ := hf.more hy hm.1 hm.2 (fun _ a u => Nat.find_min' ex ⟨a,u⟩)
  have he : b+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr hg.bound,g,hg,(h0 0 (by omega)).trans hx'⟩
  exact (Nat.not_succ_le_self b (le_max' S (b+1) he)).elim
end

end
end Decimal

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R1_H3_R1.H1 := by
  intro B C m hp hC base added
  obtain ⟨A,h0,hs⟩ := base
  have hb : Decimal.Band B m A := by
    refine ⟨h0,?_⟩
    intro x hx
    obtain ⟨f,b,hf,ex,hit,cl⟩ := hs x hx
    exact ⟨f,b,⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2⟩,ex,hit,cl⟩
  refine ⟨Finset.range C,Finset.mem_range.mpr (hp.trans_le hC),?_⟩
  intro y hy
  obtain ⟨f,b,hf,e⟩ := Decimal.scan_exists (Finset.mem_range.mp hy)
  have ht := hf.trail le_rfl
  refine ⟨f,b,⟨ht.inside,ht.unique,ht.edge,ht.rule⟩,e,?_,
    fun i hi _ => Finset.mem_range.mpr (ht.inside i hi.le)⟩
  intro z hz
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hz) with h|rfl
  · exact (hb.individual h).forces hC f b hf
  exact added f b ⟨hf.inside,hf.unique,hf.edge,hf.rule⟩
