import OMAReductions.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1

-- Credit: @a458312
-- Source: https://github.com/alchemist2014/left-to-solve-research/releases/tag/unique-sums-and-sidon-sets-v1

/-!
A finite gap test related to the odd mixed products in Jamar Johnson's
*Recurring residues and uniquely represented pair sums*.

Walk backwards from y along odd marks with successive gaps at most D.
Counting pairs in an interval bounds the walk. Its last mark t gives
a unique diagonal (t,t,c) among ordered triples of two odd and one
even mark with sum 2*t+c. Swapping the two odd coordinates pairs all
the other triples. Some fiber over the first coordinate therefore has
odd size, which must be one by the representation bound.
-/

namespace PrefixGap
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

/-- Ordered pairs, useful for taking products of digit sets. -/
def fiber (X Y : Finset ℕ) (n : ℕ) := (X ×ˢ Y).filter (fun p => p.1 + p.2 = n)
def mult (X Y : Finset ℕ) (n : ℕ) := (fiber X Y n).card

lemma in_fiber (X Y : Finset ℕ) (n x y : ℕ) :
    (x,y) ∈ fiber X Y n ↔ x ∈ X ∧ y ∈ Y ∧ x+y=n := by
  simp [fiber,and_assoc]

lemma mult_spec (X : Finset ℕ) (n : ℕ) :
    mult X X n ≤ 2*r (X : Set ℕ) n ∧ 2*r (X : Set ℕ) n ≤ mult X X n + 1 := by
  let L := (fiber X X n).filter (fun p => p.1 ≤ p.2)
  let R := (fiber X X n).filter (fun p => p.2 ≤ p.1)
  have hc : r (X : Set ℕ) n = L.card := by
    unfold r
    rw [← Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext ⟨x,y⟩
    simp [L,in_fiber,and_assoc,and_comm,and_left_comm]
  have hswap : L.card = R.card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨x,y⟩ h
      simpa [L,R,in_fiber,add_comm,and_left_comm,and_assoc] using h
    · intro p _ q _ hp
      exact Prod.swap_injective hp
    · rintro ⟨x,y⟩ h
      exact ⟨(y,x),by simpa [L,R,in_fiber,add_comm,and_left_comm,and_assoc] using h,rfl⟩
  have he : L∪R = fiber X X n := by
    ext ⟨x,y⟩
    simp only [L,R,mem_union,mem_filter]
    grind
  have hd : (L∩R).card ≤ 1 := by
    rw [card_le_one]
    rintro ⟨x,y⟩ h ⟨u,v⟩ g
    simp only [L,R,mem_inter,mem_filter,in_fiber] at h g
    exact Prod.ext (show x=u by omega) (show y=v by omega)
  have hh := card_union_add_card_inter L R
  rw [he] at hh
  unfold mult
  omega

namespace Twice
def tri (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p =>
    p.1 ∈ A ∧ p.1%2 = 1 ∧ p.2 ∈ A ∧ p.2%2 = 1 ∧
    p.1+p.2 ≤ n ∧ n-(p.1+p.2) ∈ A ∧ (n-(p.1+p.2))%2=0

lemma in_tri {A : Set ℕ} {n a b : ℕ} :
    (a,b) ∈ tri A n ↔ a ∈ A ∧ a%2=1 ∧ b ∈ A ∧ b%2=1 ∧
      a+b ≤ n ∧ n-(a+b) ∈ A ∧ (n-(a+b))%2=0 := by
  simp only [tri,mem_filter,mem_product,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨⟨by omega,by omega⟩,h⟩⟩

lemma swap_card (A : Set ℕ) (n : ℕ) :
    (tri A n).card % 2 = ((tri A n).filter (fun p => p.1 = p.2)).card % 2 := by
  let L := (tri A n).filter (fun p => p.1 ≤ p.2)
  let R := (tri A n).filter (fun p => p.2 ≤ p.1)
  have he : L∪R = tri A n := by
    ext ⟨x,y⟩
    simp only [L,R,mem_union,mem_filter]
    grind
  have hd : L∩R = (tri A n).filter (fun p => p.1 = p.2) := by
    ext ⟨x,y⟩
    simp only [L,R,mem_inter,mem_filter]
    grind
  have eq : L.card = R.card := by
    apply card_bij (fun p _ => p.swap)
    · rintro ⟨x,y⟩ h
      simpa [L,R,in_tri,add_comm,and_left_comm,and_assoc] using h
    · intro p _ q _ hp
      exact Prod.swap_injective hp
    · rintro ⟨x,y⟩ h
      exact ⟨(y,x),by simpa [L,R,in_tri,add_comm,and_left_comm,and_assoc] using h,rfl⟩
  have hh := card_union_add_card_inter L R
  rw [he,hd] at hh
  omega

lemma odd_fiber {A : Set ℕ} {n a : ℕ} (hn : n%2=0) (ha : a ∈ A)
    (ho : a%2=1) (hle : a ≤ n) :
    ((tri A n).filter (fun p => p.1 = a)).card = r A (n-a) := by
  rw [lower_count]
  apply card_bij (fun p _ => min p.2 (n-(a+p.2)))
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,in_tri] at h
    obtain ⟨⟨_,_,hy,_,hyn,hz,_⟩,rfl⟩ := h
    simp only [mem_filter,mem_Icc]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    rcases le_total y (n-(x+y)) with hl|hl
    · rw [min_eq_left hl,show n-x-y=n-(x+y) by omega]
      exact ⟨hy,hz⟩
    · rw [min_eq_right hl,show n-x-(n-(x+y))=y by omega]
      exact ⟨hz,hy⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ g eq
    simp only [mem_filter,in_tri] at h g
    simp only [Prod.mk.injEq] at *
    omega
  · intro j hj
    obtain ⟨hj,hjA,hkA⟩ := mem_filter.mp hj
    obtain ⟨_,hle'⟩ := mem_Icc.mp hj
    by_cases h : j%2=1
    · refine ⟨(a,j),?_,?_⟩
      · simp only [mem_filter,in_tri, and_true]
        exact ⟨ha,ho,hjA,h,by omega,by rwa [show n-(a+j)=n-a-j by omega],by omega⟩
      · omega
    · refine ⟨(a,n-a-j),?_,?_⟩
      · simp only [mem_filter,in_tri,and_true]
        exact ⟨ha,ho,hkA,by omega,by omega,by rwa [show n-(a+(n-a-j))=j by omega],by omega⟩
      · omega

end Twice

namespace Twice
/-- Removing the occurrences away from the diagonal in two different ways
leaves an odd singleton sum with one more odd summand. -/
theorem one_diagonal {A : Set ℕ} (cap : ∀ n : ℕ, r A n ≤ 2)
    {c y : ℕ} (hc : c ∈ A) (he : c%2=0) (hy : y ∈ A) (ho : y%2=1)
    (hu : ∀ t ∈ A, t%2=1 → ∀ d ∈ A, 2*t+d=2*y+c → t=y) :
    ∃ a ∈ A, a%2=1 ∧ ∃ p : ℕ, p%2=1 ∧ r A p=1 ∧ a+p=2*y+c := by
  let n := 2*y+c
  have hn : n%2=0 := by unfold n; omega
  have diag : (tri A n).filter (fun p => p.1 = p.2) = {(y,y)} := by
    ext ⟨u,v⟩
    simp only [mem_filter,in_tri,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,hb,_,_,hl,hd,_⟩,rfl⟩
      have hh := hu u ha hb (n-(u+u)) hd (by unfold n at *; omega)
      exact ⟨hh,hh⟩
    · rintro ⟨huy,hvy⟩
      subst u
      subst v
      refine ⟨⟨hy,ho,hy,ho,by omega,?_,by omega⟩,rfl⟩
      rwa [show n-(y+y)=c by omega]
  have od := swap_card A n
  rw [diag,card_singleton] at od
  let S := (tri A n).image Prod.fst
  have valid (a : ℕ) (ha : a ∈ S) : a ∈ A ∧ a%2=1 ∧ a ≤ n := by
    obtain ⟨⟨x,b⟩,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨h₁,h₂,_,_,hl,_⟩ := in_tri.mp hb
    exact ⟨h₁,h₂,by omega⟩
  have count : (tri A n).card = ∑ a ∈ S, r A (n-a) := by
    rw [card_eq_sum_card_image Prod.fst (tri A n)]
    exact sum_congr rfl fun a ha =>
      odd_fiber hn (valid a ha).1 (valid a ha).2.1 (valid a ha).2.2
  by_contra h
  have hp (a : ℕ) (ha : a ∈ S) : 2 ∣ r A (n-a) := by
    obtain ⟨ha,h₁,h₂⟩ := valid a ha
    have hh : r A (n-a) ≠ 1 := fun hh => h ⟨a,ha,h₁,n-a,by omega, hh,by omega⟩
    have := cap (n-a)
    omega
  have hv : 2 ∣ (tri A n).card := by rw [count]; exact dvd_sum hp
  omega
end Twice

namespace Twice
lemma mono_r {X A : Set ℕ} (h : X ⊆ A) (n : ℕ) : r X n ≤ r A n := by
  rw [lower_count,lower_count]
  apply card_le_card
  intro x hx
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hl,h ha,h hb⟩

/-- Each ordered sum has at most four presentations in any subset. -/
lemma cross_cap {A : Set ℕ} (cap : ∀ n : ℕ, r A n ≤ 2)
    {s : Finset ℕ} (hs : ∀ x ∈ s, x ∈ A) (n : ℕ) :
    mult s s n ≤ 4 := by
  have le : r (s : Set ℕ) n ≤ r A n := mono_r (fun x hx => hs x hx) n
  have := (mult_spec s n).1
  have := le.trans (cap n)
  omega

/-- All sums are even, so an interval of span L gives L+1 candidate sums. -/
lemma crowded {A : Set ℕ} (cap : ∀ n : ℕ, r A n ≤ 2)
    {s : Finset ℕ} {l u : ℕ} (hu : l ≤ u)
    (hs : ∀ x ∈ s, x ∈ A ∧ x%2=1 ∧ l ≤ x ∧ x ≤ u) :
    s.card*s.card ≤ 4*(u-l+1) := by
  let f (p : ℕ × ℕ) := (p.1+p.2)/2
  have maps : ((s ×ˢ s : Finset _) : Set (ℕ × ℕ)).MapsTo f (Icc l u : Finset ℕ) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have := hs x hx
    have := hs y hy
    exact mem_Icc.mpr ⟨by unfold f; omega,by unfold f; omega⟩
  have hh (i : ℕ) :
      ((s ×ˢ s).filter fun p => f p=i).card ≤ 4 := by
    refine le_trans (b := mult s s (2*i)) ?_ (cross_cap cap (fun x hx => (hs x hx).1) _)
    apply card_le_card
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have := hs x hx
    have := hs y hy
    exact mem_filter.mpr ⟨hxy,by unfold f at he; omega⟩
  rw [← card_product,card_eq_sum_card_fiberwise maps]
  refine le_trans (sum_le_sum (g := fun _ => 4) fun i _ => hh i) ?_
  simp only [sum_const,smul_eq_mul,Nat.card_Icc]
  omega
end Twice

namespace Twice
def Before (left : Bool) (x y : ℕ) := if left then x ≤ y else y ≤ x

/-- A monotone path through odd marks with all jumps ≤ D has bounded length. -/
lemma endpoint {A : Set ℕ} (cap : ∀ n : ℕ, r A n ≤ 2)
    {y : ℕ} (hy : y ∈ A) (ho : y%2=1) (left : Bool) (D : ℕ) :
    ∃ t ∈ A, t%2=1 ∧ Before left t y ∧
      t ≤ y+(4*D+1)*D ∧ y ≤ t+(4*D+1)*D ∧
      ∀ u ∈ A, u%2=1 → Before left u t → u ≤ t+D → t ≤ u+D → u=t := by
  by_contra! fail
  have path (k : ℕ) (h : k ≤ 4*D+2) :
      ∃ (s : Finset ℕ) (t : ℕ), t ∈ s ∧ s.card=k+1 ∧
        t ≤ y+k*D ∧ y ≤ t+k*D ∧
        (∀ x ∈ s, x ∈ A ∧ x%2=1 ∧ Before left t x ∧ Before left x y) := by
    induction k with
    | zero =>
      refine ⟨{y},y,by simp,by simp,by simp,by simp,?_⟩
      intro x hx
      rw [mem_singleton.mp hx]
      exact ⟨hy,ho,by simp [Before],by simp [Before]⟩
    | succ k ih =>
      obtain ⟨s,t,ht,hcard,hu,hv,hs⟩ := ih (by omega)
      have hd := Nat.mul_le_mul_right D (show k ≤ 4*D+1 by omega)
      obtain ⟨ha,hb,_,hc⟩ := hs t ht
      obtain ⟨u,huA,huo,hut,hup,hlo,hne⟩ :=
        fail t ha hb hc (by omega) (by omega)
      have hns : u ∉ s := by
        intro hus
        have hh := (hs u hus).2.2.1
        cases left <;> simp [Before] at hut hh <;> omega
      refine ⟨insert u s,u,mem_insert_self _ _,by rw [card_insert_of_notMem hns,hcard],
        by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega,?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|hsx
      · exact ⟨huA,huo,by simp [Before],by cases left <;> simp [Before] at * <;> omega⟩
      obtain ⟨ha,hb,htt,hxy⟩ := hs x hsx
      exact ⟨ha,hb,by cases left <;> simp [Before] at hut htt ⊢ <;> omega,hxy⟩
  obtain ⟨s,t,_,hk,hu,hv,hs⟩ := path (4*D+2) le_rfl
  have hc := crowded cap (s := s) (show min y t ≤ max y t by omega) (by
    intro x hx
    obtain ⟨ha,hb,hc,hd⟩ := hs x hx
    refine ⟨ha,hb,?_⟩
    cases left <;> simp [Before] at hc hd <;> omega)
  rw [hk] at hc
  have bound : max y t - min y t ≤ (4*D+2)*D := by omega
  nlinarith
end Twice

namespace Twice
/-- Only the prefix through 2*y+c is inspected. An empty interval of odd
marks forces an odd singleton in (L,2*y+c]. -/
theorem finite_test {A : Set ℕ} (cap : ∀ n : ℕ, r A n ≤ 2)
    {c D y L : ℕ} (hc : c ∈ A) (he : c%2=0) (hy : y ∈ A) (ho : y%2=1)
    (bounds : ∀ d ∈ A, d ≤ 2*y+c → d%4=c%4 → c ≤ d ∧ d ≤ c+2*D)
    (gap : ∀ a ∈ A, a%2=1 → a < 2*y+c → a+L+2*((4*D+1)*D) < 2*y+c) :
    ∃ p : ℕ, L < p ∧ p ≤ 2*y+c ∧ p%2=1 ∧ r A p=1 := by
  obtain ⟨t,ht,hto,hb,_,h₂,hn⟩ := endpoint cap hy ho true D
  have hty : t ≤ y := by simpa [Before] using hb
  have hd (u : ℕ) (hu : u ∈ A) (huo : u%2=1) (d : ℕ) (ha : d ∈ A)
      (hh : 2*u+d=2*t+c) : u=t := by
    obtain ⟨hl,hr⟩ := bounds d ha (by omega) (by omega)
    exact hn u hu huo (by simp [Before]; omega) (by omega) (by omega)
  obtain ⟨a,ha,hao,p,hpo,hp,heq⟩ := one_diagonal cap hc he ht hto hd
  have := gap a ha hao (by omega)
  exact ⟨p,by omega,by omega,hpo,hp⟩
end Twice

end
end PrefixGap

theorem OMA.solution : OMA.R_infinitely_many_unique_sums_in_an_infinite_b2_two_set_R1_H3_R1.H2 :=
  fun _ cap _ _ _ _ hc he hy ho bd gap => PrefixGap.Twice.finite_test cap hc he hy ho bd gap
