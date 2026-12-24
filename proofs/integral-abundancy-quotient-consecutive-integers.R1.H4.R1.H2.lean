import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1

namespace SmallMultiperfect
open ArithmeticFunction Finset
open scoped sigma

def S (p t : ℕ) := ∑ i ∈ range t, p^i

lemma step (p t : ℕ) : S p (t+1) = p * S p t + 1 := geom_sum_succ

lemma no_common {p : ℕ} (hp : Nat.Prime p) (t : ℕ) : (S p (t+1)).Coprime p := by
  rw [step, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro d
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p (S p t))).mp d)

end SmallMultiperfect

/-!
Numerical primality certificates for the odd-perfect-number argument.
Check the order criterion from Mathlib for each listed integer. All modular
identities are checked by kernel reduction on natural numbers.
-/

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect
open scoped sigma

def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | f+1, e => (residue p a f (e/2) ^ 2 * a^(e%2)) % p

lemma residue_eq (p a f e : ℕ) : (residue p a f e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero => rw [residue, ZMod.natCast_mod, Nat.cast_pow]
  | succ f ih =>
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih,
      ← pow_mul, ← pow_add, show e/2*2+e%2 = e by omega]

lemma prime_part {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (hl : ∀ r ∈ L, Nat.Prime r) (d : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one d).elim
  | cons a L ih =>
    rw [List.prod_cons] at d
    rcases hq.dvd_mul.mp d with f | f
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hl _ (List.mem_cons.mpr (.inl rfl)))).mp f))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hl r (List.mem_cons.mpr (.inr hr))) f))

end Abundancy

namespace Abundancy
open ArithmeticFunction Finset SmallMultiperfect
open scoped sigma

lemma certify (p a fuel : ℕ) (L : List ℕ) (hl : ∀ r ∈ L, Nat.Prime r)
    (test : 1 < p ∧ p-1 = L.prod ∧ residue p a fuel (p-1) = 1 ∧
      ∀ q ∈ L, residue p a fuel ((p-1)/q) % p ≠ 1) : Nat.Prime p := by
  obtain ⟨hp,e,v,w⟩ := test
  let : Fact (1 < p) := ⟨hp⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_eq p a fuel,v,Nat.cast_one]
  intro q hq d x
  rw [e] at d
  apply w q (prime_part hq hl d)
  rw [← ZMod.val_natCast,residue_eq,x,ZMod.val_one]


def C : ℕ := 318478853712049995294903882476492708253856206070307751809528680

structure RatioCandidate (n : ℕ) : Prop where
  pos : 0 < n
  ub : n ≤ C
  relation : 5 * σ 1 n = 7*n
  odd : ¬ 2 ∣ n
  three : ¬ 3 ∣ n

namespace RatioCandidate
variable {n : ℕ} (a : RatioCandidate n)
include a

lemma not2 : ¬ 2 ∣ 7*n := fun h => a.odd ((Nat.prime_two.dvd_mul.mp h).resolve_left (by decide))
lemma not3 : ¬ 3 ∣ 7*n := fun h => a.three ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))

lemma part {p : ℕ} (hp : Nat.Prime p) : S p (n.factorization p+1) ∣ σ 1 n := by
  by_cases d : p ∣ n
  · rw [sigma_one_apply,Nat.sum_divisors a.pos.ne']
    exact dvd_prod_of_mem (fun q => S q (n.factorization q+1))
      (Nat.mem_primeFactors.mpr ⟨hp,d,a.pos.ne'⟩)
  · rw [Nat.factorization_eq_zero_of_not_dvd d]
    simp [S]

lemma power_bound {p : ℕ} (hp : Nat.Prime p) :
    p^(n.factorization p) * p^(n.factorization p) ≤ 7*C := by
  have fd : S p (n.factorization p+1) ∣ 7*n := by
    rw [← a.relation]
    exact dvd_mul_of_dvd_right (a.part hp) 5
  have d := ((no_common hp (n.factorization p)).pow_right (n.factorization p)).symm
    |>.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) 7) fd
  have e : p^(n.factorization p) ≤ S p (n.factorization p+1) := by
    rw [S, geom_sum_succ']
    exact Nat.le_add_right _ _
  exact (Nat.mul_le_mul_left _ e).trans ((Nat.le_of_dvd
    (by have := a.pos; positivity) d).trans (Nat.mul_le_mul_left 7 a.ub))

lemma reject (p k : ℕ) (L : List ℕ) (hp : Nat.Prime p)
    (test : ¬ p ∣ 7 ∧ 7*C < p^k*p^k ∧
       ∀ e ∈ range k, 0 < e → ∃ q ∈ L, q ∣ S p (e+1))
    (forbid : ∀ q ∈ L, ¬ q ∣ 7*n) : ¬ p ∣ 7*n := by
  intro d
  obtain ⟨ne,bound,forced⟩ := test
  have dp := (hp.dvd_mul.mp d).resolve_left ne
  have pos := hp.factorization_pos_of_dvd a.pos.ne' dp
  have lt : n.factorization p < k := by
    by_contra! h
    have le := Nat.pow_le_pow_right hp.pos h
    exact bound.not_ge ((Nat.mul_le_mul le le).trans (a.power_bound hp))
  obtain ⟨q,hq,dq⟩ := forced _ (mem_range.mpr lt) pos
  apply forbid q hq
  rw [← a.relation]
  exact dvd_mul_of_dvd_right (dq.trans (a.part hp)) 5

end RatioCandidate
end Abundancy

namespace Abundancy
namespace RatioCandidate
open Finset SmallMultiperfect

private theorem cert2 : Nat.Prime 2 := by decide +kernel
private theorem cert3 : Nat.Prime 3 := by decide +kernel
private theorem cert5 : Nat.Prime 5 := by decide +kernel
private theorem cert7 : Nat.Prime 7 := by decide +kernel
private theorem cert11 : Nat.Prime 11 := by decide +kernel
private theorem cert13 : Nat.Prime 13 := by decide +kernel
private theorem cert17 : Nat.Prime 17 := by decide +kernel
private theorem cert19 : Nat.Prime 19 := by decide +kernel
private theorem cert23 : Nat.Prime 23 := by decide +kernel
private theorem cert29 : Nat.Prime 29 := by decide +kernel
private theorem cert31 : Nat.Prime 31 := by decide +kernel
private theorem cert37 : Nat.Prime 37 := by decide +kernel
private theorem cert41 : Nat.Prime 41 := by decide +kernel
private theorem cert43 : Nat.Prime 43 := by decide +kernel
private theorem cert47 : Nat.Prime 47 := by decide +kernel
private theorem cert53 : Nat.Prime 53 := by decide +kernel
private theorem cert59 : Nat.Prime 59 := by decide +kernel
private theorem cert61 : Nat.Prime 61 := by decide +kernel
private theorem cert67 : Nat.Prime 67 := by decide +kernel
private theorem cert71 : Nat.Prime 71 := by decide +kernel
private theorem cert73 : Nat.Prime 73 := by decide +kernel
private theorem cert83 : Nat.Prime 83 := by decide +kernel
private theorem cert97 : Nat.Prime 97 := by decide +kernel
private theorem cert101 : Nat.Prime 101 := by decide +kernel
private theorem cert103 : Nat.Prime 103 := by decide +kernel
private theorem cert107 : Nat.Prime 107 := by decide +kernel
private theorem cert109 : Nat.Prime 109 := by decide +kernel
private theorem cert127 : Nat.Prime 127 := by decide +kernel
private theorem cert131 : Nat.Prime 131 := by decide +kernel
private theorem cert139 : Nat.Prime 139 := by decide +kernel
private theorem cert151 : Nat.Prime 151 := by decide +kernel
private theorem cert163 : Nat.Prime 163 := by decide +kernel
private theorem cert173 : Nat.Prime 173 := by decide +kernel
private theorem cert179 : Nat.Prime 179 := by decide +kernel
private theorem cert181 : Nat.Prime 181 := by decide +kernel
private theorem cert191 : Nat.Prime 191 := by decide +kernel
private theorem cert193 : Nat.Prime 193 := by decide +kernel
private theorem cert197 : Nat.Prime 197 := by decide +kernel
private theorem cert199 : Nat.Prime 199 := by decide +kernel
private theorem cert227 : Nat.Prime 227 := by decide +kernel
private theorem cert241 : Nat.Prime 241 := by decide +kernel
private theorem cert257 : Nat.Prime 257 := by decide +kernel
private theorem cert263 : Nat.Prime 263 := by decide +kernel
private theorem cert269 : Nat.Prime 269 := by decide +kernel
private theorem cert277 : Nat.Prime 277 := by decide +kernel
private theorem cert283 : Nat.Prime 283 := by decide +kernel
private theorem cert293 : Nat.Prime 293 := by decide +kernel
private theorem cert317 : Nat.Prime 317 := by decide +kernel
private theorem cert331 : Nat.Prime 331 := by decide +kernel
private theorem cert337 : Nat.Prime 337 := by decide +kernel
private theorem cert347 : Nat.Prime 347 := by decide +kernel
private theorem cert359 : Nat.Prime 359 := by decide +kernel
private theorem cert367 : Nat.Prime 367 := by decide +kernel
private theorem cert397 : Nat.Prime 397 := by decide +kernel
private theorem cert409 : Nat.Prime 409 := by decide +kernel
private theorem cert433 : Nat.Prime 433 := by decide +kernel
private theorem cert439 : Nat.Prime 439 := by decide +kernel
private theorem cert491 : Nat.Prime 491 := by decide +kernel
private theorem cert521 : Nat.Prime 521 := by decide +kernel
private theorem cert523 : Nat.Prime 523 := by decide +kernel
private theorem cert541 : Nat.Prime 541 := by decide +kernel
private theorem cert599 : Nat.Prime 599 := by decide +kernel
private theorem cert601 : Nat.Prime 601 := by decide +kernel
private theorem cert617 : Nat.Prime 617 := by decide +kernel
private theorem cert641 : Nat.Prime 641 := by decide +kernel
private theorem cert647 : Nat.Prime 647 := by decide +kernel
private theorem cert691 : Nat.Prime 691 := by decide +kernel
private theorem cert701 : Nat.Prime 701 := by decide +kernel
private theorem cert733 : Nat.Prime 733 := by decide +kernel
private theorem cert761 : Nat.Prime 761 := by decide +kernel
private theorem cert823 : Nat.Prime 823 := by decide +kernel
private theorem cert967 : Nat.Prime 967 := by decide +kernel
private theorem cert983 : Nat.Prime 983 := by decide +kernel
private theorem cert1013 : Nat.Prime 1013 := by decide +kernel
private theorem cert1117 : Nat.Prime 1117 := by decide +kernel
private theorem cert1129 : Nat.Prime 1129 := by decide +kernel
private theorem cert1187 : Nat.Prime 1187 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1213 : Nat.Prime 1213 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1229 : Nat.Prime 1229 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1249 : Nat.Prime 1249 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1291 : Nat.Prime 1291 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1307 : Nat.Prime 1307 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1427 : Nat.Prime 1427 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1433 : Nat.Prime 1433 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1453 : Nat.Prime 1453 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1511 : Nat.Prime 1511 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1583 : Nat.Prime 1583 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1607 : Nat.Prime 1607 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1627 : Nat.Prime 1627 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1873 : Nat.Prime 1873 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert1889 : Nat.Prime 1889 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2017 : Nat.Prime 2017 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2221 : Nat.Prime 2221 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2311 : Nat.Prime 2311 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2357 : Nat.Prime 2357 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2549 : Nat.Prime 2549 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2557 : Nat.Prime 2557 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2671 : Nat.Prime 2671 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2713 : Nat.Prime 2713 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2749 : Nat.Prime 2749 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2897 : Nat.Prime 2897 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert2927 : Nat.Prime 2927 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert3331 : Nat.Prime 3331 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert3413 : Nat.Prime 3413 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert3631 : Nat.Prime 3631 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert3863 : Nat.Prime 3863 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert4007 : Nat.Prime 4007 := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cert4447 : Nat.Prime 4447 := by decide +kernel
private theorem cert5113 : Nat.Prime 5113 :=
  certify 5113 19 13 [2, 2, 2, 3, 3, 71]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert3, cert71, by simp⟩)
    (by decide +kernel)

private theorem cert5279 : Nat.Prime 5279 :=
  certify 5279 7 13 [2, 7, 13, 29]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert7, cert13, cert29, by simp⟩)
    (by decide +kernel)

private theorem cert5641 : Nat.Prime 5641 :=
  certify 5641 14 13 [2, 2, 2, 3, 5, 47]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert5, cert47, by simp⟩)
    (by decide +kernel)

private theorem cert5669 : Nat.Prime 5669 :=
  certify 5669 3 13 [2, 2, 13, 109]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert13, cert109, by simp⟩)
    (by decide +kernel)

private theorem cert5741 : Nat.Prime 5741 :=
  certify 5741 2 13 [2, 2, 5, 7, 41]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert5, cert7, cert41, by simp⟩)
    (by decide +kernel)

private theorem cert6247 : Nat.Prime 6247 :=
  certify 6247 5 13 [2, 3, 3, 347]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert347, by simp⟩)
    (by decide +kernel)

private theorem cert6271 : Nat.Prime 6271 :=
  certify 6271 11 13 [2, 3, 5, 11, 19]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert11, cert19, by simp⟩)
    (by decide +kernel)

private theorem cert6827 : Nat.Prime 6827 :=
  certify 6827 2 13 [2, 3413]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3413, by simp⟩)
    (by decide +kernel)

private theorem cert6949 : Nat.Prime 6949 :=
  certify 6949 2 13 [2, 2, 3, 3, 193]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert193, by simp⟩)
    (by decide +kernel)

private theorem cert8719 : Nat.Prime 8719 :=
  certify 8719 3 14 [2, 3, 1453]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert1453, by simp⟩)
    (by decide +kernel)

private theorem cert9781 : Nat.Prime 9781 :=
  certify 9781 6 14 [2, 2, 3, 5, 163]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert5, cert163, by simp⟩)
    (by decide +kernel)

private theorem cert10141 : Nat.Prime 10141 :=
  certify 10141 2 14 [2, 2, 3, 5, 13, 13]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert5, cert13, cert13, by simp⟩)
    (by decide +kernel)

private theorem cert10559 : Nat.Prime 10559 :=
  certify 10559 23 14 [2, 5279]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5279, by simp⟩)
    (by decide +kernel)

private theorem cert10853 : Nat.Prime 10853 :=
  certify 10853 2 14 [2, 2, 2713]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2713, by simp⟩)
    (by decide +kernel)

private theorem cert11483 : Nat.Prime 11483 :=
  certify 11483 2 14 [2, 5741]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5741, by simp⟩)
    (by decide +kernel)

private theorem cert11939 : Nat.Prime 11939 :=
  certify 11939 2 14 [2, 47, 127]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert47, cert127, by simp⟩)
    (by decide +kernel)

private theorem cert13171 : Nat.Prime 13171 :=
  certify 13171 11 14 [2, 3, 5, 439]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert439, by simp⟩)
    (by decide +kernel)

private theorem cert14143 : Nat.Prime 14143 :=
  certify 14143 3 14 [2, 3, 2357]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert2357, by simp⟩)
    (by decide +kernel)

private theorem cert14293 : Nat.Prime 14293 :=
  certify 14293 6 14 [2, 2, 3, 3, 397]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert397, by simp⟩)
    (by decide +kernel)

private theorem cert15581 : Nat.Prime 15581 :=
  certify 15581 2 14 [2, 2, 5, 19, 41]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert5, cert19, cert41, by simp⟩)
    (by decide +kernel)

private theorem cert15601 : Nat.Prime 15601 :=
  certify 15601 23 14 [2, 2, 2, 2, 3, 5, 5, 13]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert3, cert5, cert5, cert13, by simp⟩)
    (by decide +kernel)

private theorem cert16069 : Nat.Prime 16069 :=
  certify 16069 2 14 [2, 2, 3, 13, 103]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert13, cert103, by simp⟩)
    (by decide +kernel)

private theorem cert17351 : Nat.Prime 17351 :=
  certify 17351 11 15 [2, 5, 5, 347]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert5, cert347, by simp⟩)
    (by decide +kernel)

private theorem cert17573 : Nat.Prime 17573 :=
  certify 17573 2 15 [2, 2, 23, 191]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert23, cert191, by simp⟩)
    (by decide +kernel)

private theorem cert17729 : Nat.Prime 17729 :=
  certify 17729 3 15 [2, 2, 2, 2, 2, 2, 277]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert277, by simp⟩)
    (by decide +kernel)

private theorem cert19531 : Nat.Prime 19531 :=
  certify 19531 13 15 [2, 3, 3, 5, 7, 31]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert5, cert7, cert31, by simp⟩)
    (by decide +kernel)

private theorem cert19919 : Nat.Prime 19919 :=
  certify 19919 7 15 [2, 23, 433]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert23, cert433, by simp⟩)
    (by decide +kernel)

private theorem cert21787 : Nat.Prime 21787 :=
  certify 21787 23 15 [2, 3, 3631]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3631, by simp⟩)
    (by decide +kernel)

private theorem cert22433 : Nat.Prime 22433 :=
  certify 22433 3 15 [2, 2, 2, 2, 2, 701]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert701, by simp⟩)
    (by decide +kernel)

private theorem cert23549 : Nat.Prime 23549 :=
  certify 23549 2 15 [2, 2, 7, 29, 29]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert7, cert29, cert29, by simp⟩)
    (by decide +kernel)

private theorem cert23869 : Nat.Prime 23869 :=
  certify 23869 2 15 [2, 2, 3, 3, 3, 13, 17]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert3, cert13, cert17, by simp⟩)
    (by decide +kernel)

private theorem cert23879 : Nat.Prime 23879 :=
  certify 23879 7 15 [2, 11939]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert11939, by simp⟩)
    (by decide +kernel)

private theorem cert36871 : Nat.Prime 36871 :=
  certify 36871 15 16 [2, 3, 5, 1229]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert1229, by simp⟩)
    (by decide +kernel)

private theorem cert45233 : Nat.Prime 45233 :=
  certify 45233 3 16 [2, 2, 2, 2, 11, 257]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert11, cert257, by simp⟩)
    (by decide +kernel)

private theorem cert58573 : Nat.Prime 58573 :=
  certify 58573 2 16 [2, 2, 3, 3, 1627]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert1627, by simp⟩)
    (by decide +kernel)

private theorem cert67021 : Nat.Prime 67021 :=
  certify 67021 7 17 [2, 2, 3, 5, 1117]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert5, cert1117, by simp⟩)
    (by decide +kernel)

private theorem cert67429 : Nat.Prime 67429 :=
  certify 67429 2 17 [2, 2, 3, 3, 1873]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert1873, by simp⟩)
    (by decide +kernel)

private theorem cert70321 : Nat.Prime 70321 :=
  certify 70321 7 17 [2, 2, 2, 2, 3, 5, 293]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert3, cert5, cert293, by simp⟩)
    (by decide +kernel)

private theorem cert93607 : Nat.Prime 93607 :=
  certify 93607 3 17 [2, 3, 15601]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert15601, by simp⟩)
    (by decide +kernel)

private theorem cert114161 : Nat.Prime 114161 :=
  certify 114161 3 17 [2, 2, 2, 2, 5, 1427]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert5, cert1427, by simp⟩)
    (by decide +kernel)

private theorem cert134507 : Nat.Prime 134507 :=
  certify 134507 2 18 [2, 109, 617]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert109, cert617, by simp⟩)
    (by decide +kernel)

private theorem cert136463 : Nat.Prime 136463 :=
  certify 136463 5 18 [2, 31, 31, 71]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert31, cert31, cert71, by simp⟩)
    (by decide +kernel)

private theorem cert171811 : Nat.Prime 171811 :=
  certify 171811 15 18 [2, 3, 3, 5, 23, 83]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert5, cert23, cert83, by simp⟩)
    (by decide +kernel)

private theorem cert191033 : Nat.Prime 191033 :=
  certify 191033 3 18 [2, 2, 2, 23879]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert23879, by simp⟩)
    (by decide +kernel)

private theorem cert201781 : Nat.Prime 201781 :=
  certify 201781 6 18 [2, 2, 3, 3, 5, 19, 59]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert5, cert19, cert59, by simp⟩)
    (by decide +kernel)

private theorem cert226631 : Nat.Prime 226631 :=
  certify 226631 13 18 [2, 5, 131, 173]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert131, cert173, by simp⟩)
    (by decide +kernel)

private theorem cert234293 : Nat.Prime 234293 :=
  certify 234293 2 18 [2, 2, 58573]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert58573, by simp⟩)
    (by decide +kernel)

private theorem cert238099 : Nat.Prime 238099 :=
  certify 238099 2 18 [2, 3, 7, 5669]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert7, cert5669, by simp⟩)
    (by decide +kernel)

private theorem cert239731 : Nat.Prime 239731 :=
  certify 239731 2 18 [2, 3, 5, 61, 131]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert61, cert131, by simp⟩)
    (by decide +kernel)

private theorem cert243577 : Nat.Prime 243577 :=
  certify 243577 5 18 [2, 2, 2, 3, 3, 17, 199]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert3, cert17, cert199, by simp⟩)
    (by decide +kernel)

private theorem cert391337 : Nat.Prime 391337 :=
  certify 391337 3 19 [2, 2, 2, 11, 4447]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert11, cert4447, by simp⟩)
    (by decide +kernel)

private theorem cert482071 : Nat.Prime 482071 :=
  certify 482071 6 19 [2, 3, 5, 16069]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert16069, by simp⟩)
    (by decide +kernel)

private theorem cert613169 : Nat.Prime 613169 :=
  certify 613169 3 20 [2, 2, 2, 2, 19, 2017]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert19, cert2017, by simp⟩)
    (by decide +kernel)

private theorem cert637841 : Nat.Prime 637841 :=
  certify 637841 21 20 [2, 2, 2, 2, 5, 7, 17, 67]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert5, cert7, cert17, cert67, by simp⟩)
    (by decide +kernel)

private theorem cert852191 : Nat.Prime 852191 :=
  certify 852191 7 20 [2, 5, 31, 2749]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert31, cert2749, by simp⟩)
    (by decide +kernel)

private theorem cert918469 : Nat.Prime 918469 :=
  certify 918469 6 20 [2, 2, 3, 3, 31, 823]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert31, cert823, by simp⟩)
    (by decide +kernel)

private theorem cert1076057 : Nat.Prime 1076057 :=
  certify 1076057 3 21 [2, 2, 2, 134507]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert134507, by simp⟩)
    (by decide +kernel)

private theorem cert1275683 : Nat.Prime 1275683 :=
  certify 1275683 2 21 [2, 637841]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert637841, by simp⟩)
    (by decide +kernel)

private theorem cert1642843 : Nat.Prime 1642843 :=
  certify 1642843 2 21 [2, 3, 3, 3, 3, 10141]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert3, cert3, cert10141, by simp⟩)
    (by decide +kernel)

private theorem cert1768423 : Nat.Prime 1768423 :=
  certify 1768423 3 21 [2, 3, 47, 6271]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert47, cert6271, by simp⟩)
    (by decide +kernel)

private theorem cert3034859 : Nat.Prime 3034859 :=
  certify 3034859 2 22 [2, 269, 5641]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert269, cert5641, by simp⟩)
    (by decide +kernel)

private theorem cert4760281 : Nat.Prime 4760281 :=
  certify 4760281 23 23 [2, 2, 2, 3, 3, 5, 7, 1889]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert3, cert5, cert7, cert1889, by simp⟩)
    (by decide +kernel)

private theorem cert7908811 : Nat.Prime 7908811 :=
  certify 7908811 2 23 [2, 3, 5, 7, 13, 2897]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert7, cert13, cert2897, by simp⟩)
    (by decide +kernel)

private theorem cert9141731 : Nat.Prime 9141731 :=
  certify 9141731 6 24 [2, 5, 13, 70321]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert13, cert70321, by simp⟩)
    (by decide +kernel)

private theorem cert9782083 : Nat.Prime 9782083 :=
  certify 9782083 3 24 [2, 3, 3, 59, 61, 151]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert59, cert61, cert151, by simp⟩)
    (by decide +kernel)

private theorem cert12207031 : Nat.Prime 12207031 :=
  certify 12207031 6 24 [2, 3, 5, 11, 71, 521]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert11, cert71, cert521, by simp⟩)
    (by decide +kernel)

private theorem cert12263431 : Nat.Prime 12263431 :=
  certify 12263431 11 24 [2, 3, 5, 337, 1213]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert337, cert1213, by simp⟩)
    (by decide +kernel)

private theorem cert14686393 : Nat.Prime 14686393 :=
  certify 14686393 10 24 [2, 2, 2, 3, 7, 19, 43, 107]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert7, cert19, cert43, cert107, by simp⟩)
    (by decide +kernel)

private theorem cert16880011 : Nat.Prime 16880011 :=
  certify 16880011 2 25 [2, 3, 5, 7, 7, 11483]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert7, cert7, cert11483, by simp⟩)
    (by decide +kernel)

private theorem cert17154559 : Nat.Prime 17154559 :=
  certify 17154559 3 25 [2, 3, 3, 3, 491, 647]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert3, cert491, cert647, by simp⟩)
    (by decide +kernel)

private theorem cert17950001 : Nat.Prime 17950001 :=
  certify 17950001 3 25 [2, 2, 2, 2, 5, 5, 5, 5, 5, 359]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert5, cert5, cert5, cert5, cert5, cert359, by simp⟩)
    (by decide +kernel)

private theorem cert21020917 : Nat.Prime 21020917 :=
  certify 21020917 2 25 [2, 2, 3, 7, 19, 13171]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert7, cert19, cert13171, by simp⟩)
    (by decide +kernel)

private theorem cert25654001 : Nat.Prime 25654001 :=
  certify 25654001 6 25 [2, 2, 2, 2, 5, 5, 5, 101, 127]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert5, cert5, cert5, cert101, cert127, by simp⟩)
    (by decide +kernel)

private theorem cert28294769 : Nat.Prime 28294769 :=
  certify 28294769 3 25 [2, 2, 2, 2, 1768423]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert1768423, by simp⟩)
    (by decide +kernel)

private theorem cert51041027 : Nat.Prime 51041027 :=
  certify 51041027 2 26 [2, 2927, 8719]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2927, cert8719, by simp⟩)
    (by decide +kernel)

private theorem cert108365261 : Nat.Prime 108365261 :=
  certify 108365261 2 27 [2, 2, 5, 227, 23869]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert5, cert227, cert23869, by simp⟩)
    (by decide +kernel)

private theorem cert127473943 : Nat.Prime 127473943 :=
  certify 127473943 5 27 [2, 3, 317, 67021]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert317, cert67021, by simp⟩)
    (by decide +kernel)

private theorem cert150332843 : Nat.Prime 150332843 :=
  certify 150332843 2 28 [2, 11, 73, 93607]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert11, cert73, cert93607, by simp⟩)
    (by decide +kernel)

private theorem cert164551159 : Nat.Prime 164551159 :=
  certify 164551159 3 28 [2, 3, 3, 9141731]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert9141731, by simp⟩)
    (by decide +kernel)

private theorem cert166484861 : Nat.Prime 166484861 :=
  certify 166484861 3 28 [2, 2, 5, 61, 136463]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert5, cert61, cert136463, by simp⟩)
    (by decide +kernel)

private theorem cert186991531 : Nat.Prime 186991531 :=
  certify 186991531 11 28 [2, 3, 5, 11, 83, 6827]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert11, cert83, cert6827, by simp⟩)
    (by decide +kernel)

private theorem cert194750197 : Nat.Prime 194750197 :=
  certify 194750197 2 28 [2, 2, 3, 29, 53, 10559]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert29, cert53, cert10559, by simp⟩)
    (by decide +kernel)

private theorem cert211147099 : Nat.Prime 211147099 :=
  certify 211147099 10 28 [2, 3, 73, 482071]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert73, cert482071, by simp⟩)
    (by decide +kernel)

private theorem cert305175781 : Nat.Prime 305175781 :=
  certify 305175781 6 29 [2, 2, 3, 3, 5, 7, 13, 31, 601]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert5, cert7, cert13, cert31, cert601, by simp⟩)
    (by decide +kernel)

private theorem cert466344409 : Nat.Prime 466344409 :=
  certify 466344409 7 29 [2, 2, 2, 3, 17, 31, 36871]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert17, cert31, cert36871, by simp⟩)
    (by decide +kernel)

private theorem cert469243451 : Nat.Prime 469243451 :=
  certify 469243451 2 29 [2, 5, 5, 13, 53, 53, 257]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert5, cert13, cert53, cert53, cert257, by simp⟩)
    (by decide +kernel)

private theorem cert917087137 : Nat.Prime 917087137 :=
  certify 917087137 5 30 [2, 2, 2, 2, 2, 3, 7, 7, 19, 31, 331]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert3, cert7, cert7, cert19, cert31, cert331, by simp⟩)
    (by decide +kernel)

private theorem cert1000433431 : Nat.Prime 1000433431 :=
  certify 1000433431 3 30 [2, 3, 3, 3, 3, 3, 5, 541, 761]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert3, cert3, cert3, cert5, cert541, cert761, by simp⟩)
    (by decide +kernel)

private theorem cert1168501183 : Nat.Prime 1168501183 :=
  certify 1168501183 3 31 [2, 3, 194750197]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert194750197, by simp⟩)
    (by decide +kernel)

private theorem cert1644512641 : Nat.Prime 1644512641 :=
  certify 1644512641 11 31 [2, 2, 2, 2, 2, 2, 2, 3, 5, 43, 19919]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert2, cert3, cert5, cert43, cert19919, by simp⟩)
    (by decide +kernel)

private theorem cert2343849413 : Nat.Prime 2343849413 :=
  certify 2343849413 2 32 [2, 2, 97, 967, 6247]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert97, cert967, cert6247, by simp⟩)
    (by decide +kernel)

private theorem cert2879800139 : Nat.Prime 2879800139 :=
  certify 2879800139 2 32 [2, 181, 733, 10853]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert181, cert733, cert10853, by simp⟩)
    (by decide +kernel)

private theorem cert2938723001 : Nat.Prime 2938723001 :=
  certify 2938723001 3 32 [2, 2, 2, 5, 5, 5, 131, 22433]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert5, cert5, cert5, cert131, cert22433, by simp⟩)
    (by decide +kernel)

private theorem cert5759600279 : Nat.Prime 5759600279 :=
  certify 5759600279 11 33 [2, 2879800139]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2879800139, by simp⟩)
    (by decide +kernel)

private theorem cert9993477157 : Nat.Prime 9993477157 :=
  certify 9993477157 7 34 [2, 2, 3, 13, 263, 243577]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert13, cert263, cert243577, by simp⟩)
    (by decide +kernel)

private theorem cert13080080081 : Nat.Prime 13080080081 :=
  certify 13080080081 3 34 [2, 2, 2, 2, 5, 71, 1433, 1607]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert5, cert71, cert1433, cert1607, by simp⟩)
    (by decide +kernel)

private theorem cert13624382047 : Nat.Prime 13624382047 :=
  certify 13624382047 5 34 [2, 3, 11, 17, 691, 17573]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert11, cert17, cert691, cert17573, by simp⟩)
    (by decide +kernel)

private theorem cert18007801759 : Nat.Prime 18007801759 :=
  certify 18007801759 17 35 [2, 3, 3, 1000433431]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert1000433431, by simp⟩)
    (by decide +kernel)

private theorem cert19350342553 : Nat.Prime 19350342553 :=
  certify 19350342553 7 35 [2, 2, 2, 3, 47, 17154559]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert47, cert17154559, by simp⟩)
    (by decide +kernel)

private theorem cert25085030513 : Nat.Prime 25085030513 :=
  certify 25085030513 3 35 [2, 2, 2, 2, 1229, 1275683]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert1229, cert1275683, by simp⟩)
    (by decide +kernel)

private theorem cert26983486273 : Nat.Prime 26983486273 :=
  certify 26983486273 5 35 [2, 2, 2, 2, 2, 2, 3, 19, 523, 14143]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert3, cert19, cert523, cert14143, by simp⟩)
    (by decide +kernel)

private theorem cert64704045557 : Nat.Prime 64704045557 :=
  certify 64704045557 2 36 [2, 2, 23, 31, 37, 613169]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert23, cert31, cert37, cert613169, by simp⟩)
    (by decide +kernel)

private theorem cert70160495113 : Nat.Prime 70160495113 :=
  certify 70160495113 5 37 [2, 2, 2, 3, 3, 3, 3, 15581, 6949]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert3, cert3, cert3, cert15581, cert6949, by simp⟩)
    (by decide +kernel)

private theorem cert105165106471 : Nat.Prime 105165106471 :=
  certify 105165106471 3 37 [2, 3, 3, 5, 1168501183]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert5, cert1168501183, by simp⟩)
    (by decide +kernel)

private theorem cert138222973561 : Nat.Prime 138222973561 :=
  certify 138222973561 11 38 [2, 2, 2, 3, 5, 7, 164551159]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert5, cert7, cert164551159, by simp⟩)
    (by decide +kernel)

private theorem cert332207361361 : Nat.Prime 332207361361 :=
  certify 332207361361 13 39 [2, 2, 2, 2, 3, 3, 5, 7, 23, 293, 9781]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert3, cert3, cert5, cert7, cert23, cert293, cert9781, by simp⟩)
    (by decide +kernel)

private theorem cert395950646197 : Nat.Prime 395950646197 :=
  certify 395950646197 2 39 [2, 2, 3, 3, 3, 7, 2311, 226631]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert3, cert7, cert2311, cert226631, by simp⟩)
    (by decide +kernel)

private theorem cert405811649819 : Nat.Prime 405811649819 :=
  certify 405811649819 2 39 [2, 238099, 852191]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert238099, cert852191, by simp⟩)
    (by decide +kernel)

private theorem cert734791904521 : Nat.Prime 734791904521 :=
  certify 734791904521 14 40 [2, 2, 2, 3, 5, 29, 211147099]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert5, cert29, cert211147099, by simp⟩)
    (by decide +kernel)

private theorem cert3154953194131 : Nat.Prime 3154953194131 :=
  certify 3154953194131 10 42 [2, 3, 5, 105165106471]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert105165106471, by simp⟩)
    (by decide +kernel)

private theorem cert3949510875139 : Nat.Prime 3949510875139 :=
  certify 3949510875139 2 42 [2, 3, 3, 197, 367, 3034859]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert197, cert367, cert3034859, by simp⟩)
    (by decide +kernel)

private theorem cert5196608121641 : Nat.Prime 5196608121641 :=
  certify 5196608121641 6 43 [2, 2, 2, 5, 13, 9993477157]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert5, cert13, cert9993477157, by simp⟩)
    (by decide +kernel)

private theorem cert8737481256739 : Nat.Prime 8737481256739 :=
  certify 8737481256739 2 43 [2, 3, 13, 37, 107, 28294769]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert13, cert37, cert107, cert28294769, by simp⟩)
    (by decide +kernel)

private theorem cert22125996444329 : Nat.Prime 22125996444329 :=
  certify 22125996444329 3 45 [2, 2, 2, 7, 29, 13624382047]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert7, cert29, cert13624382047, by simp⟩)
    (by decide +kernel)

private theorem cert86182788072221 : Nat.Prime 86182788072221 :=
  certify 86182788072221 2 47 [2, 2, 5, 7, 97, 3863, 1642843]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert5, cert7, cert97, cert3863, cert1642843, by simp⟩)
    (by decide +kernel)

private theorem cert1173607291276549 : Nat.Prime 1173607291276549 :=
  certify 1173607291276549 7 51 [2, 2, 3, 241, 405811649819]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert241, cert405811649819, by simp⟩)
    (by decide +kernel)

private theorem cert1183576566098753 : Nat.Prime 1183576566098753 :=
  certify 1183576566098753 5 51 [2, 2, 2, 2, 2, 2, 7, 29, 31, 2938723001]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert7, cert29, cert31, cert2938723001, by simp⟩)
    (by decide +kernel)

private theorem cert1648012040336791 : Nat.Prime 1648012040336791 :=
  certify 1648012040336791 3 51 [2, 3, 3, 5, 283, 64704045557]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert5, cert283, cert64704045557, by simp⟩)
    (by decide +kernel)

private theorem cert1655911223260781 : Nat.Prime 1655911223260781 :=
  certify 1655911223260781 2 51 [2, 2, 5, 599, 138222973561]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert5, cert599, cert138222973561, by simp⟩)
    (by decide +kernel)

private theorem cert2014250546320891 : Nat.Prime 2014250546320891 :=
  certify 2014250546320891 2 51 [2, 3, 5, 17, 3949510875139]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert17, cert3949510875139, by simp⟩)
    (by decide +kernel)

private theorem cert3959601301239169 : Nat.Prime 3959601301239169 :=
  certify 3959601301239169 14 52 [2, 2, 2, 2, 2, 2, 2, 3, 13, 17, 19, 14293, 171811]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert2, cert3, cert13, cert17, cert19, cert14293, cert171811, by simp⟩)
    (by decide +kernel)

private theorem cert7048176468568399 : Nat.Prime 7048176468568399 :=
  certify 7048176468568399 13 53 [2, 3, 3, 19, 37, 1187, 469243451]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert3, cert19, cert37, cert1187, cert469243451, by simp⟩)
    (by decide +kernel)

private theorem cert21261152595806269 : Nat.Prime 21261152595806269 :=
  certify 21261152595806269 2 55 [2, 2, 3, 1249, 1511, 4007, 234293]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert1249, cert1511, cert4007, cert234293, by simp⟩)
    (by decide +kernel)

private theorem cert143554218709131407 : Nat.Prime 143554218709131407 :=
  certify 143554218709131407 5 57 [2, 11, 2557, 23549, 108365261]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert11, cert2557, cert23549, cert108365261, by simp⟩)
    (by decide +kernel)

private theorem cert244905154120945177 : Nat.Prime 244905154120945177 :=
  certify 244905154120945177 5 58 [2, 2, 2, 3, 317, 1291, 2549, 9782083]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert317, cert1291, cert2549, cert9782083, by simp⟩)
    (by decide +kernel)

private theorem cert484563667343825089 : Nat.Prime 484563667343825089 :=
  certify 484563667343825089 7 59 [2, 2, 2, 2, 2, 2, 3, 3, 3, 17, 1013, 17729, 918469]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert3, cert3, cert3, cert17, cert1013, cert17729, cert918469, by simp⟩)
    (by decide +kernel)

private theorem cert625552508473588471 : Nat.Prime 625552508473588471 :=
  certify 625552508473588471 3 60 [2, 3, 5, 31, 67, 25654001, 391337]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert5, cert31, cert67, cert25654001, cert391337, by simp⟩)
    (by decide +kernel)

private theorem cert5079304643216687969 : Nat.Prime 5079304643216687969 :=
  certify 5079304643216687969 3 63 [2, 2, 2, 2, 2, 7, 7, 41, 41, 114161, 16880011]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert7, cert7, cert41, cert41, cert114161, cert16880011, by simp⟩)
    (by decide +kernel)

private theorem cert5138795381294456383 : Nat.Prime 5138795381294456383 :=
  certify 5138795381294456383 3 63 [2, 3, 23, 127, 127, 45233, 51041027]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert3, cert23, cert127, cert127, cert45233, cert51041027, by simp⟩)
    (by decide +kernel)

private theorem cert10646965346460852529 : Nat.Prime 10646965346460852529 :=
  certify 10646965346460852529 33 64 [2, 2, 2, 2, 3, 3, 3, 3, 7, 1173607291276549]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert3, cert3, cert3, cert3, cert7, cert1173607291276549, by simp⟩)
    (by decide +kernel)

private theorem cert19566123517737808021 : Nat.Prime 19566123517737808021 :=
  certify 19566123517737808021 6 65 [2, 2, 3, 3, 5, 17, 179, 191033, 186991531]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert5, cert17, cert179, cert191033, cert186991531, by simp⟩)
    (by decide +kernel)

private theorem cert88770666332610762169 : Nat.Prime 88770666332610762169 :=
  certify 88770666332610762169 11 67 [2, 2, 2, 3, 19, 73, 139, 3331, 5759600279]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert3, cert19, cert73, cert139, cert3331, cert5759600279, by simp⟩)
    (by decide +kernel)

private theorem cert1622337552083173402331 : Nat.Prime 1622337552083173402331 :=
  certify 1622337552083173402331 2 71 [2, 5, 7, 1583, 201781, 67429, 1076057]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert7, cert1583, cert201781, cert67429, cert1076057, by simp⟩)
    (by decide +kernel)

private theorem cert2395111327548913348181 : Nat.Prime 2395111327548913348181 :=
  certify 2395111327548913348181 3 72 [2, 2, 5, 13, 1307, 7048176468568399]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert5, cert13, cert1307, cert7048176468568399, by simp⟩)
    (by decide +kernel)

private theorem cert12567292335484050831661 : Nat.Prime 12567292335484050831661 :=
  certify 12567292335484050831661 13 74 [2, 2, 3, 3, 5, 7, 347, 12263431, 2343849413]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert5, cert7, cert347, cert12263431, cert2343849413, by simp⟩)
    (by decide +kernel)

private theorem cert751670559138758105956097 : Nat.Prime 751670559138758105956097 :=
  certify 751670559138758105956097 3 80 [2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 31, 37, 409, 1129, 25085030513]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert2, cert2, cert13, cert17, cert31, cert37, cert409, cert1129, cert25085030513, by simp⟩)
    (by decide +kernel)

private theorem cert6466800584382066040088701 : Nat.Prime 6466800584382066040088701 :=
  certify 6466800584382066040088701 2 83 [2, 2, 3, 3, 3, 5, 5, 2395111327548913348181]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert2, cert3, cert3, cert3, cert5, cert5, cert2395111327548913348181, by simp⟩)
    (by decide +kernel)

private theorem cert33899939683211028917156831 : Nat.Prime 33899939683211028917156831 :=
  certify 33899939683211028917156831 13 85 [2, 5, 641, 983, 2671, 2014250546320891]
    (by simp only [List.forall_mem_cons]; exact ⟨cert2, cert5, cert641, cert983, cert2671, cert2014250546320891, by simp⟩)
    (by decide +kernel)


variable {n : ℕ} (a : RatioCandidate n)
include a

private theorem not3959601301239169 : ¬ 3959601301239169 ∣ 7*n :=
  a.reject 3959601301239169 3 [2, 3] cert3959601301239169 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not166484861 : ¬ 166484861 ∣ 7*n :=
  a.reject 166484861 4 [2, 3, 3959601301239169] cert166484861 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not3959601301239169, by simp⟩)

private theorem not1622337552083173402331 : ¬ 1622337552083173402331 ∣ 7*n :=
  a.reject 1622337552083173402331 2 [2, 3] cert1622337552083173402331 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not21787 : ¬ 21787 ∣ 7*n :=
  a.reject 21787 8 [2, 3, 166484861, 1622337552083173402331] cert21787 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not166484861, a.not1622337552083173402331, by simp⟩)

private theorem not395950646197 : ¬ 395950646197 ∣ 7*n :=
  a.reject 395950646197 3 [2, 3] cert395950646197 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not1648012040336791 : ¬ 1648012040336791 ∣ 7*n :=
  a.reject 1648012040336791 3 [2, 3] cert1648012040336791 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not17351 : ¬ 17351 ∣ 7*n :=
  a.reject 17351 8 [2, 3, 21787, 395950646197, 1648012040336791] cert17351 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not21787, a.not395950646197, a.not1648012040336791, by simp⟩)

private theorem not6466800584382066040088701 : ¬ 6466800584382066040088701 ∣ 7*n :=
  a.reject 6466800584382066040088701 2 [2, 3] cert6466800584382066040088701 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not7908811 : ¬ 7908811 ∣ 7*n :=
  a.reject 7908811 5 [2, 3, 6466800584382066040088701] cert7908811 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not6466800584382066040088701, by simp⟩)

private theorem not127473943 : ¬ 127473943 ∣ 7*n :=
  a.reject 127473943 4 [2, 3] cert127473943 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not150332843 : ¬ 150332843 ∣ 7*n :=
  a.reject 150332843 4 [2, 3, 127473943] cert150332843 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not127473943, by simp⟩)

private theorem not917087137 : ¬ 917087137 ∣ 7*n :=
  a.reject 917087137 4 [2, 3] cert917087137 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not88770666332610762169 : ¬ 88770666332610762169 ∣ 7*n :=
  a.reject 88770666332610762169 2 [2, 3] cert88770666332610762169 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not751670559138758105956097 : ¬ 751670559138758105956097 ∣ 7*n :=
  a.reject 751670559138758105956097 2 [2, 3] cert751670559138758105956097 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not31 : ¬ 31 ∣ 7*n :=
  a.reject 31 22 [2, 3, 17351, 7908811, 150332843, 917087137, 88770666332610762169, 751670559138758105956097] cert31 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not17351, a.not7908811, a.not150332843, a.not917087137, a.not88770666332610762169, a.not751670559138758105956097, by simp⟩)

private theorem not19350342553 : ¬ 19350342553 ∣ 7*n :=
  a.reject 19350342553 4 [2, 3] cert19350342553 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not18007801759 : ¬ 18007801759 ∣ 7*n :=
  a.reject 18007801759 4 [2, 3] cert18007801759 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not86182788072221 : ¬ 86182788072221 ∣ 7*n :=
  a.reject 86182788072221 3 [2, 3, 18007801759] cert86182788072221 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not18007801759, by simp⟩)

private theorem not17950001 : ¬ 17950001 ∣ 7*n :=
  a.reject 17950001 5 [2, 3, 19350342553, 86182788072221] cert17950001 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not19350342553, a.not86182788072221, by simp⟩)

private theorem not5138795381294456383 : ¬ 5138795381294456383 ∣ 7*n :=
  a.reject 5138795381294456383 2 [2, 3] cert5138795381294456383 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not1183576566098753 : ¬ 1183576566098753 ∣ 7*n :=
  a.reject 1183576566098753 3 [2, 3, 5138795381294456383] cert1183576566098753 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not5138795381294456383, by simp⟩)

private theorem not2221 : ¬ 2221 ∣ 7*n :=
  a.reject 2221 10 [2, 3, 17950001, 1183576566098753] cert2221 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not17950001, a.not1183576566098753, by simp⟩)

private theorem not26983486273 : ¬ 26983486273 ∣ 7*n :=
  a.reject 26983486273 4 [2, 3] cert26983486273 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not1655911223260781 : ¬ 1655911223260781 ∣ 7*n :=
  a.reject 1655911223260781 3 [2, 3, 26983486273] cert1655911223260781 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not26983486273, by simp⟩)

private theorem not14686393 : ¬ 14686393 ∣ 7*n :=
  a.reject 14686393 5 [2, 3, 1655911223260781] cert14686393 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not1655911223260781, by simp⟩)

private theorem not21261152595806269 : ¬ 21261152595806269 ∣ 7*n :=
  a.reject 21261152595806269 2 [2, 3] cert21261152595806269 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not13080080081 : ¬ 13080080081 ∣ 7*n :=
  a.reject 13080080081 4 [2, 3, 21261152595806269] cert13080080081 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not21261152595806269, by simp⟩)

private theorem not5113 : ¬ 5113 ∣ 7*n :=
  a.reject 5113 9 [2, 3, 14686393, 13080080081] cert5113 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not14686393, a.not13080080081, by simp⟩)

private theorem not19566123517737808021 : ¬ 19566123517737808021 ∣ 7*n :=
  a.reject 19566123517737808021 2 [2, 3] cert19566123517737808021 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not21020917 : ¬ 21020917 ∣ 7*n :=
  a.reject 21020917 5 [2, 3, 19566123517737808021] cert21020917 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not19566123517737808021, by simp⟩)

private theorem not244905154120945177 : ¬ 244905154120945177 ∣ 7*n :=
  a.reject 244905154120945177 2 [2, 3] cert244905154120945177 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not5196608121641 : ¬ 5196608121641 ∣ 7*n :=
  a.reject 5196608121641 3 [2, 3, 244905154120945177] cert5196608121641 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not244905154120945177, by simp⟩)

private theorem not143554218709131407 : ¬ 143554218709131407 ∣ 7*n :=
  a.reject 143554218709131407 2 [2, 3] cert143554218709131407 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not484563667343825089 : ¬ 484563667343825089 ∣ 7*n :=
  a.reject 484563667343825089 2 [2, 3] cert484563667343825089 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not71 : ¬ 71 ∣ 7*n :=
  a.reject 71 18 [2, 3, 2221, 5113, 21020917, 5196608121641, 143554218709131407, 484563667343825089] cert71 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not2221, a.not5113, a.not21020917, a.not5196608121641, a.not143554218709131407, a.not484563667343825089, by simp⟩)

private theorem not734791904521 : ¬ 734791904521 ∣ 7*n :=
  a.reject 734791904521 3 [2, 3] cert734791904521 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not10646965346460852529 : ¬ 10646965346460852529 ∣ 7*n :=
  a.reject 10646965346460852529 2 [2, 3] cert10646965346460852529 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not6271 : ¬ 6271 ∣ 7*n :=
  a.reject 6271 9 [2, 3, 734791904521, 10646965346460852529] cert6271 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not734791904521, a.not10646965346460852529, by simp⟩)

private theorem not3154953194131 : ¬ 3154953194131 ∣ 7*n :=
  a.reject 3154953194131 3 [2, 3] cert3154953194131 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not239731 : ¬ 239731 ∣ 7*n :=
  a.reject 239731 6 [2, 3, 3154953194131] cert239731 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not3154953194131, by simp⟩)

private theorem not4760281 : ¬ 4760281 ∣ 7*n :=
  a.reject 4760281 5 [2, 3, 239731] cert4760281 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not239731, by simp⟩)

private theorem not12567292335484050831661 : ¬ 12567292335484050831661 ∣ 7*n :=
  a.reject 12567292335484050831661 2 [2, 3] cert12567292335484050831661 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not19531 : ¬ 19531 ∣ 7*n :=
  a.reject 19531 8 [2, 3, 4760281, 12567292335484050831661] cert19531 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not4760281, a.not12567292335484050831661, by simp⟩)

private theorem not33899939683211028917156831 : ¬ 33899939683211028917156831 ∣ 7*n :=
  a.reject 33899939683211028917156831 2 [2, 3] cert33899939683211028917156831 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not12207031 : ¬ 12207031 ∣ 7*n :=
  a.reject 12207031 5 [2, 3, 33899939683211028917156831] cert12207031 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not33899939683211028917156831, by simp⟩)

private theorem not305175781 : ¬ 305175781 ∣ 7*n :=
  a.reject 305175781 4 [2, 3] cert305175781 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not466344409 : ¬ 466344409 ∣ 7*n :=
  a.reject 466344409 4 [2, 3] cert466344409 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not1644512641 : ¬ 1644512641 ∣ 7*n :=
  a.reject 1644512641 4 [2, 3] cert1644512641 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not332207361361 : ¬ 332207361361 ∣ 7*n :=
  a.reject 332207361361 3 [2, 3] cert332207361361 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not8737481256739 : ¬ 8737481256739 ∣ 7*n :=
  a.reject 8737481256739 3 [2, 3] cert8737481256739 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not70160495113 : ¬ 70160495113 ∣ 7*n :=
  a.reject 70160495113 3 [2, 3] cert70160495113 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not22125996444329 : ¬ 22125996444329 ∣ 7*n :=
  a.reject 22125996444329 3 [2, 3, 70160495113] cert22125996444329 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not70160495113, by simp⟩)

private theorem not625552508473588471 : ¬ 625552508473588471 ∣ 7*n :=
  a.reject 625552508473588471 2 [2, 3] cert625552508473588471 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

private theorem not5079304643216687969 : ¬ 5079304643216687969 ∣ 7*n :=
  a.reject 5079304643216687969 2 [2, 3] cert5079304643216687969 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, by simp⟩)

theorem not5 : ¬ 5 ∣ 7*n :=
  a.reject 5 46 [2, 3, 31, 71, 6271, 19531, 12207031, 305175781, 466344409, 1644512641, 332207361361, 8737481256739, 22125996444329, 625552508473588471, 5079304643216687969] cert5 (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨a.not2, a.not3, a.not31, a.not71, a.not6271, a.not19531, a.not12207031, a.not305175781, a.not466344409, a.not1644512641, a.not332207361361, a.not8737481256739, a.not22125996444329, a.not625552508473588471, a.not5079304643216687969, by simp⟩)

end RatioCandidate
end Abundancy

open Abundancy

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H4_R1.H2 := by
  intro n pos lim odd ht eq
  have a : RatioCandidate n := ⟨pos,lim,eq,odd,ht⟩
  apply a.not5
  rw [← eq]
  exact dvd_mul_right _ _
