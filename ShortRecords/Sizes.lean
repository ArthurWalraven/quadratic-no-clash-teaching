import ShortRecords.Demands

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

def samples (q : ℕ) := (levels q)^3
def High (q M : ℕ) := samples q * q ≤ M * unitLog q

variable {q k M n x : ℕ}

theorem levels_ge (hq : 2 ≤ q) : 2 ≤ levels q := by
  unfold levels
  exact le_trans (by decide : 2 ≤ 2^2) (Nat.pow_le_pow_left hq _)

theorem unit_pos (hq : 2 ≤ q) : 0 < unitLog q :=
  Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hq)

theorem levels_pow (q : ℕ) : levels q ≤ 2^unitLog q := by
  rw [unitLog,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem pow_clog (hq : 2 ≤ q) : 2^Nat.clog 2 q ≤ 2*q := by
  have hp := Nat.clog_pos (b := 2) (by decide) hq
  have hb := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hq
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hp, pow_succ]
  omega

theorem pow_unit (hq : 2 ≤ q) : 2^unitLog q ≤ (levels q)^2 := by
  rw [unitLog,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((pow_clog hq).trans (by rw [levels,sq];gcongr)) _

theorem pow_add_one (hk : 2 ≤ k) (hx : x ≤ k^n) : x+1 ≤ k^(n+1) := by
  rw [pow_succ]
  have hu : 0 < k^n := pow_pos (by omega) _
  exact (show x+1 ≤ k^n*2 by omega).trans (Nat.mul_le_mul_left _ hk)

theorem word_bound (hk : 2 ≤ k) : (k^5+1)^k + 1 ≤ k^(7*k) := by
  have hu : k^5+1 ≤ k^6 := pow_add_one hk le_rfl
  have ht := Nat.pow_le_pow_left hu k
  rw [← pow_mul] at ht
  exact (pow_add_one hk ht).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem pointer_bound (hk : 2 ≤ k) : k^3*(k+1) ≤ k^5 := by
  have ht : k+1 ≤ k^2 := pow_add_one (n := 1) hk (by simp)
  exact (Nat.mul_le_mul_left _ ht).trans (by rw [← pow_add])

theorem letter_bound (hk : 2 ≤ k) : k^3*(k*k^5)+1 ≤ k^10 := by
  apply pow_add_one (n := 9) hk
  rw [← pow_succ',← pow_add]

theorem probe_bound (hk : 2 ≤ k) : k^3*(k*(k*k^5))+1 ≤ k^11 := by
  apply pow_add_one (n := 10) hk
  rw [← pow_succ',← pow_succ',← pow_add]

theorem high_le (hq : 2 ≤ q) (hu : unitLog q ≤ q) (hm : High q M) : samples q ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  exact le_trans hm (Nat.mul_le_mul_left _ hu)

theorem samples_pos (hq : 2 ≤ q) : 0 < samples q :=
  pow_pos ((by decide : 0 < 2).trans_le (levels_ge hq)) _

theorem Report.small (hq : 2 ≤ q) (hu : unitLog q ≤ q) (hm : High q M) :
    cost q (versions q) (samples q) M ≤ (levels q)^(100*M) := by
  let k := levels q
  let N := samples q
  have hk : 2 ≤ k := levels_ge hq
  have hkp : 0 < k := by omega
  have hn : N ≤ M := high_le hq hu hm
  have hm' : 0 < M := (samples_pos hq).trans_le hn
  have hk' : k*k ≤ M := by
    rw [← sq]
    exact (Nat.pow_le_pow_right hkp (by decide : 2 ≤ 3)).trans hn
  have hbit : 2^(q*N) ≤ k^(2*M) := by
    rw [Nat.mul_comm q N]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ?_
    rw [Nat.mul_comm M, pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (pow_unit hq) _
  have hw : ((k^5+1)^k + 1)^k ≤ k^(7*M) := by
    refine (Nat.pow_le_pow_left (word_bound hk) k).trans ?_
    rw [← pow_mul,Nat.mul_assoc]
    exact Nat.pow_le_pow_right hkp (Nat.mul_le_mul_left 7 hk')
  have hp : (N*(k*(k*k^5))+1)^M ≤ k^(11*M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (probe_bound hk) _
  have hn' : (N*(k+1))^N ≤ k^(5*M) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (pointer_bound hk) _).trans
      (Nat.pow_le_pow_right (by positivity) hn)
  have hl : (N*(k*k^5)+1)^(4*M) ≤ k^(10*(4*M)) := by
    rw [pow_mul k 10]
    exact Nat.pow_le_pow_left (letter_bound hk) _
  have hh : k*2 ≤ k^2 := by rw [sq];gcongr
  refine (Nat.mul_le_mul hh (Nat.mul_le_mul hw (Nat.mul_le_mul hp (Nat.mul_le_mul hbit
    (Nat.mul_le_mul hn' hl))))).trans ?_
  change _ ≤ k^_
  simp only [← pow_add]
  exact Nat.pow_le_pow_right hkp (by omega)

theorem small_suffixes (hq : 2 ≤ q) (hu : unitLog q ≤ q)
    {D : Set (Streams q (versions q) (samples q))}
    (h : ∀ S ∈ D, ¬High q #(allPaid S)) :
    Cover D settledList (2^(16*(samples q*q))) := by
  let k := levels q
  let N := samples q
  let M := N*q/unitLog q
  have hk : 2 ≤ k := levels_ge hq
  have hm (S) (hs : S ∈ D) : #(allPaid S) ≤ M :=
    (Nat.le_div_iff_mul_le (unit_pos hq)).mpr (le_of_not_ge (h S hs))
  apply (settledList_cover hm).weaken
  have hp : (N*(k+1))^N ≤ 2^(5*(N*q)) := by
    calc
      _ ≤ ((2^unitLog q)^5)^N :=
        Nat.pow_le_pow_left ((pointer_bound hk).trans (Nat.pow_le_pow_left (levels_pow _) _)) _
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.mul_comm (unitLog q),Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
  have hl : (N*(k*k^5)+1)^M ≤ 2^(10*(N*q)) := by
    calc
      _ ≤ ((2^unitLog q)^10)^M :=
        Nat.pow_le_pow_left ((letter_bound hk).trans (Nat.pow_le_pow_left (levels_pow _) _)) _
      _ ≤ _ := by
        rw [← pow_mul,← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.mul_comm (unitLog q),Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  refine (Nat.mul_le_mul le_rfl (Nat.mul_le_mul hp hl)).trans ?_
  change 2^(q*N) * _ ≤ 2^(16*(N*q))
  rw [← pow_add,← pow_add,Nat.mul_comm q]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ShortRecords
