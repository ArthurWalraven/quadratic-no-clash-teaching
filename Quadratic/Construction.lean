import Quadratic.Counts.Oracle
import Quadratic.Encode.Packet

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

theorem name_count {k : ℕ} {F : Type} [Fintype F] (hk : 2 ≤ k)
    (hf : Fintype.card F = 2^(k^2)) : Fintype.card (Name k F) ≤ k^(k^4) := by
  unfold Name
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,hf,←pow_add,←pow_mul]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans (Nat.pow_le_pow_left hk _)
  rw [show (k^2+k^2)*k = 2*k^3 by ring,pow_succ' k 3]
  exact Nat.mul_le_mul_right _ hk

theorem parameters {n : ℕ} {K : Type} [Fintype K] (hn : 2^64 ≤ n)
    (hk : Fintype.card K ≤ (depth n)^61) :
    Room n (n^2) (copies n) ((depth n)^6) (batch n) (width n) (bits n) K := by
  have hn' : 32768 ≤ n := (by decide : 32768 ≤ 2^64).trans hn
  have hnq : n ≤ n^2 := le_self_pow₀ (by omega) (by decide)
  have hq : 32768 ≤ n^2 := hn'.trans hnq
  have hqk : n^2 ≤ depth n := le_self_pow₀ (by omega) (by decide)
  have htwo : 2 ≤ depth n := by omega
  have hu : 0 < bits n := Nat.clog_pos (by decide) htwo
  have hfit : anchors (n^2) ≤ depth n := by
    rw [depth,sq (n^2)]
    exact Nat.mul_le_mul_right _ hq
  have hw : width n = batch n * bits n := pow_succ _ 2
  have hs := polylog n hn
  have hl : batch n ≤ depth n := by
    have h₁ : batch n ≤ width n := hw.symm ▸ Nat.le_mul_of_pos_right _ hu
    exact h₁.trans ((Nat.le_mul_of_pos_right _ hu).trans (hs.trans (hnq.trans hqk)))
  exact ⟨⟨htwo,rfl,hqk,hfit,rfl,Nat.le_pow_clog (by decide) _,rfl,hl⟩,rfl,hw,hs,hk⟩

theorem rules_of (h : MasksGoal) (ho : OffsetsGoal) : RulesGoal := by
  obtain ⟨B,C,hb,h⟩ := h
  obtain ⟨a,ha⟩ := ho B C hb
  refine ⟨Encode.cost B a 1,Encode.cost_pos B a,?_⟩
  filter_upwards [h,eventually_ge_atTop (2^64 : ℕ)] with n hm hn
  obtain ⟨K,hK,iK,hk,D,hd⟩ := hm
  intro F hF iF hf
  have room := parameters hn hk
  have hf' := name_count room.counts.two hf
  obtain ⟨c,hc⟩ := Counts.pressure room.counts hf' hd
  obtain ⟨p,hp⟩ := Counts.oracle room.counts hf' hk hd
  have : NeZero n := ⟨(lt_of_lt_of_le (by decide : 0 < 2^64) hn).ne'⟩
  have : NeZero (batch n) := ⟨room.counts.lpos.ne'⟩
  have : NeZero (width n) := ⟨(room.upos.trans_le room.within).ne'⟩
  let A : Tests n (n^2) (copies n) (batch n) (width n) F K := ⟨D,c,p⟩
  exact ⟨A.rule hd.quota,Encode.short (A := A) (a := a) room hb hd (ha D hd) hc hp⟩

end Quadratic

end
