import ShortRecords.Colors

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {α : Type} {W V : Finset α} {f : α → ℕ} {u X B : ℕ}

def Bands (W : Finset α) (f : α → ℕ) (u X B : ℕ) :=
  ∀ V ⊆ W, ∀ M t : ℕ, 0 < t → (t = 1 ∨ X*t^2 ≤ M) → X ≤ M*u →
    (∀ x ∈ V, M ≤ f x ∧ f x ≤ 4*M) → #V*t ≤ B

theorem Bands.upper (h : Bands W f u X B) (hu : 0 < u) (n t : ℕ)
    (ht : 0 < t) (hs : V ⊆ W) (hf : ∀ x ∈ V, X*t^2 ≤ f x ∧ f x < X*t^2*4^n) :
    #V*t ≤ 2*B := by
  induction n generalizing V t with
  | zero =>
    have hv : V = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hl,hh⟩ := hf x hx
      simp only [pow_zero,mul_one] at hh
      omega
    simp [hv]
  | succ n ih =>
    let p : α → Prop := fun x => f x ≤ 4*(X*t^2)
    let L := V.filter p
    let H := V.filter fun x => ¬ p x
    have hc : #L + #H = #V := card_filter_add_card_filter_not _
    have hl : #L*t ≤ B := by
      apply h L ((filter_subset _ _).trans hs) (X*t^2) t ht (Or.inr le_rfl)
      · exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos ht _)) (Nat.le_mul_of_pos_right _ hu)
      exact fun x hx => ⟨(hf x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    have hh : #H*(2*t) ≤ 2*B := by
      apply ih _ (by positivity) ((filter_subset _ _).trans hs)
      intro x hx
      have hh := (hf x (mem_filter.mp hx).1).2
      have he : X*(2*t)^2 = 4*(X*t^2) := by ring
      rw [he]
      refine ⟨le_of_not_ge (mem_filter.mp hx).2,?_⟩
      convert hh using 1
      ring
    rw [← hc,add_mul]
    rw [show #H*(2*t) = 2*(#H*t) by ring] at hh
    omega

theorem Bands.total (h : Bands W f u X B) (hu : 0 < u) (hx : 0 < X) (n H : ℕ)
    (hh : 0 < H) (hscale : u ≤ H*4^n) (hs : V ⊆ W)
    (hf : ∀ x ∈ V, X*H ≤ f x * u) : #V ≤ (n+2)*B := by
  induction n generalizing V H with
  | zero =>
    simp only [pow_zero,mul_one] at hscale
    let b := V.sup f
    have hh' (x) (hx' : x ∈ V) : X*1^2 ≤ f x ∧ f x < X*1^2*4^b := by
      simp only [one_pow,mul_one]
      constructor
      · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left X hscale).trans (hf _ hx')) hu
      · exact lt_of_le_of_lt (le_sup hx') <| (Nat.lt_pow_self (by decide : 1 < 4)).trans_le
          (Nat.le_mul_of_pos_left _ hx)
    simpa using h.upper hu b 1 (by decide) hs hh'
  | succ n ih =>
    let p : α → Prop := fun x => f x * u ≤ 4*(X*H)
    let L := V.filter p
    let T := V.filter fun x => ¬ p x
    have hc : #L + #T = #V := card_filter_add_card_filter_not _
    have hl : #L ≤ B := by
      rcases L.eq_empty_or_nonempty with h0|hn
      · simp [h0]
      obtain ⟨x,hx',hm⟩ := L.exists_min_image f hn
      have hxm := hf x (mem_filter.mp hx').1
      rw [← Nat.mul_one #L]
      apply h L ((filter_subset _ _).trans hs) (f x) 1 (by decide) (Or.inl rfl)
        ((Nat.le_mul_of_pos_right X hh).trans hxm)
      intro y hy
      refine ⟨hm _ hy, Nat.le_of_mul_le_mul_right ?_ hu⟩
      rw [Nat.mul_assoc]
      exact le_trans (mem_filter.mp hy).2 (Nat.mul_le_mul_left _ hxm)
    have ht : #T ≤ (n+2)*B := by
      apply ih (4*H) (by positivity) _ ((filter_subset _ _).trans hs)
      · intro x hx'
        rw [show X*(4*H) = 4*(X*H) by ring]
        exact le_of_not_ge (mem_filter.mp hx').2
      · convert hscale using 1
        ring
    rw [← hc]
    nlinarith

variable {q C R r L : ℕ} {K : Type} [Field K] [NeZero q] [NeZero L]
  {A : Law q (versions q) R r L K} {e : Bool} {V : Finset (Word q (versions q))}
  {S : Streams q (versions q) (samples q)}

def anchorCount (q C : ℕ) := (dim q+2)*(800*C*q) + 1

theorem Held.reduced (h : Held A V S e) (hq : 2 ≤ q) (hn : #V ≤ levels q)
    (hg : Regular (q := q) C A.pass A.color) (hv : anchorCount q C ≤ #V)
    {w : Word q (versions q)} (hw : w ∈ V) (ht : ∀ x ∈ V, tip x ≤ tip w) :
    ¬ High q #(allPaid (cut S (tip w))) := by
  let f := fun x : Word q (versions q) => #(allPaid (cut S (tip x)))
  have hb : Bands V f (unitLog q) (samples q * q) (800*C*q) := by
    intro W hW M t ht' hM hu hf
    rcases W.eq_empty_or_nonempty with h0|h₀
    · simp [h0]
    obtain ⟨x,hx,hmin⟩ := W.exists_min_image tip h₀
    obtain ⟨y,hy,hmax⟩ := W.exists_max_image tip h₀
    have hl := (hf y hy).1
    have hh : High q (f y) := hu.trans (Nat.mul_le_mul_right _ hl)
    exact (h.mono hW).band ((card_le_card hW).trans hn) hmin hmax (h.uniform (hW hy))
      ((hf x hx).2.trans (Nat.mul_le_mul_left _ hl)) rfl ht'
      (hM.imp_right (fun h => h.trans hl)) (hg (f y) (allPaid_card _) hh)
  intro hh
  have he : unitLog q ≤ 1*4^(dim q) := by
    rw [one_mul]
    exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  have hc := hb.total (unit_pos hq) (Nat.mul_pos (samples_pos hq) (by omega))
    (dim q) 1 (by decide) he (Subset.refl V) (by
      intro x hx
      rw [mul_one]
      exact le_trans hh (Nat.mul_le_mul_right _ (paid_mono (ht _ hx) (h.uniform hw))))
  exact (not_lt_of_ge hc) hv

end ShortRecords
