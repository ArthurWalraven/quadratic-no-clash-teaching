import MutualTests.Feature

/-!
# Choosing the path after seeing the labeling

The sampled set `S` includes the observed negatives. The set `A` consists
of the observed positives, even below an erasure. Some raw positives outside
`A` may already have been replaced by zero. No other error is allowed.
-/

open Finset NQT

namespace MutualTests

variable {σ : Params} {k m h : ℕ} {T : Finset (Rec k m)}

def Encoded (T : Finset (Rec k m)) (h : ℕ) (r : Pt σ m h) (S A : Finset (Pt σ m h)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ z ∈ S, ∃ P : Rec k m, Rec.ht P ≤ h ∧
    ∀ c ∈ S, predict T P (feature T h a b z c) = recd σ T h r c ∨
      predict T P (feature T h a b z c) = none ∧ c ∉ A

private def child (v : Grp σ m h) (S : Finset (Pt σ m (h + 1))) :=
  univ.filter fun c => ptMk v c ∈ S

private theorem mem_child {v : Grp σ m h} {S : Finset (Pt σ m (h + 1))} {c : Pt σ m h} :
    c ∈ child v S ↔ ptMk v c ∈ S := by simp [child]

private theorem child_mono (v : Grp σ m h) {A S : Finset (Pt σ m (h + 1))}
    (ha : A ⊆ S) : child v A ⊆ child v S :=
  fun _ hc => mem_child.2 (ha (mem_child.1 hc))

section Step

variable (hT : IsRecTree T) (hk : h < k)
    {v U V W : Grp σ m h} {y a b z : Pt σ m h} {S A : Finset (Pt σ m (h + 1))}

include hT hk

private theorem enter_data
    (ih : Encoded T h y (child v S) (child v A)) :
    Encoded T (h + 1) (ptMk v y) S A := by
  obtain ⟨a, ha, b, hb, z, hz, P, hP, hfit⟩ := ih
  refine ⟨_, mem_child.1 ha, _, mem_child.1 hb, _, mem_child.1 hz,
    P, hP.trans (Nat.le_succ h), ?_⟩
  intro p hp
  obtain ⟨D, c, rfl⟩ := exists_ptMk p
  by_cases hd : D = v
  · subst D
    rw [feature_inner, recd_mk_self]
    simpa only [mem_child] using hfit c (mem_child.2 hp)
  · left
    rw [feature_outer hd, predict_side hT hk hP]
    exact side_of_ne a y c hd

private theorem enter_copy {x : Pt σ m h} {g : Fin m}
    (hr : role v U = some (some (x, g))) (hall : ∀ p ∈ A, ptFst p = U)
    (ih : Encoded T h x (child U S) (child U A)) :
    Encoded T (h + 1) (ptMk v y) S A := by
  obtain ⟨a, ha, b, hb, z, hz, P, hP, hfit⟩ := ih
  refine ⟨_, mem_child.1 ha, _, mem_child.1 hb, _, mem_child.1 hz,
    Rec.snoc P h g, (Rec.ht_snoc hP hk).le, ?_⟩
  intro p hp
  obtain ⟨D, c, rfl⟩ := exists_ptMk p
  by_cases hd : D = U
  · subst D
    rw [feature_inner, predict_inner_jump hT hk hP, recd_mk_copy y c hr]
    rcases hfit c (mem_child.2 hp) with he | ⟨he, hn⟩
    · exact .inl (congrArg (fun o => ext T o h g) he)
    · exact .inr ⟨by rw [he]; rfl, fun hc => hn (mem_child.2 hc)⟩
  · right
    rw [feature_outer hd, predict_side_jump hT hk]
    exact ⟨rfl, fun hc => hd (hall _ hc)⟩

private theorem stop_with_center (hv : ∀ c, ptMk v c ∉ A)
    (ha : ptMk U a ∈ A) (hb : ptMk V b ∈ A) (hz : ptMk W z ∈ S) (hne : U ≠ V)
    (he : ∀ D c, stop T U V W D a c = side T v D a c) :
    Encoded T (h + 1) (ptMk v y) S A := by
  refine ⟨_, ha, _, hb, _, hz, Rec.emp, by simp, ?_⟩
  intro p hp
  obtain ⟨D, c, rfl⟩ := exists_ptMk p
  rw [predict_empty hT hk, feature_split hne, he]
  by_cases hd : D = v
  · subst D
    exact .inr ⟨by simp [side], hv c⟩
  · exact .inl (side_of_ne a y c hd)

private theorem stop_at_split (hAS : A ⊆ S) (hv : ∀ c, ptMk v c ∉ A)
    (hpos : ∀ p ∈ A, recd σ T (h + 1) (ptMk v y) p ≠ none)
    (ha : ptMk U a ∈ A) (hb : ptMk V b ∈ A) (hne : U ≠ V) :
    Encoded T (h + 1) (ptMk v y) S A := by
  by_cases hp : ∀ p ∈ A, ∀ q ∈ A, role (ptFst p) (ptFst q) ≠ none
  · have huv : role U V ≠ none := hp _ ha _ hb
    by_cases hc : ∃ c, ptMk v c ∈ S
    · obtain ⟨z, hz⟩ := hc
      have hvu : v ≠ U := by rintro rfl; exact hv a ha
      apply stop_with_center hT hk hv ha hb hz hne
      intro D c
      rw [stop, if_neg huv, if_pos hvu]
    · refine ⟨_, ha, _, hb, _, hAS ha, Rec.emp, by simp, ?_⟩
      intro p hps
      obtain ⟨D, c, rfl⟩ := exists_ptMk p
      have hd : D ≠ v := by rintro rfl; exact hc ⟨c, hps⟩
      rw [predict_empty hT hk, feature_split hne, stop, if_neg huv, if_neg (not_not.mpr rfl)]
      by_cases hline : role U D ≠ none ∧ role V D ≠ none
      · rw [if_pos hline]
        exact .inl (line_prediction hne huv (role_ne_none_of_recd_mk (hpos _ ha))
          (role_ne_none_of_recd_mk (hpos _ hb)) hd hline.1 hline.2 a y c)
      · rw [if_neg hline]
        exact .inr ⟨rfl, fun hpa => hline ⟨hp _ ha _ hpa, hp _ hb _ hpa⟩⟩
  · push Not at hp
    obtain ⟨p, hp, q, hq, hpq⟩ := hp
    obtain ⟨X, x, rfl⟩ := exists_ptMk p
    obtain ⟨Y, u, rfl⟩ := exists_ptMk q
    simp only [ptFst_mk] at hpq
    have hxy : X ≠ Y := by rintro rfl; simp at hpq
    rcases exists_midpoint (role_ne_none_of_recd_mk (hpos _ hp))
        (role_ne_none_of_recd_mk (hpos _ hq)) hpq with he | he
    · apply stop_with_center hT hk hv hp hq (hAS hp) hxy
      intro D c
      rw [stop, if_pos hpq, he]
    · apply stop_with_center hT hk hv hp hq (hAS hq) hxy
      intro D c
      rw [stop, if_pos hpq, he]

end Step

/-- Two positive anchors and one sampled location determine a template for
every nonzero trace. Only the answer-table path remains unspecified. -/
theorem encode (hT : IsRecTree T) :
    ∀ {h : ℕ}, h ≤ k → ∀ (r : Pt σ m h) (S A : Finset (Pt σ m h)),
      A ⊆ S → A.Nonempty → (∀ c ∈ A, recd σ T h r c ≠ none) → Encoded T h r S A := by
  intro h
  induction h with
  | zero =>
    intro hk r S A hAS hA hpos
    obtain ⟨a, ha⟩ := hA
    have he : r = a := by
      by_contra hn
      exact hpos a ha (recd_zero_of_ne T hn)
    subst r
    refine ⟨_, ha, _, ha, _, hAS ha, Rec.emp, by simp, ?_⟩
    intro c _
    left
    rw [predict_empty hT hk, feature]
  | succ h ih =>
    intro hk r S A hAS hA hpos
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    by_cases hd : ∃ c, ptMk v c ∈ A
    · obtain ⟨c, hc⟩ := hd
      apply enter_data hT hk
      apply ih (Nat.le_of_succ_le hk) y _ _ (child_mono v hAS) ⟨c, mem_child.2 hc⟩
      intro x hx
      rw [← recd_mk_self T v]
      exact hpos _ (mem_child.1 hx)
    push Not at hd
    obtain ⟨p, hp⟩ := hA
    obtain ⟨U, a, rfl⟩ := exists_ptMk p
    by_cases hall : ∀ q ∈ A, ptFst q = U
    · have hact := role_ne_none_of_recd_mk (hpos _ hp)
      rcases hr : role v U with _ | _ | ⟨x, g⟩
      · exact absurd hr hact
      · have he := role_eq_some_none.1 hr
        subst U
        exact absurd hp (hd a)
      · apply enter_copy hT hk hr hall
        apply ih (Nat.le_of_succ_le hk) x _ _ (child_mono U hAS) ⟨a, mem_child.2 hp⟩
        intro c hc
        have hne := hpos _ (mem_child.1 hc)
        rw [recd_mk_copy y c hr] at hne
        exact ne_none_of_ext_ne_none hne
    push Not at hall
    obtain ⟨q, hq, hne⟩ := hall
    obtain ⟨V, b, rfl⟩ := exists_ptMk q
    exact stop_at_split hT hk hAS hd hpos hp hq hne.symm

end MutualTests
