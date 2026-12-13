import MutualTests.Teaching
import NearQuadraticTeaching.Shatter

/-!
# Decoding with three sampled locations

At a split, two nonadjacent positive children determine at most two centers.
On a line, a third location either identifies the center or signals that it
was not sampled. The decoder only needs to inspect one answer-table path
after the three locations are fixed.
-/

open Finset NQT

namespace MutualTests

variable {σ : Params} {k m : ℕ}

/-- A one in a copy block at level `h` carries a record of height `h + 1`. -/
theorem side_record {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h < k)
    {v B : Grp σ m h} {y c : Pt σ m h} (hB : B ≠ v) {w : Rec k m}
    (hw : recd σ T (h + 1) (v, y) (B, c) = some w) :
    w ∈ T ∧ w ≠ Rec.emp ∧ Rec.ht w = h + 1 := by
  rw [recd_succ] at hw
  rcases hr : role v B with _ | _ | ⟨x, g⟩
  · rw [hr] at hw; cases hw
  · exact absurd (role_eq_some_none.1 hr) hB
  · rw [hr] at hw
    obtain ⟨w₀, hw₀, hmem, rfl⟩ := ext_eq_some.1 hw
    have := recd_mem hT (Nat.le_of_lt hk) hw₀
    exact ⟨hmem, Rec.snoc_ne_emp hk, Rec.ht_snoc this.2 hk⟩

variable {T : Finset (Rec k m)} {h : ℕ}

noncomputable def side (T : Finset (Rec k m)) (v D : Grp σ m h) (y c : Pt σ m h) :
    Option (Rec k m) :=
  if D = v then none else recd σ T (h + 1) (v, y) (D, c)

theorem side_of_ne {v D : Grp σ m h} (y y' c : Pt σ m h) (hne : D ≠ v) :
    side T v D y c = recd σ T (h + 1) (v, y') (D, c) := by
  rw [side, if_neg hne]
  exact recd_succ_of_ne y y' c hne

theorem side_mem (hT : IsRecTree T) (hk : h < k)
    {v D : Grp σ m h} {y c : Pt σ m h} {w : Rec k m} (hw : side T v D y c = some w) :
    w ∈ T ∧ w ≠ Rec.emp ∧ Rec.ht w = h + 1 := by
  unfold side at hw
  split_ifs at hw with he
  exact side_record hT hk he hw

/-- At a stop, `U` and `V` are distinct children with observed positives.
For a line stop `W = U` indicates that the center is unsampled. -/
noncomputable def stop (T : Finset (Rec k m)) (U V W D : Grp σ m h)
    (a c : Pt σ m h) : Option (Rec k m) :=
  if role U V = none then side T (midpoint U V W) D a c
  else if W ≠ U then side T W D a c
  else if role U D ≠ none ∧ role V D ≠ none then
    side T (if D = U then V else U) D a c
  else none

theorem stop_mem (hT : IsRecTree T) (hk : h < k)
    {U V W D : Grp σ m h} {a c : Pt σ m h} {w : Rec k m}
    (hw : stop T U V W D a c = some w) : w ∈ T ∧ w ≠ Rec.emp ∧ Rec.ht w = h + 1 := by
  unfold stop at hw
  split_ifs at hw <;> exact side_mem hT hk hw

/-- Away from the unsampled center all sampled children on the line carry
the same copy, including the two anchor children. -/
theorem line_prediction {U V v D : Grp σ m h}
    (hne : U ≠ V) (huv : role U V ≠ none)
    (huv' : role v U ≠ none) (hvv' : role v V ≠ none)
    (hd : D ≠ v) (hu : role U D ≠ none) (hv : role V D ≠ none)
    (a y c : Pt σ m h) :
    side T (if D = U then V else U) D a c = recd σ T (h + 1) (v, y) (D, c) := by
  obtain ⟨⟨x, g⟩, hl⟩ := line_of_active huv hne
  have hc := line_of_common hl hne (active_symm huv') (active_symm hvv')
  have hp := line_of_common hl hne hu hv
  have hr := role_of_line (hc.symm.trans hp) hd.symm
  have he : D ≠ (if D = U then V else U) := by
    split_ifs with hdu
    · exact hdu ▸ hne
    · exact hdu
  have hline : Line (x, g) (if D = U then V else U) D := by
    split
    · exact hl.symm.trans hp
    · exact hp
  rw [side, if_neg he, recd_succ_of_role_copy a c (role_of_line hline he.symm),
    recd_succ_of_role_copy y c hr]

/-- A fixed triple of sampled locations gives each location a record or
a constant zero. Along the common prefix of the first two anchors we use
the corresponding side entries. -/
noncomputable def feature (T : Finset (Rec k m)) :
    (h : ℕ) → Pt σ m h → Pt σ m h → Pt σ m h → Pt σ m h → Option (Rec k m)
  | 0, a, _, _, c => recd σ T 0 a c
  | h + 1, (U, a), (V, b), (W, z), (D, c) =>
    if U = V then
      if D = U then feature T h a b z c else side T U D a c
    else stop T U V W D a c

@[simp] theorem feature_inner {v : Grp σ m h} {a b z c : Pt σ m h} :
    feature T (h + 1) (ptMk v a) (ptMk v b) (ptMk v z) (ptMk v c) =
      feature T h a b z c := by rw [ptMk, ptMk, ptMk, ptMk, feature, if_pos rfl, if_pos rfl]

theorem feature_outer {v D : Grp σ m h} {a b z c : Pt σ m h} (hd : D ≠ v) :
    feature T (h + 1) (ptMk v a) (ptMk v b) (ptMk v z) (ptMk D c) =
      side T v D a c := by rw [ptMk, ptMk, ptMk, ptMk, feature, if_pos rfl, if_neg hd]

theorem feature_split {U V W D : Grp σ m h} {a b z c : Pt σ m h} (hne : U ≠ V) :
    feature T (h + 1) (ptMk U a) (ptMk V b) (ptMk W z) (ptMk D c) =
      stop T U V W D a c := by rw [ptMk, ptMk, ptMk, ptMk, feature, if_neg hne]

theorem feature_mem (hT : IsRecTree T) :
    ∀ {h : ℕ}, h ≤ k → ∀ {a b z c : Pt σ m h} {w : Rec k m},
      feature T h a b z c = some w → w ∈ T ∧ Rec.ht w ≤ h ∧ (w = Rec.emp → c = a)
  | 0, hk, a, _, _, c, w, hw => by
    rw [feature] at hw
    obtain ⟨h₁, h₂⟩ := recd_mem hT hk hw
    refine ⟨h₁, h₂, fun _ => ?_⟩
    by_contra hn
    rw [recd_zero_of_ne T (Ne.symm hn)] at hw
    cases hw
  | h + 1, hk, (U, a), (V, b), (W, z), (D, c), w, hw => by
    rw [feature] at hw
    by_cases huv : U = V
    · rw [if_pos huv] at hw
      by_cases hdu : D = U
      · rw [if_pos hdu] at hw
        obtain ⟨h₁, h₂, h₃⟩ := feature_mem hT (Nat.le_of_succ_le hk) hw
        exact ⟨h₁, h₂.trans (Nat.le_succ h), fun he => Prod.ext hdu (h₃ he)⟩
      · rw [if_neg hdu] at hw
        obtain ⟨h₁, h₂, h₃⟩ := side_mem hT hk hw
        exact ⟨h₁, h₃.le, fun he => absurd he h₂⟩
    · rw [if_neg huv] at hw
      obtain ⟨h₁, h₂, h₃⟩ := stop_mem hT hk hw
      exact ⟨h₁, h₃.le, fun he => absurd he h₂⟩

/-- Apply the answer-table rule, leaving an absent record at zero. -/
def predict (T : Finset (Rec k m)) (P : Rec k m) (o : Option (Rec k m)) :=
  o.bind (tableEntry T P)

theorem predict_empty (hT : IsRecTree T) (hk : h ≤ k) (a b z c : Pt σ m h) :
    predict T Rec.emp (feature T h a b z c) = feature T h a b z c := by
  cases hw : feature T h a b z c with
  | none => rfl
  | some w =>
    have hm := (feature_mem hT hk hw).1
    have he := Rec.merge_emp_of_ht_le (le_refl (Rec.ht w))
    have hq : Qent T Rec.emp w := ⟨fun _ _ => rfl, by rw [he]; exact hm⟩
    change tableEntry T Rec.emp w = _
    rw [tableEntry, if_pos hq, he]

theorem predict_side (hT : IsRecTree T) (hk : h < k)
    {P : Rec k m} (hP : Rec.ht P ≤ h)
    (v D : Grp σ m h) (a c : Pt σ m h) :
    predict T P (side T v D a c) = side T v D a c := by
  cases hw : side T v D a c with
  | none => rfl
  | some w =>
    obtain ⟨hwT, _, hwh⟩ := side_mem hT hk hw
    exact tableEntry_side hwT hwh hP

theorem predict_side_jump (hT : IsRecTree T) (hk : h < k)
    (P : Rec k m) (g : Fin m) (v D : Grp σ m h) (a c : Pt σ m h) :
    predict T (Rec.snoc P h g) (side T v D a c) = none := by
  cases hw : side T v D a c with
  | none => rfl
  | some w => exact tableEntry_side_jump hk (side_mem hT hk hw).2.2

theorem predict_inner_jump (hT : IsRecTree T) (hk : h < k)
    {P : Rec k m} (hP : Rec.ht P ≤ h) (g : Fin m) (a b z c : Pt σ m h) :
    predict T (Rec.snoc P h g) (feature T h a b z c) =
      ext T (predict T P (feature T h a b z c)) h g := by
  cases hw : feature T h a b z c with
  | none => rfl
  | some w =>
    have hw' := (feature_mem hT (Nat.le_of_lt hk) hw).2.1
    exact (ext_tableEntry hT hw' hP).symm

end MutualTests
