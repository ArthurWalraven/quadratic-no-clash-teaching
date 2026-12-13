import GraphTeaching.Placement
import NearQuadraticTeaching.Shatter

/-!
# Decoding with two positive anchors

At their first split, the two anchors determine a unique common neighboring
center. Before the split we use the side blocks of their common path. A
repeated anchor denotes a path all the way to the seed.
-/

open Finset NQT
open scoped Classical

namespace GraphTeaching

variable {σ : Layout} {k m h : ℕ} [NeZero m] {T : Finset (Rec k m)}

noncomputable def side (T : Finset (Rec k m)) (v u : Grp σ m h) (c : Pt σ m h) :=
  (color v u).bind fun a => ext T (recd σ T h a.1 c) h a.2

@[simp] theorem side_self (T : Finset (Rec k m)) (v : Grp σ m h) (c : Pt σ m h) :
    side T v v c = none := by simp [side]

theorem side_of_ne {v D : Grp σ m h} (y c : Pt σ m h) (hne : D ≠ v) :
    side T v D c = recd σ T (h + 1) (ptMk v y) (ptMk D c) := by
  rw [recd_mk, if_neg hne]
  rfl

theorem side_mem (hT : IsRecTree T) (hk : h < k)
    {v D : Grp σ m h} {c : Pt σ m h} {w : Rec k m} (hw : side T v D c = some w) :
    w ∈ T ∧ w ≠ Rec.emp ∧ Rec.ht w = h + 1 := by
  unfold side at hw
  cases hc : color v D with
  | none => rw [hc] at hw; cases hw
  | some a =>
    rw [hc, Option.bind_some] at hw
    obtain ⟨w₀, hw₀, hmem, rfl⟩ := ext_eq_some.1 hw
    exact ⟨hmem, Rec.snoc_ne_emp hk, Rec.ht_snoc (recd_mem hT hk.le hw₀).2 hk⟩

noncomputable def center (u w : Grp σ m h) : Grp σ m h :=
  if hex : ∃ v, color v u ≠ none ∧ color v w ≠ none then hex.choose
  else Classical.choice inferInstance

theorem center_eq {v u w : Grp σ m h} (hne : u ≠ w)
    (hu : color v u ≠ none) (hw : color v w ≠ none) : center u w = v := by
  have hex : ∃ v, color v u ≠ none ∧ color v w ≠ none := ⟨v, hu, hw⟩
  rw [center, dif_pos hex]
  exact (graph σ m h).common hne hex.choose_spec.1 hex.choose_spec.2 hu hw

theorem center_symm (u w : Grp σ m h) : center u w = center w u := by
  by_cases he : u = w
  · rw [he]
  by_cases hex : ∃ v, color v u ≠ none ∧ color v w ≠ none
  · obtain ⟨v, hu, hw⟩ := hex
    rw [center_eq he hu hw, center_eq (Ne.symm he) hw hu]
  have hn : ¬ ∃ v, color v w ≠ none ∧ color v u ≠ none := by
    rintro ⟨v, hw, hu⟩
    exact hex ⟨v, hu, hw⟩
  rw [center, center, dif_neg hex, dif_neg hn]

/-- Every location is assigned either a column of the table, a constant zero
or the empty record, which can occur only at the repeated anchor. -/
noncomputable def feature (T : Finset (Rec k m)) :
    (h : ℕ) → Pt σ m h → Pt σ m h → Pt σ m h → Option (Rec k m)
  | 0, a, b, c => if a = b then recd σ T 0 a c else none
  | h + 1, (U, a), (V, b), (D, c) =>
    if U = V then
      if D = U then feature T h a b c else side T U D c
    else side T (center U V) D c

theorem feature_mk {U V D : Grp σ m h} {a b c : Pt σ m h} :
    feature T (h + 1) (ptMk U a) (ptMk V b) (ptMk D c) =
      if U = V then
        if D = U then feature T h a b c else side T U D c
      else side T (center U V) D c := by
  rw [feature.eq_def]
  rfl

@[simp] theorem feature_inner {v : Grp σ m h} {a b c : Pt σ m h} :
    feature T (h + 1) (ptMk v a) (ptMk v b) (ptMk v c) =
      feature T h a b c := by rw [feature_mk, if_pos rfl, if_pos rfl]

theorem feature_outer {v D : Grp σ m h} {a b c : Pt σ m h} (hd : D ≠ v) :
    feature T (h + 1) (ptMk v a) (ptMk v b) (ptMk D c) =
      side T v D c := by rw [feature_mk, if_pos rfl, if_neg hd]

theorem feature_split {U V D : Grp σ m h} {a b c : Pt σ m h} (hne : U ≠ V) :
    feature T (h + 1) (ptMk U a) (ptMk V b) (ptMk D c) =
      side T (center U V) D c := by rw [feature_mk, if_neg hne]

theorem feature_symm (T : Finset (Rec k m)) :
    ∀ (h : ℕ) (a b c : Pt σ m h), feature T h a b c = feature T h b a c := by
  intro h
  induction h with
  | zero =>
    intro a b c
    by_cases he : a = b
    · rw [he]
    rw [feature, feature, if_neg he, if_neg (Ne.symm he)]
  | succ h ih =>
    intro p q r
    obtain ⟨U, a, rfl⟩ := exists_ptMk p
    obtain ⟨V, b, rfl⟩ := exists_ptMk q
    obtain ⟨D, c, rfl⟩ := exists_ptMk r
    by_cases huv : U = V
    · subst V
      rw [feature_mk, feature_mk, ih a b c]
    rw [feature_split huv, feature_split (Ne.symm huv), center_symm U V]

theorem feature_mem (hT : IsRecTree T) :
    ∀ {h : ℕ}, h ≤ k → ∀ {a b c : Pt σ m h} {w : Rec k m},
      feature T h a b c = some w → w ∈ T ∧ Rec.ht w ≤ h ∧ (w = Rec.emp → c = a) := by
  intro h
  induction h with
  | zero =>
    intro hk a b c w hw
    rw [feature] at hw
    split_ifs at hw
    obtain ⟨h₁, h₂⟩ := recd_mem hT hk hw
    refine ⟨h₁, h₂, fun _ => ?_⟩
    by_contra hn
    rw [recd_zero_of_ne T (Ne.symm hn)] at hw
    cases hw
  | succ h ih =>
    intro hk p q r w hw
    obtain ⟨U, a, rfl⟩ := exists_ptMk p
    obtain ⟨V, b, rfl⟩ := exists_ptMk q
    obtain ⟨D, c, rfl⟩ := exists_ptMk r
    rw [feature_mk] at hw
    split_ifs at hw with huv hdu
    · obtain ⟨h₁, h₂, h₃⟩ := ih (Nat.le_of_succ_le hk) hw
      exact ⟨h₁, h₂.trans (Nat.le_succ h), fun he => ptMk_inj.2 ⟨hdu, h₃ he⟩⟩
    all_goals
      obtain ⟨h₁, h₂, h₃⟩ := side_mem hT hk hw
      exact ⟨h₁, h₃.le, fun he => absurd he h₂⟩

/-- Apply the answer-table rule, leaving an absent record at zero. -/
def predict (T : Finset (Rec k m)) (P : Rec k m) (o : Option (Rec k m)) :=
  o.bind (tableEntry T P)

theorem predict_empty (hT : IsRecTree T) (hk : h ≤ k) (a b c : Pt σ m h) :
    predict T Rec.emp (feature T h a b c) = feature T h a b c := by
  cases hw : feature T h a b c with
  | none => rfl
  | some w =>
    have hm := (feature_mem hT hk hw).1
    have he := Rec.merge_emp_of_ht_le (le_refl (Rec.ht w))
    have hq : Qent T Rec.emp w := ⟨fun _ _ => rfl, by rw [he]; exact hm⟩
    change tableEntry T Rec.emp w = _
    rw [tableEntry, if_pos hq, he]

theorem predict_side (hT : IsRecTree T) (hk : h < k)
    {P : Rec k m} (hP : Rec.ht P ≤ h)
    (v D : Grp σ m h) (c : Pt σ m h) :
    predict T P (side T v D c) = side T v D c := by
  cases hw : side T v D c with
  | none => rfl
  | some w =>
    obtain ⟨hwT, _, hwh⟩ := side_mem hT hk hw
    exact tableEntry_side hwT hwh hP

theorem predict_side_jump (hT : IsRecTree T) (hk : h < k)
    (P : Rec k m) (g : Fin m) (v D : Grp σ m h) (c : Pt σ m h) :
    predict T (Rec.snoc P h g) (side T v D c) = none := by
  cases hw : side T v D c with
  | none => rfl
  | some w => exact tableEntry_side_jump hk (side_mem hT hk hw).2.2

theorem predict_inner_jump (hT : IsRecTree T) (hk : h < k)
    {P : Rec k m} (hP : Rec.ht P ≤ h) (g : Fin m) (a b c : Pt σ m h) :
    predict T (Rec.snoc P h g) (feature T h a b c) =
      ext T (predict T P (feature T h a b c)) h g := by
  cases hw : feature T h a b c with
  | none => rfl
  | some w =>
    have hw' := (feature_mem hT (Nat.le_of_lt hk) hw).2.1
    exact (ext_tableEntry hT hw' hP).symm

end GraphTeaching
