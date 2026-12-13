import UnlabeledCompression.Projection

/-!
# Changes of label and the extraction of triples

The changes from an initial zero give either a short parity message or a long
alternating subsequence. In the latter case each old location can interrupt at
most one triple. The extraction merges the two sorted lists from left to right.
-/

namespace UnlabeledCompression

variable {A : Type*}

def changes (h : A → Bool) : Bool → List A → List A
  | _, [] => []
  | b, x :: xs => if h x = b then changes h b xs else x :: changes h (!b) xs

theorem changes_sublist (h : A → Bool) (b : Bool) (xs : List A) :
    (changes h b xs).Sublist xs := by
  induction xs generalizing b with
  | nil => simp [changes]
  | cons x xs ih =>
    rw [changes]
    split_ifs
    · exact (ih b).cons x
    · exact (ih (!b)).cons_cons x

theorem changes_alternate (h : A → Bool) (b : Bool) (xs : List A) :
    Alternates (!b) ((changes h b xs).map h) := by
  induction xs generalizing b with
  | nil => simp [changes, Alternates]
  | cons x xs ih =>
    rw [changes]
    split_ifs with he
    · exact ih b
    · exact ⟨Bool.eq_not_of_ne he, ih (!b)⟩

variable [LinearOrder A]

/-- Start at `b` and flip at each location at or before the query. -/
def parity : Bool → List A → A → Bool
  | b, [], _ => b
  | b, y :: ys, x => if y ≤ x then parity (!b) ys x else b

private theorem parity_before {xs : List A} {x : A} (b : Bool) (hlt : ∀ y ∈ xs, x < y) :
    parity b xs x = b := by
  cases xs with
  | nil => rfl
  | cons y ys => rw [parity, if_neg (not_le_of_gt (hlt y (by simp)))]

theorem parity_changes (h : A → Bool) (b : Bool) {xs : List A} (hs : xs.Pairwise (· < ·)) :
    ∀ x ∈ xs, parity b (changes h b xs) x = h x := by
  induction xs generalizing b with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hs
    have head (a : Bool) : parity a (changes h a ys) y = a :=
      parity_before a fun x hx => hy x ((changes_sublist ..).subset hx)
    intro x hx
    rw [changes]
    rcases List.mem_cons.mp hx with rfl | hx
    · split_ifs with he
      · exact (head b).trans he.symm
      · rw [parity, if_pos le_rfl, head, Bool.eq_not_of_ne he]
    · split_ifs
      · exact ih b hys x hx
      · rw [parity, if_pos (hy x hx).le]
        exact ih (!b) hys x hx

variable {h : A → Bool} {b : Bool} {x y z u : A} {ts : List A}

/-- Removing the initial entries up to an interrupting mark costs at most three changes. -/
private theorem after_mark (hu : u ≤ z) (ht : (x :: y :: z :: ts).Pairwise (· < ·))
    (ha : Alternates b ((x :: y :: z :: ts).map h)) :
    ∃ (ys : List A) (d : Bool), ys.Sublist (x :: y :: z :: ts) ∧ ts.length ≤ ys.length ∧
      Alternates d (ys.map h) ∧ ∀ a ∈ ys, u < a := by
  by_cases hx : u < x
  · refine ⟨_, b, List.Sublist.refl _, by simp only [List.length_cons]; omega, ha, ?_⟩
    exact List.forall_mem_cons.mpr ⟨hx, fun a ha => hx.trans ((List.pairwise_cons.mp ht).1 a ha)⟩
  have ht' := (List.pairwise_cons.mp ht).2
  by_cases hy : u < y
  · refine ⟨_, !b, List.sublist_cons_self _ _, by simp only [List.length_cons]; omega, ha.2, ?_⟩
    exact List.forall_mem_cons.mpr ⟨hy, fun a ha => hy.trans ((List.pairwise_cons.mp ht').1 a ha)⟩
  have ht'' := (List.pairwise_cons.mp ht').2
  by_cases hz : u < z
  · refine ⟨_, !!b, (List.sublist_cons_self _ _).cons _, by simp, ha.2.2, ?_⟩
    exact List.forall_mem_cons.mpr ⟨hz, fun a ha => hz.trans ((List.pairwise_cons.mp ht'').1 a ha)⟩
  exact ⟨ts, !!!b, ((List.sublist_cons_self _ _).cons _).cons _, le_rfl, ha.2.2.2,
    fun a ha => hu.trans_lt ((List.pairwise_cons.mp ht'').1 a ha)⟩

omit [LinearOrder A] in
private theorem all_marks (h : A → Bool) (us : List A) : ∃ p, Blocks h 0 p us us := by
  induction us with
  | nil => exact ⟨[], .nil⟩
  | cons u _ ih =>
    obtain ⟨p, B⟩ := ih
    exact ⟨false :: p, .mark u B⟩

/-- Interleave all marks `us` with `t` whole alternating triples drawn from `ts`.
All locations are distinct and in increasing order. -/
theorem extract_blocks (h : A → Bool) (t : ℕ) (ts us : List A) (b : Bool)
    (ht : ts.Pairwise (· < ·)) (hu : us.Pairwise (· < ·)) (ha : Alternates b (ts.map h))
    (hlen : 3 * (t + us.length) ≤ ts.length) :
    ∃ p xs, Blocks h t p xs us ∧ xs.Pairwise (· < ·) ∧ ∀ a ∈ xs, a ∈ ts ∨ a ∈ us := by
  cases t with
  | zero =>
    obtain ⟨p, B⟩ := all_marks h us
    exact ⟨p, us, B, hu, fun _ h => .inr h⟩
  | succ t =>
    match ts with
    | [] | [_] | [_, _] => simp only [List.length_cons, List.length_nil] at hlen; omega
    | x :: y :: z :: ts =>
      simp only [List.length_cons] at hlen
      by_cases hfront : ∀ a ∈ us, z < a
      · have ho := ht
        simp only [List.pairwise_cons, List.forall_mem_cons] at ho
        obtain ⟨⟨hxy, hxz, _⟩, ⟨hyz, _⟩, hz, hts⟩ := ho
        simp only [List.map_cons, Alternates, Bool.not_not] at ha
        obtain ⟨hx, hy, hzz, ha⟩ := ha
        obtain ⟨p, xs, B, hs, hm⟩ := extract_blocks h t ts us (!b) hts hu ha (by omega)
        have hrest (a) (ha : a ∈ xs) : z < a := (hm a ha).elim (hz a) (hfront a)
        refine ⟨true :: p, x :: y :: z :: xs, .triple x y z (by rw [hx, hy]) (by rw [hx, hzz]) B,
          ?_, ?_⟩
        · simp only [List.pairwise_cons, List.forall_mem_cons]
          exact ⟨⟨hxy, hxz, fun a ha => hxz.trans (hrest a ha)⟩,
            ⟨hyz, fun a ha => hyz.trans (hrest a ha)⟩, hrest, hs⟩
        · intro a ha
          simp only [List.mem_cons] at ha ⊢
          rcases ha with rfl | rfl | rfl | ha
          · exact .inl (.inl rfl)
          · exact .inl (.inr (.inl rfl))
          · exact .inl (.inr (.inr (.inl rfl)))
          · exact (hm a ha).imp (fun h => .inr (.inr (.inr h))) id
      · cases us with
        | nil => simp at hfront
        | cons u us =>
          obtain ⟨hu', hus⟩ := List.pairwise_cons.mp hu
          have huz : u ≤ z := le_of_not_gt fun hzu =>
            hfront (List.forall_mem_cons.mpr ⟨hzu, fun a ha => hzu.trans (hu' a ha)⟩)
          obtain ⟨ys, d, hsub, hlen', halt, huys⟩ := after_mark huz ht ha
          simp only [List.length_cons] at hlen
          obtain ⟨p, xs, B, hs, hm⟩ := extract_blocks h (t + 1) ys us d (ht.sublist hsub) hus halt
            (by omega)
          refine ⟨false :: p, u :: xs, .mark u B, List.pairwise_cons.mpr ⟨?_, hs⟩, ?_⟩
          · exact fun a ha => (hm a ha).elim (huys a) (hu' a)
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact .inr (by simp)
            · exact (hm a ha).imp (fun h => hsub.subset h) (fun h => List.mem_cons_of_mem _ h)
termination_by t + us.length
decreasing_by
  · omega
  · subst_vars
    simp only [List.length_cons]
    omega

end UnlabeledCompression
