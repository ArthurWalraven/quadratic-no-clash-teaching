import MutualTests.Placement
import NearQuadraticTeaching.Construction

/-!
# Hamming placements of copies

Every distinct block on a line through the center holds the same copy.
The line color determines the inner row and version.
-/

open Finset NQT

namespace MutualTests

/-- A row and a coordinate have the same index type. At each step the new
Hamming space has one factor for each pair of an inner index and a version. -/
def Pt (σ : Params) (m : ℕ) : ℕ → Type
  | 0 => Fin σ.B
  | h + 1 => (Pt σ m h × Fin m → Fin σ.B) × Pt σ m h

abbrev Grp (σ : Params) (m h : ℕ) := Pt σ m h × Fin m → Fin σ.B

private def ptInstances (σ : Params) (m : ℕ) :
    (h : ℕ) → Fintype (Pt σ m h) × DecidableEq (Pt σ m h)
  | 0 => ⟨inferInstanceAs (Fintype (Fin σ.B)), inferInstanceAs (DecidableEq (Fin σ.B))⟩
  | h + 1 => by
    letI := (ptInstances σ m h).1
    letI := (ptInstances σ m h).2
    exact ⟨inferInstanceAs (Fintype (Grp σ m h × Pt σ m h)),
      inferInstanceAs (DecidableEq (Grp σ m h × Pt σ m h))⟩

instance (σ : Params) (m h : ℕ) : Fintype (Pt σ m h) := (ptInstances σ m h).1
instance (σ : Params) (m h : ℕ) : DecidableEq (Pt σ m h) := (ptInstances σ m h).2

instance Pt.instNonempty (σ : Params) (m : ℕ) : (h : ℕ) → Nonempty (Pt σ m h)
  | 0 => ⟨(⟨0, σ.pos⟩ : Fin σ.B)⟩
  | h + 1 => ⟨((0 : Grp σ m h), (Pt.instNonempty σ m h).some)⟩

variable (σ : Params) {k m : ℕ}

/-- The entry of the row `r` of `X_h` at the coordinate `c`: `none` for a zero and `some w` for a
one carrying the record `w` (rule (2.3)). -/
noncomputable def recd (σ : Params) (T : Finset (Rec k m)) :
    (h : ℕ) → Pt σ m h → Pt σ m h → Option (Rec k m)
  | 0, r, c => if (r : Fin σ.B) = c then some Rec.emp else none
  | h + 1, (v, y), (B, c) =>
    match role v B with
    | some none => recd σ T h y c
    | some (some (x, g)) => ext T (recd σ T h x c) h g
    | none => none

/-- The binary value of the row `r` at the coordinate `c`. -/
noncomputable def val (T : Finset (Rec k m)) (h : ℕ) (r c : Pt σ m h) : Bool :=
  (recd σ T h r c).isSome

/-- The concept (set of ones) of the row `r`. -/
noncomputable def concept (T : Finset (Rec k m)) (h : ℕ) (r : Pt σ m h) : Finset (Pt σ m h) :=
  univ.filter fun c => val σ T h r c = true

/-- The class `X_h`. -/
noncomputable def cls (T : Finset (Rec k m)) (h : ℕ) : Finset (Finset (Pt σ m h)) :=
  univ.image (concept σ T h)

variable {σ}

theorem recd_zero (T : Finset (Rec k m)) (r c : Pt σ m 0) :
    recd σ T 0 r c = if (r : Fin σ.B) = c then some Rec.emp else none := rfl

theorem recd_succ (T : Finset (Rec k m)) (h : ℕ) (v : Grp σ m h) (y : Pt σ m h) (B : Grp σ m h)
    (c : Pt σ m h) :
    recd σ T (h + 1) (v, y) (B, c) =
      match role v B with
      | some none => recd σ T h y c
      | some (some (x, g)) => ext T (recd σ T h x c) h g
      | none => none := by
  rw [recd]
  rcases hr : role v B with _ | _ | ⟨x, g⟩ <;> rfl

theorem recd_succ_of_role_data {T : Finset (Rec k m)} {h : ℕ} {v B : Grp σ m h} (y c : Pt σ m h)
    (hr : role v B = some none) : recd σ T (h + 1) (v, y) (B, c) = recd σ T h y c := by
  rw [recd_succ, hr]

theorem recd_succ_of_role_copy {T : Finset (Rec k m)} {h : ℕ} {v B : Grp σ m h} (y c : Pt σ m h)
    {x : Pt σ m h} {g : Fin m} (hr : role v B = some (some (x, g))) :
    recd σ T (h + 1) (v, y) (B, c) = ext T (recd σ T h x c) h g := by
  rw [recd_succ, hr]

theorem recd_succ_of_role_none {T : Finset (Rec k m)} {h : ℕ} {v B : Grp σ m h} (y c : Pt σ m h)
    (hr : role v B = none) : recd σ T (h + 1) (v, y) (B, c) = none := by
  rw [recd_succ, hr]

@[simp] theorem recd_succ_self (T : Finset (Rec k m)) (h : ℕ) (v : Grp σ m h) (y c : Pt σ m h) :
    recd σ T (h + 1) (v, y) (v, c) = recd σ T h y c :=
  recd_succ_of_role_data y c (role_self v)

theorem role_ne_none_of_recd {T : Finset (Rec k m)} {h : ℕ} {v B : Grp σ m h} {y c : Pt σ m h}
    (hne : recd σ T (h + 1) (v, y) (B, c) ≠ none) : role v B ≠ none := fun hr =>
  hne (recd_succ_of_role_none y c hr)

/-- Outside its data block, a row does not depend on its data. -/
theorem recd_succ_of_ne {T : Finset (Rec k m)} {h : ℕ} {v B : Grp σ m h} (y y' c : Pt σ m h)
    (hB : B ≠ v) : recd σ T (h + 1) (v, y) (B, c) = recd σ T (h + 1) (v, y') (B, c) := by
  rw [recd_succ, recd_succ]
  rcases hr : role v B with _ | _ | ⟨x, g⟩
  · rfl
  · exact absurd (role_eq_some_none.1 hr) hB
  · rfl

/-- Every record occurring in `X_h` belongs to the tree and has height at most `h`. -/
theorem recd_mem {T : Finset (Rec k m)} (hT : IsRecTree T) :
    ∀ {h : ℕ}, h ≤ k → ∀ {r c : Pt σ m h} {w : Rec k m}, recd σ T h r c = some w →
      w ∈ T ∧ Rec.ht w ≤ h
  | 0, _, r, c, w, hw => by
    rw [recd_zero] at hw
    split_ifs at hw
    obtain rfl := Option.some.inj hw
    exact ⟨hT.emp_mem, by simp⟩
  | h + 1, hk, (v, y), (B, c), w, hw => by
    rw [recd_succ] at hw
    rcases hr : role v B with _ | _ | ⟨x, g⟩
    · rw [hr] at hw; cases hw
    · rw [hr] at hw
      have := recd_mem hT (Nat.le_of_succ_le hk) hw
      exact ⟨this.1, this.2.trans (Nat.le_succ h)⟩
    · rw [hr] at hw
      obtain ⟨w₀, hw₀, hmem, rfl⟩ := ext_eq_some.1 hw
      have := recd_mem hT (Nat.le_of_succ_le hk) hw₀
      exact ⟨hmem, (Rec.ht_snoc this.2 hk).le⟩

/-- Every row has a one carrying the empty record (its seed one). -/
theorem exists_recd_emp (T : Finset (Rec k m)) : ∀ (h : ℕ) (r : Pt σ m h),
    ∃ c : Pt σ m h, recd σ T h r c = some Rec.emp
  | 0, r => ⟨r, by rw [recd_zero, if_pos rfl]⟩
  | h + 1, (v, y) => by
    obtain ⟨c, hc⟩ := exists_recd_emp T h y
    exact ⟨(v, c), by rw [recd_succ_self, hc]⟩

theorem val_eq_true {T : Finset (Rec k m)} {h : ℕ} {r c : Pt σ m h} :
    val σ T h r c = true ↔ recd σ T h r c ≠ none := by
  unfold val
  rw [Option.isSome_iff_ne_none]

theorem mem_concept {T : Finset (Rec k m)} {h : ℕ} {r c : Pt σ m h} :
    c ∈ concept σ T h r ↔ recd σ T h r c ≠ none := by
  simp [concept, val_eq_true]

theorem mem_cls {T : Finset (Rec k m)} {h : ℕ} {x : Finset (Pt σ m h)} :
    x ∈ cls σ T h ↔ ∃ r : Pt σ m h, concept σ T h r = x := by
  simp [cls]

end MutualTests
