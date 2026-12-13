import GraphTeaching.Graph
import NearQuadraticTeaching.Construction

/-!
# Reciprocal placement

Each level may use any colored graph with the stated properties. The type of its
colors depends on all earlier choices. The two seed rows have one positive each.
-/

open Finset NQT

namespace GraphTeaching

/-- A choice of colored graph at each height for every possible finite color type. -/
structure Layout where
  graph (h : ℕ) (L : Type) [Fintype L] [Nonempty L] : ColoredGraph L

private structure Space where
  carrier : Type
  [finiteCarrier : Fintype carrier]
  [hasCarrier : Nonempty carrier]

attribute [instance] Space.finiteCarrier Space.hasCarrier

private def spaces (σ : Layout) (m : ℕ) [NeZero m] : ℕ → Space
  | 0 => { carrier := Fin 2 }
  | h + 1 =>
    let X := (spaces σ m h).carrier
    { carrier := (σ.graph h (X × Fin m)).Vertex × X }

/-- The rows and the test locations at height `h` have a common index set. -/
def Pt (σ : Layout) (m : ℕ) [NeZero m] (h : ℕ) : Type := (spaces σ m h).carrier

instance (σ : Layout) (m : ℕ) [NeZero m] (h : ℕ) : Fintype (Pt σ m h) :=
  (spaces σ m h).finiteCarrier

instance (σ : Layout) (m : ℕ) [NeZero m] (h : ℕ) : Nonempty (Pt σ m h) :=
  (spaces σ m h).hasCarrier

noncomputable instance (σ : Layout) (m : ℕ) [NeZero m] (h : ℕ) :
    DecidableEq (Pt σ m h) := Classical.typeDecidableEq _

def graph (σ : Layout) (m : ℕ) [NeZero m] (h : ℕ) :=
  σ.graph h (Pt σ m h × Fin m)

abbrev Grp (σ : Layout) (m : ℕ) [NeZero m] (h : ℕ) := (graph σ m h).Vertex

variable {σ : Layout} {k m h : ℕ} [NeZero m]

def color (v u : Grp σ m h) := (graph σ m h).color v u

theorem color_symm (v u : Grp σ m h) : color v u = color u v := (graph σ m h).symm v u

@[simp] theorem color_self (v : Grp σ m h) : color v v = none := (graph σ m h).loop v

theorem ne_of_color {v u : Grp σ m h} (hu : color v u ≠ none) : u ≠ v :=
  fun he => hu (he ▸ color_self v)

theorem exists_neighbor (v : Grp σ m h) (a : Pt σ m h × Fin m) :
    ∃ u, u ≠ v ∧ color v u = some a := by
  obtain ⟨u, _, _, hu, _⟩ := (graph σ m h).two v a
  exact ⟨u, ne_of_color (by rw [show color v u = _ from hu]; simp), hu⟩

noncomputable section

open scoped Classical

variable (σ)

/-- Positive entries carry records. Data have the same records as before.
An edge of color `(x,g)` holds version `g` of row `x` in both directions. -/
def recd (T : Finset (Rec k m)) : (h : ℕ) → Pt σ m h → Pt σ m h → Option (Rec k m)
  | 0, r, c => if r = c then some Rec.emp else none
  | h + 1, (v, y), (u, c) =>
    if u = v then recd T h y c
    else (color v u).bind fun a => ext T (recd T h a.1 c) h a.2

def concept (T : Finset (Rec k m)) (h : ℕ) (r : Pt σ m h) : Finset (Pt σ m h) :=
  univ.filter fun c => recd σ T h r c ≠ none

def cls (T : Finset (Rec k m)) (h : ℕ) : Finset (Finset (Pt σ m h)) :=
  univ.image (concept σ T h)

end

variable {T : Finset (Rec k m)}

theorem mem_concept {r c : Pt σ m h} :
    c ∈ concept σ T h r ↔ recd σ T h r c ≠ none := by simp [concept]

theorem mem_cls {x : Finset (Pt σ m h)} :
    x ∈ cls σ T h ↔ ∃ r : Pt σ m h, concept σ T h r = x := by simp [cls]

theorem recd_zero (T : Finset (Rec k m)) (r c : Pt σ m 0) :
    recd σ T 0 r c = if r = c then some Rec.emp else none := by rw [recd]

theorem recd_zero_self (T : Finset (Rec k m)) (r : Pt σ m 0) : recd σ T 0 r r = some Rec.emp := by
  rw [recd_zero, if_pos rfl]

theorem recd_zero_of_ne (T : Finset (Rec k m)) {r c : Pt σ m 0} (hne : r ≠ c) :
    recd σ T 0 r c = none := by rw [recd_zero, if_neg hne]

def ptMk (v : Grp σ m h) (y : Pt σ m h) : Pt σ m (h + 1) := (v, y)

def ptFst (p : Pt σ m (h + 1)) : Grp σ m h := Prod.fst (α := Grp σ m h) (β := Pt σ m h) p

def ptSnd (p : Pt σ m (h + 1)) : Pt σ m h := Prod.snd (α := Grp σ m h) (β := Pt σ m h) p

@[simp] theorem ptFst_mk (v : Grp σ m h) (y : Pt σ m h) : ptFst (ptMk v y) = v := rfl

@[simp] theorem ptSnd_mk (v : Grp σ m h) (y : Pt σ m h) : ptSnd (ptMk v y) = y := rfl

theorem ptMk_eta (p : Pt σ m (h + 1)) : ptMk (ptFst p) (ptSnd p) = p := rfl

theorem ptMk_inj {v v' : Grp σ m h} {y y' : Pt σ m h} :
    ptMk v y = ptMk v' y' ↔ v = v' ∧ y = y' := by
  constructor
  · intro he
    exact ⟨congrArg ptFst he, congrArg ptSnd he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exists_ptMk (p : Pt σ m (h + 1)) : ∃ v y, p = ptMk v y :=
  ⟨ptFst p, ptSnd p, (ptMk_eta p).symm⟩

open scoped Classical in
theorem recd_mk (T : Finset (Rec k m)) (v u : Grp σ m h) (y c : Pt σ m h) :
    recd σ T (h + 1) (ptMk v y) (ptMk u c) =
      if u = v then recd σ T h y c
      else (color v u).bind fun a => ext T (recd σ T h a.1 c) h a.2 := by
  rw [recd.eq_def]
  rfl

@[simp] theorem recd_mk_self (T : Finset (Rec k m)) (v : Grp σ m h) (y c : Pt σ m h) :
    recd σ T (h + 1) (ptMk v y) (ptMk v c) = recd σ T h y c := by rw [recd_mk, if_pos rfl]

theorem recd_mk_copy {v u : Grp σ m h} (y c : Pt σ m h) {x : Pt σ m h}
    {g : Fin m} (hr : color v u = some (x, g)) :
    recd σ T (h + 1) (ptMk v y) (ptMk u c) = ext T (recd σ T h x c) h g := by
  rw [recd_mk, if_neg (ne_of_color (by rw [hr]; simp)), hr]
  rfl

theorem recd_mk_of_ne {v u : Grp σ m h} (y y' c : Pt σ m h) (hu : u ≠ v) :
    recd σ T (h + 1) (ptMk v y) (ptMk u c) = recd σ T (h + 1) (ptMk v y') (ptMk u c) := by
  rw [recd_mk, recd_mk, if_neg hu, if_neg hu]

theorem color_of_recd {v u : Grp σ m h} {y c : Pt σ m h} (hu : u ≠ v)
    (hne : recd σ T (h + 1) (ptMk v y) (ptMk u c) ≠ none) : color v u ≠ none := by
  intro hc
  rw [recd_mk, if_neg hu, hc] at hne
  exact hne rfl

/-- Every surviving entry has a valid record at its current height. -/
theorem recd_mem (hT : IsRecTree T) :
    ∀ {h : ℕ}, h ≤ k → ∀ {r c : Pt σ m h} {w : Rec k m}, recd σ T h r c = some w →
      w ∈ T ∧ Rec.ht w ≤ h := by
  intro h
  induction h with
  | zero =>
    intro _ r c w hw
    rw [recd_zero] at hw
    split_ifs at hw
    obtain rfl := Option.some.inj hw
    exact ⟨hT.emp_mem, by simp⟩
  | succ h ih =>
    intro hk r p w hw
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    obtain ⟨u, c, rfl⟩ := exists_ptMk p
    by_cases hu : u = v
    · subst u
      rw [recd_mk_self] at hw
      obtain ⟨hm, hh⟩ := ih (Nat.le_of_succ_le hk) hw
      exact ⟨hm, hh.trans (Nat.le_succ h)⟩
    obtain ⟨⟨x, g⟩, hc⟩ := Option.ne_none_iff_exists'.1
      (color_of_recd hu (show recd σ T (h + 1) (ptMk v y) (ptMk u c) ≠ none by rw [hw]; simp))
    rw [recd_mk_copy y c hc] at hw
    obtain ⟨w₀, hw₀, hmem, rfl⟩ := ext_eq_some.1 hw
    exact ⟨hmem, (Rec.ht_snoc (ih (Nat.le_of_succ_le hk) hw₀).2 hk).le⟩

theorem recd_diagonal (T : Finset (Rec k m)) : ∀ (h : ℕ) (r : Pt σ m h),
    recd σ T h r r = some Rec.emp := by
  intro h
  induction h with
  | zero => exact recd_zero_self T
  | succ h ih =>
    intro r
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    rw [recd_mk_self, ih]

theorem exists_other : ∀ {h : ℕ} (x : Pt σ m h), ∃ y, y ≠ x := by
  intro h
  induction h with
  | zero =>
    intro x
    exact @exists_ne (Fin 2) _ x
  | succ h ih =>
    intro r
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    obtain ⟨z, hz⟩ := ih y
    exact ⟨ptMk v z, fun he => hz (congrArg ptSnd he)⟩

theorem copy_nonempty (hT : IsRecTree T) (hk : h < k) (x : Pt σ m h) (g : Fin m) :
    ext T (recd σ T h x x) h g ≠ none := by
  rw [recd_diagonal, ext_some_of_mem (hT.snoc_emp_mem hk g)]
  simp

end GraphTeaching
