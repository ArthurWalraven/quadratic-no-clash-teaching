import GraphTeaching.Budget

/-!
# The no-clash witness and the lower bound for individual rows
-/

open Finset NQT

namespace GraphTeaching

variable {σ : Layout} {k m h : ℕ} [NeZero m] {T : Finset (Rec k m)}

def Agrees (T : Finset (Rec k m)) (x y : Pt σ m h) (S : Finset (Pt σ m h)) : Prop :=
  ∀ c ∈ S, recd σ T h y c ≠ none ↔ recd σ T h x c ≠ none

theorem Agrees.data {v : Grp σ m h} {x y : Pt σ m h} {S : Finset (Pt σ m (h + 1))}
    (ha : Agrees T x y (child v S)) : Agrees T (ptMk v x) (ptMk v y) S := by
  intro p hp
  obtain ⟨u, c, rfl⟩ := exists_ptMk p
  by_cases hu : u = v
  · subst u
    rw [recd_mk_self, recd_mk_self]
    exact ha c (mem_child.2 hp)
  rw [recd_mk_of_ne y x c hu]

/-- Every short assignment with a budget inside the center admits an agreeing
rival at every neighboring center of the chosen color, independently of its data. -/
theorem Budget.rivals (hT : IsRecTree T) (hE : ExtHyp T) (hk : h < k)
    {v : Grp σ m h} {y : Pt σ m h} {S : Finset (Pt σ m (h + 1))}
    (hb : Budget h y (child v S)) (hs : #S ≤ h + 1) :
    ∃ g : Fin m, ∀ u, color v u = some (y, g) → ∀ z, Agrees T (ptMk v y) (ptMk u z) S := by
  obtain ⟨hc, he⟩ := hb.support hs
  obtain ⟨g, hg⟩ := hb.copy hT hE hk hc
  refine ⟨g, fun u hu z p hp => ?_⟩
  rw [he] at hp
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
  rw [recd_mk_self, recd_mk_copy z c ((color_symm u v).trans hu)]
  exact hg c hc

/-- No pair of distinct rows is consistent with both assigned samples. -/
def NoClash (T : Finset (Rec k m)) (tests : Pt σ m h → Finset (Pt σ m h)) : Prop :=
  ∀ x y, Agrees T x y (tests x) → Agrees T y x (tests y) → x = y

theorem NoClash.restrict {tests : Pt σ m (h + 1) → Finset (Pt σ m (h + 1))}
    (hn : NoClash T tests) (v : Grp σ m h) :
    NoClash T (fun y => child v (tests (ptMk v y))) :=
  fun _ _ hxy hyx => (ptMk_inj.1 (hn _ _ hxy.data hyx.data)).2

/-- One row witnesses the budget simultaneously on all its nested data blocks. -/
theorem NoClash.witness (hT : IsRecTree T) (hE : ExtHyp T) :
    ∀ {h : ℕ}, h ≤ k → ∀ {tests : Pt σ m h → Finset (Pt σ m h)}, NoClash T tests →
      ∃ r, Budget h r (tests r) := by
  intro h
  induction h with
  | zero =>
    intro hk tests hn
    by_contra! hsmall
    have he (r) : tests r = ∅ := by
      have : ¬ 1 ≤ #(tests r) := hsmall r
      exact card_eq_zero.1 (by omega)
    obtain ⟨x⟩ := (inferInstance : Nonempty (Pt σ m 0))
    obtain ⟨y, hy⟩ := exists_other x
    exact hy (hn y x (by simp [Agrees, he]) (by simp [Agrees, he]))
  | succ h ih =>
    intro hk tests hn
    choose y hy using fun v => ih (Nat.le_of_succ_le hk) (hn.restrict v)
    by_contra! hsmall
    have hs (v) : #(tests (ptMk v (y v))) ≤ h + 1 := by
      by_contra! hlarge
      exact hsmall _ ⟨hlarge, hy v⟩
    choose g hg using fun v => (hy v).rivals hT hE hk (hs v)
    obtain ⟨u, v, huv, hc, he⟩ := (graph σ m h).matching (fun v => (y v, g v))
    have h₁ : color u v = some (y u, g u) := hc
    have h₂ : color v u = some (y v, g v) := (color_symm v u).trans (h₁.trans (congrArg some he))
    exact huv (ptMk_inj.1 (hn _ _ (hg u v h₁ (y v)) (hg v u h₂ (y u)))).1

def Teaches (T : Finset (Rec k m)) (x : Pt σ m h) (S : Finset (Pt σ m h)) : Prop :=
  ∀ y, Agrees T x y S → y = x

theorem Teaches.budget (hT : IsRecTree T) (hE : ExtHyp T) :
    ∀ {h : ℕ}, h ≤ k → ∀ {x : Pt σ m h} {S : Finset (Pt σ m h)}, Teaches T x S → Budget h x S := by
  intro h
  induction h with
  | zero =>
    intro hk x S ht
    show 1 ≤ #S
    by_contra! hs
    have he : S = ∅ := card_eq_zero.1 (by omega)
    obtain ⟨y, hy⟩ := exists_other x
    exact hy (ht y (by simp [Agrees, he]))
  | succ h ih =>
    intro hk x S ht
    obtain ⟨v, y, rfl⟩ := exists_ptMk x
    have hc : Teaches T y (child v S) :=
      fun z ha => (ptMk_inj.1 (ht _ ha.data)).2
    have hb := ih (Nat.le_of_succ_le hk) hc
    refine ⟨?_, hb⟩
    by_contra! hsmall
    obtain ⟨g, hg⟩ := hb.rivals hT hE hk (by omega)
    obtain ⟨u, hu, he⟩ := exists_neighbor v (y, g)
    exact hu (ptMk_inj.1 (ht _ (hg u he y))).1

end GraphTeaching
