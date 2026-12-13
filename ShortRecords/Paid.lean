import ShortRecords.Counting
import ShortRecords.State

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

abbrev Streams (q m N : ℕ) := Fin N → Word q m

variable {q m N : ℕ} {P R : Word q m} {i j : Step q} {S T : Streams q m N}

def paid (P : Word q m) : Finset (Key q m) :=
  (univ.filter fun i => visible P i ≠ none).image (key P)

def allPaid (S : Streams q m N) := univ.biUnion fun a => paid (S a)

def settledList (S : Streams q m N) : Fin N → Settled q m := fun a => settle (S a)

theorem mem_paid {x : Key q m} : x ∈ paid P ↔ ∃ i, visible P i ≠ none ∧ key P i = x := by
  simp [paid]

theorem mem_allPaid {x : Key q m} : x ∈ allPaid S ↔ ∃ a i,
    visible (S a) i ≠ none ∧ key (S a) i = x := by
  simp [allPaid,mem_paid]

theorem paid_card (P : Word q m) : #(paid P) ≤ levels q := by
  exact card_image_le.trans ((card_filter_le _ _).trans (by simp [Step]))

theorem allPaid_card (S : Streams q m N) : #(allPaid S) ≤ N * levels q := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := univ) (fun a _ => paid_card (S a))

theorem key_step (h : key P i = key R j) : i = j := congrArg Prod.fst h

def Fresh (S : Streams q m N) (a : Fin N) (i : Step q) :=
  ∀ c, c < a → key (S a) i ∉ paid (S c)

def newLetters (S : Streams q m N) : Finset (Fin N × Step q × Fin m) :=
  univ.filter fun x => visible (S x.1) x.2.1 = some x.2.2 ∧ Fresh S x.1 x.2.1

theorem mem_newLetters {a : Fin N} {g : Fin m} :
    (a,i,g) ∈ newLetters S ↔ visible (S a) i = some g ∧ Fresh S a i := by
  simp [newLetters]

theorem newLetters_card (S : Streams q m N) : #(newLetters S) ≤ #(allPaid S) := by
  apply card_le_card_of_injOn (fun x => key (S x.1) x.2.1)
  · rintro ⟨a,i,g⟩ hx
    have hg := (mem_newLetters.mp hx).1
    exact mem_allPaid.mpr ⟨a,i,by simp [hg],rfl⟩
  · rintro ⟨a,i,g⟩ hx ⟨b,j,h⟩ hy he
    obtain ⟨hg,hf⟩ := mem_newLetters.mp hx
    obtain ⟨hh,hf'⟩ := mem_newLetters.mp hy
    change key (S a) i = key (S b) j at he
    obtain rfl := key_step he
    have hab : a = b := by
      rcases lt_trichotomy a b with hab|hab|hab
      · exact (hf' _ hab <| mem_paid.mpr ⟨_,by simp [hg],he⟩).elim
      · exact hab
      · exact (hf _ hab <| mem_paid.mpr ⟨_,by simp [hh],he.symm⟩).elim
    subst b
    rw [Option.some.inj (hg.symm.trans hh)]

abbrev Pointer (q N : ℕ) := Fin N × Fin (levels q+1)

def Copies (S : Streams q m N) (a : Fin N) (p : Pointer q N) :=
  (∀ i : Step q, i.val < p.2.val → p.1 < a ∧ visible (S a) i = visible (S p.1) i) ∧
  ∀ i : Step q, p.2.val ≤ i.val → visible (S a) i ≠ none → Fresh S a i

theorem copies_exists (S : Streams q m N) (a : Fin N) : ∃ p, Copies S a p := by
  let U := univ.filter fun i => visible (S a) i ≠ none ∧ ¬ Fresh S a i
  by_cases hu : U.Nonempty
  · let i := U.max' hu
    have hi : i ∈ U := U.max'_mem hu
    obtain ⟨hpos,hn⟩ := (mem_filter.mp hi).2
    unfold Fresh at hn
    push Not at hn
    obtain ⟨b,hb,hp⟩ := hn
    obtain ⟨j,hj,hkey⟩ := mem_paid.mp hp
    obtain rfl := key_step hkey.symm
    have he := ((key_paid (visible_some.mp hpos).2 (visible_some.mp hj).2).mp hkey.symm).1
    refine ⟨(b,⟨i.val+1,Nat.succ_lt_succ i.isLt⟩),?_,?_⟩
    · exact fun t ht => ⟨hb,he t (Nat.le_of_lt_succ ht)⟩
    · intro t ht hv
      by_contra hn
      have hh : t ≤ i := U.le_max' _ (mem_filter.mpr ⟨mem_univ _,hv,hn⟩)
      exact (not_lt_of_ge hh) (show i.val < t.val from ht)
  · refine ⟨(a,0),fun i hi => (Nat.not_lt_zero _ hi).elim,?_⟩
    intro i _ hp
    exact Classical.byContradiction fun hn => hu ⟨i,mem_filter.mpr ⟨mem_univ _,hp,hn⟩⟩

def pointer (S : Streams q m N) (a : Fin N) : Pointer q N := (copies_exists S a).choose

theorem visible_eq_of_code (hp : pointer S = pointer T) (hn : newLetters S = newLetters T)
    (a : Fin N) : visible (S a) = visible (T a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hs : Copies S a (pointer S a) := (copies_exists S a).choose_spec
    have ht : Copies T a (pointer S a) := by
      rw [hp]
      exact (copies_exists T a).choose_spec
    funext i
    rcases lt_or_ge i.val (pointer S a).2.val with hi|hi
    · rw [(hs.1 i hi).2,(ht.1 i hi).2,ih _ (hs.1 i hi).1]
    · cases hv : visible (S a) i with
      | none =>
        by_contra hh
        obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp (Ne.symm hh)
        have hm : (a,i,g) ∈ newLetters T := mem_newLetters.mpr ⟨hg,ht.2 i hi (Ne.symm hh)⟩
        rw [← hn] at hm
        cases (hv.symm.trans (mem_newLetters.mp hm).1)
      | some g =>
        have hm : (a,i,g) ∈ newLetters S :=
          mem_newLetters.mpr ⟨hv,hs.2 i hi (by simp [hv])⟩
        rw [hn] at hm
        exact (mem_newLetters.mp hm).1.symm

theorem settledList_cover {M : ℕ} {D : Set (Streams q m N)}
    (h : ∀ S ∈ D, #(allPaid S) ≤ M) :
    Cover D settledList ((2^(q*N))*((N*(levels q+1))^N*(N*(levels q*m)+1)^M)) := by
  have hc := (Cover.of_card D (fun S a => (settle (S a)).2)).pair
    ((Cover.of_card D pointer).pair (Cover.small (n := M)
      (fun S hS => (newLetters_card S).trans (h S hS))))
  simp only [Pointer,Step,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    ← pow_mul] at hc
  apply hc.determines
  intro S _ T _ he
  obtain ⟨hs,h⟩ := Prod.mk.inj he
  obtain ⟨hp,hn⟩ := Prod.mk.inj h
  exact funext fun a => Prod.ext (visible_eq_of_code hp hn a) (congrFun hs a)

end ShortRecords
