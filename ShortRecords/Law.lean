import ShortRecords.Second
import NearQuadraticTeaching.Construction

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q k m R r L : ℕ} {K : Type} [Field K]
  {P S : Word q m} {i j : Step q} {b : Fin q}

def origin (L : ℕ) (b : Fin q) := b.val / L * L

def slot (L : ℕ) [NeZero L] (b : Fin q) : Fin L := ⟨b.val % L,Nat.mod_lt _ (NeZero.pos L)⟩

theorem origin_le (L : ℕ) (b : Fin q) : origin L b ≤ b.val := Nat.div_mul_le_self _ _

theorem origin_add (L : ℕ) [NeZero L] (b : Fin q) :
    origin L b + (slot L b).val = b.val := by
  simp only [origin,slot,Nat.div_add_mod,mul_comm (b.val / L)]

def history (L : ℕ) (P : Word q m) (o : ℕ) : History (levels q) m L :=
  fun j => if h : o + j.val < q then temp P ⟨o+j.val,h⟩ else none

structure Law (q m R r L : ℕ) (K : Type) where
  pass : Test R m
  F : Fin m → Cube K r
  oracle : Oracle (Settled q m) K (levels q) m L
  color : Key q m → Fin R
  past : ∀ γ j z z', (∀ b < j, z b = z' b) → oracle γ j z = oracle γ j z'

def tip [NeZero q] (P : Word q m) : Step q :=
  ⟨Rec.ht P - 1, by
    have := Rec.ht_le_k P
    have : 0 < levels q := pow_pos (NeZero.pos q) _
    omega⟩

theorem tip_eq [NeZero q] (h : i.val + 1 = Rec.ht P) : tip P = i := by
  ext
  simp [tip,← h]

theorem tip_ht [NeZero q] (h : P ≠ Rec.emp) : (tip P).val + 1 = Rec.ht P :=
  Nat.sub_add_cancel (Rec.ht_pos h)

theorem tip_mem [NeZero q] (h : P ≠ Rec.emp) : P (tip P) ≠ none := by
  obtain ⟨i,hi,hp⟩ := Rec.exists_top h
  rwa [tip_eq hi]

theorem tip_max [NeZero q] (h : P i ≠ none) : i ≤ tip P := by
  have := Rec.lt_ht h
  change i.val ≤ Rec.ht P - 1
  omega

theorem adj_last (ha : Adj P i j) (h : ∀ a, a < j → P a = S a) (hh : Rec.ht S ≤ j.val) :
    i.val + 1 = Rec.ht S := by
  have hp := Rec.lt_ht (show S i ≠ none by rw [← h i ha.2.2.2.1];exact ha.1)
  have he : Rec.ht S ≤ i.val+1 := by
    apply Rec.ht_le_iff.mpr
    intro a hi
    by_cases hj : a < j
    · rw [← h a hj,ha.2.2.2.2 a (show i.val < a.val from hi) hj]
    · exact Rec.eq_none_of_ht_le hh (le_of_not_gt hj)
  omega

namespace Law

variable (A : Law q m R r L K) [NeZero L]

def read (P : Word q m) (b : Fin q) :=
  A.oracle (prior P (origin L b)) (slot L b) (history L P (origin L b))

omit [Field K] in
theorem read_eq (h : ∀ c, c < b → Agrees P S c) : A.read P b = A.read S b := by
  unfold read
  rw [prior_of_agrees (P := P) (R := S) (t := origin L b)
    (fun c hc => h c (hc.trans_le (origin_le L b)))]
  apply A.past
  intro j hj
  have hj' : origin L b + j.val < b.val := by
    simpa only [origin_add] using Nat.add_lt_add_left (show j.val < (slot L b).val from hj) (origin L b)
  have hq := hj'.trans b.isLt
  simp only [history,dif_pos hq,(h ⟨_,hq⟩ hj').temp]

def Accept (P : Word q m) : Prop :=
  ∀ i j, Adj P i j → ∀ g, P j = some g →
    A.pass (A.color (key P i)) g (j.val-i.val) ∧
    (First P i → A.read P (block i) ∉ cube (A.F g))

def tree : Finset (Word q m) := univ.filter A.Accept

theorem mem_tree : P ∈ A.tree ↔ A.Accept P := by simp [tree]

theorem inherits (h : A.Accept P) (ha : Adj S i j) (he : ∀ a, a ≤ j → P a = S a)
    (g : Fin m) (hg : S j = some g) :
    A.pass (A.color (key S i)) g (j.val-i.val) ∧
      (First S i → A.read S (block i) ∉ cube (A.F g)) := by
  have hi := ha.2.2.2.1.le
  have e := h i j (adj_prior (fun a h => (he a h).symm) ha) g ((he j le_rfl).trans hg)
  have hk := key_of_eq (P := P) (R := S) (i := i) (fun a h => he a (h.trans hi))
  have hr := A.read_eq (P := P) (S := S) (b := block i) fun b hb a ha =>
    he a ((block_lt (ha.trans_lt hb)).le.trans hi)
  rw [← hk,← hr]
  exact ⟨e.1,fun hf => e.2 (first_prior (fun a h => (he a (h.trans hi)).symm) hf)⟩

theorem is_tree : IsRecTree A.tree where
  small_mem P hp := by
    apply A.mem_tree.mpr
    intro i j h
    exact (h.1 (Rec.par_eq_emp_iff.mp hp i (by
      have := Rec.lt_ht h.2.1
      have h' : i.val < j.val := h.2.2.2.1
      omega))).elim
  trunc_mem P h t := by
    apply A.mem_tree.mpr
    intro i j ha
    apply A.inherits (A.mem_tree.mp h) ha
    have hj := Rec.lt_ht ha.2.1
    have ht := Rec.ht_truncLt_le t P
    intro a h
    simp [show a.val < t from (show a.val ≤ j.val from h).trans_lt (hj.trans_le ht)]

theorem checked [NeZero m] (h : A.Accept P) (hm : multi P b) :
    A.read P b ∉ cube (A.F (version P b)) := by
  obtain ⟨i,j,rfl,ha,hf,hg⟩ := second_version hm
  exact (h i j ha _ hg).2 hf

def request [NeZero q] (j : Step q) (P : Word q m) : Fin R × ℕ × K :=
  (A.color (key P (tip P)),j.val + 1 - Rec.ht P,A.read P (block j))

theorem extend [NeZero q] {C : ℕ} (ht : GoodTables q (levels q) m R r C K A.pass A.F) :
    ExtHyp A.tree := by
  intro h hh W hw htop hgap
  let j : Step q := ⟨h,hh⟩
  let S := (W.filter fun w => h+1 - Rec.ht w ≤ q).image (A.request j)
  have hs : ∀ x ∈ S, x.2.1 ≤ q := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hw).2
  have hf (t : ℕ) : #(S.filter fun x => x.2.1 ≤ t) ≤ t := by
    refine le_trans (b := #((W.filter fun w => h+1 - Rec.ht w ≤ t).image (A.request j)))
      (card_le_card ?_) (card_image_le.trans (hgap t))
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨(mem_filter.mp hw).1,ht⟩,rfl⟩
  obtain ⟨g,hg⟩ := ht.quota S hs hf
  refine ⟨g,?_⟩
  intro w hW
  apply A.mem_tree.mpr
  intro i t ha
  have hbound := Rec.lt_ht ha.2.1
  rw [Rec.ht_snoc (htop w hW).2 hh] at hbound
  have he : ∀ a, a < j → w a = Rec.snoc w h g a := by
    intro a ha
    simp [show a.val ≠ h from (show a.val < h from ha).ne]
  rcases lt_or_eq_of_le (show t ≤ j by change t.val ≤ h; omega) with ht|ht
  · exact A.inherits (A.mem_tree.mp (hw hW)) ha (fun _ ha => he _ (ha.trans_lt ht))
  subst t
  intro g' hg'
  have hg₀ : Rec.snoc w h g j = some g := by simp [j]
  obtain rfl := Option.some.inj (hg'.symm.trans hg₀)
  have hi := adj_last ha (fun a h => (he a h).symm) (htop w hW).2
  have h₁ : ∀ a, a ≤ i → w a = Rec.snoc w h g' a := fun a ha' => he a (ha'.trans_lt ha.2.2.2.1)
  have h₂ : h + 1 - Rec.ht w = j.val - i.val := by rw [← hi]; simp [j]
  have hmem : A.request j w ∈ S :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hW,h₂.le.trans (block_gap ha.2.2.1)⟩)
  have h₃ := hg _ hmem
  simp only [request,tip_eq hi] at h₃
  have h₄ : A.read w (block i) = A.read (Rec.snoc w h g') (block i) :=
    A.read_eq fun c hc a ha => h₁ a (block_lt (ha.trans_lt hc)).le
  rw [← key_of_eq h₁,← h₄,ha.2.2.1]
  rw [← hi,Nat.add_sub_add_right] at h₃
  exact ⟨h₃.1,fun _ => h₃.2⟩

end Law

end ShortRecords
