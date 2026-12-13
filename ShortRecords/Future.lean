import ShortRecords.Anchors

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m R r L : ℕ} {K : Type} [Field K] {P T : Word q m}
  {b : Fin q} {t : ℕ} {i : Step q}

theorem prior_of_settle (h : settle P = settle T) (t : ℕ) : prior P t = prior T t :=
  prior_eq.mpr ⟨fun _ _ => congrFun (settle_eq.mp h).1 _,fun _ _ => (settle_eq.mp h).2 _⟩

theorem settle_glue (hp : prior P t = prior T t) (ha : ∀ b : Fin q, t ≤ b.val → Agrees P T b) :
    settle P = settle T := by
  obtain ⟨h₁,h₂⟩ := prior_eq.mp hp
  refine settle_eq.mpr ⟨funext fun i => ?_,fun b => ?_⟩
  · rcases lt_or_ge (block i).val t with h|h
    · exact h₁ _ h
    · exact (ha _ h).visible rfl
  · rcases lt_or_ge b.val t with h|h
    · exact h₂ _ h
    · exact (ha _ h).occ

theorem mask_multi (h : settle P = settle T) (b : Fin q) : multi P b ↔ multi T b :=
  multi_congr (fun _ _ => congrFun (settle_eq.mp h).1 _)

theorem agrees_multi (h : settle P = settle T) (he : temp P b = temp T b) (hm : multi P b) :
    Agrees P T b := by
  apply agrees_of_terminal (fun _ _ => congrFun (settle_eq.mp h).1 _)
  simpa only [temp,if_pos hm,if_pos ((mask_multi h b).mp hm)] using he

theorem origin_next {c : Fin q} (h : b < c) (hne : origin L b ≠ origin L c) :
    b.val < origin L c := by
  by_contra! hle
  have hh : c.val / L ≤ b.val / L := by
    by_cases hL : L = 0
    · simp [hL]
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hL)).mpr hle
  exact hne (congrArg (· * L) (le_antisymm (Nat.div_le_div_right (show b.val ≤ c.val from h.le)) hh))

variable [NeZero q] {w z : Word q m}

def home (w : Word q m) := block (tip w)

theorem follow_low (w P : Word q m) (hi : i ≤ tip w) : follow w P i = w i :=
  splice_low w P hi

theorem follow_below (w P : Word q m) (hb : b < home w) : Agrees (follow w P) w b :=
  agrees_below _ _ hb

theorem follow_above (w P : Word q m) (hb : home w < b) : Agrees (follow w P) P b :=
  agrees_above _ _ hb

theorem follow_prior (w P : Word q m) : prior (follow w P) (home w).val = prior w (home w).val :=
  prior_of_agrees fun _ h => follow_below _ _ h

theorem follow_home (h : ¬ later P (tip w)) : Agrees (follow w P) w (home w) := by
  intro i hi
  rcases le_or_gt i (tip w) with hi'|hi'
  · exact follow_low _ _ hi'
  rw [follow,splice_high _ _ hi']
  have hp : P i = none := Classical.byContradiction fun hn => h ⟨i,hi,hi',hn⟩
  have hw : w i = none := Classical.byContradiction fun hn => (not_lt_of_ge (tip_max hn)) hi'
  exact hp.trans hw.symm

theorem follow_edge (h : ¬ later P (tip w)) :
    prior (follow w P) (edge w) = prior w (edge w) := by
  apply prior_of_agrees
  intro c hc
  rcases (show c ≤ home w from Nat.le_of_lt_succ hc).lt_or_eq with h'|h'
  · exact follow_below _ _ h'
  · subst c
    exact follow_home h

theorem follow_other (h : home w < b) (h' : home z < b)
    (hu : Agrees P T b) : Agrees (follow w P) (follow z T) b := by
  intro i hi
  exact ((follow_above _ _ h) i hi).trans ((hu i hi).trans ((follow_above _ _ h') i hi).symm)

namespace Law

variable (A : Law q m R r L K) [NeZero L] [NeZero m]

def Ordinary (P : Word q m) (b : Fin q) :=
  ∀ i j, block i = b → Adj P i j → ∀ g, P j = some g →
    A.pass (A.color (key P i)) g (j.val-i.val)

def Check (P : Word q m) (b : Fin q) :=
  multi P b → A.read P b ∉ cube (A.F (version P b))

def Future (P : Word q m) (b : Fin q) :=
  ∀ c, b < c → A.Ordinary P c ∧ (origin L b ≠ origin L c → A.Check P c)

def Eligible (P w : Word q m) :=
  ∀ b, home w < b → origin L (home w) = origin L b → A.Check (follow w P) b

def Local (P w : Word q m) :=
  P (tip w) = none ∧ A.Ordinary (follow w P) (home w) ∧ A.Check (follow w P) (home w)

omit [Field K] [NeZero L] [NeZero m] [NeZero q] in
theorem ordinary_of (hp : prior P b.val = prior T b.val) (hb : Agrees P T b)
    (h : A.Ordinary P b) : A.Ordinary T b := by
  intro i j hi ha g hg
  have he : key P i = key T i :=
    key_eq.mpr ⟨by rwa [hi], fun a he _ => hb a (he.trans hi)⟩
  rw [← he]
  exact h i j hi ((show Agrees T P (block i) by rw [hi]; exact hb.symm).adj ha)
    g ((hb j (ha.2.2.1.symm.trans hi)).trans hg)

omit [NeZero q] in
theorem block_ok (h : A.Accept P) (b : Fin q) : A.Ordinary P b ∧ A.Check P b :=
  ⟨fun i j _ ha g hg => (h i j ha g hg).1,fun hm => A.checked h hm⟩

omit [NeZero q] in
theorem accept_of (h : ∀ b, A.Ordinary P b ∧ A.Check P b) : A.Accept P := by
  intro i j ha g hg
  obtain ⟨ho,hc⟩ := h (block i)
  refine ⟨ho _ _ rfl ha _ hg,fun hf => ?_⟩
  have hh : Second P (block i) g := ⟨i,j,rfl,ha,hf,hg⟩
  rw [← hh.version]
  exact hc hh.multi

omit [NeZero q] in
theorem block_of (hp : ∀ c, c ≤ b → Agrees P T c) (h : A.Accept P) :
    A.Ordinary T b ∧ A.Check T b := by
  have hb := hp b le_rfl
  refine ⟨A.ordinary_of (prior_of_agrees fun c hc => hp c (le_of_lt hc)) hb (A.block_ok h b).1,?_⟩
  intro hm
  rw [← A.read_eq (P := P) (S := T) (fun c hc => hp c hc.le),hb.symm.version hm]
  exact (A.block_ok h b).2 ((multi_congr fun _ hi => hb.visible hi).mpr hm)

omit [NeZero q] in
theorem future_of (he : settle P = settle T) (hz : ∀ c, b < c → temp P c = temp T c)
    (h : A.Future P b) : A.Future T b := by
  intro c hc
  by_cases hm : multi T c
  · have hm' := (mask_multi he c).mpr hm
    have ha := agrees_multi he (hz c hc) hm'
    refine ⟨A.ordinary_of (prior_of_settle he _) ha (h c hc).1,fun hne _ => ?_⟩
    have hor := origin_next hc hne
    have hh : history L P (origin L c) = history L T (origin L c) := by
      funext i
      unfold history
      split_ifs with hs
      · exact hz _ (show b.val < origin L c + i.val from hor.trans_le (Nat.le_add_right _ _))
      · rfl
    have hr : A.read P c = A.read T c := by rw [read,read,prior_of_settle he _,hh]
    rw [← hr,← ha.version hm']
    exact (h c hc).2 hne hm'
  · exact ⟨fun i _ hi ha => (hm ⟨i,hi,ha.visible⟩).elim,fun _ h => (hm h).elim⟩

theorem row_iff (hw : w ∈ A.tree) (hne : w ≠ Rec.emp) (h : A.Eligible P w) :
    w ∈ Qrow A.tree P ↔ A.Local P w ∧ A.Future (follow w P) (home w) := by
  constructor
  · intro hm
    have ha := follows hm
    exact ⟨⟨(mem_Qrow.mp hm).2.2.1 _ (tip_ht hne),A.block_ok ha _⟩,
      fun c _ => ⟨(A.block_ok ha c).1,fun _ => (A.block_ok ha c).2⟩⟩
  · rintro ⟨⟨ht,hl⟩,hf⟩
    refine mem_Qrow.mpr ⟨hw,hne,fun i hi => by rw [← tip_eq hi];exact ht,?_⟩
    rw [← follow_eq hne]
    apply A.mem_tree.mpr
    apply A.accept_of
    intro b
    rcases lt_trichotomy b (home w) with hb|hb|hb
    · exact A.block_of (fun c hc => (follow_below w P (hc.trans_lt hb)).symm) (A.mem_tree.mp hw)
    · exact hb.symm ▸ hl
    · exact ⟨(hf b hb).1,if he : origin L (home w) = origin L b then h _ hb he
        else (hf b hb).2 he⟩

theorem dormant_local (hw : w ∈ A.tree) (he : P (tip w) = none) (hl : ¬later P (tip w)) :
    A.Local P w := by
  refine ⟨he,A.block_of (P := w) ?_ (A.mem_tree.mp hw)⟩
  intro c hc
  rcases hc.lt_or_eq with h|h
  · exact (follow_below _ _ h).symm
  · subst c
    exact (follow_home hl).symm

end Law

end ShortRecords
