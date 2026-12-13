import ShortRecords.Future

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m R r L C : ℕ} {K : Type} [Field K] [NeZero q] [NeZero m] [NeZero L]
  {w z P T : Word q m} {A : Law q m R r L K} {X Y : Finset (Word q m)}
  {D E : Set (Word q m)} {e : Word q m → Bool}

def Realizes (A : Law q m R r L K) (D : Set (Word q m)) (X : Finset (Word q m)) :=
  ∀ b : Word q m → Prop, ∃ P ∈ D, ∀ w ∈ X, w ∈ Qrow A.tree P ↔ b w

structure Prepared (A : Law q m R r L K) (D : Set (Word q m))
    (X : Finset (Word q m)) (e : Word q m → Bool) : Prop where
  valid : ∀ w ∈ X, w ∈ A.tree ∧ w ≠ Rec.emp
  eligible : ∀ w ∈ X, ∀ P ∈ D, A.Eligible P w
  mode : ∀ w ∈ X, ∀ P ∈ D, later P (tip w) ↔ e w = true
  untied : ∀ w ∈ X, ∀ P ∈ D, ¬later P (tip w) → P (tip w) = none

omit [NeZero q] [NeZero m] in
theorem Realizes.sub (h : Realizes A D X) (hy : Y ⊆ X) : Realizes A D Y := by
  intro b
  obtain ⟨P,hp,he⟩ := h b
  exact ⟨P,hp,fun _ hw => he _ (hy hw)⟩

theorem Prepared.sub (h : Prepared A D X e) (hy : Y ⊆ X) (he : E ⊆ D) :
    Prepared A E Y e :=
  ⟨fun _ hw => h.valid _ (hy hw),fun _ hw _ hp => h.eligible _ (hy hw) _ (he hp),
    fun _ hw _ hp => h.mode _ (hy hw) _ (he hp),fun _ hw _ hp => h.untied _ (hy hw) _ (he hp)⟩

def activeKey (w : Word q m) := key w (tip w)

omit [NeZero m] in
theorem active_anchors (hp : ∀ w ∈ X, ∀ P ∈ D, w ∈ Qrow A.tree P)
    (ha : ∀ w ∈ X, ∀ P ∈ D, later P (tip w)) (hi : Set.InjOn activeKey (↑X : Set (Word q m))) :
    Anchors A D X true := by
  refine ⟨hp,fun w hw P hP => iff_of_true (ha w hw P hP) rfl,?_⟩
  intro w hw z hz P hP T hT hle hm
  simp only [Match, if_true] at hm
  have hw' : later (follow w P) (tip w) := (later_high _ _ le_rfl).mpr (ha _ hw _ hP)
  have hz' : later (follow z T) (tip z) := (later_high _ _ le_rfl).mpr (ha _ hz _ hT)
  have he : tip w = tip z := by
    rcases hle.lt_or_eq with hl|he
    · have h₀ := (mem_Qrow.mp (hp _ hz _ hP)).2
      have hnone := h₀.2.1 _ (tip_ht h₀.1)
      have hl' : follow w P (tip z) = none := (splice_high _ _ hl).trans hnone
      have hv : visible (follow w P) (tip z) = none := by simp [visible,hl']
      rw [hm.1 _ le_rfl, visible_eq hz',follow_low _ _ le_rfl] at hv
      exact (tip_mem h₀.1 hv).elim
    · exact he
  apply hi hw hz
  have he₁ := key_of_eq (P := follow w P) (R := w) (i := tip w) fun _ h => follow_low _ _ h
  have he₂ := key_of_eq (P := follow z T) (R := z) (i := tip z) fun _ h => follow_low _ _ h
  unfold activeKey
  rw [← he₁,← he₂,he]
  rw [he] at hw'
  exact (key_paid hw' hz').mpr ⟨hm.1,(prior_eq.mp hm.2).2⟩

omit [NeZero m] [NeZero L] in
theorem active_blocks (h : activeKey w = activeKey z) (P : Word q m) :
    home w = home z ∧ settle (follow w P) = settle (follow z P) ∧
    ∀ c, home w ≤ c → Agrees (follow w P) (follow z P) c := by
  have ht := key_step h
  have hh : home w = home z := congrArg block ht
  unfold activeKey at h
  rw [← ht] at h
  obtain ⟨hp,hs⟩ := key_eq.mp h
  have hb (c) (hc : home w ≤ c) : Agrees (follow w P) (follow z P) c := by
    rcases hc.lt_or_eq with hc|hc
    · exact follow_other hc (hh.symm.trans_lt hc) (fun _ _ => rfl)
    · subst c
      intro i hi
      rcases le_or_gt i (tip w) with hi'|hi'
      · rw [follow_low _ _ hi',follow_low _ _ (hi'.trans_eq ht),hs i hi hi']
      · exact (splice_high _ _ hi').trans (splice_high _ _ (ht.symm.trans_lt hi')).symm
  refine ⟨hh,settle_glue (t := (home w).val) ?_ hb,hb⟩
  rw [follow_prior,hh,follow_prior,← hh]
  exact hp

theorem active_pattern (h : Prepared A D X e) (hw : w ∈ X) (hz : z ∈ X)
    (ha : e w = true) (hp : P ∈ D) (hw' : w ∈ Qrow A.tree P)
    (he : activeKey w = activeKey z) :
    z ∈ Qrow A.tree P ↔ A.read z (home z) ∉ cube (A.F (version (follow w P) (home w))) := by
  have ht := key_step he
  obtain ⟨hb,hs,hb'⟩ := active_blocks he P
  have hl := (h.mode w hw P hp).mpr ha
  have hv : visible (follow w P) (tip w) ≠ none := visible_some.mpr
    ⟨by rw [follow_low _ _ le_rfl]; exact tip_mem (h.valid _ hw).2,(later_high _ _ le_rfl).mpr hl⟩
  have hm : multi (follow w P) (home w) := ⟨_,rfl,hv⟩
  have hm' := (mask_multi hs _).mp hm
  have he' := (hb' _ le_rfl).version hm
  have hc := Law.follows hw'
  have hf : A.Future (follow w P) (home w) := fun c _ =>
    ⟨(A.block_ok hc c).1,fun _ => (A.block_ok hc c).2⟩
  have hg := A.future_of hs (fun c h => (hb' c h.le).temp) hf
  have ho := A.ordinary_of (prior_of_settle hs _) (hb' _ le_rfl) (A.block_ok hc _).1
  have htip : P (tip z) = none := ht ▸ (mem_Qrow.mp hw').2.2.1 _ (tip_ht (h.valid _ hw).2)
  have hr : A.read (follow z P) (home z) = A.read z (home z) :=
    A.read_eq fun _ h => follow_below _ _ h
  rw [A.row_iff (h.valid _ hz).1 (h.valid _ hz).2 (h.eligible _ hz _ hp)]
  unfold Law.Local Law.Check
  rw [hr,← hb,← he']
  exact ⟨fun h => h.1.2.2 hm',fun h => ⟨⟨htip,ho,fun _ => h⟩,hg⟩⟩

def groupBound (C : ℕ) := 2*(1+(2*C+1)*C)

theorem power_small {n C : ℕ} (h : 2^n ≤ (n+1)^C + 1) : n ≤ groupBound C := by
  let t := 2*C+1
  have h₁ : 2^n ≤ 2^(1+(t+n/2^t)*C) := by
    rw [pow_add,pow_one,pow_mul]
    have hpos : 0 < (n+1)^C := by positivity
    exact h.trans (le_trans (by omega : (n+1)^C + 1 ≤ 2*(n+1)^C)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_cost _ _) _)))
  have hb := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₁
  rw [add_mul] at hb
  have hh : n / 2^t * (2*C) ≤ n :=
    (Nat.mul_le_mul_left _ ((by omega : 2*C ≤ t).trans Nat.lt_two_pow_self.le)).trans
      (Nat.div_mul_le_self _ _)
  rw [show n / 2^t * (2*C) = 2*(n / 2^t * C) by ring] at hh
  change n ≤ 2*(1+t*C)
  omega

theorem active_small (ht : GoodTables q (levels q) m R r C K A.pass A.F)
    (h : Prepared A D X e) (hr : Realizes A D X) (ha : ∀ x ∈ X, e x = true)
    (he : ∀ x ∈ X, ∀ y ∈ X, activeKey x = activeKey y) : #X ≤ groupBound C := by
  let v (i : X) := A.read i.val (home i.val)
  let B := univ.image fun g : Fin m => fun i : X => decide (v i ∈ cube (A.F g))
  have hs : (univ : Finset (X → Bool)) ⊆ insert (fun _ => true) B := by
    intro b _
    obtain ⟨P,hp,hl⟩ := hr (fun w => ∃ hw : w ∈ X, b ⟨w,hw⟩ = false)
    have hb (w : X) : w.val ∈ Qrow A.tree P ↔ b w = false := by
      rw [hl _ w.property]
      exact ⟨fun ⟨_,h⟩ => h,fun hh => ⟨w.property,hh⟩⟩
    by_cases hw : ∃ w : X, b w = false
    · obtain ⟨w,hw⟩ := hw
      refine mem_insert_of_mem (mem_image.mpr
        ⟨version (follow w.val P) (home w.val),mem_univ _,?_⟩)
      funext i
      have heq := (hb i).symm.trans (active_pattern h w.property i.property (ha _ w.property)
        hp ((hb w).mpr hw) (he _ w.property _ i.property))
      unfold v
      cases hi : b i <;> simp [hi] at heq ⊢ <;> exact heq
    · push Not at hw
      exact mem_insert.mpr (Or.inl (funext fun i => by simpa using hw i))
  have hc : #(univ : Finset (X → Bool)) ≤ (Fintype.card X+1)^C + 1 :=
    (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (ht.cubeCount X v) _))
  apply power_small
  simpa [Fintype.card_fun] using hc

end ShortRecords
