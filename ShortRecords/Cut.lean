import ShortRecords.Paid
import ShortRecords.Law

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m N : ℕ} {P R w : Word q m} {i j c d : Step q} {b : Fin q}

def splice (w P : Word q m) (c : Step q) := Rec.merge (c.val+1) w P

def suffix (P : Word q m) (c : Step q) := splice Rec.emp P c

def cut (S : Streams q m N) (c : Step q) : Streams q m N := fun a => suffix (S a) c

theorem splice_low (w P : Word q m) (h : i ≤ c) : splice w P c i = w i :=
  if_pos (Nat.lt_succ_iff.mpr h)

theorem splice_high (w P : Word q m) (h : c < i) : splice w P c i = P i :=
  if_neg (Nat.not_lt.mpr h)

theorem suffix_low (P : Word q m) (h : i ≤ c) : suffix P c i = none :=
  splice_low _ _ h

theorem suffix_high (P : Word q m) (h : c < i) : suffix P c i = P i :=
  splice_high _ _ h

theorem suffix_lt (h : suffix P c i ≠ none) : c < i :=
  lt_of_not_ge fun hi => h (suffix_low _ hi)

theorem agrees_above (w P : Word q m) (hb : block c < b) : Agrees (splice w P c) P b :=
  fun _ ha => splice_high _ _ (block_lt (hb.trans_eq ha.symm))

theorem agrees_below (w P : Word q m) (hb : b < block c) : Agrees (splice w P c) w b :=
  fun _ ha => splice_low _ _ (block_lt (ha.trans_lt hb)).le

theorem later_high (w P : Word q m) (h : c ≤ i) :
    later (splice w P c) i ↔ later P i := by
  constructor
  · rintro ⟨j,hb,hj,hp⟩
    exact ⟨j,hb,hj,by rwa [splice_high _ _ (h.trans_lt hj)] at hp⟩
  · rintro ⟨j,hb,hj,hp⟩
    exact ⟨j,hb,hj,by rwa [splice_high _ _ (h.trans_lt hj)]⟩

theorem visible_high (w P : Word q m) (h : c < i) :
    visible (splice w P c) i = visible P i := by
  simp only [visible,splice_high _ _ h,later_high _ _ h.le]

theorem later_low (w : Word q m) (h : i ≤ c) (hm : later P c ↔ later R c) :
    later (splice w P c) i ↔ later (splice w R c) i := by
  have aux {P R : Word q m} (hm : later P c → later R c)
      (hp : later (splice w P c) i) : later (splice w R c) i := by
    obtain ⟨j,hb,hij,hj⟩ := hp
    rcases le_or_gt j c with hjc|hcj
    · exact ⟨j,hb,hij,by rwa [splice_low _ _ hjc,← splice_low w P hjc]⟩
    have hc := step_between h hcj.le hb.symm
    rw [splice_high _ _ hcj] at hj
    obtain ⟨a,ha,ha',hr⟩ := hm ⟨j,hb.trans hc.symm,hcj,hj⟩
    exact ⟨a,ha.trans hc,h.trans_lt ha',by rwa [splice_high _ _ ha']⟩
  exact ⟨aux hm.mp,aux hm.mpr⟩

theorem visible_low (w : Word q m) (h : i ≤ c) (hm : later P c ↔ later R c) :
    visible (splice w P c) i = visible (splice w R c) i := by
  simp only [visible,splice_low _ _ h,later_low w h hm]

theorem occ_low (w : Word q m) (h : b ≤ block c) (hm : later P c ↔ later R c) :
    occ (splice w P c) b ↔ occ (splice w R c) b := by
  rcases h.lt_or_eq with hb|hb
  · exact (agrees_below w P hb).occ.trans (agrees_below w R hb).occ.symm
  subst b
  have aux {P R : Word q m} (hm : later P c → later R c)
      (hp : occ (splice w P c) (block c)) : occ (splice w R c) (block c) := by
    obtain ⟨i,hi,hp⟩ := hp
    rcases le_or_gt i c with hic|hci
    · exact ⟨i,hi,by rwa [splice_low _ _ hic,← splice_low w P hic]⟩
    rw [splice_high _ _ hci] at hp
    obtain ⟨a,ha,ha',hr⟩ := hm ⟨i,hi,hci,hp⟩
    exact ⟨a,ha,by rwa [splice_high _ _ ha']⟩
  exact ⟨aux hm.mp,aux hm.mpr⟩

theorem splice_key (w : Word q m) (h : c < i) (hp : later P i) (hr : later R i)
    (hm : later P c ↔ later R c) :
    key (splice w P c) i = key (splice w R c) i ↔
    (∀ a, c < a → a ≤ i → visible P a = visible R a) ∧
    (∀ b, block c < b → b < block i → (occ P b ↔ occ R b)) := by
  rw [key_paid ((later_high _ _ h.le).mpr hp) ((later_high _ _ h.le).mpr hr)]
  constructor
  · rintro ⟨hv,ho⟩
    exact ⟨fun a ha ha' => by simpa only [visible_high _ _ ha] using hv a ha',
      fun b hb hb' => (agrees_above w P hb).occ.symm.trans
        ((ho b hb').trans (agrees_above w R hb).occ)⟩
  · rintro ⟨hv,ho⟩
    constructor
    · intro a ha
      rcases le_or_gt a c with h'|h'
      · exact visible_low _ h' hm
      · rw [visible_high _ _ h',visible_high _ _ h',hv a h' ha]
    · intro b hb
      rcases le_or_gt b (block c) with h'|h'
      · exact occ_low _ h' hm
      · exact (agrees_above w P h').occ.trans
          ((ho b h' hb).trans (agrees_above w R h').occ.symm)

theorem key_lower (h : c ≤ d) (hd : d < i) (hp : later P i) (hr : later R i)
    (hm : later P d ↔ later R d) (hk : key (suffix P c) i = key (suffix R c) i) :
    key (splice w P d) i = key (splice w R d) i := by
  obtain ⟨hv,ho⟩ := (key_paid ((later_high _ _ (h.trans hd.le)).mpr hp)
    ((later_high _ _ (h.trans hd.le)).mpr hr)).mp hk
  apply (splice_key w hd hp hr hm).mpr
  refine ⟨fun a ha ha' => ?_,fun b hb hb' => ?_⟩
  · simpa only [visible_high _ _ (h.trans_lt ha)] using hv a ha'
  · have hh := (block_mono h).trans_lt hb
    exact (agrees_above _ P hh).occ.symm.trans ((ho _ hb').trans (agrees_above _ R hh).occ)

theorem settle_lower (w : Word q m) (h : c ≤ d) (hm : later P d ↔ later R d)
    (he : settle (suffix P c) = settle (suffix R c)) :
    settle (splice w P d) = settle (splice w R d) := by
  obtain ⟨hv,ho⟩ := settle_eq.mp he
  apply settle_eq.mpr
  constructor
  · funext i
    rcases le_or_gt i d with hi|hi
    · exact visible_low _ hi hm
    · rw [visible_high _ _ hi,visible_high _ _ hi]
      simpa only [suffix,visible_high _ _ (h.trans_lt hi)] using congrFun hv i
  · intro b
    rcases le_or_gt b (block d) with hb|hb
    · exact occ_low _ hb hm
    have hh := (block_mono h).trans_lt hb
    exact (agrees_above _ P hb).occ.trans <| (agrees_above _ P hh).occ.symm.trans <|
      (ho b).trans <| (agrees_above _ R hh).occ.trans (agrees_above _ R hb).occ.symm

def Uniform (S : Streams q m N) (c : Step q) :=
  ∀ a b, later (S a) c ↔ later (S b) c

theorem paid_mono {S : Streams q m N} (h : c ≤ d) (hm : Uniform S d) :
    #(allPaid (cut S d)) ≤ #(allPaid (cut S c)) := by
  let V := allPaid (cut S d)
  have pick (x : V) : ∃ a i, visible (suffix (S a) d) i ≠ none ∧
      key (suffix (S a) d) i = x.val := mem_allPaid.mp x.property
  choose a i hv hk using pick
  have lo (x : V) : d < i x := suffix_lt (visible_some.mp (hv x)).1
  have hi (x : V) : visible (S (a x)) (i x) ≠ none := by
    simpa only [suffix,visible_high _ _ (lo x)] using hv x
  let f := fun x : V => key (suffix (S (a x)) c) (i x)
  have inj : Function.Injective f := by
    intro x y he
    have hxy : i x = i y := key_step he
    apply Subtype.ext
    rw [← hk x,← hk y,hxy]
    have hl := (visible_some.mp (hi x)).2
    unfold f at he
    rw [hxy] at hl he
    exact key_lower h (lo y) hl (visible_some.mp (hi y)).2 (hm _ _) he
  have hs : univ.image f ⊆ allPaid (cut S c) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    refine mem_allPaid.mpr ⟨a x,i x,?_,rfl⟩
    simpa only [cut,suffix,visible_high _ _ (h.trans_lt (lo x))] using hi x
  simpa only [card_image_of_injective _ inj, card_univ,Fintype.card_coe] using card_le_card hs

end ShortRecords
