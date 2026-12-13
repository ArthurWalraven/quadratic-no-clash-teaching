import Quadratic.Law.Compare
import Quadratic.Survival.Terminal

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q k m n M L : ℕ} {F K : Type} {S T : Finset (Fin q)}
    {b : Fin q} {g g' : Fin q → Fin m} {D : Masks q k m K}

theorem offset_congr (e : Fin L) (x : K) (h : ∀ c, b < c → (c ∈ S ↔ c ∈ T))
    (hg : ∀ c ∈ S, b < c → g c = g' c) : OffsetHit D S g b e x ↔ OffsetHit D T g' b e x := by
  have he (c) : ahead S b c = ahead T b c := by
    apply congrArg card
    ext j
    by_cases hj : b < j
    · simp [hj,h j hj]
    simp [hj]
  constructor
  · rintro ⟨c,hc,hb,hl,hr,hx⟩
    rw [he] at hl hr
    exact ⟨c,(h c hb).mp hc,hb,hl,hr,by rwa [← hg c hc hb]⟩
  rintro ⟨c,hc,hb,hl,hr,hx⟩
  have hs := (h c hb).mpr hc
  rw [← he] at hl hr
  exact ⟨c,hs,hb,hl,hr,by rwa [hg c hs hb]⟩

def offset (L : ℕ) [NeZero L] (T : Finset (Fin q)) (b : Fin q) : Fin L :=
  ⟨pos T b % L,Nat.mod_lt _ (NeZero.pos L)⟩

namespace Tests

variable [Zero F] [Field K] [NeZero q] [NeZero m] [NeZero L]
    {A : Tests n q m L M F K} {P R : Word q m} {s : Tags q F}

theorem delay_iff (hb : multi P b) :
    let T := multiples M (zone M b) P
    A.delayed s P b ↔ OffsetHit A.D T (version P) b (offset L T b)
      (A.poly (clip (start q M (zone M b)) s) (A.payload (zone M b) P (pos T b/L))) := by
  let T := multiples M (zone M b) P
  have hm : b ∈ T := mem_multiples.mpr ⟨rfl,hb⟩
  have hv (c) (hc : c ∈ T) (he : pos T c / L = pos T b / L + 1) :
      A.batchColor s P c =
        A.poly (clip (start q M (zone M b)) s) (A.payload (zone M b) P (pos T b/L)) := by
    rw [batchColor,(mem_multiples.mp hc).1,preceding_next he,payload]
  constructor
  · rintro ⟨c,⟨hc,h,he⟩,hx⟩
    obtain ⟨hl,hr⟩ := (previous_iff (NeZero.pos L) hm h).mp he
    exact ⟨c,hc,h,hl,hr,by rwa [← hv c hc he]⟩
  rintro ⟨c,hc,h,hl,hr,hx⟩
  have he := (previous_iff (NeZero.pos L) hm h).mpr ⟨hl,hr⟩
  exact ⟨c,⟨hc,h,he⟩,by rwa [hv c hc he]⟩

omit [Zero F] in
theorem coordinate (h : MatchExcept P R b) :
    let T := multiples M (zone M b) P
    ∀ j, j ≠ offset L T b →
      A.payload (zone M b) P (pos T b/L) j = A.payload (zone M b) R (pos T b/L) j := by
  intro T j hj
  rw [payload,payload,← multiples_visible M (zone M b) h.seen]
  apply frame_eq
  intro c hc he
  apply A.terminalCode_eq
  refine h.other c ?_ (mem_multiples.mp hc).2
  rintro rfl
  exact hj (Fin.ext (quotient j he).2.symm)

omit [Zero F] in
theorem read_self (A : Tests n q m L M F K) (hb : multi P b) :
    let T := multiples M (zone M b) P
    A.payload (zone M b) P (pos T b/L) (offset L T b) = A.terminalCode P b :=
  own_slot (mem_multiples.mpr ⟨rfl,hb⟩)

theorem affine_delay [Fintype K] (hp : GoodTest A.D A.poly) (s : Tags q F) (hb : multi P b) :
    ∃ (e : Fin L) (f : K × K), ∀ R, MatchExcept P R b →
      (A.delayed s R b ↔ OffsetHit A.D (multiples M (zone M b) R) (version R) b e
        (affine f (A.terminalCode R b))) := by
  let T := multiples M (zone M b) P
  let x := clip (start q M (zone M b)) s
  obtain ⟨f,hf⟩ := hp.line x (A.payload (zone M b) P (pos T b/L)) (offset L T b)
  refine ⟨offset L T b,f,fun R h => ?_⟩
  have hr := (multi_congr (P := P) (R := R) (fun _ _ => congrFun h.seen _)).mp hb
  have he := multiples_visible M (zone M b) h.seen
  have hv := hf _ (coordinate h)
  have hc := A.read_self hr
  dsimp only at hc
  rw [← he] at hc
  rw [hc] at hv
  apply (delay_iff (A := A) (s := s) hr).trans
  rw [← he,hv]

end Tests

end Quadratic

end
