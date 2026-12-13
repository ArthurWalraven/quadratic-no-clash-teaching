import ShortRecords.Interface
import ShortRecords.Polynomial.Triangular

noncomputable section

open Finset
open scoped Classical

namespace ShortRecords.Polynomial

open Module

variable {K B : Type} [Field K] {L : ℕ}

abbrev Encode (B K : Type) := B ↪ (Fin 13 → K)
abbrev Factor (K : Type) := Option (Fin 13 × K)
abbrev Terms (K : Type) (L : ℕ) := Fin L → Factor K
abbrev Features (K : Type) (L : ℕ) := Terms K L → K

/-- Adding shifted copies of each coordinate to the tensor presentation
retains the constant projection and makes separating products explicit. -/
def factor (e : Encode B K) (z : B) : Factor K → K
  | none => 1
  | some (c,t) => e z c - t

def phi (e : Encode B K) (D : Finset (Fin L)) (z : Fin L → B) : Features K L :=
  fun t => ∏ i ∈ D, factor e (z i) (t i)

def proj (K : Type) [Field K] (D : Finset (Fin L)) : Features K L →ₗ[K] Features K L where
  toFun v t := v fun i => if i ∈ D then t i else none
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem proj_phi {D E : Finset (Fin L)} (h : D ⊆ E) (e : Encode B K) (z : Fin L → B) :
    proj K D (phi e E z) = phi e D z := by
  funext t
  change (∏ i ∈ E, factor e (z i) (if i ∈ D then t i else none)) = _
  rw [← prod_subset h (fun i _ hi => by rw [if_neg hi]; rfl)]
  exact prod_congr rfl fun i hi => by rw [if_pos hi]

variable [DecidableEq B]

def plot (D : Finset (Fin L)) (z : Fin L → B) : Finset (Fin L × B) :=
  D.image fun i => (i,z i)

@[simp] theorem mem_plot {D : Finset (Fin L)} {z : Fin L → B} {i : Fin L} {b : B} :
    (i,b) ∈ plot D z ↔ i ∈ D ∧ z i = b := by simp [plot]

variable (e : Encode B K) {D : Finset (Fin L)} {S : Finset (Fin L × B)}

/-- In a shattered subset of the graph of a word, each index is used
only once. For a fixed trace choose one separating coordinate per omitted
point. Their product kills any witness containing an extra point. -/
theorem separator (hs : ∃ z, S ⊆ plot D z) (z : Fin L → B) :
    ∃ t : Terms K L, phi e D z t ≠ 0 ∧
      ∀ w, ¬ S ∩ plot D w ⊆ S ∩ plot D z → phi e D w t = 0 := by
  obtain ⟨r,hr⟩ := hs
  have hex (i : Fin L) : ∃ a : Factor K, factor e (z i) a ≠ 0 ∧
      ∀ b, (i,b) ∈ S → z i ≠ b → factor e b a = 0 := by
    by_cases h : z i = r i
    · refine ⟨none,one_ne_zero,fun b hb hn => ?_⟩
      exact (hn (h.trans (mem_plot.mp (hr hb)).2)).elim
    have hc : ∃ c, e (z i) c ≠ e (r i) c := by
      by_contra! h'
      exact h (e.injective (funext h'))
    obtain ⟨c,hc⟩ := hc
    exact ⟨some (c,e (r i) c), sub_ne_zero.mpr hc, fun b hb _ =>
      by rw [← (mem_plot.mp (hr hb)).2]; simp [factor]⟩
  choose t ht hz using hex
  refine ⟨t,prod_ne_zero_iff.mpr (fun i _ => ht i), ?_⟩
  intro w hn
  obtain ⟨⟨i,b⟩,hp,hq⟩ := not_subset.mp hn
  obtain ⟨hi,hw⟩ := mem_inter.mp hp
  obtain ⟨hd,hw⟩ := mem_plot.mp hw
  have hne : z i ≠ b := fun he => hq (mem_inter.mpr ⟨hi,mem_plot.mpr ⟨hd,he⟩⟩)
  exact prod_eq_zero hd (by rw [hw]; exact hz i b hi hne)

theorem shatter_rank (A : Finset (Fin L → B)) (h : (A.image (plot D)).Shatters S)
    {W : Submodule K (Features K L)} [Module.Finite K W]
    (hw : ∀ z ∈ A, phi e D z ∈ W) :
    2 ^ #S ≤ finrank K W := by
  have hex (s : S.powerset) : ∃ z ∈ A, S ∩ plot D z = s.val := by
    obtain ⟨v,hv,he⟩ := h (mem_powerset.mp s.property)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact ⟨z,hz,he⟩
  choose z hz he using hex
  have hs : ∃ r, S ⊆ plot D r := by
    let s : S.powerset := ⟨S,mem_powerset.mpr (Subset.refl _)⟩
    exact ⟨z s,(he s).symm.subset.trans inter_subset_right⟩
  choose t ht ho using fun s => separator e hs (z s)
  let v (s : S.powerset) := phi e D (z s)
  have hi : LinearIndependent K v := by
    apply triangular S.powerset v (fun s => LinearMap.proj (t s)) ht
    intro x y hn
    exact ho x (z y) (by rwa [he,he])
  simpa using rank_lower hi (fun s => hw (z s) (hz s))

theorem plot_card [Fintype B] (A : Finset (Fin L → B))
    {W : Submodule K (Features K L)} [Module.Finite K W]
    (hw : ∀ z ∈ A, phi e D z ∈ W) {t : ℕ} (ht : finrank K W ≤ 2 ^ t) :
    #(A.image (plot D)) ≤ (L * Fintype.card B + 1)^t := by
  refine (card_le_card_shatterer _).trans ?_
  have h : ∀ S ∈ (A.image (plot D)).shatterer, #S ≤ t := by
    intro S hs
    have hh := (shatter_rank e A (mem_shatterer.mp hs) hw).trans ht
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  simpa using small_sets _ h

end ShortRecords.Polynomial

end
