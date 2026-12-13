import ShortRecords.Polynomial.Lists
import ShortRecords.Polynomial.Queries

noncomputable section

open Finset
open scoped Classical

namespace ShortRecords.Polynomial

open Module

variable {Γ K : Type} [Field K] [Fintype K] {k m L N u r : ℕ}

theorem uniform_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    (f : X → Y) (ha : ∀ x y, f (x+y) = f x + f y) (hf : Function.Surjective f)
    (A : Finset X) (B : Finset Y) (hg : ∀ x ∈ A, f x ∈ B) :
    #A * Fintype.card Y ≤ Fintype.card X * #B := by
  choose g h using hf
  let encode (u : A × Y) : X × B := (u.1.val + g u.2,⟨f u.1.val,hg _ u.1.property⟩)
  have he : Function.Injective encode := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ hh
    have h₁ : x.val + g y = x'.val + g y' := congrArg Prod.fst hh
    have h₂ : f x.val = f x'.val := congrArg (fun z => z.2.val) hh
    have h₃ := congrArg f h₁
    rw [ha,ha,h,h,h₂] at h₃
    have := add_left_cancel h₃
    subst y'
    exact Prod.ext (Subtype.ext (add_right_cancel h₁)) rfl
  simpa using Fintype.card_le_of_injective encode he

omit [Fintype K] in
theorem dot_repr {X : Type} [Fintype X] (f : Dual K (X → K)) :
    ∃ c : X → K, ∀ v, ∑ i, c i * v i = f v := by
  refine ⟨fun i => f (Pi.single i 1),fun v => ?_⟩
  have he : v = ∑ i, v i • (Pi.single i 1 : X → K) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  conv_rhs => rw [he,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

variable (e : Encode (Slot k m) K) (h : Batch k m L N)

omit [Fintype K] in
theorem interpolate (D : Finset (Fin L)) (s : Finset (Fin N)) (b : Fin N → K)
    (hs : ∀ i ∈ s, Fresh e D h i (h i)) :
    ∃ f : Dual K (Features K L), ∀ i ∈ s, f (phi e D (h i)) = b i := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0,by simp⟩
  | insert j s hj ih =>
    obtain ⟨f,hf⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi))
    obtain ⟨g,hg,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show phi e D (h j) ∉ prior e D h j from hs j (mem_insert_self _ _)) inferInstance
    let a := (b j - f (phi e D (h j))) / g (phi e D (h j))
    refine ⟨f + a • g, fun i hi => ?_⟩
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rcases mem_insert.mp hi with rfl | hi
    · simp [a,div_mul_cancel₀ _ hg]
    have hm : phi e D (h i) ∈ prior e D h j :=
      Submodule.subset_span ⟨⟨i,mem_Iio.mpr (hj i hi)⟩,rfl⟩
    have he : g (phi e D (h i)) ∈ (prior e D h j).map g :=
      ⟨_,hm,rfl⟩
    rw [hz,Submodule.mem_bot] at he
    rw [he,mul_zero,add_zero,hf i hi]

abbrev Pick (I : Finset Γ) (M : Finset (Fin L)) :=
  ↥I × (Σ i : Fin N, ↥(charges e M h i (h i)))

variable (I : Finset Γ) (M : Finset (Fin L))

def read (c : Coins Γ K L) (x : Pick e h I M) :=
  oracle e c x.1.val x.2.2.val (h x.2.1)

theorem read_surjective : Function.Surjective (read e h I M) := by
  intro b
  let s (j : Fin L) := univ.filter fun i => j ∈ charges e M h i (h i)
  let y (p : Γ × Fin L) (i : Fin N) :=
    if hγ : p.1 ∈ I then
      if hj : p.2 ∈ charges e M h i (h i) then
        b (⟨p.1,hγ⟩,⟨i,⟨p.2,hj⟩⟩)
      else 0
    else 0
  have hex (p : Γ × Fin L) : ∃ c : Terms K L → K, ∀ i ∈ s p.2,
      ∑ t, c t * phi e (Iio p.2) (h i) t = y p i := by
    obtain ⟨f,hf⟩ := interpolate e h (Iio p.2) (s p.2) (y p)
      (fun i hi => (mem_filter.mp (mem_filter.mp hi).2).2)
    obtain ⟨c,hc⟩ := dot_repr f
    exact ⟨c,fun i hi => (hc _).trans (hf i hi)⟩
  choose c hc using hex
  refine ⟨c,?_⟩
  funext x
  rcases x with ⟨⟨γ,hγ⟩,⟨i,⟨j,hj⟩⟩⟩
  exact (hc (γ,j) i (mem_filter.mpr ⟨mem_univ _,hj⟩)).trans (by simp [y,hγ,hj])

theorem read_add (c c' : Coins Γ K L) :
    read e h I M (c+c') = read e h I M c + read e h I M c' := by
  funext x
  simp [read,oracle,add_mul,sum_add_distrib]

variable [Fintype Γ] [NeZero m] (F : Fin m → Cube K r)
    (G : Fin L → Option (Fin m))

def passAll (h : Batch k m L N) (I : Finset Γ) (M : Finset (Fin L)) :=
  univ.filter fun c : Coins Γ K L => ∀ i, survives F (oracle e c) I M G (h i)

theorem independent_bound (hw : ∀ g, #(cube (F g)) = 2^r) :
    let a := #I * ∑ i, #(charges e M h i (h i));
    #(passAll e F G h I M) * (Fintype.card K)^a ≤
      Fintype.card (Coins Γ K L) * (Fintype.card K - 2^r)^a := by
  let X := Pick e h I M
  let B (x : X) := (cube (F (second G (h x.2.1) x.2.2.val)))ᶜ
  have hg (c : Coins Γ K L) (hc : c ∈ passAll e F G h I M) :
      read e h I M c ∈ Fintype.piFinset B := by
    apply Fintype.mem_piFinset.mpr
    intro x
    exact mem_compl.mpr (((mem_filter.mp hc).2 x.2.1).2 x.1.val x.1.property
      x.2.2.val (mem_filter.mp x.2.2.property).1)
  have hh := uniform_bound (read e h I M) (read_add e h I M) (read_surjective e h I M)
    (passAll e F G h I M) (Fintype.piFinset B) hg
  have hc : Fintype.card X = #I * ∑ i, #(charges e M h i (h i)) := by
    simp [X,Pick,Fintype.card_sigma]
  have hb : ∀ x, #(B x) = Fintype.card K - 2^r := by simp [B,card_compl,hw]
  rw [Fintype.card_fun,Fintype.card_piFinset] at hh
  simp only [hb,prod_const,card_univ] at hh
  simpa only [X,hc] using hh

end ShortRecords.Polynomial

end
