import Quadratic

/-!
The contract uses sets of positive sites and labeled observations directly.
Its statement is independent of the construction and of the project’s
definitions of teaching and compression.
-/

open Finset Filter

namespace QuadraticVerification

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def individual (C : Finset (Finset X)) (x : Finset X) :=
  sInf {n | ∃ S : Finset X, (∀ y ∈ C, y ∩ S = x ∩ S → y = x) ∧ #S = n}

noncomputable def minimum (C : Finset (Finset X)) :=
  sInf {n | ∃ x ∈ C, individual C x = n}

noncomputable def noClash (C : Finset (Finset X)) :=
  sInf {n | ∃ T : C → Finset X,
    (∀ x y, x ≠ y → x.val ∩ (T x ∪ T y) ≠ y.val ∩ (T x ∪ T y)) ∧ ∀ x, #(T x) ≤ n}

def full (x : Finset X) := univ.image fun i => (i, decide (i ∈ x))

abbrev Observation (C : Finset (Finset X)) :=
  {S : Finset (X × Bool) // ∃ x ∈ C, S ⊆ full x}

noncomputable def compression (C : Finset (Finset X)) (stable : Bool) :=
  sInf {n | ∃ (E : Observation C → Observation C) (D : Observation C → X → Bool),
    (∀ S, (E S).val ⊆ S.val) ∧
    ((∀ S i b, (i,b) ∈ S.val → D (E S) i = b) ∧
      (stable = true → ∀ S R, (E S).val ⊆ R.val ∧ R.val ⊆ S.val → D (E R) = D (E S))) ∧
    ∀ S, #(E S).val ≤ n}

def labeled (C : Finset (Finset X)) (a b : ℕ) :=
  ∃ (E : Finset (X × Bool) → Finset (X × Bool) × List Bool)
    (D : Finset (X × Bool) → List Bool → X → Bool),
    ∀ S, (∃ h ∈ {h : X → Bool | ∃ x ∈ C, ∀ i, h i = decide (i ∈ x)},
      ∀ i b, (i,b) ∈ S → h i = b) →
        (E S).1 ⊆ S ∧ #(E S).1 ≤ a ∧ (E S).2.length ≤ b ∧
        ∀ i b, (i,b) ∈ S → D (E S).1 (E S).2 i = b

def unlabeled (C : Finset (Finset X)) (n : ℕ) :=
  ∃ (E : Finset (X × Bool) → Finset X) (D : Finset X → X → Bool),
    ∀ S, (∃ h ∈ {h : X → Bool | ∃ x ∈ C, ∀ i, h i = decide (i ∈ x)},
      ∀ i b, (i,b) ∈ S → h i = b) →
        (∀ i ∈ E S, ∃ b, (i,b) ∈ S) ∧ #(E S) ≤ n ∧ ∀ i b, (i,b) ∈ S → D (E S) i = b

def obligations {n : ℕ} (C : Finset (Finset (Fin n))) (d r : ℕ) :=
  C.Nonempty ∧
  (∃ S : Finset (Fin n), #S = d ∧ ∀ W ⊆ S, ∃ x ∈ C, S ∩ x = W) ∧
  (∀ S : Finset (Fin n), (∀ W ⊆ S, ∃ x ∈ C, S ∩ x = W) → #S ≤ d) ∧
  (∀ x ∈ C, individual C x = r ∧
    ∃ U ⊆ x, #U = r ∧ ∀ y ∈ C, y ∩ U = x ∩ U → y = x) ∧
  minimum C = r ∧ C.powerset.sup minimum = r ∧ C.sup (individual C) = r ∧
  noClash C = r ∧ r ≤ compression C true ∧
  (∀ (T : C → Finset (Fin n)) (P : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)),
    (∀ x : C, ∀ S, T x ⊆ S → P S (x.val ∩ S) = x.val) → ∃ x, r ≤ #(T x)) ∧
  (∀ (Aux : Type) (E : Finset (Fin n × Bool) → Finset (Fin n × Bool) × Aux)
    (D : Finset (Fin n × Bool) → Aux → Fin n → Bool),
    (∀ x ∈ C, (E (full x)).1 ⊆ full x) →
    (∀ x ∈ C, ∀ i, D (E (full x)).1 (E (full x)).2 i = decide (i ∈ x)) →
    (∀ x ∈ C, ∀ R, (E (full x)).1 ⊆ R → R ⊆ full x →
      D (E R).1 (E R).2 = D (E (full x)).1 (E (full x)).2) →
    ∃ x ∈ C, r ≤ #(E (full x)).1) ∧
  labeled C d 0 ∧ unlabeled C d ∧
  (∀ a b, labeled C a b → d ≤ 87*(a+b)) ∧ (∀ a, unlabeled C a → d ≤ a) ∧
  (∀ S W : Finset (Fin n), (C.filter fun x => x ∩ S = W).Nonempty →
    2 ^ (r - #S) ≤ #(C.filter fun x => x ∩ S = W)) ∧
  (∀ S : Finset (Fin n), #S = d+1 → ∃ W ⊆ S, (C.filter fun x => x ∩ S = W) = ∅)

theorem unpack {n d r : ℕ} {C : Finset (Finset (Fin n))} (h : Quadratic.Bounds C d r) :
    obligations C d r := by
  refine ⟨h.inhabited,?_,?_,h.positive,h.minimum,h.recursive,h.maximum,
    h.noclash,h.stableSize,h.stable,fun _ => h.stable_auxiliary,h.labeled,h.unlabeled,
    h.labeledLower,h.unlabeledLower,h.many,h.missing⟩
  · have hn : C.shatterer.Nonempty := by
      obtain ⟨x,hx⟩ := h.inhabited
      exact ⟨∅,mem_shatterer.mpr (fun W hw => ⟨x,hx,by simp [subset_empty.mp hw]⟩)⟩
    obtain ⟨S,hs,he⟩ := C.shatterer.exists_mem_eq_sup hn card
    exact ⟨S,he.symm.trans h.vc,fun _ hw => mem_shatterer.mp hs hw⟩
  intro S hs
  have hh : C.Shatters S := fun _ hw => hs _ hw
  exact hh.card_le_vcDim.trans_eq h.vc

theorem simultaneous :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      ∃ (n r : ℕ) (C : Finset (Finset (Fin n))),
        c * (d : ℝ)^2 ≤ r ∧ (r : ℝ) ≤ A * (d : ℝ)^2 ∧ obligations C d r := by
  obtain ⟨c,A,hc,hA,h⟩ := Quadratic.main
  obtain ⟨d₀,hd⟩ := eventually_atTop.1 h
  refine ⟨c,A,hc,hA,d₀,fun d h₀ => ?_⟩
  obtain ⟨n,r,C,hl,hu,h⟩ := hd d h₀
  exact ⟨n,r,C,hl,hu,unpack h⟩

def shortAndMean {n : ℕ} (C : Finset (Finset (Fin n))) (k : ℕ) (cost : C → ℕ) :=
  #{x | cost x < k+1} * 2^(k^2) ≤ #C * (k*k^10+1) ∧
  #C * (k+1) * (2^(k^2) - (k*k^10+1)) ≤ (∑ x, cost x) * 2^(k^2)

theorem quantitative :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      ∃ (n k : ℕ) (C : Finset (Finset (Fin n))),
        c * (d : ℝ)^2 ≤ (↑(k+1 : ℕ) : ℝ) ∧ (↑(k+1 : ℕ) : ℝ) ≤ A * (d : ℝ)^2 ∧
        obligations C d (k+1) ∧
        (∀ T : C → Finset (Fin n),
          (∀ x y, x ≠ y → x.val ∩ (T x ∪ T y) ≠ y.val ∩ (T x ∪ T y)) →
          shortAndMean C k (fun x => #(T x))) ∧
        (∀ (T : C → Finset (Fin n)) (P : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)),
          (∀ x : C, ∀ S, T x ⊆ S → P S (x.val ∩ S) = x.val) →
          shortAndMean C k (fun x => #(T x))) ∧
        (∀ (Aux : Type) (E : Finset (Fin n × Bool) → Finset (Fin n × Bool) × Aux)
          (D : Finset (Fin n × Bool) → Aux → Fin n → Bool),
          (∀ x ∈ C, (E (full x)).1 ⊆ full x) →
          (∀ x ∈ C, ∀ i, D (E (full x)).1 (E (full x)).2 i = decide (i ∈ x)) →
          (∀ x ∈ C, ∀ R, (E (full x)).1 ⊆ R → R ⊆ full x →
            D (E R).1 (E R).2 = D (E (full x)).1 (E (full x)).2) →
          shortAndMean C k (fun x => #(E (full x.val)).1)) := by
  obtain ⟨c,A,hc,hA,h⟩ := Quadratic.fraction
  obtain ⟨d₀,hd⟩ := eventually_atTop.1 h
  refine ⟨c,A,hc,hA,d₀,fun d h₀ => ?_⟩
  obtain ⟨n,k,C,hl,hu,h,hn,hs⟩ := hd d h₀
  refine ⟨n,k,C,hl,hu,unpack h,hn,hs,?_⟩
  exact fun _ E D hr hc ht => Quadratic.fraction_auxiliary E D hr hc ht hs

#print axioms simultaneous
#print axioms quantitative

end QuadraticVerification
