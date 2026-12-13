import NearQuadraticTeaching.Basic
import NearQuadraticTeaching.Record

/-!
# The recursive construction `X_h`

Rows and coordinates of `X_h` are indexed by the same type `Pt m h`:
`Pt m 0 = Bool` and `Pt m (h+1) = Grp m h × Pt m h`, where `Grp m h = ℤ/(2b+1) × ℤ/(2b²+1)` and
`b = m · |Pt m h|`.  A row `(v, y)` has *center* `v` and *data* `y`; a coordinate `(B, c)` lies in
the *block* `B`.
-/

open Finset

namespace NQT

/-! ### The Sidon set `{(a, a²)}` (Lemma 2.1) -/

theorem sidon_aux {b a a' c c' : ℕ} (ha : a ≤ b) (ha' : a' ≤ b) (hc : c ≤ b) (hc' : c' ≤ b)
    (hne : a ≠ a')
    (h1 : ((a : ℕ) : ZMod (2 * b + 1)) - (a' : ℕ) = (c : ℕ) - (c' : ℕ))
    (h2 : ((a ^ 2 : ℕ) : ZMod (2 * b ^ 2 + 1)) - ((a' ^ 2 : ℕ)) = ((c ^ 2 : ℕ)) - ((c' ^ 2 : ℕ))) :
    a = c ∧ a' = c' := by
  have e1 : ((a : ℤ) - a') - (c - c') = 0 := by
    have hd : ((2 * b + 1 : ℕ) : ℤ) ∣ ((a : ℤ) - a') - (c - c') := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [sub_eq_zero]
      exact_mod_cast h1
    apply Int.eq_zero_of_abs_lt_dvd hd
    rw [abs_lt]
    push_cast
    constructor <;> omega
  have e2 : ((a : ℤ) ^ 2 - a' ^ 2) - (c ^ 2 - c' ^ 2) = 0 := by
    have hd : ((2 * b ^ 2 + 1 : ℕ) : ℤ) ∣ ((a : ℤ) ^ 2 - a' ^ 2) - (c ^ 2 - c' ^ 2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [sub_eq_zero]
      exact_mod_cast h2
    apply Int.eq_zero_of_abs_lt_dvd hd
    have ha2 : (a : ℤ) ^ 2 ≤ b ^ 2 := by exact_mod_cast Nat.pow_le_pow_left ha 2
    have ha'2 : (a' : ℤ) ^ 2 ≤ b ^ 2 := by exact_mod_cast Nat.pow_le_pow_left ha' 2
    have hc2 : (c : ℤ) ^ 2 ≤ b ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hc 2
    have hc'2 : (c' : ℤ) ^ 2 ≤ b ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hc' 2
    have p1 := sq_nonneg (a : ℤ)
    have p2 := sq_nonneg (a' : ℤ)
    have p3 := sq_nonneg (c : ℤ)
    have p4 := sq_nonneg (c' : ℤ)
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  have hne' : ((a : ℤ) - a') ≠ 0 := by
    intro h
    apply hne
    omega
  have e3 : ((a : ℤ) - a') * ((a + a') - (c + c')) = 0 := by
    have : (c : ℤ) - c' = a - a' := by linarith
    have h3 : ((a : ℤ) - a') * (a + a') = (c - c') * (c + c') := by ring_nf; ring_nf at e2; linarith
    rw [this] at h3
    linarith [mul_sub ((a : ℤ) - a') (a + a') (c + c')]
  rcases mul_eq_zero.1 e3 with h | h
  · exact absurd h hne'
  · constructor <;> omega

/-! ### Points -/

/-- Number of rows (and of coordinates) of `X_h`. -/
def nSize (m : ℕ) : ℕ → ℕ
  | 0 => 2
  | h + 1 => (2 * (m * nSize m h) + 1) * (2 * (m * nSize m h) ^ 2 + 1) * nSize m h

/-- The number `b` of copies at level `h`. -/
abbrev bSize (m h : ℕ) : ℕ := m * nSize m h

/-- The group `G_b` indexing the blocks at level `h`. -/
abbrev Grp (m h : ℕ) : Type := ZMod (2 * bSize m h + 1) × ZMod (2 * bSize m h ^ 2 + 1)

/-- Index type for both the rows and the coordinates of `X_h`. -/
def Pt (m : ℕ) : ℕ → Type
  | 0 => Bool
  | h + 1 => Grp m h × Pt m h

instance Pt.instDecidableEq (m : ℕ) : (h : ℕ) → DecidableEq (Pt m h)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | h + 1 => @instDecidableEqProd _ _ _ (Pt.instDecidableEq m h)

instance Pt.instFintype (m : ℕ) : (h : ℕ) → Fintype (Pt m h)
  | 0 => inferInstanceAs (Fintype Bool)
  | h + 1 => @instFintypeProd _ _ _ (Pt.instFintype m h)

instance Pt.instNonempty (m : ℕ) : (h : ℕ) → Nonempty (Pt m h)
  | 0 => ⟨true⟩
  | h + 1 => ⟨((0 : Grp m h), (Pt.instNonempty m h).some)⟩

theorem card_Pt (m : ℕ) : ∀ h, Fintype.card (Pt m h) = nSize m h
  | 0 => by
    change Fintype.card Bool = 2
    exact Fintype.card_bool
  | h + 1 => by
    change Fintype.card (Grp m h × Pt m h) = _
    rw [Fintype.card_prod, card_Pt m h, Fintype.card_prod, ZMod.card, ZMod.card]
    rfl

/-! ### Offsets -/

/-- The integer `a ∈ {0, …, b}` attached to a role: `0` for the data and `1, …, b` for the
copies `(x, g)`. -/
noncomputable def offN (m h : ℕ) : Option (Pt m h × Fin m) → ℕ
  | none => 0
  | some a => (Fintype.equivFin (Pt m h × Fin m) a : ℕ) + 1

theorem offN_le (m h : ℕ) (a : Option (Pt m h × Fin m)) : offN m h a ≤ bSize m h := by
  cases a with
  | none => exact Nat.zero_le _
  | some a =>
    have h1 := (Fintype.equivFin (Pt m h × Fin m) a).2
    have h2 : Fintype.card (Pt m h × Fin m) = bSize m h := by
      rw [Fintype.card_prod, card_Pt, Fintype.card_fin, mul_comm]
    simp only [offN]
    omega

theorem offN_injective (m h : ℕ) : Function.Injective (offN m h) := by
  intro a c hac
  cases a with
  | none =>
    cases c with
    | none => rfl
    | some c => simp [offN] at hac
  | some a =>
    cases c with
    | none => simp [offN] at hac
    | some c =>
      simp only [offN, Nat.add_right_cancel_iff] at hac
      rw [(Fintype.equivFin (Pt m h × Fin m)).injective (Fin.ext hac)]

/-- The offsets `u_a = (a, a²)`; the data has offset `u_0 = 0`. -/
noncomputable def off (m h : ℕ) (a : Option (Pt m h × Fin m)) : Grp m h :=
  ((offN m h a : ℕ), ((offN m h a) ^ 2 : ℕ))

@[simp] theorem off_none (m h : ℕ) : off m h none = 0 := by
  simp [off, offN]

/-- **Lemma 2.1** (Sidon property): the ordered difference of two distinct offsets determines
both of them. -/
theorem off_sidon {m h : ℕ} {a a' c c' : Option (Pt m h × Fin m)} (hne : a ≠ a')
    (hd : off m h a - off m h a' = off m h c - off m h c') : a = c ∧ a' = c' := by
  have h1 := congrArg Prod.fst hd
  have h2 := congrArg Prod.snd hd
  simp only [off, Prod.fst_sub, Prod.snd_sub] at h1 h2
  have := sidon_aux (offN_le m h a) (offN_le m h a') (offN_le m h c) (offN_le m h c')
    (fun e => hne (offN_injective m h e)) h1 h2
  exact ⟨offN_injective m h this.1, offN_injective m h this.2⟩

theorem off_injective (m h : ℕ) : Function.Injective (off m h) := by
  intro a c hac
  by_contra hne
  have := off_sidon (a := a) (a' := c) (c := none) (c' := none) hne (by rw [hac]; simp)
  exact hne (this.1.trans this.2.symm)

/-- The role of the block `B` in a row with center `v`: `some none` if it is the data block,
`some (some (x, g))` if it holds the copy `C_{h,g}(x)`, and `none` if it is inactive. -/
noncomputable def role (m h : ℕ) (v B : Grp m h) : Option (Option (Pt m h × Fin m)) :=
  Function.partialInv (off m h) (B - v)

theorem role_eq_some {m h : ℕ} {v B : Grp m h} {a : Option (Pt m h × Fin m)} :
    role m h v B = some a ↔ B = v + off m h a := by
  unfold role
  rw [(off_injective m h).isPartialInv]
  constructor
  · intro h; rw [h]; abel
  · intro h; rw [h]; abel

@[simp] theorem role_self (m h : ℕ) (v : Grp m h) : role m h v v = some none :=
  role_eq_some.2 (by simp)

@[simp] theorem role_add_off (m h : ℕ) (v : Grp m h) (a : Option (Pt m h × Fin m)) :
    role m h v (v + off m h a) = some a :=
  role_eq_some.2 rfl

theorem role_eq_some_none {m h : ℕ} {v B : Grp m h} : role m h v B = some none ↔ B = v := by
  rw [role_eq_some]; simp

/-- **Lemma 2.1**: two distinct blocks are active together for at most one center. -/
theorem center_unique {m h : ℕ} {v v' B₁ B₂ : Grp m h} (hB : B₁ ≠ B₂)
    (h1 : role m h v B₁ ≠ none) (h2 : role m h v B₂ ≠ none)
    (h1' : role m h v' B₁ ≠ none) (h2' : role m h v' B₂ ≠ none) : v = v' := by
  obtain ⟨a₁, ha₁⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨a₂, ha₂⟩ := Option.ne_none_iff_exists'.1 h2
  obtain ⟨c₁, hc₁⟩ := Option.ne_none_iff_exists'.1 h1'
  obtain ⟨c₂, hc₂⟩ := Option.ne_none_iff_exists'.1 h2'
  rw [role_eq_some] at ha₁ ha₂ hc₁ hc₂
  have hne : a₁ ≠ a₂ := by
    rintro rfl
    exact hB (ha₁.trans ha₂.symm)
  have hd : off m h a₁ - off m h a₂ = off m h c₁ - off m h c₂ := by
    have e1 : off m h a₁ - off m h a₂ = B₁ - B₂ := by rw [ha₁, ha₂]; abel
    have e2 : off m h c₁ - off m h c₂ = B₁ - B₂ := by rw [hc₁, hc₂]; abel
    rw [e1, e2]
  obtain ⟨rfl, -⟩ := off_sidon hne hd
  have : v + off m h a₁ = v' + off m h a₁ := ha₁.symm.trans hc₁
  exact add_right_cancel this

/-! ### The entries of the rows -/

variable {k m : ℕ}

/-- The effect of the copy `C_{h,g}` on an entry (rule (2.2)): a zero stays zero, and a one with
record `w` survives with record `w(h,g)` exactly when `w(h,g) ∈ 𝒯`. -/
def ext (T : Finset (Rec k m)) (o : Option (Rec k m)) (h : ℕ) (g : Fin m) : Option (Rec k m) :=
  o.bind fun w => if Rec.snoc w h g ∈ T then some (Rec.snoc w h g) else none

/-- The entry of the row `r` of `X_h` at the coordinate `c`: `none` for a zero and `some w` for a
one carrying the record `w` (rule (2.3)). -/
noncomputable def recd (T : Finset (Rec k m)) : (h : ℕ) → Pt m h → Pt m h → Option (Rec k m)
  | 0, r, c => if (r : Bool) = c then some Rec.emp else none
  | h + 1, (v, y), (B, c) =>
    match role m h v B with
    | some none => recd T h y c
    | some (some (x, g)) => ext T (recd T h x c) h g
    | none => none

/-- The binary value of the row `r` at the coordinate `c`. -/
noncomputable def val (T : Finset (Rec k m)) (h : ℕ) (r c : Pt m h) : Bool :=
  (recd T h r c).isSome

/-- The concept (set of ones) of the row `r`. -/
noncomputable def concept (T : Finset (Rec k m)) (h : ℕ) (r : Pt m h) : Finset (Pt m h) :=
  univ.filter fun c => val T h r c = true

/-- The class `X_h`. -/
noncomputable def cls (T : Finset (Rec k m)) (h : ℕ) : Finset (Finset (Pt m h)) :=
  univ.image (concept T h)

/-! ### Basic API for the entries -/

theorem recd_zero (T : Finset (Rec k m)) (r c : Pt m 0) :
    recd T 0 r c = if (r : Bool) = c then some Rec.emp else none := rfl

theorem recd_succ (T : Finset (Rec k m)) (h : ℕ) (v : Grp m h) (y : Pt m h) (B : Grp m h)
    (c : Pt m h) :
    recd T (h + 1) (v, y) (B, c) =
      match role m h v B with
      | some none => recd T h y c
      | some (some (x, g)) => ext T (recd T h x c) h g
      | none => none := rfl

theorem recd_succ_of_role_data {T : Finset (Rec k m)} {h : ℕ} {v B : Grp m h} (y c : Pt m h)
    (hr : role m h v B = some none) : recd T (h + 1) (v, y) (B, c) = recd T h y c := by
  rw [recd_succ, hr]

theorem recd_succ_of_role_copy {T : Finset (Rec k m)} {h : ℕ} {v B : Grp m h} (y c : Pt m h)
    {x : Pt m h} {g : Fin m} (hr : role m h v B = some (some (x, g))) :
    recd T (h + 1) (v, y) (B, c) = ext T (recd T h x c) h g := by
  rw [recd_succ, hr]

theorem recd_succ_of_role_none {T : Finset (Rec k m)} {h : ℕ} {v B : Grp m h} (y c : Pt m h)
    (hr : role m h v B = none) : recd T (h + 1) (v, y) (B, c) = none := by
  rw [recd_succ, hr]

@[simp] theorem recd_succ_self (T : Finset (Rec k m)) (h : ℕ) (v : Grp m h) (y c : Pt m h) :
    recd T (h + 1) (v, y) (v, c) = recd T h y c :=
  recd_succ_of_role_data y c (role_self m h v)

theorem role_ne_none_of_recd {T : Finset (Rec k m)} {h : ℕ} {v B : Grp m h} {y c : Pt m h}
    (hne : recd T (h + 1) (v, y) (B, c) ≠ none) : role m h v B ≠ none := fun hr =>
  hne (recd_succ_of_role_none y c hr)

/-- Outside its data block, a row does not depend on its data. -/
theorem recd_succ_of_ne {T : Finset (Rec k m)} {h : ℕ} {v B : Grp m h} (y y' c : Pt m h)
    (hB : B ≠ v) : recd T (h + 1) (v, y) (B, c) = recd T (h + 1) (v, y') (B, c) := by
  rw [recd_succ, recd_succ]
  rcases hr : role m h v B with _ | _ | ⟨x, g⟩
  · rfl
  · exact absurd (role_eq_some_none.1 hr) hB
  · rfl

theorem ext_eq_some {T : Finset (Rec k m)} {o : Option (Rec k m)} {h : ℕ} {g : Fin m}
    {w' : Rec k m} :
    ext T o h g = some w' ↔ ∃ w, o = some w ∧ Rec.snoc w h g ∈ T ∧ Rec.snoc w h g = w' := by
  unfold ext
  cases o with
  | none => simp
  | some w =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
    split_ifs with hw
    · simp [hw]
    · simp [hw]

theorem ext_some_of_mem {T : Finset (Rec k m)} {w : Rec k m} {h : ℕ} {g : Fin m}
    (hw : Rec.snoc w h g ∈ T) : ext T (some w) h g = some (Rec.snoc w h g) := by
  simp [ext, hw]

theorem ext_some_of_not_mem {T : Finset (Rec k m)} {w : Rec k m} {h : ℕ} {g : Fin m}
    (hw : Rec.snoc w h g ∉ T) : ext T (some w) h g = none := by
  simp [ext, hw]

@[simp] theorem ext_none (T : Finset (Rec k m)) (h : ℕ) (g : Fin m) : ext T none h g = none := rfl

theorem ne_none_of_ext_ne_none {T : Finset (Rec k m)} {o : Option (Rec k m)} {h : ℕ} {g : Fin m}
    (hne : ext T o h g ≠ none) : o ≠ none := by
  rintro rfl
  exact hne rfl

/-- Every record occurring in `X_h` belongs to the tree and has height at most `h`. -/
theorem recd_mem {T : Finset (Rec k m)} (hT : IsRecTree T) :
    ∀ {h : ℕ}, h ≤ k → ∀ {r c : Pt m h} {w : Rec k m}, recd T h r c = some w →
      w ∈ T ∧ Rec.ht w ≤ h
  | 0, _, r, c, w, hw => by
    rw [recd_zero] at hw
    split_ifs at hw
    obtain rfl := Option.some.inj hw
    exact ⟨hT.emp_mem, by simp⟩
  | h + 1, hk, (v, y), (B, c), w, hw => by
    rw [recd_succ] at hw
    rcases hr : role m h v B with _ | _ | ⟨x, g⟩
    · rw [hr] at hw; cases hw
    · rw [hr] at hw
      have := recd_mem hT (Nat.le_of_succ_le hk) hw
      exact ⟨this.1, this.2.trans (Nat.le_succ h)⟩
    · rw [hr] at hw
      obtain ⟨w₀, hw₀, hmem, rfl⟩ := ext_eq_some.1 hw
      have := recd_mem hT (Nat.le_of_succ_le hk) hw₀
      exact ⟨hmem, (Rec.ht_snoc this.2 hk).le⟩

/-- Every row has a one carrying the empty record (its seed one). -/
theorem exists_recd_emp (T : Finset (Rec k m)) : ∀ (h : ℕ) (r : Pt m h),
    ∃ c : Pt m h, recd T h r c = some Rec.emp
  | 0, r => ⟨r, by rw [recd_zero, if_pos rfl]⟩
  | h + 1, (v, y) => by
    obtain ⟨c, hc⟩ := exists_recd_emp T h y
    exact ⟨(v, c), by rw [recd_succ_self, hc]⟩

theorem val_eq_true {T : Finset (Rec k m)} {h : ℕ} {r c : Pt m h} :
    val T h r c = true ↔ recd T h r c ≠ none := by
  unfold val
  rw [Option.isSome_iff_ne_none]

theorem mem_concept {T : Finset (Rec k m)} {h : ℕ} {r c : Pt m h} :
    c ∈ concept T h r ↔ recd T h r c ≠ none := by
  simp [concept, val_eq_true]

theorem mem_cls {T : Finset (Rec k m)} {h : ℕ} {x : Finset (Pt m h)} :
    x ∈ cls T h ↔ ∃ r : Pt m h, concept T h r = x := by
  simp [cls]

/-! ### The extension hypothesis and the answer table -/

/-- The hypothesis of **Proposition 2.2**.  For every level `h` and every family `F` of nonempty
records of the tree whose gaps `h + 1 - ht w` satisfy the counting form of (2.4) — at most `t` of
them are `≤ t`, i.e. after sorting the `j`-th gap is at least `j` — some version `g` extends all
the records of `F`. -/
def ExtHyp (T : Finset (Rec k m)) : Prop :=
  ∀ h < k, ∀ F : Finset (Rec k m), F ⊆ T → (∀ w ∈ F, w ≠ Rec.emp ∧ Rec.ht w ≤ h) →
    (∀ t : ℕ, (F.filter fun w => h + 1 - Rec.ht w ≤ t).card ≤ t) →
    ∃ g : Fin m, ∀ w ∈ F, Rec.snoc w h g ∈ T

/-- The entry `Q_P(w)` of the answer table (3.1): the path `P` does not jump at the top level of
`w`, and `w · P_{> ℓ(w)}` belongs to the tree. -/
def Qent (T : Finset (Rec k m)) (P w : Rec k m) : Prop :=
  (∀ i : Fin k, (i : ℕ) + 1 = Rec.ht w → P i = none) ∧ Rec.merge (Rec.ht w) w P ∈ T

instance (T : Finset (Rec k m)) (P w : Rec k m) : Decidable (Qent T P w) := by
  unfold Qent; infer_instance

/-- The row `Q_P` of the answer table, as the set of columns (nonempty records of the tree) where
it equals one. -/
def Qrow (T : Finset (Rec k m)) (P : Rec k m) : Finset (Rec k m) :=
  T.filter fun w => w ≠ Rec.emp ∧ Qent T P w

/-- The answer table `𝒬 = {Q_P : P ∈ 𝒲}`. -/
def Qcls (T : Finset (Rec k m)) : Finset (Finset (Rec k m)) :=
  univ.image (Qrow T)

theorem mem_Qrow {T : Finset (Rec k m)} {P w : Rec k m} :
    w ∈ Qrow T P ↔ w ∈ T ∧ w ≠ Rec.emp ∧ Qent T P w := by
  simp [Qrow]

end NQT
