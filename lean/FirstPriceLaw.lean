import Mathlib
open Finset Function
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace FirstPrice
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Bid profiles: bidder `i` bids `s i / k` with `s i ∈ {0,…,V i}`; her value is `V i / k`. -/
abbrev Profile (V : ι → ℕ) := ∀ i, Fin (V i + 1)

/-- The highest bid, in grid steps. -/
def price {V : ι → ℕ} (s : Profile V) : ℕ := univ.sup fun i => (s i : ℕ)

/-- Number of bidders who bid the price. -/
def tied {V : ι → ℕ} (s : Profile V) : ℕ := #{i | (s i : ℕ) = price s}

/-- Expected utility with uniform tie-breaking (equation (1) of the source). -/
noncomputable def util {V : ι → ℕ} (k : ℕ) (i : ι) (s : Profile V) : ℝ :=
  if (s i : ℕ) = price s then ((V i : ℝ) / k - (s i : ℕ) / k) / tied s else 0

/-- `μ` is a probability distribution on profiles. -/
def IsDist {V : ι → ℕ} (μ : Profile V → ℝ) : Prop := (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1

/-- `ε`-approximate correlated equilibrium (Definition 1 of the source). -/
def IsCE {V : ι → ℕ} (k : ℕ) (μ : Profile V → ℝ) (ε : ℝ) : Prop :=
  ∀ (i : ι) (δ : Fin (V i + 1) → Fin (V i + 1)),
    ∑ s, μ s * util k i (update s i (δ (s i))) - ∑ s, μ s * util k i s ≤ ε

/-- Expected price. -/
noncomputable def revenue {V : ι → ℕ} (k : ℕ) (μ : Profile V → ℝ) : ℝ :=
  ∑ s, μ s * ((price s : ℝ) / k)

/-- Probability that the price is below `j / k`. -/
noncomputable def below {V : ι → ℕ} (μ : Profile V → ℝ) (j : ℕ) : ℝ :=
  ∑ s, μ s * if price s < j then 1 else 0

/-- The law: `∫₀^{v₂} min(1, ε (v₁+v₂) / ((v₁-b)(v₂-b))) db`. -/
noncomputable def law (v₁ v₂ ε : ℝ) : ℝ :=
  ∫ b in (0 : ℝ)..v₂, min 1 (ε * (v₁ + v₂) / ((v₁ - b) * (v₂ - b)))

/-! ### Upper bound -/

noncomputable def share {V : ι → ℕ} (i : ι) (s : Profile V) : ℝ :=
  if (s i : ℕ) = price s then 1 / (tied s : ℝ) else 0

variable {V : ι → ℕ}

lemma le_price (s : Profile V) (i : ι) : (s i : ℕ) ≤ price s :=
  le_sup (f := fun i => (s i : ℕ)) (mem_univ i)

lemma share_nonneg (i : ι) (s : Profile V) : 0 ≤ share i s := by
  unfold share; split_ifs <;> positivity

lemma share_add_le {p q : ι} (h : p ≠ q) (s : Profile V) : share p s + share q s ≤ 1 := by
  have key : ∀ i, (s i : ℕ) = price s → (1 : ℝ) / tied s ≤ 1 := fun i hi => by
    have : 0 < tied s := card_pos.2 ⟨i, by simpa using hi⟩
    rw [div_le_one (by exact_mod_cast this)]; exact_mod_cast this
  unfold share
  split_ifs with h1 h2 h2
  · have h3 : 2 ≤ tied s := by
      have : ({p, q} : Finset ι) ⊆ univ.filter (fun i => (s i : ℕ) = price s) := by
        intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> assumption
      have := card_le_card this
      rwa [card_pair h] at this
    have h3' : (2 : ℝ) ≤ tied s := by exact_mod_cast h3
    rw [← add_div, div_le_one (by linarith)]; linarith
  · simpa using key p h1
  · simpa using key q h2
  · norm_num

lemma util_eq (k : ℕ) (i : ι) (s : Profile V) :
    util k i s = ((V i : ℝ) - price s) * share i s / k := by
  unfold util share
  split_ifs with h
  · rw [h]; ring
  · simp

lemma util_nonneg (k : ℕ) (i : ι) (s : Profile V) : 0 ≤ util k i s := by
  unfold util
  split_ifs
  · have : ((s i : ℕ) : ℝ) ≤ V i := by exact_mod_cast Nat.lt_succ_iff.1 (s i).2
    rw [← sub_div]
    exact div_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)
  · exact le_rfl

/-- Gain from raising all bids below `j` to `j`, for one profile. -/
lemma floor_gain {k : ℕ} (hk : 0 < k) (i : ι) (j : ℕ) (hj : j ≤ V i) (s : Profile V) :
    (if price s < j then ((V i : ℝ) - j) * (1 - share i s) - ((j : ℝ) - price s) * share i s
      else 0) / k
    ≤ util k i (update s i (if (s i : ℕ) < j then ⟨j, by omega⟩ else s i)) - util k i s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h : price s < j
  · have hi : (s i : ℕ) < j := (le_price s i).trans_lt h
    simp only [h, hi, ite_true]
    set s' : Profile V := update s i ⟨j, by omega⟩ with hs'
    have e1 : (s' i : ℕ) = j := by simp [hs']
    have e2 : ∀ l, l ≠ i → (s' l : ℕ) < j := fun l hl => by
      simp only [hs', update_of_ne hl]; exact (le_price s l).trans_lt h
    have e3 : price s' = j := by
      apply le_antisymm
      · refine Finset.sup_le fun l _ => ?_
        by_cases hl : l = i
        · subst hl; exact e1.le
        · exact (e2 l hl).le
      · rw [← e1]; exact le_price s' i
    have e4 : tied s' = 1 := by
      unfold tied; rw [card_eq_one]; refine ⟨i, ?_⟩
      ext l; simp only [mem_filter, mem_univ, true_and, mem_singleton, e3]
      constructor
      · intro hl; by_contra hne; exact absurd hl (e2 l hne).ne
      · rintro rfl; exact e1
    have e5 : share i s' = 1 := by simp [share, e1, e3, e4]
    rw [util_eq, util_eq, e5, e3, ← sub_div]
    apply le_of_eq; ring
  · simp only [h, ite_false, zero_div, sub_nonneg]
    by_cases hi : (s i : ℕ) < j
    · have : util k i s = 0 := by
        unfold util; rw [ite_eq_right]; intro h'; omega
      rw [this]; exact util_nonneg _ _ _
    · simp [hi]

/-- Weighted shortfall. -/
noncomputable def acc (μ : Profile V → ℝ) (w : Profile V → ℝ) (j : ℕ) : ℝ :=
  ∑ s, μ s * if price s < j then ((j : ℝ) - price s) * w s else 0
noncomputable def mass (μ : Profile V → ℝ) (w : Profile V → ℝ) (j : ℕ) : ℝ :=
  ∑ s, μ s * if price s < j then w s else 0

lemma acc_zero (μ w : Profile V → ℝ) : acc μ w 0 = 0 := by simp [acc]
lemma acc_succ (μ w : Profile V → ℝ) (j : ℕ) : acc μ w (j + 1) = acc μ w j + mass μ w (j + 1) := by
  unfold acc mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_add]; congr 1
  by_cases h : price s < j
  · have : price s < j + 1 := by omega
    simp only [h, this, ite_true]; push_cast; ring
  · by_cases h' : price s < j + 1
    · have : price s = j := by omega
      simp [h, h', this]
    · simp [h, h']

lemma acc_mono {μ : Profile V → ℝ} (hμ : IsDist μ) {w w' : Profile V → ℝ} (h : ∀ s, w s ≤ w' s)
    (j : ℕ) : acc μ w j ≤ acc μ w' j := by
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 s)
  split_ifs with h1
  · have : (price s : ℝ) < j := by exact_mod_cast h1
    exact mul_le_mul_of_nonneg_left (h s) (by linarith)
  · exact le_rfl
lemma mass_mono {μ : Profile V → ℝ} (hμ : IsDist μ) {w w' : Profile V → ℝ} (h : ∀ s, w s ≤ w' s)
    (j : ℕ) : mass μ w j ≤ mass μ w' j := by
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 s)
  split_ifs
  · exact h s
  · exact le_rfl

/-- Floor inequality. -/
lemma floor_ineq {k : ℕ} (hk : 0 < k) {μ : Profile V → ℝ} (hμ : IsDist μ) {ε : ℝ}
    (h : IsCE k μ ε) (i : ι) (j : ℕ) (hj : j ≤ V i) :
    ((V i : ℝ) - j) * mass μ (fun s => 1 - share i s) j ≤ ε * k + acc μ (share i) j := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := h i (fun x => if (x : ℕ) < j then ⟨j, by omega⟩ else x)
  rw [← sum_sub_distrib] at h1
  have h2 : (((V i : ℝ) - j) * mass μ (fun s => 1 - share i s) j - acc μ (share i) j) / k ≤ ε := by
    refine le_trans (le_of_eq ?_) (le_trans (sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (floor_gain hk i j hj s) (hμ.1 s))
      (le_trans (le_of_eq (sum_congr rfl fun s _ => mul_sub _ _ _)) h1))
    unfold mass acc
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [div_le_iff₀ hk'] at h2
  linarith

/-- **Pointwise price bound**, any number of bidders:
`Pr(r < b) ≤ ε (v₁+v₂) / ((v₁-b)(v₂-b-1/k))`, in grid units. -/
theorem below_le {k : ℕ} (hk : 0 < k) {μ : Profile V → ℝ} (hμ : IsDist μ) {ε : ℝ}
    (h : IsCE k μ ε) {p q : ι} (hpq : p ≠ q) (hV : V q ≤ V p) (j : ℕ) (hj : j + 2 ≤ V q) :
    below μ j * (((V p : ℝ) - j) * ((V q : ℝ) - j - 1)) ≤ ε * k * ((V p : ℝ) + V q) := by
  set E := ε * k with hE
  let a := mass μ (share p)
  let b := mass μ (fun s => 1 - share p s)
  let A := acc μ (share p)
  let B := acc μ (fun s => 1 - share p s)
  have i1 : ∀ j ≤ V q, ((V p : ℝ) - j) * b j ≤ E + A j := fun j hj =>
    floor_ineq hk hμ h p j (hj.trans hV)
  have i2 : ∀ j ≤ V q, ((V q : ℝ) - j) * a j ≤ E + B j := fun j hj => by
    have h1 := floor_ineq hk hμ h q j hj
    have h2 : a j ≤ mass μ (fun s => 1 - share q s) j :=
      mass_mono hμ (fun s => by linarith [share_add_le hpq s]) j
    have h3 : acc μ (share q) j ≤ B j := acc_mono hμ (fun s => by linarith [share_add_le hpq s]) j
    have h4 : (j : ℝ) ≤ V q := by exact_mod_cast hj
    have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h4)
    linarith
  have J : ∀ j ≤ V q, ((V q : ℝ) - j - 1) * A j + ((V p : ℝ) - j - 1) * B j ≤ 2 * E * j := by
    intro j
    induction j with
    | zero => intro _; simp [A, B, acc_zero]
    | succ j ih =>
      intro hj
      have h1 := i1 _ hj
      have h2 := i2 _ hj
      have h3 := ih (by omega)
      have h4 : A (j + 1) = A j + a (j + 1) := acc_succ _ _ _
      have h5 : B (j + 1) = B j + b (j + 1) := acc_succ _ _ _
      push_cast at h1 h2 ⊢
      rw [h4] at h1 ⊢; rw [h5] at h2 ⊢
      linarith
  have hA : 0 ≤ A j := by
    have h0 : acc μ (fun _ => 0) j = 0 := by simp [acc]
    exact h0 ▸ acc_mono hμ (w := fun _ => 0) (fun s => share_nonneg p s) j
  have hB : 0 ≤ B j := by
    have h0 : acc μ (fun _ => 0) j = 0 := by simp [acc]
    exact h0 ▸ acc_mono hμ (w := fun _ => 0) (w' := fun s => 1 - share p s)
      (fun s => by linarith [share_add_le hpq s, share_nonneg q s]) j
  have hG : below μ j = a j + b j := by
    simp only [a, b, below, mass, ← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  have h1 := i1 j (by omega)
  have h2 := i2 j (by omega)
  have h3 := J j (by omega)
  have hjq : (j : ℝ) + 2 ≤ V q := by exact_mod_cast hj
  have hV' : (V q : ℝ) ≤ V p := by exact_mod_cast hV
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set y : ℝ := (V q : ℝ) - j - 1 with hy
  set X : ℝ := (V p : ℝ) - j with hX
  have hy1 : 1 ≤ y := by linarith
  have hXy : y + 1 ≤ X := by linarith
  have hE0 : 0 ≤ E := by
    have := h p id
    simp only [id, update_eq_self, sub_self] at this
    positivity
  have s1 : y * (A j + B j) ≤ 2 * E * j := by nlinarith
  have s2 : (y + 1) * X * (a j + b j) ≤ E * (y + 1 + X) + 2 * E * j + (A j + B j) := by
    have e1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ y + 1)
    have e2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ X)
    have : (V q : ℝ) - j = y + 1 := by rw [hy]; ring
    rw [this] at e2
    nlinarith
  have s3 : (y + 1) * (X * y * (a j + b j)) ≤ (y + 1) * (E * ((V p : ℝ) + V q)) := by
    have e1 := mul_le_mul_of_nonneg_left s2 (by linarith : 0 ≤ y)
    have e2 : (V p : ℝ) + V q = X + y + 1 + 2 * j := by rw [hX, hy]; ring
    have e3 : 2 * E * j ≤ E * (X + y + 1 + 2 * j) := by nlinarith
    rw [e2]; nlinarith
  rw [hG]
  linarith [le_of_mul_le_mul_left s3 (by linarith)]

/-! ### The integrand -/

/-- The integrand of `law`. -/
noncomputable def dens (v₁ v₂ ε b : ℝ) : ℝ := min 1 (ε * (v₁ + v₂) / ((v₁ - b) * (v₂ - b)))

section Dens
variable {v₁ v₂ ε : ℝ}

lemma dens_nonneg (h2 : 0 ≤ v₂) (h1 : v₂ ≤ v₁) (hε : 0 ≤ ε) {b : ℝ} (hb : b ≤ v₂) :
    0 ≤ dens v₁ v₂ ε b := by
  have := mul_nonneg (by linarith : 0 ≤ v₁ - b) (by linarith : 0 ≤ v₂ - b)
  have : 0 ≤ v₁ + v₂ := by linarith
  unfold dens; positivity

lemma dens_le_one (b : ℝ) : dens v₁ v₂ ε b ≤ 1 := min_le_left _ _

lemma dens_mono (h2 : 0 ≤ v₂) (h1 : v₂ ≤ v₁) (hε : 0 ≤ ε) {a b : ℝ} (hab : a ≤ b) (hb : b < v₂) :
    dens v₁ v₂ ε a ≤ dens v₁ v₂ ε b := by
  unfold dens
  have : 0 ≤ v₁ + v₂ := by linarith
  have h3 : 0 < (v₁ - b) * (v₂ - b) := mul_pos (by linarith) (by linarith)
  refine min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) h3 ?_)
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

lemma dens_int (h2 : 0 ≤ v₂) (h1 : v₂ ≤ v₁) (hε : 0 ≤ ε) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ v₂) :
    IntervalIntegrable (dens v₁ v₂ ε) MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · unfold dens; exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    show ‖dens v₁ v₂ ε x‖ ≤ 1
    rw [Real.norm_of_nonneg (dens_nonneg h2 h1 hε (hx.2.trans hb))]
    exact dens_le_one x

/-- A cell integral lies between the left value and the right value. -/
lemma cell_ge (h2 : 0 ≤ v₂) (h1 : v₂ ≤ v₁) (hε : 0 ≤ ε) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ v₂) :
    (b - a) * dens v₁ v₂ ε a ≤ ∫ x in a..b, dens v₁ v₂ ε x := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (intervalIntegrable_const (c := dens v₁ v₂ ε a)) (dens_int h2 h1 hε hab hb)
    (fun x hx => dens_mono h2 h1 hε hx.1.le (hx.2.trans_le hb))
  simpa using this
lemma cell_le (h2 : 0 ≤ v₂) (h1 : v₂ ≤ v₁) (hε : 0 ≤ ε) {a b : ℝ} (hab : a ≤ b) (hb : b < v₂) :
    ∫ x in a..b, dens v₁ v₂ ε x ≤ (b - a) * dens v₁ v₂ ε b := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab (dens_int h2 h1 hε hab hb.le)
    (intervalIntegrable_const (c := dens v₁ v₂ ε b))
    (fun x hx => dens_mono h2 h1 hε hx.2.le hb)
  simpa using this
lemma cell_le_one (h2 : 0 ≤ v₂) (h1 : v₂ ≤ v₁) (hε : 0 ≤ ε) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ v₂) : ∫ x in a..b, dens v₁ v₂ ε x ≤ b - a := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab (dens_int h2 h1 hε hab hb)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun x hx => dens_le_one x)
  simpa using this
lemma cell_nonneg (h2 : 0 ≤ v₂) (h1 : v₂ ≤ v₁) (hε : 0 ≤ ε) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ v₂) : 0 ≤ ∫ x in a..b, dens v₁ v₂ ε x :=
  intervalIntegral.integral_nonneg hab fun _ hx => dens_nonneg h2 h1 hε (hx.2.trans hb)

/-- `law` as a sum over grid cells. -/
lemma law_cells {k N : ℕ} (hk : 0 < k) (h1 : ((N : ℝ) / k) ≤ v₁) (hε : 0 ≤ ε) :
    law v₁ ((N : ℝ) / k) ε
      = ∑ i ∈ range N, ∫ x in ((i : ℝ) / k)..((i + 1 : ℕ) : ℝ) / k, dens v₁ ((N : ℝ) / k) ε x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := dens v₁ ((N : ℝ) / k) ε) (a := fun i : ℕ => (i : ℝ) / k) (n := N) (fun i hi => by
      refine dens_int (by positivity) h1 hε ?_ ?_
      · gcongr; simp
      · gcongr; exact_mod_cast hi)
  rw [this]; simp [law, dens]
end Dens

lemma sub_le_count (N r : ℕ) : (N : ℝ) - r ≤ ∑ j ∈ range N, if r < j + 1 then (1 : ℝ) else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    split_ifs with h
    · push_cast; linarith
    · have h1 : ((N + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast not_lt.1 h
      have : (0 : ℝ) ≤ ∑ j ∈ range N, if r < j + 1 then (1 : ℝ) else 0 :=
        sum_nonneg fun j _ => by split_ifs <;> norm_num
      linarith

lemma below_le_one {μ : Profile V → ℝ} (hμ : IsDist μ) (j : ℕ) : below μ j ≤ 1 := by
  rw [← hμ.2]
  refine sum_le_sum fun s _ => ?_
  have := hμ.1 s
  split_ifs <;> simp [this]

lemma eps_nonneg {k : ℕ} {μ : Profile V → ℝ} {ε : ℝ} (h : IsCE k μ ε) (p : ι) : 0 ≤ ε := by
  have := h p id
  simpa only [id, update_eq_self, sub_self] using this

/-- **Upper bound**, any number of bidders, any two of them with values `v₂ ≤ v₁`. -/
theorem upper_bound {k : ℕ} (hk : 0 < k) {μ : Profile V → ℝ} (hμ : IsDist μ) {ε : ℝ}
    (h : IsCE k μ ε) {p q : ι} (hpq : p ≠ q) (hV : V q ≤ V p) :
    (V q : ℝ) / k - revenue k μ ≤ law ((V p : ℝ) / k) ((V q : ℝ) / k) ε + 2 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hε := eps_nonneg h p
  have hV' : (V q : ℝ) ≤ V p := by exact_mod_cast hV
  have h1 : (V q : ℝ) / k ≤ (V p : ℝ) / k := by gcongr
  have h2 : (0 : ℝ) ≤ (V q : ℝ) / k := by positivity
  have s1 : (V q : ℝ) / k - revenue k μ ≤ (∑ j ∈ range (V q), below μ (j + 1)) / k := by
    have e1 : (V q : ℝ) / k - revenue k μ = (∑ s, μ s * ((V q : ℝ) - price s)) / k := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ.2, revenue, sub_div, one_mul, sum_div,
        mul_div_assoc]
    rw [e1]
    have e2 : ∑ j ∈ range (V q), below μ (j + 1)
        = ∑ s, μ s * ∑ j ∈ range (V q), if price s < j + 1 then (1 : ℝ) else 0 := by
      simp only [below, mul_sum]; exact sum_comm
    rw [e2]
    gcongr with s _
    · exact hμ.1 s
    · exact sub_le_count _ _
  refine s1.trans ?_
  rw [law_cells hk h1 hε]
  have small : ∀ M : ℕ, V q = M → M < 2 → (∑ j ∈ range (V q), below μ (j + 1)) / k ≤ 2 / k := by
    intro M hM hM2
    gcongr
    refine (sum_le_sum fun j _ => below_le_one hμ (j + 1)).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : V q ≤ 2)
  have cn : ∀ i < V q, 0 ≤ ∫ x in ((i : ℝ) / k)..((i + 1 : ℕ) : ℝ) / k,
      dens ((V p : ℝ) / k) ((V q : ℝ) / k) ε x := fun i hi =>
    cell_nonneg h2 h1 hε (by gcongr; simp) (by gcongr; exact_mod_cast hi)
  by_cases hN : V q < 2
  · have := small _ rfl hN
    have := sum_nonneg fun i hi => cn i (mem_range.1 hi)
    linarith
  obtain ⟨M, hM⟩ : ∃ M, V q = M + 2 := ⟨V q - 2, by omega⟩
  have t1 : (∑ j ∈ range (V q), below μ (j + 1)) / k
      ≤ (∑ j ∈ range M, below μ (j + 1)) / k + 2 / k := by
    rw [hM, sum_range_succ, sum_range_succ, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hk'.le
    linarith [below_le_one hμ (M + 1), below_le_one hμ (M + 1 + 1)]
  have t2 : (∑ j ∈ range M, below μ (j + 1)) / k ≤ ∑ i ∈ range M,
      ∫ x in (((i + 1 + 1 : ℕ) : ℝ) / k)..((i + 1 + 1 + 1 : ℕ) : ℝ) / k,
        dens ((V p : ℝ) / k) ((V q : ℝ) / k) ε x := by
    rw [sum_div]
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    refine le_trans ?_ (cell_ge h2 h1 hε (by gcongr; simp) (by gcongr; omega))
    have b1 := below_le hk hμ h hpq hV (j + 1) (by omega)
    have c1 : ((j : ℝ) + 1 + 1 + 1) ≤ V q := by exact_mod_cast (by omega : j + 1 + 1 + 1 ≤ V q)
    have e : (((j + 1 + 1 + 1 : ℕ) : ℝ) / k - ((j + 1 + 1 : ℕ) : ℝ) / k) = 1 / k := by
      rw [← sub_div]; push_cast; ring_nf
    rw [e, div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_min (below_le_one hμ _) ?_) (by positivity)
    push_cast at b1 ⊢
    have pos1 : 0 < (V q : ℝ) - (j + 1 + 1) := by linarith
    have pos2 : 0 < (V p : ℝ) - (j + 1 + 1) := by linarith
    have e2 : ε * ((V p : ℝ) / k + (V q : ℝ) / k) /
        (((V p : ℝ) / k - ((j : ℝ) + 1 + 1) / k) * ((V q : ℝ) / k - ((j : ℝ) + 1 + 1) / k))
        = ε * k * ((V p : ℝ) + V q) / (((V p : ℝ) - (j + 1 + 1)) * ((V q : ℝ) - (j + 1 + 1))) := by
      rw [← sub_div, ← sub_div, ← add_div]; field_simp
    rw [e2, le_div_iff₀ (mul_pos pos2 pos1)]
    refine le_trans ?_ b1
    have hb : 0 ≤ below μ (j + 1) :=
      sum_nonneg fun s _ => mul_nonneg (hμ.1 s) (by split_ifs <;> norm_num)
    refine mul_le_mul_of_nonneg_left ?_ hb
    exact mul_le_mul (by linarith) (by linarith) pos1.le (by linarith)
  refine t1.trans ?_
  have t3 := cn 0 (by omega)
  have t4 := cn 1 (by omega)
  rw [hM, sum_range_succ', sum_range_succ', ← hM]
  linarith

/-! ### Lower bound: two bidders -/

/-- `Pr(X < b)` when `G b = Pr(X ≤ b)`. -/
noncomputable def lt (G : ℕ → ℝ) (b : ℕ) : ℝ := if b = 0 then 0 else G (b - 1)
noncomputable def pmf (G : ℕ → ℝ) (b : ℕ) : ℝ := G b - lt G b
noncomputable def win (a b : ℕ) : ℝ := if b < a then 1 else if b = a then 1 / 2 else 0

structure Cdf (G : ℕ → ℝ) (N : ℕ) : Prop where
  nonneg : 0 ≤ G 0
  mono : ∀ j, G j ≤ G (j + 1)
  one : ∀ j, N ≤ j → G j = 1

lemma Cdf.nonneg' {G : ℕ → ℝ} {N : ℕ} (h : Cdf G N) (j : ℕ) : 0 ≤ G j :=
  h.nonneg.trans (monotone_nat_of_le_succ h.mono (Nat.zero_le j))

lemma Cdf.weaken {G : ℕ → ℝ} {N M : ℕ} (h : Cdf G N) (hM : N ≤ M) : Cdf G M :=
  ⟨h.nonneg, h.mono, fun j hj => h.one j (hM.trans hj)⟩

@[simp] lemma lt_succ (G : ℕ → ℝ) (b : ℕ) : lt G (b + 1) = G b := by simp [lt]
@[simp] lemma lt_zero (G : ℕ → ℝ) : lt G 0 = 0 := by simp [lt]

lemma Cdf.pmf_nonneg {G : ℕ → ℝ} {N : ℕ} (h : Cdf G N) (b : ℕ) : 0 ≤ pmf G b := by
  cases b with
  | zero => simpa [pmf] using h.nonneg
  | succ b => simpa [pmf] using h.mono b

lemma sum_pmf (G : ℕ → ℝ) (n : ℕ) : ∑ b ∈ range (n + 1), pmf G b = G n := by
  induction n with
  | zero => simp [pmf]
  | succ n ih => rw [sum_range_succ, ih]; simp [pmf]

lemma sum_win_aux (G : ℕ → ℝ) (a n : ℕ) :
    ∑ b ∈ range (n + 1), pmf G b * win a b = if n < a then G n else (lt G a + G a) / 2 := by
  induction n with
  | zero =>
    by_cases h : 0 < a
    · simp [pmf, win, h]
    · have : a = 0 := by omega
      subst this; simp [pmf, win]; ring
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases lt_trichotomy (n + 1) a with h | h | h
    · have : n < a := by omega
      simp [win, h, this, pmf]
    · subst h; simp [win, pmf]; ring
    · have h1 : ¬ n < a := by omega
      have h2 : ¬ n + 1 < a := by omega
      have h3 : ¬ n + 1 = a := by omega
      simp [win, h1, h2, h3]

lemma sum_win {G : ℕ → ℝ} {N : ℕ} (h : Cdf G N) (a : ℕ) :
    ∑ b ∈ range (N + 1), pmf G b * win a b = (lt G a + G a) / 2 := by
  rw [sum_win_aux]
  split_ifs with h1
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    rw [lt_succ, h.one N le_rfl, h.one c (by omega), h.one (c + 1) (by omega)]; norm_num
  · rfl

lemma sum_le_aux (G : ℕ → ℝ) (j n : ℕ) :
    ∑ b ∈ range (n + 1), pmf G b * (if b ≤ j then 1 else 0) = G (min n j) := by
  induction n with
  | zero => simp [pmf]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n + 1 ≤ j
    · rw [min_eq_left h, min_eq_left (by omega)]; simp [h, pmf]
    · rw [min_eq_right (by omega), min_eq_right (by omega)]; simp [h]

lemma sum_le' {G : ℕ → ℝ} {N : ℕ} (h : Cdf G N) (j : ℕ) :
    ∑ b ∈ range (N + 1), pmf G b * (if b ≤ j then 1 else 0) = G j := by
  rw [sum_le_aux]
  rcases le_total N j with h1 | h1
  · rw [min_eq_left h1, h.one N le_rfl, h.one j h1]
  · rw [min_eq_right h1]

lemma count_eq (N r : ℕ) (h : r ≤ N) :
    (N : ℝ) - r = ∑ j ∈ range N, if r ≤ j then (1 : ℝ) else 0 := by
  induction N with
  | zero => have : r = 0 := by omega
            simp [this]
  | succ N ih =>
    rw [sum_range_succ]
    by_cases h1 : r ≤ N
    · rw [← ih h1]; simp [h1]; ring
    · have h2 : r = N + 1 := by omega
      have : ∑ j ∈ range N, (if r ≤ j then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun j hj => by
          have := mem_range.1 hj
          rw [ite_eq_right (by omega)]
      rw [this]; simp [h1, h2]

section Two
variable {V : Fin 2 → ℕ}

lemma univ_two {i j : Fin 2} (h : i ≠ j) : (univ : Finset (Fin 2)) = {i, j} := by
  revert i j; decide

lemma price_two (s : Profile V) {i j : Fin 2} (h : i ≠ j) :
    price s = max (s i : ℕ) (s j : ℕ) := by
  unfold price; rw [univ_two h, sup_insert, sup_singleton]

lemma util_two (k : ℕ) (s : Profile V) {i j : Fin 2} (h : i ≠ j) :
    util k i s = ((V i : ℝ) - (s i : ℕ)) / k * win (s i) (s j) := by
  have hp := price_two s h
  have ht : tied s = (if (s i : ℕ) = price s then 1 else 0)
      + (if (s j : ℕ) = price s then 1 else 0) := by
    unfold tied; rw [card_filter, univ_two h, sum_pair h]
  unfold util win
  rcases lt_trichotomy (s j : ℕ) (s i : ℕ) with h1 | h1 | h1
  · have hp' : price s = s i := by rw [hp]; exact max_eq_left h1.le
    rw [hp'] at ht ⊢
    rw [ht]; simp [h1, h1.ne]; ring
  · have hp' : price s = s i := by rw [hp, h1]; simp
    rw [hp'] at ht ⊢
    rw [ht]; simp [h1]; ring
  · have hp' : price s = s j := by rw [hp]; exact max_eq_right h1.le
    rw [hp']; simp [h1.ne, h1.ne', not_lt.2 h1.le]

lemma two_sum {i j : Fin 2} (h : i ≠ j) (φ : Fin (V i + 1) → Fin (V j + 1) → ℝ) :
    ∑ s : Profile V, φ (s i) (s j) = ∑ a, ∑ b, φ a b := by
  have key : ∀ φ : Fin (V 0 + 1) → Fin (V 1 + 1) → ℝ,
      ∑ s : Profile V, φ (s 0) (s 1) = ∑ a, ∑ b, φ a b := fun φ => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (piFinTwoEquiv fun i => Fin (V i + 1)) _ _ fun s => rfl
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · exact key φ
  · rw [sum_comm]; exact key fun a b => φ b a
  · exact absurd rfl h

/-- Independent bids with distribution functions `G 0`, `G 1`. -/
noncomputable def prodμ (G : Fin 2 → ℕ → ℝ) (s : Profile V) : ℝ := ∏ i, pmf (G i) (s i)

lemma prodμ_eq (G : Fin 2 → ℕ → ℝ) (s : Profile V) {i j : Fin 2} (h : i ≠ j) :
    prodμ G s = pmf (G i) (s i) * pmf (G j) (s j) := by
  unfold prodμ; rw [univ_two h, prod_pair h]

lemma prod_dist {G : Fin 2 → ℕ → ℝ} (hG : ∀ i, Cdf (G i) (V i)) : IsDist (prodμ (V := V) G) := by
  refine ⟨fun s => prod_nonneg fun i _ => (hG i).pmf_nonneg _, ?_⟩
  have h : (0 : Fin 2) ≠ 1 := by decide
  simp only [prodμ_eq G _ h]
  rw [two_sum h fun a b => pmf (G 0) a * pmf (G 1) b]
  simp only [← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun b => pmf (G 1) b), sum_pmf, (hG 1).one _ le_rfl]
  simp only [mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun b => pmf (G 0) b), sum_pmf, (hG 0).one _ le_rfl]

/-- Payoff (in grid units) of a bidder with value `W` who bids `a` against distribution `G`. -/
noncomputable def pay (W : ℕ) (G : ℕ → ℝ) (a : ℕ) : ℝ := ((W : ℝ) - a) * ((lt G a + G a) / 2)

lemma exp_util {G : Fin 2 → ℕ → ℝ} (hG : ∀ i, Cdf (G i) (V i)) (k : ℕ) {i j : Fin 2} (h : i ≠ j)
    (δ : Fin (V i + 1) → Fin (V i + 1)) :
    ∑ s : Profile V, prodμ G s * util k i (update s i (δ (s i)))
      = ∑ a : Fin (V i + 1), pmf (G i) a * (pay (V i) (G j) (δ a) / k) := by
  simp only [prodμ_eq G _ h, util_two k _ h, update_self, update_of_ne h.symm]
  rw [two_sum h fun a b => pmf (G i) a * pmf (G j) b *
    (((V i : ℝ) - (δ a : ℕ)) / k * win (δ a) b)]
  refine sum_congr rfl fun a _ => ?_
  have := sum_win (hG j) (δ a)
  rw [← Fin.sum_univ_eq_sum_range (fun b => pmf (G j) b * win (δ a) b)] at this
  unfold pay
  rw [← this, mul_sum, sum_div, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  ring

lemma prod_CE {G : Fin 2 → ℕ → ℝ} (hG : ∀ i, Cdf (G i) (V i)) {k : ℕ} (C : Fin 2 → ℝ)
    {E : ℝ} (h1 : ∀ i j, i ≠ j → ∀ a ≤ V i, pay (V i) (G j) a ≤ C i)
    (h2 : ∀ i j, i ≠ j → ∀ a, a + 1 ≤ V i →
      pmf (G i) (a + 1) * (C i - pay (V i) (G j) (a + 1)) = 0)
    (h3 : ∀ i j, i ≠ j → pmf (G i) 0 * (C i - pay (V i) (G j) 0) ≤ E) :
    IsCE k (prodμ (V := V) G) (E / k) := by
  intro i δ
  obtain ⟨j, h⟩ : ∃ j, i ≠ j := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have e2 := exp_util hG k h id
  simp only [id, update_eq_self] at e2
  rw [exp_util hG k h δ, e2, ← sum_sub_distrib]
  have : ∑ a : Fin (V i + 1), pmf (G i) a * (C i - pay (V i) (G j) a) ≤ E := by
    rw [Fin.sum_univ_succ]
    have : ∑ a : Fin (V i), pmf (G i) (a.succ : ℕ) * (C i - pay (V i) (G j) (a.succ : ℕ)) = 0 :=
      sum_eq_zero fun a _ => by rw [Fin.val_succ]; exact h2 i j h a a.2
    rw [this, add_zero]; exact h3 i j h
  refine le_trans ?_ (div_le_div_of_nonneg_right this (Nat.cast_nonneg k))
  rw [sum_div]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sub, ← sub_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k))
    ((hG i).pmf_nonneg _)
  linarith [h1 i j h (δ a) (Nat.lt_succ_iff.1 (δ a).2)]

lemma prod_loss {G : Fin 2 → ℕ → ℝ} (hV : V 1 ≤ V 0) (hG : ∀ i, Cdf (G i) (V 1)) :
    (V 1 : ℝ) - ∑ s : Profile V, prodμ G s * (price s : ℝ) = ∑ j ∈ range (V 1), G 0 j * G 1 j := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hG' : ∀ i, Cdf (G i) (V i) := fun i => by
    fin_cases i
    · exact (hG 0).weaken hV
    · exact hG 1
  have hd := (prod_dist hG').2
  have e1 : (V 0 : ℝ) - ∑ s : Profile V, prodμ G s * (price s : ℝ)
      = ∑ j ∈ range (V 0), G 0 j * G 1 j := by
    have : (V 0 : ℝ) - ∑ s : Profile V, prodμ G s * (price s : ℝ)
        = ∑ s : Profile V, prodμ G s * ((V 0 : ℝ) - price s) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd, one_mul]
    rw [this]
    have e3 : ∀ s : Profile V, prodμ G s * ((V 0 : ℝ) - price s) = ∑ j ∈ range (V 0),
        (pmf (G 0) (s 0) * (if (s 0 : ℕ) ≤ j then 1 else 0)) *
        (pmf (G 1) (s 1) * (if (s 1 : ℕ) ≤ j then 1 else 0)) := fun s => by
      have hp := price_two s h01
      have hle : price s ≤ V 0 := by
        have := (s 0).2; have := (s 1).2; rw [hp]; omega
      rw [count_eq _ _ hle, mul_sum, prodμ_eq G s h01]
      refine sum_congr rfl fun j _ => ?_
      by_cases a : (s 0 : ℕ) ≤ j <;> by_cases b : (s 1 : ℕ) ≤ j <;> simp [hp, a, b]
    simp only [e3]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [two_sum h01 fun a b => (pmf (G 0) a * (if (a : ℕ) ≤ j then 1 else 0)) *
        (pmf (G 1) b * (if (b : ℕ) ≤ j then 1 else 0))]
    simp only [← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun b => pmf (G 1) b * (if b ≤ j then 1 else 0)),
      sum_le' (hG' 1), ← sum_mul,
      Fin.sum_univ_eq_sum_range (fun b => pmf (G 0) b * (if b ≤ j then 1 else 0)), sum_le' (hG' 0)]
  obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hV
  rw [hd', sum_range_add] at e1
  have : ∑ x ∈ range d, G 0 (V 1 + x) * G 1 (V 1 + x) = d := by
    rw [sum_congr rfl fun x _ => by
      rw [(hG 0).one _ (Nat.le_add_right _ x), (hG 1).one _ (Nat.le_add_right _ x)]]
    simp
  rw [this] at e1
  push_cast at e1; linarith
end Two

/-! ### The indifference recursion -/

/-- `φ₀ = φ₁ = W/(W-1)`, `φ_j = 2W/(W-j) - φ_{j-1}`. -/
noncomputable def phi (W : ℕ) : ℕ → ℝ
  | 0 => W / (W - 1)
  | 1 => W / (W - 1)
  | (j + 2) => 2 * W / (W - (j + 2)) - phi W (j + 1)

lemma phi_rec {W j : ℕ} (hj : 1 ≤ j) (h : j + 2 ≤ W) :
    ((W : ℝ) - (j + 1)) * (phi W j + phi W (j + 1)) = 2 * W := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h' : ((i : ℝ) + 1 + 2) ≤ W := by exact_mod_cast h
  have : (W : ℝ) - (i + 2) ≠ 0 := by intro h0; linarith
  simp only [phi]; push_cast
  rw [show (W : ℝ) - (i + 1 + 1) = W - (i + 2) by ring]
  field_simp; ring

lemma phi_bounds {W j : ℕ} (hj : 1 ≤ j) :
    j + 1 ≤ W → (W : ℝ) ≤ (W - j) * phi W j ∧ ((W : ℝ) - j - 1) * phi W j ≤ W := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro h
    have h' : (2 : ℝ) ≤ W := by exact_mod_cast h
    have h0 : (W : ℝ) - 1 ≠ 0 := by intro h0; linarith
    have e : ((W : ℝ) - 1) * phi W 1 = W := by simp only [phi]; field_simp
    have p : 0 ≤ phi W 1 := by simp only [phi]; exact div_nonneg (by linarith) (by linarith)
    push_cast
    exact ⟨e.ge, by linarith⟩
  | succ j hj ih =>
    intro h
    obtain ⟨a, b⟩ := ih (by omega)
    have r := phi_rec hj h
    have h' : (j : ℝ) + 1 + 1 ≤ W := by exact_mod_cast h
    push_cast
    set t : ℝ := (W : ℝ) - (j + 1) with ht
    have t1 : 1 ≤ t := by linarith
    have a' : (W : ℝ) ≤ (t + 1) * phi W j := by rw [ht]; ring_nf at a ⊢; exact a
    have b' : t * phi W j ≤ W := by rw [ht]; ring_nf at b ⊢; exact b
    have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    refine ⟨by linarith, ?_⟩
    -- t (t+1) φ_{j+1} = 2W(t+1) - t(t+1)φ_j ≤ W (t+2)
    have c : t * (t + 1) * phi W (j + 1) ≤ W * (t + 2) := by nlinarith
    have d : t * (t + 1) * ((t - 1) * phi W (j + 1)) ≤ t * (t + 1) * W := by
      nlinarith [mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ t - 1)]
    exact le_of_mul_le_mul_left d (by positivity)

lemma phi_pos {W j : ℕ} (hj : 1 ≤ j) (h : j + 1 ≤ W) : 0 < phi W j := by
  have a := (phi_bounds hj h).1
  have h' : (j : ℝ) + 1 ≤ W := by exact_mod_cast h
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  by_contra hc
  nlinarith [not_lt.1 hc]

lemma phi_mono {W j : ℕ} (hj : 1 ≤ j) (h : j + 2 ≤ W) : phi W j ≤ phi W (j + 1) := by
  have a := (phi_bounds (W := W) (j := j + 1) (by omega) h).1
  have b := (phi_bounds hj (by omega : j + 1 ≤ W)).2
  have h' : (j : ℝ) + 2 ≤ W := by exact_mod_cast h
  push_cast at a
  have : ((W : ℝ) - j - 1) * phi W j ≤ (W - j - 1) * phi W (j + 1) := by
    rw [show (W : ℝ) - (j + 1) = W - j - 1 by ring] at a; exact b.trans a
  exact le_of_mul_le_mul_left this (by linarith)

/-- Distribution function with top bid `m`, value `x / φ_m` at bid zero. -/
noncomputable def fam (x : ℝ) (W m j : ℕ) : ℝ :=
  if j = 0 then x / phi W m else if j < m then phi W j / phi W m else 1

section Fam
variable {x : ℝ} {W m : ℕ}

lemma fam_zero : fam x W m 0 = x / phi W m := by simp [fam]
lemma fam_le (hm : 1 ≤ m) (hW : m + 1 ≤ W) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    fam x W m j = phi W j / phi W m := by
  rcases hjm.eq_or_lt with rfl | h
  · have h0 : j ≠ 0 := by omega
    simp [fam, h0, (phi_pos hm hW).ne']
  · have h0 : j ≠ 0 := by omega
    simp [fam, h0, h]
lemma fam_ge (hm : 1 ≤ m) {j : ℕ} (hj : m ≤ j) : fam x W m j = 1 := by
  have h0 : j ≠ 0 := by omega
  simp [fam, h0, not_lt.2 hj]

lemma fam_cdf (hm : 1 ≤ m) (hW : m + 1 ≤ W) (h0 : 0 ≤ x) (h1 : x ≤ phi W 1) :
    Cdf (fam x W m) m := by
  have hp := phi_pos hm hW
  refine ⟨by rw [fam_zero]; positivity, fun j => ?_, fun j hj => fam_ge hm hj⟩
  by_cases hj : j < m
  · rw [fam_le hm hW (by omega : 1 ≤ j + 1) (by omega)]
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [fam_zero]; exact div_le_div_of_nonneg_right h1 hp.le
    · rw [fam_le hm hW h hj.le]
      exact div_le_div_of_nonneg_right (phi_mono h (by omega)) hp.le
  · rw [fam_ge hm (not_lt.1 hj), fam_ge hm (by omega)]

lemma pay_mid (hm : 1 ≤ m) (hW : m + 1 ≤ W) {a : ℕ} (ha : 1 ≤ a) (ham : a + 1 ≤ m) :
    pay W (fam x W m) (a + 1) = W / phi W m := by
  unfold pay
  rw [lt_succ, fam_le hm hW ha (by omega), fam_le hm hW (by omega) ham, ← add_div]
  have := phi_rec ha (by omega : a + 2 ≤ W)
  push_cast
  rw [show ((W : ℝ) - (a + 1)) * ((phi W a + phi W (a + 1)) / phi W m / 2)
    = ((W : ℝ) - (a + 1)) * (phi W a + phi W (a + 1)) / (2 * phi W m) by ring, this]
  ring

lemma pay_one (hm : 1 ≤ m) (hW : m + 1 ≤ W) :
    pay W (fam x W m) 1 = W / phi W m - ((W : ℝ) - 1) * (phi W 1 - x) / (2 * phi W m) := by
  have h' : (2 : ℝ) ≤ W := by exact_mod_cast (by omega : 2 ≤ W)
  have h0 : (W : ℝ) - 1 ≠ 0 := by intro h0; linarith
  have e : ((W : ℝ) - 1) * phi W 1 = W := by simp only [phi]; field_simp
  have hp := (phi_pos hm hW).ne'
  unfold pay
  have l1 : lt (fam x W m) 1 = x / phi W m := by rw [← fam_zero (x := x)]; exact lt_succ _ 0
  rw [l1, fam_le hm hW le_rfl hm]
  push_cast
  nth_rewrite 2 [← e]
  field_simp; ring

lemma pay_zero : pay W (fam x W m) 0 = W * x / (2 * phi W m) := by
  unfold pay; rw [lt_zero, fam_zero]; push_cast; ring

lemma pay_le (hm : 1 ≤ m) (hW : m + 1 ≤ W) (h1 : x ≤ phi W 1) (a : ℕ) :
    pay W (fam x W m) a ≤ W / phi W m := by
  have h' : (2 : ℝ) ≤ W := by exact_mod_cast (by omega : 2 ≤ W)
  have hp := phi_pos hm hW
  rcases Nat.eq_zero_or_pos a with rfl | h
  · rw [pay_zero, div_le_div_iff₀ (by positivity) hp]
    have : phi W 1 ≤ 2 := by
      simp only [phi]; rw [div_le_iff₀ (by linarith)]; linarith
    have : (W : ℝ) * x ≤ W * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [zero_add, pay_one hm hW]
      have : 0 ≤ ((W : ℝ) - 1) * (phi W 1 - x) / (2 * phi W m) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    · by_cases hbm : b + 1 ≤ m
      · exact (pay_mid hm hW hb hbm).le
      · unfold pay
        rw [lt_succ, fam_ge hm (by omega), fam_ge hm (by omega), le_div_iff₀ hp]
        refine le_trans ?_ (phi_bounds hm hW).2
        refine mul_le_mul_of_nonneg_right ?_ hp.le
        have : (m : ℝ) ≤ b := by exact_mod_cast (by omega : m ≤ b)
        push_cast; linarith
end Fam

section Main
variable {V : Fin 2 → ℕ}

/-- The regret factor. -/
noncomputable def rho (V : Fin 2 → ℕ) : ℝ := (V 0 : ℝ) / (((V 0 : ℝ) - 1) * (V 0 + V 1))

lemma forall_two {P : Fin 2 → Fin 2 → Prop} (h1 : P 0 1) (h2 : P 1 0) : ∀ i j, i ≠ j → P i j := by
  intro i j h
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · exact h1
  · exact h2
  · exact absurd rfl h

lemma fam_exists (hV : V 1 ≤ V 0) (hV1 : 1 ≤ V 1) (k : ℕ) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ V 1) :
    ∃ (μ : Profile V → ℝ) (κ : ℝ), (m = V 1 → κ = 0) ∧ 0 ≤ κ ∧ IsDist μ ∧
      IsCE k μ (κ * rho V / k) ∧
      ∑ j ∈ Ico 1 (V 1), (if j < m then κ / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j)) else 1)
        ≤ (V 1 : ℝ) - ∑ s, μ s * (price s : ℝ) := by
  have hVr : (V 1 : ℝ) ≤ V 0 := by exact_mod_cast hV
  have cdf' : ∀ G : Fin 2 → ℕ → ℝ, (∀ i, Cdf (G i) (V 1)) → ∀ i, Cdf (G i) (V i) := fun G h i => by
    fin_cases i
    · exact (h 0).weaken hV
    · exact h 1
  have drop : ∀ G : Fin 2 → ℕ → ℝ, (∀ i, Cdf (G i) (V 1)) →
      ∑ j ∈ Ico 1 (V 1), G 0 j * G 1 j ≤ ∑ j ∈ range (V 1), G 0 j * G 1 j := fun G h => by
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      (fun j _ _ => mul_nonneg ((h 0).nonneg' j) ((h 1).nonneg' j))
    exact mem_range.2 (mem_Ico.1 hj).2
  rcases hm'.eq_or_lt with hmV | hmV
  · -- exact equilibrium
    let t := if V 0 = V 1 then V 1 else V 1 - 1
    let st : ℕ → ℕ → ℝ := fun t j => if j < t then 0 else 1
    let G : Fin 2 → ℕ → ℝ := ![st (V 1), st t]
    have ht : t ≤ V 1 := by simp only [t]; split_ifs <;> omega
    have stc : ∀ t, Cdf (st t) t := fun t => by
      refine ⟨?_, fun j => ?_, fun j hj => ?_⟩ <;> simp only [st]
      · split_ifs <;> norm_num
      · by_cases h : j + 1 < t
        · have h' : j < t := by omega
          simp [h, h']
        · simp only [h, ite_false]; split_ifs <;> norm_num
      · rw [ite_eq_right (by omega)]
    have hG : ∀ i, Cdf (G i) (V 1) := fun i => by
      fin_cases i
      · exact stc _
      · exact (stc t).weaken ht
    have pay1 : ∀ a ≤ V 1, pay (V 1) (st (V 1)) a = 0 := fun a ha => by
      rcases ha.eq_or_lt with rfl | h
      · simp [pay]
      · unfold pay
        have : st (V 1) a = 0 := by simp [st, h]
        have : lt (st (V 1)) a = 0 := by
          cases a with
          | zero => simp
          | succ a => rw [lt_succ]; simp [st, (by omega : a < V 1)]
        simp [*]
    have pay0 : ∀ a ≤ V 0, pay (V 0) (st t) a ≤ (V 0 : ℝ) - V 1 := fun a ha => by
      have ha' : (a : ℝ) ≤ V 0 := by exact_mod_cast ha
      unfold pay
      by_cases h : a < t
      · have h1 : st t a = 0 := by simp [st, h]
        have h2 : lt (st t) a = 0 := by
          cases a with
          | zero => simp
          | succ a => rw [lt_succ]; simp [st, (by omega : a < t)]
        rw [h1, h2]; simp; exact hV
      · have h1 : st t a = 1 := by simp [st, h]
        have h2 : lt (st t) a ≤ 1 := by
          cases a with
          | zero => simp
          | succ a => rw [lt_succ]; simp only [st]; split_ifs <;> norm_num
        by_cases h3 : V 1 ≤ a
        · have : (V 1 : ℝ) ≤ a := by exact_mod_cast h3
          rw [h1]; nlinarith
        · have hne : V 0 ≠ V 1 := by intro he; simp only [t, he, ite_true] at h; omega
          have hta : t = a := by simp only [t, hne, ite_false] at h ⊢; omega
          have h4 : lt (st t) a = 0 := by
            cases a with
            | zero => simp
            | succ a => rw [lt_succ]; simp [st, (by omega : a < t)]
          have h5 : (a : ℝ) + 1 = V 1 := by
            exact_mod_cast (by simp only [t, hne, ite_false] at hta; omega : a + 1 = V 1)
          have h6 : (V 1 : ℝ) + 1 ≤ V 0 := by exact_mod_cast (by omega : V 1 + 1 ≤ V 0)
          rw [h1, h4]; nlinarith
    have pay0' : pay (V 0) (st t) (V 1) = (V 0 : ℝ) - V 1 := by
      obtain ⟨c, hc⟩ : ∃ c, V 1 = c + 1 := ⟨V 1 - 1, by omega⟩
      by_cases he : V 0 = V 1
      · simp [pay, he]
      · have htc : t = c := by simp only [t, he, ite_false]; omega
        unfold pay
        rw [htc, hc, lt_succ]; simp [st]
    have pm : ∀ a, a ≠ V 1 → pmf (st (V 1)) a = 0 := fun a ha => by
      cases a with
      | zero => simp [pmf, st]; omega
      | succ a =>
        simp only [pmf, lt_succ, st]
        by_cases h : a + 1 < V 1
        · simp [h, (by omega : a < V 1)]
        · have h' : ¬ a < V 1 := by omega
          simp [h, h']
    refine ⟨prodμ G, 0, fun _ => rfl, le_rfl, prod_dist (cdf' G hG), ?_, ?_⟩
    · rw [zero_mul]
      refine prod_CE (cdf' G hG) ![(V 0 : ℝ) - V 1, 0] ?_ ?_ ?_
      · exact forall_two pay0 (fun a ha => (pay1 a ha).le)
      · refine forall_two (fun a ha => ?_) (fun a ha => ?_)
        · show pmf (st (V 1)) (a + 1) * ((V 0 : ℝ) - V 1 - pay (V 0) (st t) (a + 1)) = 0
          by_cases h : a + 1 = V 1
          · rw [h, pay0']; ring
          · rw [pm _ h, zero_mul]
        · show pmf (st t) (a + 1) * (0 - pay (V 1) (st (V 1)) (a + 1)) = 0
          rw [pay1 _ ha]; ring
      · refine forall_two ?_ ?_
        · show pmf (st (V 1)) 0 * _ ≤ _
          rw [pm 0 (by omega), zero_mul]
        · show pmf (st t) 0 * (0 - pay (V 1) (st (V 1)) 0) ≤ 0
          rw [pay1 0 (by omega)]; simp
    · rw [prod_loss hV hG]
      refine le_trans (le_of_eq (sum_eq_zero fun j hj => ?_))
        (sum_nonneg fun j _ => mul_nonneg ((hG 0).nonneg' j) ((hG 1).nonneg' j))
      rw [ite_eq_left (by rw [hmV]; exact (mem_Ico.1 hj).2), zero_div]
  · -- the indifference family
    have W1 : m + 1 ≤ V 1 := hmV
    have W0 : m + 1 ≤ V 0 := by omega
    have v1 : (2 : ℝ) ≤ V 1 := by exact_mod_cast (by omega : 2 ≤ V 1)
    have v0 : (2 : ℝ) ≤ V 0 := by linarith
    have p1 := phi_pos hm W1
    have p0 := phi_pos hm W0
    set P1 := phi (V 1) m with hP1
    set P0 := phi (V 0) m with hP0
    let σ : ℝ := 2 * V 1 / (V 0 + V 1)
    have σ0 : 0 ≤ σ := by positivity
    have σ1 : σ ≤ 1 := by simp only [σ]; rw [div_le_one (by linarith)]; linarith
    have f1 : 1 ≤ phi (V 1) 1 := by
      simp only [phi]; rw [le_div_iff₀ (by linarith)]; linarith
    have f0 : 1 ≤ phi (V 0) 1 := by
      simp only [phi]; rw [le_div_iff₀ (by linarith)]; linarith
    let G : Fin 2 → ℕ → ℝ := ![fam σ (V 1) m, fam (phi (V 0) 1) (V 0) m]
    have c0 : Cdf (fam σ (V 1) m) m := fam_cdf hm W1 σ0 (by linarith)
    have c1 : Cdf (fam (phi (V 0) 1) (V 0) m) m := fam_cdf hm W0 (by linarith) le_rfl
    have hG : ∀ i, Cdf (G i) (V 1) := fun i => by
      fin_cases i
      · exact c0.weaken hmV.le
      · exact c1.weaken hmV.le
    have pmtop : ∀ {G : ℕ → ℝ}, Cdf G m → ∀ a, m < a + 1 → pmf G (a + 1) = 0 := fun h a ha => by
      simp only [pmf, lt_succ]; rw [h.one _ (by omega), h.one _ (by omega)]; ring
    refine ⟨prodμ G, V 0 * V 1 / (P0 * P1), fun h => absurd h hmV.ne, by positivity,
      prod_dist (cdf' G hG), ?_, ?_⟩
    · refine prod_CE (cdf' G hG) ![V 0 / P0, V 1 / P1] ?_ ?_ ?_
      · exact forall_two (fun a _ => pay_le hm W0 le_rfl a) (fun a _ => pay_le hm W1 (by linarith) a)
      · refine forall_two (fun a _ => ?_) (fun a _ => ?_)
        · show pmf (fam σ (V 1) m) (a + 1) *
            (V 0 / P0 - pay (V 0) (fam (phi (V 0) 1) (V 0) m) (a + 1)) = 0
          by_cases h : m < a + 1
          · rw [pmtop c0 a h, zero_mul]
          · rcases Nat.eq_zero_or_pos a with rfl | ha
            · rw [zero_add, pay_one hm W0]; ring
            · rw [pay_mid hm W0 ha (by omega)]; ring
        · show pmf (fam (phi (V 0) 1) (V 0) m) (a + 1) *
            (V 1 / P1 - pay (V 1) (fam σ (V 1) m) (a + 1)) = 0
          by_cases h : m < a + 1
          · rw [pmtop c1 a h, zero_mul]
          · rcases Nat.eq_zero_or_pos a with rfl | ha
            · have : pmf (fam (phi (V 0) 1) (V 0) m) (0 + 1) = 0 := by
                simp only [pmf, lt_succ]
                rw [fam_zero, fam_le hm W0 (by omega) (by omega)]; simp
              rw [this, zero_mul]
            · rw [pay_mid hm W1 ha (by omega)]; ring
      · have e0 : phi (V 0) 1 = V 0 / ((V 0 : ℝ) - 1) := by simp only [phi]
        have n0 : (V 0 : ℝ) - 1 ≠ 0 := by intro h; linarith
        have n1 : (V 0 : ℝ) + V 1 ≠ 0 := by intro h; linarith
        refine forall_two ?_ ?_
        · show pmf (fam σ (V 1) m) 0 * (V 0 / P0 - pay (V 0) (fam (phi (V 0) 1) (V 0) m) 0) ≤ _
          simp only [pmf, lt_zero]
          rw [pay_zero, fam_zero]
          rw [sub_zero]
          have e : σ / phi (V 1) m * (V 0 / P0 - V 0 * phi (V 0) 1 / (2 * phi (V 0) m))
              = V 0 * V 1 / (P0 * P1) * ((2 - phi (V 0) 1) / (V 0 + V 1)) := by
            simp only [σ, ← hP0, ← hP1]; field_simp
          rw [e]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e2 : rho V = phi (V 0) 1 / (V 0 + V 1) := by rw [e0]; unfold rho; field_simp
          rw [e2]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        · show pmf (fam (phi (V 0) 1) (V 0) m) 0 * (V 1 / P1 - pay (V 1) (fam σ (V 1) m) 0) ≤ _
          simp only [pmf, lt_zero]
          rw [pay_zero, fam_zero]
          have e2 : rho V = phi (V 0) 1 / (V 0 + V 1) := by rw [e0]; unfold rho; field_simp
          rw [e2]
          apply le_of_eq
          simp only [σ, ← hP0, ← hP1]; field_simp; ring
    · rw [prod_loss hV hG]
      refine le_trans (sum_le_sum fun j hj => ?_) (drop G hG)
      obtain ⟨j1, j2⟩ := mem_Ico.1 hj
      show _ ≤ fam σ (V 1) m j * fam (phi (V 0) 1) (V 0) m j
      split_ifs with h
      · rw [fam_le hm W1 j1 h.le, fam_le hm W0 j1 h.le, ← hP0, ← hP1]
        have b1 := (phi_bounds (W := V 1) j1 (by omega)).1
        have b0 := (phi_bounds (W := V 0) j1 (by omega)).1
        have j2' : (j : ℝ) < V 1 := by exact_mod_cast j2
        have q1 : 0 < (V 1 : ℝ) - j := by linarith
        have q0 : 0 < (V 0 : ℝ) - j := by linarith
        rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul b0 b1 (by positivity) (le_trans (by positivity) b0)
        have := mul_le_mul_of_nonneg_left this (mul_pos p0 p1).le
        nlinarith
      · rw [fam_ge hm (not_lt.1 h), fam_ge hm (not_lt.1 h), mul_one]

lemma mix_dist {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → ℕ} {μ ν : Profile V → ℝ}
    (h1 : IsDist μ) (h2 : IsDist ν) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    IsDist (fun s => l * μ s + (1 - l) * ν s) := by
  refine ⟨fun s => add_nonneg (mul_nonneg hl (h1.1 s)) (mul_nonneg (by linarith) (h2.1 s)), ?_⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1.2, h2.2]; ring

lemma mix_CE {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → ℕ} {μ ν : Profile V → ℝ} {k : ℕ}
    {a b : ℝ} (h1 : IsCE k μ a) (h2 : IsCE k ν b) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    IsCE k (fun s => l * μ s + (1 - l) * ν s) (l * a + (1 - l) * b) := by
  intro i δ
  have := mul_le_mul_of_nonneg_left (h1 i δ) hl
  have := mul_le_mul_of_nonneg_left (h2 i δ) (by linarith : 0 ≤ 1 - l)
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith

/-- Interpolation: every level `κ ≥ 0` is reached, losing one grid step. -/
lemma interp (hV : V 1 ≤ V 0) (hV1 : 1 ≤ V 1) (k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ μ : Profile V → ℝ, IsDist μ ∧ IsCE k μ (κ * rho V / k) ∧
      ∑ j ∈ Ico 1 (V 1), min 1 (κ / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j))) - 1
        ≤ (V 1 : ℝ) - ∑ s, μ s * (price s : ℝ) := by
  classical
  have hVr : (V 1 : ℝ) ≤ V 0 := by exact_mod_cast hV
  have hV0 : (1 : ℝ) ≤ V 0 := by exact_mod_cast hV1.trans hV
  have hρ : 0 ≤ rho V := by
    unfold rho
    exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by positivity))
  choose μ κ' z nn dist ce loss using fam_exists hV hV1 k
  have ex : ∃ m, ∃ h1 : 1 ≤ m, ∃ h2 : m ≤ V 1, κ' m h1 h2 ≤ κ :=
    ⟨V 1, hV1, le_rfl, by rw [z _ _ _ rfl]; exact hκ⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec ex
  have hmin := fun m => Nat.find_min ex (m := m)
  set m := Nat.find ex
  rcases h1.eq_or_lt with hm1 | hm1
  · refine ⟨μ m h1 h2, dist m h1 h2, fun i δ => (ce m h1 h2 i δ).trans ?_, ?_⟩
    · gcongr
    · refine le_trans ?_ (loss m h1 h2)
      have : ∑ j ∈ Ico 1 (V 1), min 1 (κ / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j))) ≤
        ∑ j ∈ Ico 1 (V 1), (if j < m then κ' m h1 h2 / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j)) else 1) :=
        sum_le_sum fun j hj => by
          rw [ite_eq_right (by have := (mem_Ico.1 hj).1; omega)]; exact min_le_left _ _
      linarith
  · obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have n1 : 1 ≤ n := by omega
    have n2 : n ≤ V 1 := by omega
    have hlt : κ < κ' n n1 n2 := by
      by_contra hc
      exact hmin n (by omega) ⟨n1, n2, not_lt.1 hc⟩
    set a := κ' n n1 n2
    set b := κ' m h1 h2
    have hab : 0 < a - b := by linarith
    let l := (κ - b) / (a - b)
    have l0 : 0 ≤ l := div_nonneg (by linarith) hab.le
    have l1 : l ≤ 1 := by simp only [l]; rw [div_le_one hab]; linarith
    have lk : l * a + (1 - l) * b = κ := by simp only [l]; field_simp; ring
    refine ⟨_, mix_dist (dist n n1 n2) (dist m h1 h2) l0 l1, ?_, ?_⟩
    · have := mix_CE (ce n n1 n2) (ce m h1 h2) l0 l1
      have e : l * (a * rho V / k) + (1 - l) * (b * rho V / k) = κ * rho V / k := by
        rw [← lk]; ring
      rwa [e] at this
    · have L1 := mul_le_mul_of_nonneg_left (loss n n1 n2) l0
      have L2 := mul_le_mul_of_nonneg_left (loss m h1 h2) (by linarith : 0 ≤ 1 - l)
      have e : (V 1 : ℝ) - ∑ s, (l * μ n n1 n2 s + (1 - l) * μ m h1 h2 s) * (price s : ℝ)
          = l * ((V 1 : ℝ) - ∑ s, μ n n1 n2 s * (price s : ℝ))
            + (1 - l) * ((V 1 : ℝ) - ∑ s, μ m h1 h2 s * (price s : ℝ)) := by
        simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; ring
      rw [e]
      refine le_trans ?_ (add_le_add L1 L2)
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      have one : ∑ j ∈ Ico 1 (V 1), (if j = n then (1 : ℝ) else 0) ≤ 1 := by
        rw [sum_ite_eq']; split_ifs <;> norm_num
      have : ∑ j ∈ Ico 1 (V 1), min 1 (κ / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j)))
          - ∑ j ∈ Ico 1 (V 1), (if j = n then (1 : ℝ) else 0) ≤
          ∑ j ∈ Ico 1 (V 1), (l * (if j < n then a / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j)) else 1)
            + (1 - l) * (if j < m then b / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j)) else 1)) := by
        rw [← sum_sub_distrib]
        refine sum_le_sum fun j hj => ?_
        have hj2 : (j : ℝ) < V 1 := by exact_mod_cast (mem_Ico.1 hj).2
        have hd : 0 < ((V 0 : ℝ) - j) * ((V 1 : ℝ) - j) := mul_pos (by linarith) (by linarith)
        rcases lt_trichotomy j n with h | h | h
        · rw [ite_eq_left h, ite_eq_left (by omega : j < m), ite_eq_right h.ne, sub_zero]
          refine (min_le_right _ _).trans (le_of_eq ?_)
          rw [← lk]; ring
        · rw [ite_eq_right (by omega : ¬ j < n), ite_eq_left (by omega : j < m), ite_eq_left h]
          have := mul_nonneg (by linarith : 0 ≤ 1 - l) (div_nonneg (nn m h1 h2) hd.le)
          have := min_le_left 1 (κ / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j)))
          linarith
        · rw [ite_eq_right (by omega : ¬ j < n), ite_eq_right (by omega : ¬ j < m),
            ite_eq_right (by omega : ¬ j = n)]
          have := min_le_left 1 (κ / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j)))
          linarith
      linarith

/-- **Lower bound**: two bidders with any values `v₂ ≤ v₁`. -/
theorem lower_bound (hV : V 1 ≤ V 0) (hV1 : 1 ≤ V 1) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ μ : Profile V → ℝ, IsDist μ ∧ IsCE k μ ε ∧
      law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε - 3 / k ≤ (V 1 : ℝ) / k - revenue k μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hVr : (V 1 : ℝ) ≤ V 0 := by exact_mod_cast hV
  have hV1r : (1 : ℝ) ≤ V 1 := by exact_mod_cast hV1
  have hV0 : (1 : ℝ) ≤ V 0 := by linarith
  set c : ℝ := ((V 0 : ℝ) - 1) / V 0 with hc
  have c0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have c1 : 1 - c = 1 / V 0 := by rw [hc]; field_simp; ring
  have hc1 : c ≤ 1 := by have : (0 : ℝ) ≤ 1 / V 0 := by positivity
                         linarith
  set ε' := ε * c with hε'
  have e0 : 0 ≤ ε' := mul_nonneg hε c0
  obtain ⟨μ, hd, hce, hl⟩ := interp hV hV1 k (κ := ε' * k * ((V 0 : ℝ) + V 1)) (by positivity)
  refine ⟨μ, hd, fun i δ => (hce i δ).trans ?_, ?_⟩
  · unfold rho
    by_cases h : (V 0 : ℝ) = 1
    · rw [h]; simp [hε]
    · have : (V 0 : ℝ) - 1 ≠ 0 := sub_ne_zero.2 h
      have : (V 0 : ℝ) + V 1 ≠ 0 := by positivity
      apply le_of_eq; rw [hε', hc]; field_simp
  · have h1 : (V 1 : ℝ) / k ≤ (V 0 : ℝ) / k := by gcongr
    have h2 : (0 : ℝ) ≤ (V 1 : ℝ) / k := by positivity
    -- replace ε by ε'
    have s1 : law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε ≤ law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε' + 1 / k := by
      have i1 := cell_le_one h2 h1 hε h2 le_rfl
      have i2 : c * law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε ≤ law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε' := by
        unfold law
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on h2 ((dens_int h2 h1 hε h2 le_rfl).const_mul c)
          (dens_int h2 h1 e0 h2 le_rfl) fun x _ => ?_
        refine le_min ?_ ?_
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) c0).trans (by linarith)
        · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) c0).trans (le_of_eq ?_)
          rw [hε']; ring
      have i3 : (1 - c) * law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε ≤ 1 / k := by
        have : law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε ≤ (V 1 : ℝ) / k := by
          rw [sub_zero] at i1; exact i1
        refine (mul_le_mul_of_nonneg_left this (by linarith)).trans ?_
        rw [c1, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hk']
        nlinarith
      linarith
    have s2 : law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε' ≤ (∑ j ∈ Ico 1 (V 1),
        min 1 (ε' * k * ((V 0 : ℝ) + V 1) / (((V 0 : ℝ) - j) * ((V 1 : ℝ) - j)))) / k + 1 / k := by
      rw [law_cells hk h1 e0]
      obtain ⟨M, hM⟩ : ∃ M, V 1 = M + 1 := ⟨V 1 - 1, by omega⟩
      have cell : ∀ i < V 1, ((i + 1 : ℕ) : ℝ) / k - (i : ℝ) / k = 1 / k := fun i _ => by
        rw [← sub_div]; push_cast; ring_nf
      have last := cell_le_one h2 h1 e0 (a := (M : ℝ) / k) (b := ((M + 1 : ℕ) : ℝ) / k)
        (by gcongr; simp) (by rw [hM])
      rw [cell M (by omega)] at last
      have e1 : ∑ i ∈ range (V 1), (∫ x in ((i : ℝ) / k)..((i + 1 : ℕ) : ℝ) / k,
          dens ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε' x) = ∑ i ∈ range (M + 1),
          (∫ x in ((i : ℝ) / k)..((i + 1 : ℕ) : ℝ) / k,
          dens ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε' x) := by rw [show V 1 = M + 1 from hM]
      rw [e1, sum_range_succ]
      refine add_le_add ?_ last
      rw [sum_Ico_eq_sum_range, sum_div, show V 1 - 1 = M by omega]
      refine sum_le_sum fun i hi => ?_
      have hi := mem_range.1 hi
      have hiV : ((i + 1 : ℕ) : ℝ) < V 1 := by exact_mod_cast (by omega : i + 1 < V 1)
      refine (cell_le h2 h1 e0 (by gcongr; simp) (by gcongr)).trans (le_of_eq ?_)
      rw [cell i (by omega), ← mul_comm, div_eq_mul_one_div (min _ _)]
      congr 1
      unfold dens
      congr 1
      have p1 : (V 1 : ℝ) - ((i + 1 : ℕ) : ℝ) ≠ 0 := by intro h; linarith
      have p0 : (V 0 : ℝ) - ((i + 1 : ℕ) : ℝ) ≠ 0 := by intro h; linarith
      rw [show 1 + i = i + 1 by ring, ← sub_div, ← sub_div, ← add_div]
      field_simp
    have s3 : (V 1 : ℝ) / k - revenue k μ = ((V 1 : ℝ) - ∑ s, μ s * (price s : ℝ)) / k := by
      simp only [revenue, sub_div, sum_div, mul_div_assoc]
    rw [s3]
    have s4 := div_le_div_of_nonneg_right hl hk'.le
    rw [sub_div] at s4
    have : (3 : ℝ) / k = 1 / k + 1 / k + 1 / k := by ring
    linarith

/-- **The exact law for two bidders.** On the grid `{0, 1/k, …}`, for all values
`v₁ = V 0 / k ≥ v₂ = V 1 / k > 0` and all `ε ≥ 0`, the largest revenue loss `v₂ - E[price]` of an
`ε`-correlated equilibrium is `law v₁ v₂ ε` up to an error in `[-3/k, 2/k]`. -/
theorem exact_law (hV : V 1 ≤ V 0) (hV1 : 1 ≤ V 1) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ μ : Profile V → ℝ, IsDist μ → IsCE k μ ε →
      (V 1 : ℝ) / k - revenue k μ ≤ law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε + 2 / k) ∧
    (∃ μ : Profile V → ℝ, IsDist μ ∧ IsCE k μ ε ∧
      law ((V 0 : ℝ) / k) ((V 1 : ℝ) / k) ε - 3 / k ≤ (V 1 : ℝ) / k - revenue k μ) :=
  ⟨fun _ hμ h => upper_bound hk hμ h (by decide : (0 : Fin 2) ≠ 1) hV, lower_bound hV hV1 hk hε⟩
end Main

/-! ### Closed form and rate -/

section Closed
variable {v₁ v₂ ε u : ℝ}

/-- `law` splits at the top bid `v₂ - u`. -/
lemma law_split (h2 : 0 ≤ v₂) (h1 : v₂ ≤ v₁) (hu : 0 < u) (hu2 : u ≤ v₂)
    (hc : u * (u + (v₁ - v₂)) = ε * (v₁ + v₂)) :
    law v₁ v₂ ε = (∫ b in (0 : ℝ)..(v₂ - u), u * (u + (v₁ - v₂)) / ((v₁ - b) * (v₂ - b))) + u := by
  have hε : 0 ≤ ε := by
    have : 0 ≤ ε * (v₁ + v₂) := hc ▸ mul_nonneg hu.le (by linarith)
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (dens_int h2 h1 hε (by linarith : 0 ≤ v₂ - u) (by linarith))
    (dens_int h2 h1 hε (by linarith : v₂ - u ≤ v₂) le_rfl)
  have e : law v₁ v₂ ε = ∫ b in (0 : ℝ)..v₂, dens v₁ v₂ ε b := rfl
  rw [e, ← hs]
  congr 1
  · refine intervalIntegral.integral_congr fun b hb => ?_
    rw [Set.uIcc_of_le (by linarith)] at hb
    show dens v₁ v₂ ε b = _
    unfold dens
    rw [← hc]
    refine min_eq_right ?_
    have a1 : u ≤ v₂ - b := by linarith [hb.2]
    have a2 : u + (v₁ - v₂) ≤ v₁ - b := by linarith [hb.2]
    rw [div_le_one (mul_pos (by linarith) (by linarith)), mul_comm (v₁ - b)]
    exact mul_le_mul a1 a2 (by linarith) (by linarith)
  · apply le_antisymm
    · have := cell_le_one h2 h1 hε (by linarith : v₂ - u ≤ v₂) le_rfl
      linarith
    · have := cell_ge h2 h1 hε (by linarith : v₂ - u ≤ v₂) le_rfl
      have d : dens v₁ v₂ ε (v₂ - u) = 1 := by
        unfold dens
        rw [← hc]
        have : (v₁ - (v₂ - u)) * (v₂ - (v₂ - u)) = u * (u + (v₁ - v₂)) := by ring
        have h0 : u * (u + (v₁ - v₂)) ≠ 0 := (mul_pos hu (by linarith)).ne'
        rw [this, div_self h0, min_self]
      rw [d] at this; linarith

/-- Closed form for unequal values. -/
theorem law_closed (h2 : 0 < v₂) (h1 : v₂ < v₁) (hu : 0 < u) (hu2 : u ≤ v₂)
    (hc : u * (u + (v₁ - v₂)) = ε * (v₁ + v₂)) :
    law v₁ v₂ ε = u + ε * ((v₁ + v₂) / (v₁ - v₂)) *
      Real.log (v₂ * (u + (v₁ - v₂)) / (u * v₁)) := by
  have hD : v₁ - v₂ ≠ 0 := by intro h; linarith
  rw [law_split h2.le h1.le hu hu2 hc]
  set c := u * (u + (v₁ - v₂)) with hcdef
  have hint : (∫ b in (0 : ℝ)..(v₂ - u), c / ((v₁ - b) * (v₂ - b)))
      = c / (v₁ - v₂) * (Real.log (v₁ - (v₂ - u)) - Real.log (v₂ - (v₂ - u)))
        - c / (v₁ - v₂) * (Real.log (v₁ - 0) - Real.log (v₂ - 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b => c / (v₁ - v₂) * (Real.log (v₁ - b) - Real.log (v₂ - b))) (fun b hb => ?_) ?_
    · rw [Set.uIcc_of_le (by linarith)] at hb
      have a1 : v₁ - b ≠ 0 := by intro h; linarith [hb.2]
      have a2 : v₂ - b ≠ 0 := by intro h; linarith [hb.2]
      have d1 : HasDerivAt (fun y => Real.log (v₁ - y)) (-1 / (v₁ - b)) b :=
        ((hasDerivAt_id' b).const_sub v₁).log a1
      have d2 : HasDerivAt (fun y => Real.log (v₂ - y)) (-1 / (v₂ - b)) b :=
        ((hasDerivAt_id' b).const_sub v₂).log a2
      refine ((d1.sub d2).const_mul (c / (v₁ - v₂))).congr_deriv ?_
      field_simp; ring
    · refine ContinuousOn.intervalIntegrable fun b hb => ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le (by linarith)] at hb
      have a1 : v₁ - b ≠ 0 := by intro h; linarith [hb.2]
      have a2 : v₂ - b ≠ 0 := by intro h; linarith [hb.2]
      exact continuousAt_const.div
        (by fun_prop : ContinuousAt (fun b => (v₁ - b) * (v₂ - b)) b) (mul_ne_zero a1 a2)
  have n1 : v₁ ≠ 0 := by intro h; linarith
  have n2 : u + (v₁ - v₂) ≠ 0 := by intro h; linarith
  rw [hint, Real.log_div (mul_ne_zero h2.ne' n2) (mul_ne_zero hu.ne' n1), Real.log_mul h2.ne' n2,
    Real.log_mul hu.ne' n1, sub_zero, sub_zero, sub_sub_cancel,
    show v₁ - (v₂ - u) = u + (v₁ - v₂) by ring, hc]
  field_simp; ring

/-- For equal values the law is Agrawal's and Chemla's `2 √(2 v ε) - 2 ε`. -/
theorem law_equal {v : ℝ} (hv : 0 < v) (hε : 0 < ε) (h : 2 * ε ≤ v) :
    law v v ε = 2 * √(2 * v * ε) - 2 * ε := by
  set u := √(2 * v * ε) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hsq : u * u = 2 * v * ε := Real.mul_self_sqrt (by positivity)
  have huv : u ≤ v := by nlinarith
  rw [law_split hv.le le_rfl hu0 huv (by rw [sub_self, add_zero, hsq]; ring)]
  have hint : (∫ b in (0 : ℝ)..(v - u), u * (u + (v - v)) / ((v - b) * (v - b)))
      = u * u * (v - (v - u))⁻¹ - u * u * (v - 0)⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b => u * u * (v - b)⁻¹) (fun b hb => ?_) ?_
    · rw [Set.uIcc_of_le (by linarith)] at hb
      have a1 : v - b ≠ 0 := by intro h; linarith [hb.2]
      have d1 : HasDerivAt (fun y => (v - y)⁻¹) (-(-1) / (v - b) ^ 2) b :=
        ((hasDerivAt_id' b).const_sub v).fun_inv a1
      refine (d1.const_mul (u * u)).congr_deriv ?_
      rw [sub_self, add_zero]; field_simp
    · refine ContinuousOn.intervalIntegrable fun b hb => ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le (by linarith)] at hb
      have a1 : v - b ≠ 0 := by intro h; linarith [hb.2]
      exact continuousAt_const.div
        (by fun_prop : ContinuousAt (fun b => (v - b) * (v - b)) b) (mul_ne_zero a1 a1)
  rw [hint, sub_sub_cancel, sub_zero]
  have : u * u * v⁻¹ = 2 * ε := by rw [hsq]; field_simp
  rw [this]; field_simp; ring

open Filter Topology in
/-- **Rate for fixed unequal values**: `law ~ (v₁+v₂)/(v₁-v₂) · ε log(1/ε)`. -/
theorem law_rate (h2 : 0 < v₂) (h1 : v₂ < v₁) :
    Tendsto (fun ε => law v₁ v₂ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0)
      (𝓝 ((v₁ + v₂) / (v₁ - v₂))) := by
  set D := v₁ - v₂ with hD
  have hD0 : 0 < D := by linarith
  set S := v₁ + v₂ with hS
  have hS0 : 0 < S := by linarith
  let U : ℝ → ℝ := fun ε => (√(D ^ 2 + 4 * (ε * S)) - D) / 2
  have U0 : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt U 0 := by fun_prop
    have h : U 0 = 0 := by simp [U, Real.sqrt_sq hD0.le]
    have := this.tendsto; rw [h] at this
    exact this.mono_left nhdsWithin_le_nhds
  have Ueq : ∀ ε, 0 < ε → U ε * (U ε + D) = ε * S := fun ε hε => by
    have : √(D ^ 2 + 4 * (ε * S)) ^ 2 = D ^ 2 + 4 * (ε * S) := Real.sq_sqrt (by positivity)
    simp only [U]; nlinarith
  have Upos : ∀ ε, 0 < ε → 0 < U ε := fun ε hε => by
    have : D < √(D ^ 2 + 4 * (ε * S)) := by
      rw [Real.lt_sqrt hD0.le]; have := mul_pos hε hS0; linarith
    simp only [U]; linarith
  have L : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have T1 : Tendsto (fun ε => S / (U ε + D) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.div_atTop (a := S / (0 + D)) ?_ L
    exact tendsto_const_nhds.div (U0.add_const D) (by linarith)
  have T2 : Tendsto (fun ε => Real.log (v₂ * (U ε + D) ^ 2 / (S * v₁)) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.div_atTop (a := Real.log (v₂ * (0 + D) ^ 2 / (S * v₁))) ?_ L
    refine Tendsto.log ?_ ?_
    · exact (((U0.add_const D).pow 2).const_mul v₂).div_const _
    · have : 0 < v₁ := by linarith
      rw [zero_add]; positivity
  have T : Tendsto (fun ε => S / (U ε + D) / Real.log (1 / ε)
      + S / D * (1 + Real.log (v₂ * (U ε + D) ^ 2 / (S * v₁)) / Real.log (1 / ε)))
      (𝓝[>] 0) (𝓝 (S / D)) := by
    have := T1.add ((T2.const_add 1).const_mul (S / D))
    simpa using this
  refine T.congr' ?_
  have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), U ε < v₂ := U0.eventually_lt_const h2
  have ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / ε) := L.eventually_gt_atTop 0
  filter_upwards [ev1, ev2, self_mem_nhdsWithin] with ε e1 e2 e3
  have e3 : 0 < ε := e3
  have hU := Upos ε e3
  have hq := Ueq ε e3
  have hv1 : 0 < v₁ := by linarith
  rw [law_closed h2 h1 hU e1.le hq]
  have hUD : 0 < U ε + D := by linarith
  have a1 : v₂ * (U ε + D) / (U ε * v₁) = (1 / ε) * (v₂ * (U ε + D) ^ 2 / (S * v₁)) := by
    rw [one_div, inv_mul_eq_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(v₂ * (U ε + D) * v₁)) * hq
  rw [← hD, ← hS, a1, Real.log_mul (by positivity) (by positivity)]
  have a2 : S / (U ε + D) = U ε / ε := by
    rw [div_eq_div_iff hUD.ne' e3.ne']; linarith
  rw [a2]
  field_simp
end Closed

/-! ### More bidders: low bidders do not matter -/

section Many
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → ℕ} {W : Fin 2 → ℕ} {p q : ι}

/-- Bidders `p`, `q` play a two-bidder profile shifted up by one grid step, all others bid `0`. -/
def emb (hp : V p = W 0 + 1) (hq : V q = W 1 + 1) (t : Profile W) : Profile V := fun i =>
  if h : i = p then ⟨t 0 + 1, by have := (t 0).2; subst h; omega⟩
  else if h : i = q then ⟨t 1 + 1, by have := (t 1).2; subst h; omega⟩ else ⟨0, by omega⟩

noncomputable def lift (hp : V p = W 0 + 1) (hq : V q = W 1 + 1) (μ : Profile W → ℝ)
    (s : Profile V) : ℝ := ∑ t, μ t * if emb hp hq t = s then 1 else 0

lemma lift_sum (hp : V p = W 0 + 1) (hq : V q = W 1 + 1) (μ : Profile W → ℝ)
    (f : Profile V → ℝ) : ∑ s, lift hp hq μ s * f s = ∑ t, μ t * f (emb hp hq t) := by
  unfold lift
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (emb hp hq t)]
  · simp
  · intro s _ h; simp [h.symm]
  · intro h; exact absurd (mem_univ _) h

lemma price_lift {i j : ι} (s : Profile V) (h0 : ∀ l, l ≠ i → l ≠ j → (s l : ℕ) = 0) :
    price s = max (s i : ℕ) (s j : ℕ) := by
  apply le_antisymm
  · refine Finset.sup_le fun l _ => ?_
    by_cases h1 : l = i
    · subst h1; exact le_max_left _ _
    · by_cases h2 : l = j
      · subst h2; exact le_max_right _ _
      · rw [h0 l h1 h2]; exact Nat.zero_le _
  · exact max_le (le_price s i) (le_price s j)

lemma util_lift (k : ℕ) {i j : ι} (hij : i ≠ j) (s : Profile V)
    (h0 : ∀ l, l ≠ i → l ≠ j → (s l : ℕ) = 0) {a b : ℕ} (ha : (s i : ℕ) = a + 1)
    (hb : (s j : ℕ) = b + 1) : util k i s = ((V i : ℝ) - (a + 1)) / k * win a b := by
  have hp := price_lift s h0
  have ht : tied s = (if (s i : ℕ) = price s then 1 else 0)
      + (if (s j : ℕ) = price s then 1 else 0) := by
    unfold tied
    rw [card_filter, ← sum_pair (f := fun l => if (s l : ℕ) = price s then 1 else 0) hij]
    symm
    refine sum_subset (subset_univ _) fun l _ hl => ?_
    simp only [mem_insert, mem_singleton, not_or] at hl
    rw [ite_eq_right]
    rw [h0 l hl.1 hl.2, hp]; omega
  rw [ha, hb] at hp ht
  unfold util win
  rw [ha]
  rcases lt_trichotomy b a with h1 | h1 | h1
  · have hp' : price s = a + 1 := by omega
    rw [hp'] at ht ⊢
    rw [ht]; simp [h1, h1.ne]; ring
  · have hp' : price s = a + 1 := by omega
    rw [hp'] at ht ⊢
    rw [ht]; simp [h1]; ring
  · have hp' : price s = b + 1 := by omega
    rw [hp']; simp [h1.ne, h1.ne', not_lt.2 h1.le]

lemma util_lift_zero (k : ℕ) {i j : ι} (s : Profile V) {b : ℕ} (ha : (s i : ℕ) = 0)
    (hb : (s j : ℕ) = b + 1) : util k i s = 0 := by
  have := le_price s j
  unfold util; rw [ite_eq_right (by omega)]

lemma emb_p (hp : V p = W 0 + 1) (hq : V q = W 1 + 1) (t : Profile W) :
    (emb hp hq t p : ℕ) = t 0 + 1 := by simp [emb]
lemma emb_q (hp : V p = W 0 + 1) (hq : V q = W 1 + 1) (hpq : p ≠ q) (t : Profile W) :
    (emb hp hq t q : ℕ) = t 1 + 1 := by simp [emb, hpq.symm]
lemma emb_o (hp : V p = W 0 + 1) (hq : V q = W 1 + 1) (t : Profile W) (l : ι) (h1 : l ≠ p)
    (h2 : l ≠ q) : (emb hp hq t l : ℕ) = 0 := by simp [emb, h1, h2]

/-- One of the two active bidders: her deviations are those of the two-bidder game. -/
lemma lift_active (hp : V p = W 0 + 1) (hq : V q = W 1 + 1) {μ : Profile W → ℝ}
    (hμ : IsDist μ) {k : ℕ} {ε : ℝ} (h : IsCE k μ ε) {i j : ι} {i' j' : Fin 2} (hij : i ≠ j)
    (hij' : i' ≠ j') (hV : V i = W i' + 1) (e1 : ∀ t, (emb hp hq t i : ℕ) = t i' + 1)
    (e2 : ∀ t, (emb hp hq t j : ℕ) = t j' + 1)
    (e0 : ∀ t l, l ≠ i → l ≠ j → (emb hp hq t l : ℕ) = 0)
    (δ : Fin (V i + 1) → Fin (V i + 1)) :
    ∑ s, lift hp hq μ s * util k i (update s i (δ (s i))) - ∑ s, lift hp hq μ s * util k i s
      ≤ ε := by
  rw [lift_sum hp hq μ (fun s => util k i (update s i (δ (s i)))), lift_sum]
  let δ' : Fin (W i' + 1) → Fin (W i' + 1) := fun a =>
    ⟨(δ ⟨a + 1, by have := a.2; omega⟩ : ℕ) - 1, by
      have := (δ ⟨a + 1, by have := a.2; omega⟩).2; omega⟩
  refine le_trans ?_ (h i' δ')
  have hVr : (V i : ℝ) = W i' + 1 := by exact_mod_cast hV
  refine sub_le_sub (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 t))
    (le_of_eq (sum_congr rfl fun t _ => ?_))
  · have hδ : emb hp hq t i = ⟨(t i' : ℕ) + 1, by have := (t i').2; omega⟩ := Fin.ext (e1 t)
    set x := δ (emb hp hq t i) with hx
    have hx' : (δ' (t i') : ℕ) = (x : ℕ) - 1 := by rw [hx, hδ]
    have s1 : ∀ l, l ≠ i → l ≠ j → (update (emb hp hq t) i x l : ℕ) = 0 := fun l h1 h2 => by
      rw [update_of_ne h1]; exact e0 t l h1 h2
    have s2 : (update (emb hp hq t) i x j : ℕ) = t j' + 1 := by
      rw [update_of_ne hij.symm]; exact e2 t
    rcases Nat.eq_zero_or_pos (x : ℕ) with h0 | h0
    · rw [util_lift_zero k _ (by rw [update_self]; exact h0) s2]
      exact util_nonneg _ _ _
    · have s3 : (update (emb hp hq t) i x i : ℕ) = ((x : ℕ) - 1) + 1 := by
        rw [update_self]; omega
      rw [util_lift k hij _ s1 s3 s2, util_two k _ hij', update_self, update_of_ne hij'.symm, hx',
        hVr]
      apply le_of_eq; ring
  · rw [util_lift k hij _ (e0 t) (e1 t) (e2 t), util_two k t hij', hVr]; ring

/-- **Lower bound with further bidders.** All other bidders have values at most
`(v₁-h)(v₂-2h)/(v₁+v₂-2h)`, `h = 1/k`; up to `O(1/k)` this is `v₁v₂/(v₁+v₂)`. -/
theorem lower_bound_many (hpq : p ≠ q) (hV : V q ≤ V p) (hVq : 2 ≤ V q)
    (hlow : ∀ i, i ≠ p → i ≠ q →
      V i * ((V p - 1) + (V q - 1)) ≤ (V p - 1) * (V q - 2))
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ μ : Profile V → ℝ, IsDist μ ∧ IsCE k μ ε ∧
      law ((V p : ℝ) / k) ((V q : ℝ) / k) ε - 5 / k ≤ (V q : ℝ) / k - revenue k μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let W : Fin 2 → ℕ := ![V p - 1, V q - 1]
  have hp : V p = W 0 + 1 := by show V p = V p - 1 + 1; omega
  have hq : V q = W 1 + 1 := by show V q = V q - 1 + 1; omega
  have hW : W 1 ≤ W 0 := by omega
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨μ, hd, hce, hl⟩ := lower_bound hW (by omega : 1 ≤ W 1) hk hε
  have pr : ∀ t : Profile W, price (emb hp hq t) = price t + 1 := fun t => by
    rw [price_lift _ (emb_o hp hq t), emb_p, emb_q hp hq hpq, price_two t h01]; omega
  have hd' : IsDist (lift hp hq μ) := by
    refine ⟨fun s => sum_nonneg fun t _ => mul_nonneg (hd.1 t) (by split_ifs <;> norm_num), ?_⟩
    have := lift_sum hp hq μ (fun _ => 1)
    simpa only [mul_one, hd.2] using this
  refine ⟨lift hp hq μ, hd', fun i δ => ?_, ?_⟩
  · by_cases h1 : i = p
    · subst h1
      exact lift_active hp hq hd hce hpq h01 hp (emb_p hp hq) (emb_q hp hq hpq) (emb_o hp hq) δ
    by_cases h2 : i = q
    · subst h2
      exact lift_active hp hq hd hce hpq.symm h01.symm hq (emb_q hp hq hpq) (emb_p hp hq)
        (fun t l a b => emb_o hp hq t l b a) δ
    -- an inactive bidder
    rw [lift_sum hp hq μ (fun s => util k i (update s i (δ (s i)))), lift_sum]
    have z : ∀ t, emb hp hq t i = ⟨0, by omega⟩ := fun t => Fin.ext (emb_o hp hq t i h1 h2)
    set x := δ ⟨0, by omega⟩ with hx
    have hxV : (x : ℕ) ≤ V i := Nat.lt_succ_iff.1 x.2
    have hxr : (x : ℝ) ≤ V i := by exact_mod_cast hxV
    have b1 : ∀ t, util k i (update (emb hp hq t) i (δ (emb hp hq t i)))
        ≤ ((V i : ℝ) - (x : ℕ)) / k * (if price t < x then 1 else 0) := fun t => by
      rw [z t, ← hx]
      have c0 : 0 ≤ ((V i : ℝ) - (x : ℕ)) / k := div_nonneg (by linarith) hk'.le
      by_cases hw : (update (emb hp hq t) i x i : ℕ) = price (update (emb hp hq t) i x)
      · have hpr : price t < x := by
          rw [update_self] at hw
          have a1 := le_price (update (emb hp hq t) i x) p
          have a2 := le_price (update (emb hp hq t) i x) q
          rw [update_of_ne (Ne.symm h1), emb_p] at a1
          rw [update_of_ne (Ne.symm h2), emb_q hp hq hpq] at a2
          rw [price_two t h01]; omega
        rw [ite_eq_left hpr, mul_one]
        unfold util
        rw [ite_eq_left hw, update_self, ← sub_div]
        refine div_le_self c0 ?_
        have : 0 < tied (update (emb hp hq t) i x) := card_pos.2 ⟨i, by simpa using hw⟩
        exact_mod_cast this
      · unfold util; rw [ite_eq_right hw]
        exact mul_nonneg c0 (by split_ifs <;> norm_num)
    have b2 : ∑ t, μ t * util k i (emb hp hq t) = 0 := sum_eq_zero fun t _ => by
      rw [util_lift_zero k _ (emb_o hp hq t i h1 h2) (emb_p hp hq t), mul_zero]
    rw [b2, sub_zero]
    refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (b1 t) (hd.1 t)).trans ?_
    have b3 : ∑ t, μ t * (((V i : ℝ) - (x : ℕ)) / k * (if price t < x then 1 else 0))
        = ((V i : ℝ) - (x : ℕ)) / k * below μ x := by
      unfold below; rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    rw [b3]
    by_cases hv : V i = 0
    · have hx0 : (x : ℕ) = 0 := by omega
      rw [hx0, hv]; simp [hε]
    have low := hlow i h1 h2
    rw [show V p - 1 = W 0 from rfl, show V q - 1 = W 1 from rfl, show V q - 2 = W 1 - 1 by omega]
      at low
    have hW0 : 1 ≤ W 0 := by omega
    have hVW : V i + 1 < W 1 := by
      by_contra hc
      have : (W 1 - 1) * (W 0 + W 1) ≤ V i * (W 0 + W 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 : (W 1 - 1) * (W 0 + W 1) ≤ (W 1 - 1) * W 0 := by rw [mul_comm _ (W 0)]; omega
      rcases Nat.eq_zero_or_pos (W 1 - 1) with h4 | h4
      · rw [h4, mul_zero] at low
        have := Nat.mul_pos (Nat.pos_of_ne_zero hv) (by omega : 0 < W 0 + W 1); omega
      · have := Nat.le_of_mul_le_mul_left h3 h4; omega
    have bl := below_le hk hd hce h01 hW x (by omega)
    have lowr : (V i : ℝ) * ((W 0 : ℝ) + W 1) ≤ W 0 * ((W 1 : ℝ) - 1) := by
      have : ((W 1 - 1 : ℕ) : ℝ) = (W 1 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [← this]; exact_mod_cast low
    have r1 : (x : ℝ) + 2 ≤ W 1 := by exact_mod_cast (by omega : (x : ℕ) + 2 ≤ W 1)
    have r2 : (W 1 : ℝ) ≤ W 0 := by exact_mod_cast hW
    have r3 : (0 : ℝ) ≤ (x : ℕ) := Nat.cast_nonneg _
    have b0 : 0 ≤ below μ x :=
      sum_nonneg fun s _ => mul_nonneg (hd.1 s) (by split_ifs <;> norm_num)
    have q1 : ((V i : ℝ) - (x : ℕ)) * ((W 0 : ℝ) + W 1)
        ≤ ((W 0 : ℝ) - (x : ℕ)) * ((W 1 : ℝ) - (x : ℕ) - 1) := by nlinarith
    have q2 : (((V i : ℝ) - (x : ℕ)) * below μ x) * ((W 0 : ℝ) + W 1)
        ≤ (ε * k) * ((W 0 : ℝ) + W 1) := by
      have := mul_le_mul_of_nonneg_left q1 b0
      linarith
    have q3 := le_of_mul_le_mul_right q2 (by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ hk']; exact q3
  · -- the loss
    have hp' : (V p : ℝ) = W 0 + 1 := by exact_mod_cast hp
    have hq' : (V q : ℝ) = W 1 + 1 := by exact_mod_cast hq
    have rv : revenue k (lift hp hq μ) = revenue k μ + 1 / k := by
      unfold revenue
      rw [lift_sum hp hq μ (fun s => (price s : ℝ) / k)]
      have : ∀ t, μ t * ((price (emb hp hq t) : ℝ) / k) = μ t * ((price t : ℝ) / k) + μ t * (1 / k) :=
        fun t => by rw [pr t]; push_cast; ring
      simp only [this, sum_add_distrib, ← sum_mul, hd.2, one_mul]
    set w1 : ℝ := (W 0 : ℝ) / k with hw1
    set w2 : ℝ := (W 1 : ℝ) / k with hw2
    set h : ℝ := 1 / k with hh
    have h0 : 0 < h := by positivity
    have ep : (V p : ℝ) / k = w1 + h := by rw [hp']; ring
    have eq' : (V q : ℝ) / k = w2 + h := by rw [hq']; ring
    have w20 : 0 < w2 := by
      have : (0 : ℝ) < W 1 := by exact_mod_cast (by omega : 0 < W 1)
      positivity
    have w12 : w2 ≤ w1 := by
      have : (W 1 : ℝ) ≤ W 0 := by exact_mod_cast hW
      exact div_le_div_of_nonneg_right this hk'.le
    rw [ep, eq', rv]
    -- shift of the law
    have sh : law (w1 + h) (w2 + h) ε ≤ law w1 w2 ε + 2 * h := by
      have v1 : 0 ≤ w2 + h := by linarith
      have v2 : w2 + h ≤ w1 + h := by linarith
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (dens_int v1 v2 hε h0.le (by linarith : h ≤ w2 + h))
        (dens_int v1 v2 hε (by linarith : h ≤ w2 + h) le_rfl)
      have c1 := cell_le_one v1 v2 hε h0.le (by linarith : h ≤ w2 + h)
      have c2 := cell_le_one v1 v2 hε (by linarith : h ≤ w2 + h) le_rfl
      set I := ∫ x in h..(w2 + h), dens (w1 + h) (w2 + h) ε x with hI
      have hI0 : 0 ≤ I := cell_nonneg v1 v2 hε (by linarith) le_rfl
      let c := (w1 + w2) / (w1 + w2 + 2 * h)
      have hS : 0 < w1 + w2 + 2 * h := by linarith
      have cc : 0 ≤ c := div_nonneg (by linarith) hS.le
      have c1' : 1 - c = 2 * h / (w1 + w2 + 2 * h) := by simp only [c]; field_simp; ring
      have cl : c ≤ 1 := by
        have : 0 ≤ 2 * h / (w1 + w2 + 2 * h) := by positivity
        linarith
      have t1 : c * I ≤ law w1 w2 ε := by
        have e : I = ∫ x in (0 : ℝ)..w2, dens (w1 + h) (w2 + h) ε (x + h) := by
          rw [intervalIntegral.integral_comp_add_right (fun x => dens (w1 + h) (w2 + h) ε x),
            zero_add]
        have e' : law w1 w2 ε = ∫ x in (0 : ℝ)..w2, dens w1 w2 ε x := rfl
        have ii : IntervalIntegrable (fun x => dens (w1 + h) (w2 + h) ε (x + h))
            MeasureTheory.volume 0 w2 := by
          have := (dens_int v1 v2 hε (by linarith : h ≤ w2 + h) le_rfl).comp_add_right h
          simpa using this
        rw [e, e', ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on w20.le (ii.const_mul c)
          (dens_int w20.le w12 hε w20.le le_rfl) fun x _ => ?_
        refine le_min ?_ ?_
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) cc).trans (by linarith)
        · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) cc).trans (le_of_eq ?_)
          rw [show w1 + h - (x + h) = w1 - x by ring, show w2 + h - (x + h) = w2 - x by ring,
            show w1 + h + (w2 + h) = w1 + w2 + 2 * h by ring, ← mul_div_assoc]
          congr 1
          simp only [c]; field_simp
      have t2 : (1 - c) * I ≤ h := by
        have : I ≤ w2 := by linarith
        rw [c1', div_mul_eq_mul_div, div_le_iff₀ hS]
        nlinarith
      have e : law (w1 + h) (w2 + h) ε = ∫ x in (0 : ℝ)..(w2 + h), dens (w1 + h) (w2 + h) ε x := rfl
      rw [e, ← hs]; linarith
    have e3 : (3 : ℝ) / k = 3 * h := by rw [hh]; ring
    have e5 : (5 : ℝ) / k = 5 * h := by rw [hh]; ring
    rw [e3] at hl; rw [e5]
    have hl' : law w1 w2 ε - 3 * h ≤ w2 - revenue k μ := hl
    linarith
end Many
end FirstPrice
#print axioms FirstPrice.below_le
#print axioms FirstPrice.upper_bound
#print axioms FirstPrice.lower_bound
#print axioms FirstPrice.exact_law
#print axioms FirstPrice.law_closed
#print axioms FirstPrice.law_equal
#print axioms FirstPrice.law_rate
#print axioms FirstPrice.lower_bound_many
