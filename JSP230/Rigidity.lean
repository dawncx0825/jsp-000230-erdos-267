import JSP230.Library.Windows

/-! A local consequence of the fixed quadratic norm estimate. -/
namespace JSP230
open Research Filter Real goldenRatio

structure Sparse (n : ℕ → ℕ) where
  pos : ∀ k, 0 < n k
  mono : StrictMono n
  c : ℝ
  gap : 1 < c
  step : ∀ k, c * (n k : ℝ) ≤ n (k+1)
  q : ℕ
  double : 2 ≤ c^q

variable {n : ℕ → ℕ}

lemma Sparse.count (H : Sparse n) {x a : ℕ} (hx : x < 2^a) :
    selectedIndexCount n x ≤ H.q * a := by
  apply selectedIndexCount_le_of_lt_geometric n H.pos H.mono H.c
    (zero_le_one.trans H.gap.le) H.step
  calc
    (x : ℝ) < 2^a := by exact_mod_cast hx
    _ ≤ (H.c^H.q)^a := by gcongr; exact H.double
    _ ≤ H.c^(H.q*a) * (n 0 : ℝ) := by
      rw [pow_mul]
      have hc := H.gap
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast H.pos 0)

def Rigid (n : ℕ → ℕ) (w : ℕ) : Prop :=
  ∀ x y : ℕ, w ≤ x → w ≤ y → x+w+1 < 2^(w^5) → y+w+1 < 2^(w^5) →
  (∀ j ≤ 2*w, j ≠ w → selectedFibLambertCoeff n (x-w+j) =
      selectedFibLambertCoeff n (y-w+j)) →
    selectedFibLambertCoeff n x = selectedFibLambertCoeff n y

theorem rigidity (H : Sparse n) (b : ℕ) (hb : 0 < b) (U : ℝ)
    (pair : InScaledGoldenPair b ((√5)⁻¹ * (∑' k, (Nat.fib (n k) : ℝ)⁻¹)) U) :
    ∀ᶠ w in atTop, Rigid n w := by
  let C := (1 - φ⁻¹)⁻¹ + φ⁻¹ / (1 - φ⁻¹)^2 + |U|
  have hp : 0 < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have h1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hd : 0 < 1 - φ⁻¹ := sub_pos.mpr h1
  have hC : 0 ≤ C := by unfold C; positivity
  have decay (k : ℕ) := tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (show |φ⁻¹| < 1 by rwa [abs_of_pos hp])
  have post := ((decay 6).mul_const (φ⁻¹ * (2*C))).eventually
    (gt_mem_nhds (by simp : 0 * (φ⁻¹ * (2*C)) < 1))
  have pre := ((decay 12).mul_const ((2*C)^2)).eventually
    (gt_mem_nhds (by rw [zero_mul]; positivity : 0 * ((2*C)^2) < ((b:ℝ)⁻¹)^2))
  filter_upwards [post, pre, eventually_ge_atTop H.q, eventually_ge_atTop 1]
    with w hpost hpre hq hw
  intro x y hx hy bx by' eq
  let D := (w:ℝ)^6 * C
  have dn : 0 ≤ D := by unfold D; positivity
  have caps (l : ℕ) (hl : l < 2^(w^5)) :
      (0 ≤ indexCountTailBound n l ∧ indexCountTailBound n l ≤ D) ∧
      (0 ≤ indexCountConjugateBound n U l ∧ indexCountConjugateBound n U l ≤ D) := by
    have hn : (selectedIndexCount n l : ℝ) ≤ (w:ℝ)^6 := by
      exact_mod_cast (H.count hl).trans (show H.q * w^5 ≤ w^6 by
        rw [show w^6 = w*w^5 by ring]; gcongr)
    have hw' : (1:ℝ) ≤ (w:ℝ)^6 := one_le_pow₀ (by exact_mod_cast hw)
    have aa := mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hd.le)
    have bb := le_mul_of_one_le_left (by positivity : 0 ≤ φ⁻¹ / (1 - φ⁻¹)^2) hw'
    have cc := le_mul_of_one_le_left (abs_nonneg U) hw'
    unfold D C indexCountTailBound indexCountConjugateBound
    constructor <;> constructor
    · positivity
    · linarith [mul_nonneg (by positivity : 0 ≤ (w:ℝ)^6) (abs_nonneg U)]
    · positivity
    · linarith [show 0 ≤ φ⁻¹ / (1 - φ⁻¹)^2 by positivity]
  by_contra ne
  apply selected_sandwiched_mismatch_pair_obstruction n H.pos H.mono b hb _ U
    (hasSum_selectedFibLambertCoeff n H.pos H.mono) pair (x-w) (y-w) w w
  · exact fun t ht => eq t (by omega) (by omega)
  · simpa [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy] using ne
  · intro t ht
    simpa only [add_assoc] using eq (w+1+t) (by omega) (by omega)
  · have a := (caps (x-w+w+1+w) (by omega)).1
    have d := (caps (y-w+w+1+w) (by omega)).1
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show indexCountTailBound n (x-w+w+1+w) + indexCountTailBound n (y-w+w+1+w)
        ≤ 2*D by linarith) (pow_nonneg hp.le (w+1))) ?_
    dsimp [D]
    rw [pow_succ]
    convert! hpost using 1
    ring
  · have a := (caps (x-w+w) (by omega)).1
    have d := (caps (y-w+w) (by omega)).1
    have e := (caps (x-w) (by omega)).2
    have f := (caps (y-w) (by omega)).2
    refine lt_of_le_of_lt (b := (φ⁻¹)^w * (2*D) * (2*D)) ?_ ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp.le w))
        (by linarith) (add_nonneg e.1 f.1) (by positivity)
    · dsimp [D]
      convert! hpre using 1
      ring
end JSP230
