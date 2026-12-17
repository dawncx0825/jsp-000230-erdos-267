import JSP230.Descent

/-!
# Sparse reciprocal Fibonacci sums (Erdős 267)

For attribution and the history of the problem see the accompanying paper.
-/
namespace JSP230
open Filter Real

/-- A sparse sum cannot have a nonnegative radical coefficient. -/
theorem negative_radical {n : ℕ → ℕ} (H : Sparse n) {r s : ℚ}
    (eq : value n = r + s * √5) : s < 0 := by
  by_contra! hs
  obtain ⟨L,hL,_,common⟩ := common_odd_multiple H (rigidity H eq)
  exact descend L 0 H hs eq (Eventually.of_forall fun i =>
    ⟨Nat.zero_le _,Nat.le_of_dvd hL (common i)⟩)

theorem irrational {n : ℕ → ℕ} (H : Sparse n) :
    Irrational (∑' i, (Nat.fib (n i) : ℝ)⁻¹) := by
  rintro ⟨r,hr⟩
  have h : value n = (r:ℝ) + ((0:ℚ):ℝ)*√5 := by
    simpa only [value,Rat.cast_zero,zero_mul,add_zero] using hr.symm
  exact (lt_irrefl _) (negative_radical H h)

/-- The real multiplicative gap is equivalent to the rational quotient convention,
including when the sequence is allowed to take value zero. -/
theorem gap_iff (n : ℕ → ℕ) :
    ((∀ k, 0 < n k) ∧ ∃ c : ℝ, 1 < c ∧ ∀ k, c * (n k : ℝ) ≤ n (k+1)) ↔
    (∃ c : ℚ, 1 < c ∧ ∀ k, c ≤ (n (k+1) : ℚ) / n k) := by
  constructor
  · rintro ⟨pos,c,hc,step⟩
    obtain ⟨d,hd,h⟩ := exists_rat_btwn hc
    refine ⟨d,by exact_mod_cast hd,fun k => ?_⟩
    apply (le_div_iff₀ (by exact_mod_cast pos k : (0:ℚ) < n k)).mpr
    have hle := (mul_le_mul_of_nonneg_right h.le
      (by positivity : (0:ℝ) ≤ n k)).trans (step k)
    exact_mod_cast hle
  · rintro ⟨c,hc,div⟩
    have pos (k) : 0 < n k := by
      by_contra! hz
      have hn := div k
      rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero,div_zero] at hn
      linarith
    refine ⟨pos,c,by exact_mod_cast hc,fun k => ?_⟩
    exact_mod_cast (le_div_iff₀ (by exact_mod_cast pos k : (0:ℚ) < n k)).mp (div k)

/-- Real-ratio form, with the first selected index at k = 0. -/
theorem real_gap (n : ℕ → ℕ) (pos : ∀ k, 0 < n k) (mono : StrictMono n)
    (c : ℝ) (hc : 1 < c) (step : ∀ k, c * (n k : ℝ) ≤ n (k+1)) :
    Irrational (∑' k, (Nat.fib (n k) : ℝ)⁻¹) := by
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt 2 hc
  exact irrational ⟨pos,mono,c,hc,step,q,hq.le⟩

/-- Rational-ratio form of the main question in Formal Conjectures, Erdős 267. -/
theorem erdos_267 (n : ℕ → ℕ) (c : ℚ) (hc : 1 < c) (mono : StrictMono n)
    (ratio : ∀ k, c ≤ (n (k+1) : ℚ) / n k) :
    Irrational (∑' k, 1 / (Nat.fib (n k) : ℝ)) := by
  obtain ⟨pos,d,hd,step⟩ := (gap_iff n).mpr ⟨c,hc,ratio⟩
  simpa only [one_div] using real_gap n pos mono d hd step
end JSP230
