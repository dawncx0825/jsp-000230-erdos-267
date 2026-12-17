import JSP230.Dyadic
import JSP230.Library.Deletion

/-!
# Erdős 267 (JSP-000230)
The sole external mathematical inputs beyond Mathlib are specified in prepare.py.
The two-parameter isolation argument and least-odd-part propagation are in JSP230/.
-/
namespace JSP230

open Research Real

/-- No infinite remainder can persist after a maximal number of deletions. -/
theorem irrational {n : ℕ → ℕ} (H : Sparse n) :
    Irrational (∑' i, (Nat.fib (n i) : ℝ)⁻¹) := by
  rintro ⟨r,hr⟩
  have init := rational_inv_sqrtFive_mem_goldenPair r
  rw [hr] at init
  have long (j : ℕ) : ∃ cfg : DyadicDeletionConfig n,
      cfg.CoversOriginal ∧ cfg.tails.length = j := by
    induction j with
    | zero => exact ⟨initialDyadicDeletionConfig n _ init,
        initialDyadicDeletionConfig_coversOriginal n _ init,rfl⟩
    | succ j ih =>
      obtain ⟨cfg,cover,len⟩ := ih
      let F : Sparse cfg.sequence := ⟨cfg.sequence_pos H.pos, cfg.sequence_strictMono H.mono,
        H.c, H.gap, cfg.sequence_ratioGap H.mono H.c H.step, H.q, H.double⟩
      obtain ⟨b,hb,pair⟩ := cfg.total_pair
      obtain ⟨m,hm,k,hk,values⟩ := extract F (rigidity F b hb cfg.conjugate pair)
      by_cases h : {i : ℕ | i ∉ Set.range k}.Finite
      · exact ((irrational_of_covered_config_finite_remainder n H.pos H.mono
          cfg cover m hm k hk values h).ne_rat r hr.symm).elim
      · obtain ⟨next,step,cov⟩ := cfg.extend_by_complete_tail cover H.pos H.mono
          m hm k hk values h
        exact ⟨next,cov,by omega⟩
  obtain ⟨cfg,_,len⟩ := long (H.q+1)
  have := cfg.tails_length_le H.mono H.c H.gap H.step H.q H.double
  omega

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
  obtain ⟨q,_,hq⟩ := exists_ratio_doubling_block c hc
  exact irrational ⟨pos,mono,c,hc,step,q,hq⟩

/-- Rational-ratio form of the main question in Formal Conjectures, Erdős 267. -/
theorem erdos_267 (n : ℕ → ℕ) (c : ℚ) (hc : 1 < c) (mono : StrictMono n)
    (ratio : ∀ k, c ≤ (n (k+1) : ℚ) / n k) :
    Irrational (∑' k, 1 / (Nat.fib (n k) : ℝ)) := by
  obtain ⟨pos,d,hd,step⟩ := (gap_iff n).mpr ⟨c,hc,ratio⟩
  simpa only [one_div] using real_gap n pos mono d hd step
end JSP230
