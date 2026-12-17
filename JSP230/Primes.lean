import JSP230.Sieve
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

namespace JSP230
open Filter Finset Real

/-- A deliberately loose bound suffices. The same pool supplies both parameters. -/
theorem many_primes : ∀ᶠ w : ℕ in atTop,
    2 * (w^6 * (2*w+1)) + 2 < Nat.primeCounting (2^w) := by
  have growth (k : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  have small : ∀ᶠ w : ℕ in atTop,
      4 * ((w:ℝ)^8 / 2^w) + 2 * ((w:ℝ)^7 / 2^w) + 4 * ((w:ℝ)^1 / 2^w) < 1 := by
    have h := (((growth 8).const_mul 4).add ((growth 7).const_mul 2)).add
      ((growth 1).const_mul 4)
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [small, eventually_ge_atTop 1] with w h hw
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have h2 : 1 < (2:ℝ)^w := one_lt_pow₀ (by norm_num) (by omega)
  have hlog' : log ((2:ℝ)^w + 1) ≤ ((w:ℝ) + 1) * log 2 := by
    calc
      _ ≤ log ((2:ℝ)^(w+1)) := log_le_log (by positivity) (by rw [pow_succ]; linarith)
      _ = _ := by rw [log_pow]; push_cast; rfl
  have hsmall : 4*(w:ℝ)^8 + 2*(w:ℝ)^7 + 4*(w:ℝ) < 2^w := by
    rw [← div_lt_one (by positivity : (0:ℝ) < 2^w)]
    convert! h using 1
    ring
  have hc := Chebyshev.pi_ge (2^w)
  push_cast at hc
  suffices (2:ℝ) * ((w:ℝ)^6 * (2*w+1)) + 2 < (Nat.primeCounting (2^w) : ℝ) by
    exact_mod_cast this
  refine lt_of_lt_of_le ?_ hc
  rw [lt_div_iff₀ (log_pos h2), log_pow]
  have hb := mul_lt_mul_of_pos_right hsmall hlog
  have hd := mul_le_mul_of_nonneg_right hw' hlog.le
  linarith

def pool (w p : ℕ) := ((Nat.primesLE (2^w)).erase 2).erase p

lemma pool_spec {w p s : ℕ} (h : s ∈ pool w p) :
    s.Prime ∧ s ≤ 2^w ∧ s ≠ 2 ∧ s ≠ p := by
  simp only [pool, mem_erase, Nat.mem_primesLE] at h
  exact ⟨h.2.2.2,h.2.2.1,h.2.1,h.1⟩

lemma pool_card {w p : ℕ} (h : 2 * (w^6 * (2*w+1)) + 2 < Nat.primeCounting (2^w)) :
    2 * (w^6 * (2*w+1)) < (pool w p).card := by
  rw [← Nat.primesLE_card_eq_primeCounting] at h
  unfold pool
  rw [Finset.card_erase_eq_ite, Finset.card_erase_eq_ite]
  split_ifs <;> omega

/-- The least common multiple of the periods at lower p-orders preserves
every such component, without acquiring the new prime power. -/
theorem period_shift (D : Finset ℕ) (p e B : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (he : 0 < e) (hd : ∀ m ∈ D, 0 < m ∧ m ≤ B) :
    ∃ X : ℕ, 0 < X ∧ X ≤ (4*B)^D.card ∧ X.factorization p < e ∧
      ∀ m ∈ D, m.factorization p < e → 4*m ∣ X := by
  let F := D.filter fun m => m.factorization p < e
  have hF : ∀ m ∈ F, 4*m ≠ 0 := fun m h =>
    mul_ne_zero (by decide) (hd m (mem_filter.mp h).1).1.ne'
  refine ⟨F.lcm (fun m => 4*m), Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr hF), ?_, ?_,
    fun m hm hv => dvd_lcm (mem_filter.mpr ⟨hm,hv⟩)⟩
  · calc
      _ ≤ ∏ m ∈ F, 4*m := Nat.le_of_dvd (prod_pos fun i hi => Nat.pos_of_ne_zero (hF i hi))
          (lcm_dvd_prod _ _)
      _ ≤ ∏ _m ∈ F, 4*B := prod_le_prod' fun i hi =>
          Nat.mul_le_mul_left _ (hd i (mem_filter.mp hi).1).2
      _ = (4*B)^F.card := prod_const _
      _ ≤ _ := by
        by_cases hB : B = 0
        · have : D = ∅ := eq_empty_iff_forall_notMem.mpr fun m hm => by
            have := hd m hm
            omega
          simp [F, this]
        exact Nat.pow_le_pow_right (by omega) (card_filter_le _ _)
  · rw [Finset.factorization_lcm hF]
    refine lt_of_le_of_lt ?_ (Nat.sub_lt he (by decide : 0 < 1))
    apply Finset.sup_le
    intro m hm
    obtain ⟨hm, hv⟩ := mem_filter.mp hm
    have hn4 : ¬p ∣ 4 := by
      intro h
      have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)
      exact hne ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
    rw [Nat.factorization_mul (by decide) (hd m hm).1.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn4]
    omega

lemma center_clear {p e m n X s t : ℕ} (hp : p.Prime) (ps : s.Prime)
    (hne : s ≠ p) (hm : 0 < m) (hn : 0 < n) (hx : 0 < X)
    (hm' : e ≤ m.factorization p) (hn' : e ≤ n.factorization p)
    (hx' : X.factorization p < e) : ¬ Hits m n X 0 s t := by
  intro h
  have h' : m ∣ n*t + X*s := by
    unfold Hits at h
    rw [add_zero] at h
    exact_mod_cast h
  have hh := (hp.pow_dvd_iff_le_factorization hm.ne').mpr hm'
  have ha := (hp.pow_dvd_iff_le_factorization hn.ne').mpr hn'
  have hb : p^e ∣ X*s := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ha t)).mpr (hh.trans h')
  have he := (hp.pow_dvd_iff_le_factorization (mul_pos hx ps.pos).ne').mp hb
  have hps : ¬p ∣ s := fun hd => hne (((Nat.dvd_prime ps).mp hd).resolve_left hp.ne_one).symm
  rw [Nat.factorization_mul hx.ne' ps.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hps] at he
  omega
end JSP230
