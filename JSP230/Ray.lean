import JSP230.Lattice

/-! An even root gives a telescoping series with a fixed irrational part. -/
noncomputable section
namespace JSP230
open Real goldenRatio Filter Finset Topology

def credit (m : ℕ) : ℝ := √5/(φ^m-1)

lemma even_root {m : ℕ} (he : Even m) : ψ^m = (φ^m)⁻¹ := by
  rw [← inv_pow,inv_goldenRatio,he.neg_pow]

lemma telescope {m : ℕ} (hm : 0 < m) (he : Even m) :
    (Nat.fib m : ℝ)⁻¹ = credit m - credit (m*2) := by
  rw [Real.coe_fib_eq,even_root he,credit,credit,pow_mul,inv_div]
  generalize hx : φ^m = x
  have ht : 1 < x := hx ▸ one_lt_pow₀ one_lt_goldenRatio hm.ne'
  have hp : 0 < x := by linarith
  have hp' : 0 < x-1 := by linarith
  have hp'' : 0 < x^2-1 := by nlinarith
  have hp3 : 0 < x-x⁻¹ := by linarith [inv_lt_one_of_one_lt₀ ht]
  field_simp
  ring

lemma trace_credit {m : ℕ} (hm : 0 < m) (he : Even m) :
    ∃ r : ℚ, credit m = (r:ℝ) - √5/2 := by
  refine ⟨(2*(Nat.fib (m+1):ℚ)-Nat.fib m+2)/(2*Nat.fib m),?_⟩
  push_cast
  have tr : 2*(Nat.fib (m+1):ℝ)-Nat.fib m = φ^m + ψ^m := by
    linear_combination fib_succ_sub_goldenRatio_mul_fib m +
      fib_succ_sub_goldenConj_mul_fib m + (Nat.fib m:ℝ)*goldenRatio_add_goldenConj
  have hf : 0 < (Nat.fib m : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hm
  rw [tr,eq_sub_iff_add_eq,eq_div_iff (by positivity),Real.coe_fib_eq,
    even_root he,credit]
  have h : 0 < φ^m-1 := sub_pos.mpr (one_lt_pow₀ one_lt_goldenRatio hm.ne')
  have hp := goldenRatio_pos
  field_simp
  ring

lemma ray_sum {m : ℕ} (hm : 0 < m) (he : Even m) : ∃ r : ℚ,
    HasSum (fun i : ℕ => (Nat.fib (m*2^i):ℝ)⁻¹) ((r:ℝ)-√5/2) := by
  obtain ⟨r,hr⟩ := trace_credit hm he
  refine ⟨r,?_⟩
  rw [← hr, hasSum_iff_tendsto_nat_of_nonneg (by intros; positivity)]
  let f (i : ℕ) := m*2^i
  have grow : StrictMono f := by
    intro i j h
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) h) hm
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt_goldenRatio).comp grow.tendsto_atTop
  have large : Tendsto (fun i => φ^(f i)-1) atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [lim.eventually (eventually_ge_atTop (y+1))] with i hi
    change y+1 ≤ φ^(f i) at hi
    linarith
  have zero : Tendsto (fun i => credit (f i)) atTop (𝓝 0) := large.const_div_atTop _
  have t := zero.const_sub (credit m)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards with j
  rw [show credit m = credit (f 0) by simp [f],← sum_range_sub' (fun i => credit (f i)) j]
  apply sum_congr rfl
  intro i _
  simp only [f,pow_succ,← mul_assoc]
  exact (telescope (by positivity) (he.mul_right _)).symm
end JSP230
