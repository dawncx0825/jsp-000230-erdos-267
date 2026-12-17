import JSP230.Digits

/-! Sum the array by rows for Binet's formula and by columns for the recurrence. -/
noncomputable section
namespace JSP230
open Real goldenRatio Filter Finset
variable {n : ℕ → ℕ}

lemma rho_pos : 0 < φ⁻¹ := inv_pos.mpr goldenRatio_pos
lemma rho_lt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
lemma rho_norm : ‖φ⁻¹‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos rho_pos]; exact rho_lt

def entry (m u : ℕ) : ℝ := digit m u * (φ⁻¹)^u

lemma row {m : ℕ} (hm : 0 < m) :
    HasSum (entry m) ((√5)⁻¹ * (Nat.fib m : ℝ)⁻¹) := by
  let g (j : ℕ) := m + 2*m*j
  have inj : Function.Injective g := fun i j e =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*m) (Nat.add_left_cancel e)
  apply (inj.hasSum_iff (fun u hu => show entry m u = 0 from by
    have hz : digit m u = 0 := by
      by_contra ne
      exact hu ⟨_,(support ne).symm⟩
    simp [entry,hz])).mp
  have bound : ‖(ψ * φ⁻¹)^m‖ < 1 := by
    rw [norm_pow,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_neg goldenConj_neg,
      abs_of_pos rho_pos,← inv_goldenRatio]
    exact pow_lt_one₀ (by have := rho_pos; positivity)
      (mul_lt_one_of_nonneg_of_lt_one_left rho_pos.le rho_lt rho_lt.le) hm.ne'
  convert! (hasSum_geometric_of_norm_lt_one bound).mul_left ((φ⁻¹)^m) using 1
  · funext j
    rw [Function.comp_apply, show g j = m + 2*m*j from rfl, entry,digit_hit hm,Int.cast_pow,Int.cast_neg,Int.cast_one,
      pow_add,show 2*m*j = 2*(m*j) by ring,← pow_mul (ψ * φ⁻¹),mul_pow]
    rw [show ψ = -1*φ⁻¹ by rw [inv_goldenRatio]; ring,mul_pow, pow_mul]
    ring
  · have h := goldenRatio_ne_zero
    rw [Real.coe_fib_eq, inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by positivity : √5 ≠ 0),
      one_mul, mul_pow, inv_pow, ← mul_inv]
    congr 1
    field_simp

lemma small_digit (m u : ℕ) : |(digit m u : ℝ)| ≤ 1 := by
  unfold digit
  split <;> simp [abs_pow]

lemma moments : Summable fun i : ℕ => (i:ℝ)*(φ⁻¹)^i := by
  simpa using summable_pow_mul_geometric_of_norm_lt_one 1 rho_norm

lemma outside (H : Sparse n) (u i : ℕ) (hi : i ∉ active n u) : entry (n i) u = 0 := by
  have h : digit (n i) u = 0 := by
    by_contra ne
    exact hi ((H.mem _ _).mpr (by have := support ne; omega))
  simp [entry,h]

lemma array (H : Sparse n) : Summable (fun p : ℕ × ℕ => entry (n p.2) p.1) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro u
    exact summable_of_ne_finset_zero (s := active n u) fun i hi => by
      simp [outside H u i hi]
  · refine moments.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
    intro u
    rw [tsum_eq_sum (s := active n u) (fun i hi => by simp [outside H u i hi])]
    calc
      _ ≤ ∑ _i ∈ active n u, (φ⁻¹)^u := by
        apply sum_le_sum
        intro i _
        rw [entry,norm_mul, Real.norm_eq_abs,Real.norm_eq_abs, abs_of_pos (pow_pos rho_pos _)]
        exact mul_le_of_le_one_left (pow_pos rho_pos _).le (small_digit _ _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (card_filter_le (range u) (fun i => n i ≤ u)).trans (card_range u).le)
          (pow_pos rho_pos _).le

lemma convergence (H : Sparse n) : Summable fun i => (Nat.fib (n i) : ℝ)⁻¹ := by
  apply (summable_mul_left_iff (by positivity : (√5)⁻¹ ≠ 0)).mp
  exact (array H).prod_symm.prod.congr fun i => (row (H.pos i)).tsum_eq

def tail (n : ℕ → ℕ) (x : ℕ) := ∑' j, (column n (x+j) : ℝ)*(φ⁻¹)^j

lemma start (H : Sparse n) : tail n 0 = (√5)⁻¹ * ∑' i, (Nat.fib (n i) : ℝ)⁻¹ := by
  rw [← tsum_mul_left]
  have swap := Summable.tsum_comm (f := fun u i => entry (n i) u) (array H)
  unfold tail
  refine Eq.trans ?_ (swap.symm.trans (tsum_congr fun i => (row (H.pos i)).tsum_eq))
  apply tsum_congr
  intro u
  rw [tsum_eq_sum (outside H u)]
  simp [column,entry,sum_mul]
end JSP230
