import JSP230.Series

/-! Estimates for the real embedding, with constants uniform in the center. -/
noncomputable section
namespace JSP230
open Real goldenRatio Filter Finset
variable {n : ℕ → ℕ}

lemma Sparse.more (H : Sparse n) (x j : ℕ) :
    (active n (x+j)).card ≤ (active n x).card + j := by
  have sub : active n x ⊆ active n (x+j) := fun i hi =>
    (H.mem _ i).mpr (((H.mem _ i).mp hi).trans (Nat.le_add_right x j))
  have h : (active n (x+j) \ active n x).card ≤ (Ioc x (x+j)).card := by
    apply card_le_card_of_injOn n _ H.mono.injective.injOn
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_Ioc.mpr ⟨lt_of_not_ge (mt (H.mem x i).mpr b),(H.mem _ _).mp a⟩
  rw [Nat.card_Ioc] at h
  have := card_sdiff_add_card_eq_card sub
  omega

lemma col_bound (n : ℕ → ℕ) (u : ℕ) : |(column n u : ℝ)| ≤ (active n u).card := by
  rw [column,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := active n u) (fun i _ => small_digit (n i) u))

def major (n : ℕ → ℕ) (x j : ℕ) : ℝ :=
  (active n x).card * (φ⁻¹)^j + j * (φ⁻¹)^j

lemma major_sum (n : ℕ → ℕ) (x : ℕ) : Summable (major n x) :=
  ((hasSum_geometric_of_norm_lt_one rho_norm).summable.mul_left
    ((active n x).card:ℝ)).add moments

lemma dominated (H : Sparse n) (x j : ℕ) :
    ‖(column n (x+j) : ℝ)*(φ⁻¹)^j‖ ≤ major n x j := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos rho_pos _),major,← add_mul]
  exact mul_le_mul_of_nonneg_right ((col_bound n _).trans
    (by exact_mod_cast H.more x j)) (pow_pos rho_pos _).le

lemma tail_bound (H : Sparse n) (x : ℕ) :
    |tail n x| ≤ (active n x).card * (1-φ⁻¹)⁻¹ + φ⁻¹/(1-φ⁻¹)^2 := by
  rw [← Real.norm_eq_abs,tail]
  have hs := (major_sum n x).of_norm_bounded (dominated H x)
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum (dominated H x) (major_sum n x)).trans_eq ?_)
  have hg := hasSum_geometric_of_norm_lt_one rho_norm
  unfold major
  rw [((hg.summable.mul_left _).tsum_add moments),tsum_mul_left,hg.tsum_eq,
    tsum_coe_mul_geometric_of_norm_lt_one rho_norm]

lemma advance (H : Sparse n) (x : ℕ) :
    tail n x = column n x + φ⁻¹ * tail n (x+1) := by
  have hs := (major_sum n x).of_norm_bounded (dominated H x)
  unfold tail
  rw [hs.tsum_eq_zero_add,Nat.add_zero,pow_zero,mul_one,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  rw [show x+(j+1) = x+1+j by omega,pow_succ]
  ring

lemma shift (H : Sparse n) (x y k : ℕ)
    (eq : ∀ j < k, column n (x+j) = column n (y+j)) :
    tail n x - tail n y = (φ⁻¹)^k * (tail n (x+k) - tail n (y+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (fun j hj => eq j (by omega)),advance H (x+k),advance H (y+k),eq k (by omega),
      pow_succ,← Nat.add_assoc,← Nat.add_assoc y]
    ring
end JSP230
