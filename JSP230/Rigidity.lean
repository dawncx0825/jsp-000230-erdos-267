import JSP230.Lattice

namespace JSP230
open Filter Real goldenRatio
variable {n : ℕ → ℕ}

def Rigid (n : ℕ → ℕ) (w : ℕ) : Prop :=
  ∀ x y : ℕ, w ≤ x → w ≤ y → x+w+1 < 2^(w^5) → y+w+1 < 2^(w^5) →
  (∀ j ≤ 2*w, j ≠ w → column n (x-w+j) = column n (y-w+j)) →
    column n x = column n y

lemma compare_windows (H : Sparse n) {w d : ℕ} (hd : 0 < d) {D : ℝ} (hD : 0 ≤ D)
    (cap : ∀ i < 2^(w^5), |tail n i| ≤ D ∧ point n d D i)
    (left : d*((φ⁻¹)^w*(2*D))*(2*D) < 1)
    (right : (φ⁻¹)^(w+1)*(2*D) < 1) : Rigid n w := by
  intro x y hx hy bx by' eq
  have e := shift H (x-w) (y-w) w (fun j hj => eq j (by omega) (by omega))
  rw [Nat.sub_add_cancel hx,Nat.sub_add_cancel hy] at e
  have bound (i j : ℕ) (hi : i < 2^(w^5)) (hj : j < 2^(w^5)) :
      |tail n i - tail n j| ≤ 2*D :=
    (abs_sub _ _).trans (by linarith [(cap i hi).1,(cap j hj).1])
  have same : tail n (x-w) = tail n (y-w) := by
    by_contra ne
    have h := separated hd (cap (x-w) (by omega)).2 (cap (y-w) (by omega)).2 ne
    rw [e,abs_mul,abs_of_pos (pow_pos rho_pos _)] at h
    apply left.not_ge
    refine h.trans ?_
    have := rho_pos
    gcongr
    exact bound _ _ (by omega) (by omega)
  rw [same,sub_self,eq_comm,mul_eq_zero] at e
  have mid := sub_eq_zero.mp (e.resolve_left (pow_pos rho_pos w).ne')
  have post := shift H (x+1) (y+1) w (by
    intro j hj
    convert! eq (w+1+j) (by omega) (by omega) using 2 <;> omega)
  rw [advance H x,advance H y] at mid
  have he : ((column n x - column n y:ℤ):ℝ) =
      (φ⁻¹)^(w+1)*(tail n (y+1+w)-tail n (x+1+w)) := by
    rw [Int.cast_sub,pow_succ]
    linear_combination mid - φ⁻¹ * post
  by_contra ne
  have h : (1:ℝ) ≤ |((column n x - column n y:ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
  rw [he,abs_mul,abs_of_pos (pow_pos rho_pos _)] at h
  exact right.not_ge (h.trans (mul_le_mul_of_nonneg_left
    (bound _ _ (by omega) (by omega)) (pow_pos rho_pos _).le))

theorem rigidity (H : Sparse n) {r s : ℚ} (eq : value n = r + s * √5) :
    ∀ᶠ w in atTop, Rigid n w := by
  obtain ⟨d,hd,a,b,init⟩ := integral_start H eq
  let U := |(a:ℝ)+b*ψ|
  let C := (1+d:ℝ)*(1-φ⁻¹)⁻¹ + φ⁻¹/(1-φ⁻¹)^2 + U
  have hp := rho_pos
  have hh := rho_lt
  have hδ : 0 < 1-φ⁻¹ := by linarith
  have hu : 0 ≤ U := abs_nonneg _
  have hc : 0 ≤ C := by unfold C; positivity
  have decay (k : ℕ) := tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (show |φ⁻¹| < 1 by rwa [abs_of_pos hp])
  have post := ((decay 6).mul_const (φ⁻¹ * (2*C))).eventually
    (gt_mem_nhds (by simp : 0 * (φ⁻¹ * (2*C)) < 1))
  have pre := ((decay 12).mul_const ((d:ℝ)*(2*C)^2)).eventually
    (gt_mem_nhds (by simp : 0 * ((d:ℝ)*(2*C)^2) < 1))
  filter_upwards [post,pre,eventually_ge_atTop H.q,eventually_ge_atTop 1]
    with w hpost hpre hq hw
  let B := (w:ℝ)^6
  have hb : 1 ≤ B := one_le_pow₀ (by exact_mod_cast hw)
  have hz : 0 ≤ B := zero_le_one.trans hb
  let D := B*C
  have hD : 0 ≤ D := mul_nonneg hz hc
  refine compare_windows H hd hD ?_ ?_ ?_
  · have count (j : ℕ) (hj : j < 2^(w^5)) : ((active n j).card:ℝ) ≤ B := by
      unfold B
      exact_mod_cast (H.count hj).trans (show H.q*w^5 ≤ w^6 by
        rw [show w^6 = w*w^5 by ring]; gcongr)
    have majorize : B*(1+d:ℝ)*(1-φ⁻¹)⁻¹ + φ⁻¹/(1-φ⁻¹)^2 + U ≤ D := by
      unfold D C
      linarith [le_mul_of_one_le_left hu hb,le_mul_of_one_le_left
        (show 0 ≤ φ⁻¹/(1-φ⁻¹)^2 by positivity) hb]
    have hd1 : B*(1+d:ℝ)*(1-φ⁻¹)⁻¹ ≤ D := by
      linarith [show 0 ≤ φ⁻¹/(1-φ⁻¹)^2 by positivity]
    have scaled := (div_le_iff₀ hδ).mp (by rwa [div_eq_mul_inv] :
      B*(1+d:ℝ)/(1-φ⁻¹) ≤ D)
    intro i hi
    constructor
    · refine (tail_bound H i).trans ?_
      linarith [mul_le_mul_of_nonneg_right (count i hi) (inv_pos.mpr hδ).le,
        show 0 ≤ B*d*(1-φ⁻¹)⁻¹ by positivity]
    · refine walk H (B := B) ⟨a,b,init,?_⟩ ?_ i
        (fun j hj => (col_bound n j).trans (count j (hj.trans hi)))
      · change U ≤ D
        linarith [show 0 ≤ B*(1+d:ℝ)*(1-φ⁻¹)⁻¹ by positivity,
          show 0 ≤ φ⁻¹/(1-φ⁻¹)^2 by positivity]
      · linarith [mul_le_mul_of_nonneg_right hh.le (show 0 ≤ d*B by positivity)]
  · dsimp [D,B]
    convert! hpre using 1
    ring
  · dsimp [D,B]
    rw [pow_succ]
    convert! hpost using 1
    ring
end JSP230
