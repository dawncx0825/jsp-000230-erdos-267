import JSP230.Bounds

/-! A single lattice point evolves by (a,b) ↦ (b,a+b−d C).
No field extension or choice of a conjugation map is needed. -/
noncomputable section
namespace JSP230
open Real goldenRatio Filter
variable {n : ℕ → ℕ}

def value (n : ℕ → ℕ) : ℝ := ∑' i, (Nat.fib (n i) : ℝ)⁻¹

lemma integral_start (H : Sparse n) {r s : ℚ} (eq : value n = r + s * √5) :
    ∃ d : ℕ, 0 < d ∧ ∃ a b : ℤ, d * tail n 0 = a + b * φ := by
  let u := s-r/5
  let v := 2*r/5
  have e : tail n 0 = (u:ℝ) + v*φ := by
    rw [start H,← value,eq]
    unfold u v
    push_cast
    have e5 : (√5)^2 = 5 := Real.sq_sqrt (by norm_num)
    rw [show φ = (1+√5)/2 from rfl]
    field_simp
    linear_combination -(r:ℝ) * e5
  refine ⟨u.den*v.den,Nat.mul_pos u.den_pos v.den_pos,u.num*v.den,v.num*u.den,?_⟩
  rw [e,Rat.cast_def u,Rat.cast_def v]
  have hu := u.den_pos
  have hv := v.den_pos
  push_cast
  field_simp

lemma norm_min {a b : ℤ} (ne : (a:ℝ) + b*φ ≠ 0) :
    1 ≤ |(a:ℝ) + b*φ| * |(a:ℝ) + b*ψ| := by
  have other : (a:ℝ) + b*ψ ≠ 0 := by
    intro h
    by_cases hb : b = 0
    · simp [hb] at h
      simp [h,hb] at ne
    apply goldenConj_irrational.ne_rational (-a) b
    rw [eq_div_iff (by exact_mod_cast hb),Int.cast_neg]
    linarith
  let z := a^2+a*b-b^2
  have prod : ((a:ℝ)+b*φ)*(a+b*ψ) = z := by
    unfold z
    push_cast
    linear_combination (a:ℝ)*b*goldenRatio_add_goldenConj + (b:ℝ)^2*goldenRatio_mul_goldenConj
  have hz : z ≠ 0 := by
    exact_mod_cast (show (z:ℝ) ≠ 0 by rw [← prod]; exact mul_ne_zero ne other)
  rw [← abs_mul,prod]
  exact_mod_cast Int.one_le_abs hz

def point (n : ℕ → ℕ) (d : ℕ) (D : ℝ) (x : ℕ) : Prop :=
  ∃ a b : ℤ, d * tail n x = a + b * φ ∧ |(a:ℝ)+b*ψ| ≤ D

lemma walk (H : Sparse n) {d : ℕ} {B D : ℝ} (init : point n d D 0)
    (stable : φ⁻¹ * (D+d*B) ≤ D) (x : ℕ)
    (small : ∀ j < x, |(column n j:ℝ)| ≤ B) : point n d D x := by
  induction x with
  | zero => exact init
  | succ x ih =>
    obtain ⟨a,b,e,f⟩ := ih (fun j hj => small j (by omega))
    refine ⟨b,a+b-d*column n x,?_,?_⟩
    · rw [advance H x] at e
      have h := goldenRatio_ne_zero
      replace e := congrArg (φ * ·) e
      rw [mul_left_comm φ (d:ℝ), mul_add, ← mul_assoc, mul_inv_cancel₀ h, one_mul] at e
      push_cast
      linear_combination e + (b:ℝ)*goldenRatio_sq
    · push_cast
      rw [show (b:ℝ)+(a+b-d*(column n x:ℝ))*ψ =
          ψ*((a+b*ψ)-d*(column n x:ℝ)) by linear_combination -(b:ℝ)*goldenConj_sq,
        abs_mul,abs_of_neg goldenConj_neg,← inv_goldenRatio]
      apply le_trans _ stable
      apply mul_le_mul_of_nonneg_left _ rho_pos.le
      refine (abs_sub _ _).trans (add_le_add f ?_)
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
      exact mul_le_mul_of_nonneg_left (small x (by omega)) (Nat.cast_nonneg _)

lemma separated {d x y : ℕ} {D : ℝ} (hd : 0 < d)
    (p : point n d D x) (q : point n d D y) (ne : tail n x ≠ tail n y) :
    1 ≤ (d:ℝ)*|tail n x-tail n y| *(2*D) := by
  obtain ⟨a,b,u,v⟩ := p
  obtain ⟨a',b',u',v'⟩ := q
  have e : ((a-a':ℤ):ℝ) + ((b-b':ℤ):ℝ)*φ = d*(tail n x-tail n y) := by
    push_cast
    linarith
  have nz : ((a-a':ℤ):ℝ) + ((b-b':ℤ):ℝ)*φ ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr ne)
  have lower := norm_min nz
  rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)] at lower
  refine lower.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  push_cast
  rw [show (a:ℝ)-a'+(b-b')*ψ = (a+b*ψ)-(a'+b'*ψ) by ring]
  exact (abs_sub _ _).trans (by linarith)
end JSP230
