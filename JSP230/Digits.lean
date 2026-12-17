import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Each row is indexed by its odd multiples. Columns have finite support. -/
noncomputable section
namespace JSP230
open Finset Real goldenRatio Filter

structure Sparse (n : ℕ → ℕ) where
  pos : ∀ k, 0 < n k
  mono : StrictMono n
  c : ℝ
  gap : 1 < c
  step : ∀ k, c * (n k : ℝ) ≤ n (k+1)
  q : ℕ
  double : 2 ≤ c^q

variable {n : ℕ → ℕ}

lemma Sparse.lower (H : Sparse n) (i : ℕ) : i+1 ≤ n i := by
  induction i with
  | zero => exact H.pos _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (H.mono (Nat.lt_succ_self i)))

def active (n : ℕ → ℕ) (x : ℕ) := (range x).filter fun i => n i ≤ x

lemma Sparse.mem (H : Sparse n) (x i : ℕ) : i ∈ active n x ↔ n i ≤ x :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
    ⟨mem_range.mpr ((H.lower i).trans h),h⟩⟩

lemma Sparse.count (H : Sparse n) {x a : ℕ} (hx : x < 2^a) :
    (active n x).card ≤ H.q * a := by
  have growth (j : ℕ) : H.c^j ≤ (n j : ℝ) := by
    induction j with
    | zero => rw [pow_zero]; exact_mod_cast H.pos 0
    | succ j ih =>
      rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans H.gap.le)) (H.step j)
  have cut : x < n (H.q*a) := by
    have t : (2:ℝ)^a ≤ n (H.q*a) := by
      refine le_trans ?_ (growth _)
      rw [pow_mul]
      gcongr
      exact H.double
    exact hx.trans_le (by exact_mod_cast t)
  rw [← card_range (H.q*a)]
  apply card_le_card
  intro i hi
  exact mem_range.mpr (H.mono.lt_iff_lt.mp (((H.mem _ _).mp hi).trans_lt cut))

def digit (m u : ℕ) : ℤ :=
  if u % (2*m) = m then (-1 : ℤ)^(m*(u/(2*m))) else 0

lemma support {m u : ℕ} (h : digit m u ≠ 0) : u = m + 2*m*(u/(2*m)) := by
  have e : u % (2*m) = m := by by_contra hn; simp [digit,hn] at h
  exact (Nat.mod_add_div u (2*m)).symm.trans (by rw [e])

lemma digit_zero (m u : ℕ) (h : ¬ m ∣ u) : digit m u = 0 := by
  by_contra hn
  apply h
  exact ⟨1+2*(u/(2*m)),(support hn).trans (by ring)⟩

lemma digit_hit {m : ℕ} (hm : 0 < m) (j : ℕ) :
    digit m (m+2*m*j) = (-1:ℤ)^(m*j) := by
  have h : m < 2*m := by omega
  simp [digit,Nat.add_mul_div_left _ _ (show 0 < 2*m by omega),
    Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

lemma periodic (m u k : ℕ) : digit m (u+k*(4*m)) = digit m u := by
  by_cases hm : m = 0
  · simp [hm]
  rw [show k*(4*m) = 2*m*(2*k) by ring]
  unfold digit
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < 2*m),
    mul_add, pow_add, show m*(2*k) = 2*(m*k) by ring, pow_mul]
  norm_num

def column (n : ℕ → ℕ) (u : ℕ) : ℤ := ∑ i ∈ active n u, digit (n i) u

lemma Sparse.extend (H : Sparse n) {u : ℕ} {s : Finset ℕ} (hs : active n u ⊆ s) :
    column n u = ∑ i ∈ s, digit (n i) u := by
  refine sum_subset hs ?_
  intro i _ hi
  by_contra ne
  exact hi ((H.mem _ _).mpr (by have := support ne; omega))

lemma Sparse.agree (H : Sparse n) {x y : ℕ}
    (h : ∀ i, digit (n i) x = digit (n i) y) : column n x = column n y := by
  rw [H.extend (subset_union_left (s₁ := active n x) (s₂ := active n y)),
    H.extend (subset_union_right (s₁ := active n x) (s₂ := active n y))]
  exact sum_congr rfl fun i _ => h i

lemma Sparse.changed (H : Sparse n) {x y k : ℕ} (ne : digit (n k) x ≠ digit (n k) y)
    (h : ∀ i, i ≠ k → digit (n i) x = digit (n i) y) : column n x ≠ column n y := by
  classical
  let s := insert k (active n x ∪ active n y)
  have hk : k ∈ s := mem_insert_self _ _
  rw [H.extend (show active n x ⊆ s from subset_trans subset_union_left (subset_insert _ _)),
    H.extend (show active n y ⊆ s from subset_trans subset_union_right (subset_insert _ _)),
    ← add_sum_erase s _ hk, ← add_sum_erase s (fun i => digit (n i) y) hk]
  have e : ∑ i ∈ s.erase k, digit (n i) x = ∑ i ∈ s.erase k, digit (n i) y :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  rwa [e, ne_eq, add_left_inj, ← ne_eq]

end JSP230
