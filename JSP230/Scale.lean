import JSP230.Rigidity
import JSP230.Primes

namespace JSP230
open Filter Finset Research

/-- On scale w, the target lies in [2^(4w),2^(4w+4)).
Only w^6 selected components can meet either window. -/
lemma scale {n : ℕ → ℕ} (H : Sparse n) {w a p e : ℕ}
    (hw : 120 ≤ w) (hq : H.q ≤ w) (hp : p.Prime) (hne : p ≠ 2)
    (he : 0 < e) (ha : a < 2^(4*w+4)) :
    ∃ X : ℕ, 0 < X ∧ X.factorization p < e ∧
      a * 2^w + X * 2^w + w + 1 < 2^(w^5) ∧
      ∀ i, n i ≤ a * 2^w → (n i).factorization p < e → 4*n i ∣ X := by
  let B := a * 2^w
  let D := (activeIndexPositions n B).image n
  have hs : ∀ m ∈ D, 0 < m ∧ m ≤ B := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact ⟨H.pos i,(mem_filter.mp hi).2⟩
  have hb : B < 2^(9*w) := by
    calc
      _ < 2^(4*w+4)*2^w := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : D.card ≤ w * (9*w) :=
    card_image_le.trans ((H.count hb).trans (Nat.mul_le_mul_right _ hq))
  obtain ⟨X,hx,hl,hv,hper⟩ := period_shift D p e B hp hne he hs
  refine ⟨X,hx,hv,?_,?_⟩
  · have hb' : 4 * B ≤ 2^(11*w) := by
      calc
        _ ≤ 2^2 * 2^(9*w) := Nat.mul_le_mul_left 4 hb.le
        _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hx' : X * 2^w ≤ 2^(w^4+w) := by
      rw [pow_add]
      apply Nat.mul_le_mul_right
      calc
        X ≤ (4*B)^D.card := hl
        _ ≤ (2^(11*w))^(w*(9*w)) := by gcongr; exact Nat.one_le_pow _ _ (by decide)
        _ ≤ _ := by
          rw [← pow_mul]
          apply Nat.pow_le_pow_right (by decide)
          nlinarith [Nat.mul_le_mul_right (w^3) hw]
    have hww : w < 2^w := Nat.lt_two_pow_self
    have hw3 : w ≤ w^3 := Nat.le_self_pow (by decide) _
    have hw4 : 120*w^3 ≤ w^4 := by nlinarith [Nat.mul_le_mul_right (w^3) hw]
    have hw5 : 120*w^4 ≤ w^5 := by nlinarith [Nat.mul_le_mul_right (w^4) hw]
    have h1 : 2^(9*w) ≤ 2^(w^4+w) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2^w ≤ 2^(w^4+w) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2^(w^4+w)*4 ≤ 2^(w^5) := by
      change 2^(w^4+w)*2^2 ≤ 2^(w^5)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    change B + X * 2^w + w + 1 < _
    omega
  · intro i hi hv
    exact hper _ (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr ((position_add_one_le_index n H.pos H.mono i).trans hi),hi⟩,rfl⟩) hv

lemma width_bound {w a : ℕ} (hw : 1 ≤ w) (ha : 2^(4*w) ≤ a) :
    w * 2^w * 2^w < a := by
  calc
    _ < 2^w * 2^w * 2^w := by
      have h : w < 2^w := Nat.lt_two_pow_self
      gcongr
    _ ≤ 2^(4*w) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := ha

lemma hit_cast {m a t X s j w : ℕ} (h : w ≤ a*t + X*s) :
    Hits m a X ((j:ℤ) - w) s t ↔ m ∣ a*t+X*s-w+j := by
  unfold Hits
  rw [← Int.natCast_dvd_natCast, Nat.cast_add, Nat.cast_sub h]
  push_cast
  ring_nf

lemma nonzero_at_prime {a t : ℕ} (_ha : 0 < a) (ht : t.Prime) (hn : t ≠ 2) :
    fibLambertCoeff a (a*t) ≠ 0 := by
  have ho := ht.odd_of_ne_two hn
  have hm : t % 2 = 1 := Nat.odd_iff.mp ho
  have h2 : (a*t) % (2*a) = a := by
    rw [mul_comm 2, Nat.mul_mod_mul_left, hm, mul_one]
  unfold fibLambertCoeff
  rw [mul_comm 4, Nat.mul_mod_mul_left]
  rcases (show t % 4 = 1 ∨ t % 4 = 3 by omega) with h | h <;>
    simp [h2, h, mul_comm a 3]
  split_ifs <;> decide
end JSP230
