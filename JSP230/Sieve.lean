import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.GCD
import Mathlib.Data.Fintype.Card

/-!
Two parameter isolation. The shift parameter is chosen first to rule out rows
with two hits. The multiplier then avoids the remaining singletons.
-/
namespace JSP230

open Finset

lemma avoid {α β : Type*} [Nonempty α] (I : Finset α) (S : Finset β)
    (h : I.card < S.card) (bad : α → β → Prop)
    (hu : ∀ i ∈ I, ∀ a ∈ S, ∀ b ∈ S, bad i a → bad i b → a = b) :
    ∃ a ∈ S, ∀ i ∈ I, ¬ bad i a := by
  classical
  by_contra! hn
  choose! f hf using hn
  have hi : Set.InjOn f ↑S := by
    intro a ha b hb e
    exact hu (f a) (hf a ha).1 a ha b hb (hf a ha).2 (e.symm ▸ (hf b hb).2)
  exact h.not_ge (Finset.card_le_card_of_injOn f (fun a ha => (hf a ha).1) hi)

def Hits (m n X : ℕ) (r : ℤ) (s t : ℕ) : Prop :=
  (m : ℤ) ∣ (n : ℤ) * t + (X : ℤ) * s + r

lemma short_difference {x y T : ℕ} (hx : x ≤ T) (hy : y ≤ T) :
    ((x : ℤ) - y).natAbs ≤ T := by omega

lemma no_rectangle {m n X R T s v t u z : ℕ} {r : ℤ}
    (hr : r ≠ 0) (hr' : r.natAbs ≤ R) (hlarge : R * T * T < m)
    (hs : s ≤ T) (hv : v ≤ T) (ht : t ≤ T) (hu : u ≤ T)
    (hne : t ≠ u) (a : Hits m n X r s t) (b : Hits m n X r s u)
    (c : Hits m n X r v z) : s = v := by
  by_contra h
  unfold Hits at *
  have hd : (m : ℤ) ∣ r * (t - (u : ℤ)) * (s - (v : ℤ)) := by
    convert! dvd_add (dvd_mul_of_dvd_left (dvd_sub a b)
      ((u : ℤ) * v - (z : ℤ) * s)) (dvd_mul_of_dvd_left
      (dvd_sub (dvd_mul_of_dvd_left c (s : ℤ)) (dvd_mul_of_dvd_left b (v : ℤ)))
      ((t : ℤ) - u)) using 1
    ring
  have h0 : r * (t - (u : ℤ)) * (s - (v : ℤ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr (sub_ne_zero.mpr (by omega))) (sub_ne_zero.mpr (by omega))
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul] at hl
  exact hlarge.not_ge (le_trans hl
    (Nat.mul_le_mul (Nat.mul_le_mul hr' (short_difference ht hu)) (short_difference hs hv)))

lemma far_unique {m n X T s t u : ℕ} {r : ℤ} (hn : 0 < n)
    (h : n * T < m) (ht : t ≤ T) (hu : u ≤ T)
    (a : Hits m n X r s t) (b : Hits m n X r s u) : t = u := by
  by_contra he
  unfold Hits at *
  have hd : (m : ℤ) ∣ (n : ℤ) * (t - (u : ℤ)) := by
    convert! dvd_sub a b using 1
    ring
  have h0 : (n : ℤ) * (t - (u : ℤ)) ≠ 0 :=
    mul_ne_zero (by omega) (sub_ne_zero.mpr (by omega))
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at hl
  exact h.not_ge (le_trans hl (Nat.mul_le_mul_left n (short_difference ht hu)))

lemma left_unique {m n R T t u : ℕ} {r : ℤ}
    (hn : 0 < n) (hr : r.natAbs ≤ R) (hlarge : R * T * T < m) (hT : 0 < T)
    (ht : t ≤ T) (hu : u ≤ T) (pt : t.Prime) (pu : u.Prime)
    (hskip : r = 0 → n < m)
    (a : Hits m n 0 r 0 t) (b : Hits m n 0 r 0 u) : t = u := by
  by_cases he : r = 0
  · subst r
    simp only [Hits, Nat.cast_zero, mul_zero, add_zero, Int.natCast_dvd_natCast,
      ← Nat.cast_mul] at a b
    by_contra h
    have hc := (Nat.coprime_primes pt pu).mpr h
    have hd : m ∣ n := by
      have hd' := Nat.dvd_gcd a b
      rwa [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one] at hd'
    exact (hskip rfl).not_ge (Nat.le_of_dvd  hn hd)
  · by_contra h
    have c : Hits m n 0 r 1 u := by simpa [Hits] using b
    exact zero_ne_one (no_rectangle he hr hlarge (Nat.zero_le T) hT ht hu h a b c)

end JSP230

namespace JSP230
open Finset

/-- The center on the right is forbidden for every allowed shift up to nT.
For larger moduli even the center can only cost one multiplier per shift. -/
theorem isolate (A S : Finset ℕ) (n X R T : ℕ)
    (hn : 0 < n) (hT : 0 < T) (hlarge : R * T * T < n)
    (hS : ∀ t ∈ S, t.Prime ∧ t ≤ T)
    (hcard : 2 * (A.card * (2 * R + 1)) < S.card)
    (hA : ∀ m ∈ A, n ≤ m)
    (hc : ∀ m ∈ A, m ≤ n * T → ∀ s ∈ S, ∀ t ∈ S, ¬ Hits m n X 0 s t) :
    ∃ s ∈ S, ∃ t ∈ S, ∀ m ∈ A, ∀ j ≤ 2 * R,
      (m ≠ n ∨ j ≠ R → ¬ Hits m n 0 ((j : ℤ) - R) 0 t) ∧
      ¬ Hits m n X ((j : ℤ) - R) s t := by
  classical
  let I := A ×ˢ range (2 * R + 1)
  have hI : 2 * I.card < S.card := by simpa [I] using hcard
  let right := fun (i : ℕ × ℕ) s t => Hits i.1 n X ((i.2 : ℤ) - R) s t
  let crowded := fun i s => ∃ t ∈ S, ∃ u ∈ S, t ≠ u ∧ right i s t ∧ right i s u
  have hrow : ∀ i ∈ I, ∀ s ∈ S, ∀ v ∈ S, crowded i s → crowded i v → s = v := by
    rintro ⟨m,j⟩ hi s hs v hv ⟨t, ht, u, hu, htu, a, b⟩ ⟨z, hz, _w, _, _, c, _⟩
    simp only [I, mem_product, mem_range] at hi
    simp only [right] at a b c
    by_cases e : (j : ℤ) - R = 0
    · rw [e] at a
      by_cases hm : m ≤ n * T
      · exact (hc m hi.1 hm s hs t ht a).elim
      · rw [e] at b
        exact (htu (far_unique hn (by omega) (hS t ht).2 (hS u hu).2 a b)).elim
    exact no_rectangle e (by omega : ((j : ℤ) - R).natAbs ≤ R)
      (hlarge.trans_le (hA m hi.1)) (hS s hs).2 (hS v hv).2
      (hS t ht).2 (hS u hu).2 htu a b c
  obtain ⟨s, hs, hs'⟩ := avoid I S (by omega) crowded hrow
  let bad := fun (k : Bool × ℕ × ℕ) t =>
    if k.1 then right k.2 s t else
      (k.2.1 ≠ n ∨ k.2.2 ≠ R) ∧ Hits k.2.1 n 0 ((k.2.2 : ℤ) - R) 0 t
  have hB : ((univ : Finset Bool) ×ˢ I).card < S.card := by simpa [Fintype.card_bool] using hI
  obtain ⟨t, ht, ht'⟩ := avoid _ S hB bad (by
    rintro ⟨d,m,j⟩ hi a ha b hb ea eb
    have hij := (mem_product.mp hi).2
    cases d with
    | true =>
      exact Classical.byContradiction fun ne =>
        hs' (m,j) hij ⟨a,ha,b,hb,ne,ea,eb⟩
    | false =>
      simp only [bad, Bool.false_eq_true, if_false] at ea eb
      simp only [I, mem_product, mem_range] at hij
      have hnm := hA m hij.1
      exact left_unique hn (by omega : ((j : ℤ) - R).natAbs ≤ R)
        (hlarge.trans_le hnm) hT (hS a ha).2 (hS b hb).2
        (hS a ha).1 (hS b hb).1 (by omega) ea.2 eb.2)
  refine ⟨s,hs,t,ht,?_⟩
  intro m hm j hj
  have hij : (m,j) ∈ I := by simp [I, hm]; omega
  exact ⟨fun e a => ht' (false,m,j) (mem_product.mpr ⟨mem_univ _,hij⟩) ⟨e,a⟩,
    ht' (true,m,j) (mem_product.mpr ⟨mem_univ _,hij⟩)⟩
end JSP230
