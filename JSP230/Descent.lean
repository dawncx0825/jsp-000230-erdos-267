import JSP230.Dyadic
import JSP230.Ray
import Mathlib.Order.OrderIsoNat

/-! Descent on the number of remaining possible odd parts. -/
noncomputable section
namespace JSP230
open Filter
variable {n : ℕ → ℕ}

def Sparse.restrict (H : Sparse n) {g : ℕ → ℕ} (hg : StrictMono g) : Sparse (n ∘ g) :=
  ⟨fun i => H.pos (g i), H.mono.comp hg, H.c, H.gap, fun i =>
    (H.step (g i)).trans (by
      exact_mod_cast H.mono.monotone (show g i + 1 ≤ g (i+1) from hg (Nat.lt_succ_self i))),
    H.q,H.double⟩

lemma later_on_ray {m z : ℕ} (hm : 0 < m) (hz : m ≤ z)
    (eq : ordCompl[2] z = ordCompl[2] m) : ∃ j : ℕ, z = m*2^j := by
  have em := Nat.ordProj_mul_ordCompl_eq_self m 2
  have ez := Nat.ordProj_mul_ordCompl_eq_self z 2
  rw [eq] at ez
  have le : m.factorization 2 ≤ z.factorization 2 := by
    by_contra! h
    have t := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
      (Nat.ordCompl_pos 2 hm.ne')
    rw [em,ez] at t
    omega
  refine ⟨z.factorization 2 - m.factorization 2,?_⟩
  conv => rhs; lhs; rw [← em]
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le le,ez]

/-- Removing an even ray raises the coefficient of √5 by one half.
An infinite complement can be enumerated again with the original gap. -/
lemma remove_ray (H : Sparse n) {r s : ℚ} (hs : 0 ≤ s) (eq : value n = r + s * √5)
    {m : ℕ} (hm : 0 < m) (he : Even m) {k : ℕ → ℕ} (hk : StrictMono k)
    (ray : ∀ j, n (k j) = m*2^j) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, g i ∉ Set.range k) ∧
      ∃ t : ℚ, value (n ∘ g) = t + ((s+1/2:ℚ):ℝ)*√5 := by
  classical
  let f (i : ℕ) := (Nat.fib (n i):ℝ)⁻¹
  let A := (Set.range k)ᶜ
  obtain ⟨p,hp⟩ := ray_sum hm he
  have sum : (∑' i : Set.range k, f i) = (p:ℝ) - √5/2 := by
    rw [← (Equiv.ofInjective k hk.injective).tsum_eq (fun i => f i.val)]
    exact (tsum_congr (fun j => by simp only [Equiv.ofInjective_apply,f,ray])).trans hp.tsum_eq
  have split : (∑' i : Set.range k, f i) + (∑' i : A, f i) = value n :=
    (convergence H).tsum_subtype_add_tsum_subtype_compl _
  have rest : (∑' i : A, f i) = ((r-p:ℚ):ℝ) + ((s+1/2:ℚ):ℝ)*√5 := by
    rw [sum,eq] at split
    push_cast
    linarith
  have inf : A.Infinite := by
    intro fin
    letI := fin.fintype
    let q : ℚ := ∑ i : A, (Nat.fib (n i):ℚ)⁻¹
    have rat : (∑' i : A, f i) = (q:ℝ) := by
      rw [tsum_fintype]
      unfold q f
      push_cast
      rfl
    have h5 : Irrational (√5) := by simpa using (show Nat.Prime 5 by decide).irrational_sqrt
    apply (h5.ratCast_mul (by linarith : s+1/2 ≠ 0)).ne_rat (q-(r-p))
    rw [rat] at rest
    rw [Rat.cast_sub]
    linarith
  letI := inf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat A
  exact ⟨fun i => e i, (Subtype.strictMono_coe _).comp e.strictMono,
    fun i => (e i).property, r-p,(e.toEquiv.tsum_eq (fun i => f i.val)).trans rest⟩

/-- A nonnegative radical coefficient would survive arbitrarily many
strict increases of the eventual lower bound. -/
theorem descend {n : ℕ → ℕ} (L t : ℕ) (H : Sparse n) {r s : ℚ}
    (hs : 0 ≤ s) (eq : value n = r + s * √5)
    (bounds : ∀ᶠ i in atTop, t ≤ ordCompl[2] (n i) ∧ ordCompl[2] (n i) ≤ L) :
    False := by
  obtain ⟨m,hm,he,hmin,k,hk,ray⟩ := extract H (rigidity H eq)
  obtain ⟨j,hj,_⟩ := (hk.tendsto_atTop.eventually bounds).exists
  rw [ray,Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,mul_one] at hj
  obtain ⟨g,hg,avoid,u,rest⟩ := remove_ray H hs eq hm he hk ray
  have stronger : ∀ᶠ i in atTop, t+1 ≤ ordCompl[2] ((n ∘ g) i) ∧
      ordCompl[2] ((n ∘ g) i) ≤ L := by
    filter_upwards [hg.tendsto_atTop.eventually bounds, hg.tendsto_atTop.eventually hmin,
      (H.mono.comp hg).tendsto_atTop.eventually (eventually_ge_atTop m)] with i hb hmin' hi
    refine ⟨?_,hb.2⟩
    change t+1 ≤ ordCompl[2] (n (g i))
    have ne : ordCompl[2] (n (g i)) ≠ ordCompl[2] m := by
      intro e
      obtain ⟨a,ha⟩ := later_on_ray hm hi e
      exact avoid i ⟨a,H.mono.injective ((ray a).trans ha.symm)⟩
    exact Nat.succ_le_of_lt (hj.trans_lt (lt_of_le_of_ne hmin' (Ne.symm ne)))
  exact descend (n := n ∘ g) L (t+1) (H.restrict hg) (by linarith : 0 ≤ s+1/2) rest stronger
termination_by L+1-t
decreasing_by
  obtain ⟨i,_lo,_up⟩ := bounds.exists
  omega
end JSP230
