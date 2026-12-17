import JSP230.Records

/-! A common odd multiple forces a complete dyadic orbit. -/
namespace JSP230
open Research Filter
variable {n : ℕ → ℕ}

lemma order_of_support {m z : ℕ} (hm : 0 < m) (hz : 0 < z)
    (h : fibLambertCoeff m z ≠ 0) : m.factorization 2 = z.factorization 2 := by
  obtain ⟨t,rfl⟩ := index_dvd_of_fibLambertCoeff_ne_zero _ _ h
  have ht : t ≠ 0 := by intro e; simp [e] at hz
  have ho : ¬ 2 ∣ t := by
    rintro ⟨s,rfl⟩
    have h2 : m*(2*s) % (2*m) = 0 := Nat.mod_eq_zero_of_dvd ⟨s,by ring⟩
    have h4 : m*(2*s) % (4*m) = 0 ∨ m*(2*s) % (4*m) = 2*m := by
      rw [mul_comm 4, Nat.mul_mod_mul_left]
      rcases (show 2*s % 4 = 0 ∨ 2*s % 4 = 2 by omega) with e | e <;>
        simp [e, mul_comm m 2]
    rcases h4 with e | e <;> simp [fibLambertCoeff,h2,e,Ne.symm hm.ne',
      show (0:ℕ) ≠ 3*m by omega, show 2*m ≠ m by omega, show 2*m ≠ 3*m by omega] at h
  rw [Nat.factorization_mul hm.ne' ht, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ho, add_zero]

lemma away {w j z m : ℕ} (hw : 4 ≤ w) (hz : w ≤ z) (hj : j ≤ 2*w)
    (hne : j ≠ w) (hz' : 2^w ∣ z) (hm : 2^(w-1) ∣ m) :
    fibLambertCoeff m (z-w+j) = 0 := by
  apply fibLambertCoeff_eq_zero_of_not_dvd
  intro h
  have hm' := hm.trans h
  have hd := (pow_dvd_pow 2 (by omega : w-1 ≤ w)).trans hz'
  have hs : w < 2^(w-1) := by
    have aux : ∀ k : ℕ, 4 ≤ k → k < 2^(k-1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [show k+1-1 = k-1+1 by omega, pow_succ]
        omega
    exact aux w hw
  have hx : (2:ℤ)^(w-1) ∣ (j:ℤ)-w := by
    have h1 : (2:ℤ)^(w-1) ∣ (z:ℤ)-w+j := by
      have t : ((2^(w-1):ℕ):ℤ) ∣ ((z-w+j:ℕ):ℤ) := by exact_mod_cast hm'
      rwa [Nat.cast_add,Nat.cast_sub hz,Nat.cast_pow,Nat.cast_ofNat] at t
    have h2 : (2:ℤ)^(w-1) ∣ z := by exact_mod_cast hd
    convert! dvd_sub h1 h2 using 1
    ring
  have h0 : (j:ℤ)-w ≠ 0 := by omega
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.natAbs_dvd_natAbs.mpr hx)
  rw [Int.natAbs_pow, show (2:ℤ).natAbs = 2 by decide] at hle
  omega

lemma double_step (H : Sparse n) {w W L d k : ℕ}
    (hw : 4 ≤ w) (hW : W ≤ w) (hr : Rigid n w)
    (hL : ∀ i, ordCompl[2] (n i) ∣ L) (hodd : ¬2 ∣ L)
    (hd : 0 < d) (hod : ¬2 ∣ d)
    (least : ∀ i, W ≤ (n i).factorization 2 → d ≤ ordCompl[2] (n i))
    (hk : n k = 2^w*d) (size : 2^w*d*(1+L^2)+w+1 < 2^(w^5)) :
    ∃ i, n i = 2^(w+1)*d := by
  let x := 2^w*d
  let y := x*(1+L^2)
  have hx : w ≤ x := (Nat.lt_two_pow_self (n := w)).le.trans (Nat.le_mul_of_pos_right _ hd)
  have hxy : x ≤ y := Nat.le_mul_of_pos_right _ (by positivity)
  have hy := hx.trans hxy
  have hy' : y = x + x*L^2 := by unfold y; ring
  have hpx : 2^w ∣ x := dvd_mul_right _ _
  have hpy : 2^w ∣ y := hpx.trans (dvd_mul_right _ _)
  have vx : x.factorization 2 = w := by
    unfold x
    rw [Nat.factorization_mul (by positivity) hd.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hod, add_zero]
  have vy : y.factorization 2 = w+1 := by
    have hv : (1+L^2).factorization 2 = 1 := by
      have ho : Odd L := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hodd)
      obtain ⟨u,hu⟩ := ho
      rw [hu,show 1+(2*u+1)^2 = 2*(2*(u*u+u)+1) by ring,
        Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*(u*u+u)+1)]
      simp [Nat.prime_two.factorization]
    unfold y
    rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply, vx,hv]
  have matchSides : ∀ j ≤ 2*w, j ≠ w →
      selectedFibLambertCoeff n (x-w+j) = selectedFibLambertCoeff n (y-w+j) := by
    intro j hj hne
    apply selectedFibLambertCoeff_eq_of_all_components_eq n H.pos H.mono
    intro i
    by_cases low : (n i).factorization 2 + 2 ≤ w
    · have per : 4*n i ∣ x*L^2 := by
        have ha : (2:ℕ)^((n i).factorization 2 + 2) ∣ 2^w := pow_dvd_pow _ low
        have hb : ordCompl[2] (n i) ∣ d*L^2 :=
          (hL i).trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
        have cc := Nat.mul_dvd_mul ha hb
        rw [pow_add, mul_right_comm, Nat.ordProj_mul_ordCompl_eq_self, ← mul_assoc] at cc
        simpa [x, mul_comm 4, show (2:ℕ)^2 = 4 by decide] using cc
      obtain ⟨u,hu⟩ := per
      rw [show y-w+j = (x-w+j)+u*(4*n i) by
        rw [hy',hu,Nat.add_comm x,Nat.add_sub_assoc hx]; ring, fibLambertCoeff_add_period_mul]
    · have hhi : 2^(w-1) ∣ n i :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (H.pos i).ne').mpr (by omega)
      rw [away hw hx hj hne hpx hhi, away hw hy hj hne hpy hhi]
  change y+w+1 < _ at size
  have eq := hr x y hx hy (by omega) size matchSides
  have target (i z : ℕ) (hz : w ≤ z) (hv : W ≤ z.factorization 2)
      (hz' : z = x ∨ z = y) (h : fibLambertCoeff (n i) z ≠ 0) :
      n i = 2^(z.factorization 2)*d := by
    have vv := order_of_support (H.pos i) (by omega) h
    have hdv := (Nat.ordCompl_dvd (n i) 2).trans (index_dvd_of_fibLambertCoeff_ne_zero _ _ h)
    have hxv : ordCompl[2] (n i) ∣ x := by
      rcases hz' with rfl | rfl
      · exact hdv
      · rw [hy'] at hdv
        exact (Nat.dvd_add_iff_left ((hL i).trans (dvd_mul_of_dvd_right
          (dvd_pow_self _ (by decide : 2 ≠ 0)) x))).mpr hdv
    have hc := (Nat.coprime_ordCompl Nat.prime_two (H.pos i).ne').symm.pow_right w
    have dd : ordCompl[2] (n i) ∣ d := hc.dvd_of_dvd_mul_left hxv
    have heq := le_antisymm (Nat.le_of_dvd hd dd) (least i (by omega))
    rw [← vv, ← heq, Nat.ordProj_mul_ordCompl_eq_self]
  by_contra! no
  have zero (i) : fibLambertCoeff (n i) y = 0 := by
    by_contra ne
    exact no i (by simpa [vy] using target i y hy (by omega) (.inr rfl) ne)
  refine selectedFibLambertCoeff_ne_of_one_component_ne n H.pos H.mono
    (a := x) (b := y) (K := k) ?_ ?_ eq
  · rw [zero, hk]
    have xx : 0 < x := by omega
    unfold fibLambertCoeff
    change (if Even x then _ else _) ≠ _
    have ev : Even x := even_iff_two_dvd.mpr
      ((dvd_pow_self _ (by omega : w ≠ 0)).trans hpx)
    rw [if_pos ev,if_pos (Nat.mod_eq_of_lt (by omega : x < 2*x))]
    decide
  · intro i hi
    rw [zero]
    by_contra ne
    exact hi (H.mono.injective ((target i x hx (by omega) (.inl rfl) ne).trans
      (by rw [vx,hk])))
end JSP230

namespace JSP230
open Research Filter
variable {n : ℕ → ℕ}

/-- At sufficiently high levels pick the least odd part appearing anywhere.
The adjacent-level comparison then propagates it indefinitely. -/
theorem extract (H : Sparse n) (rig : ∀ᶠ w in atTop, Rigid n w) :
    ∃ m : ℕ, 0 < m ∧ ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ s, n (k s) = m*2^s := by
  classical
  obtain ⟨L,hL,ho,common⟩ := common_odd_multiple H rig
  obtain ⟨W,hW⟩ := eventually_atTop.1
    (rig.and (eventually_ge_atTop (max 4 (L*(1+L^2)))))
  have existsHigh : ∃ d, ∃ i, W ≤ (n i).factorization 2 ∧ ordCompl[2] (n i) = d := by
    let i := 2^W*L
    refine ⟨_,i,?_,rfl⟩
    by_contra! h
    have hsmall : n i < i := by
      calc
        _ = 2^((n i).factorization 2)*(ordCompl[2] (n i)) :=
          (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
        _ ≤ 2^((n i).factorization 2)*L :=
          Nat.mul_le_mul_left _ (Nat.le_of_dvd hL (common i))
        _ < 2^W*L := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) h) hL
    exact hsmall.not_ge (H.mono.id_le _)
  let d := Nat.find existsHigh
  obtain ⟨i,hi,hei⟩ := Nat.find_spec existsHigh
  change ordCompl[2] (n i) = d at hei
  have hd : 0 < d := hei ▸ Nat.ordCompl_pos 2 (H.pos i).ne'
  have hod : ¬2 ∣ d := hei ▸ Nat.not_dvd_ordCompl Nat.prime_two (H.pos i).ne'
  have least : ∀ j, W ≤ (n j).factorization 2 → d ≤ ordCompl[2] (n j) :=
    fun j hj => Nat.find_min' existsHigh ⟨j,hj,rfl⟩
  have dl : d ≤ L := Nat.le_of_dvd hL (hei ▸ common i)
  let a := (n i).factorization 2
  have chain (s : ℕ) : ∃ j, n j = 2^(a+s)*d := by
    induction s with
    | zero =>
      refine ⟨i,?_⟩
      rw [Nat.add_zero, ← hei]
      exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    | succ s ih =>
      obtain ⟨j,hj⟩ := ih
      let w := a+s
      have hw : W ≤ w := hi.trans (Nat.le_add_right _ _)
      obtain ⟨hr,hw'⟩ := hW w hw
      apply double_step H (by omega : 4 ≤ w) hw hr common ho hd hod least hj
      have h1 : d*(1+L^2) ≤ w :=
        (Nat.mul_le_mul_right _ dl).trans ((le_max_right _ _).trans hw')
      have h2 : w < 2^w := Nat.lt_two_pow_self
      have h3 : 2^w*d*(1+L^2) < 2^(w+w) := by
        rw [mul_assoc, pow_add 2 w w]
        exact Nat.mul_lt_mul_of_pos_left (h1.trans_lt h2) (by positivity)
      have h4 : 2^w ≤ 2^(w+w) := Nat.pow_le_pow_right (by decide) (by omega)
      have h5 : 2^(w+w)*2 ≤ 2^(w^5) := by
        rw [← pow_succ]
        apply Nat.pow_le_pow_right (by decide)
        have h6 : w^2 ≤ w^5 := Nat.pow_le_pow_right (by omega) (by decide)
        have hw4 : 4 ≤ w := by omega
        nlinarith
      omega
  choose k hk using chain
  refine ⟨2^a*d,by positivity,k,?_,?_⟩
  · intro s t hst
    apply H.mono.lt_iff_lt.mp
    rw [hk,hk]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) hd
  · intro s
    rw [hk,pow_add]
    ring
end JSP230
