import JSP230.Scale

namespace JSP230
open Filter Research Finset
variable {n : ℕ → ℕ}

theorem no_record (H : Sparse n) (k p w : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (hw : 120 ≤ w) (hq : H.q ≤ w) (rig : Rigid n w)
    (size : 2 * (w^6 * (2*w+1)) + 2 < Nat.primeCounting (2^w))
    (lo : 2^(4*w) ≤ n k) (hi : n k < 2^(4*w+4))
    (he : 0 < (n k).factorization p)
    (first : ∀ i < k, (n i).factorization p < (n k).factorization p) : False := by
  let a := n k
  let e := a.factorization p
  let T := 2^w
  have ht0 : 0 < T := by unfold T; positivity
  have ha : 0 < a := H.pos k
  have hw' : w < a := (Nat.lt_two_pow_self (n := w)).trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ 4*w)).trans lo)
  obtain ⟨X,hx,hv,bound,per⟩ := scale H hw hq hp hne he hi
  let U := a*T + X*T + w + 1
  let A := ((activeIndexPositions n U).image n).filter fun m => ¬4*m ∣ X
  have hin (i : ℕ) (hu : n i ≤ U) (hn : ¬4*n i ∣ X) : n i ∈ A :=
    mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr ((position_add_one_le_index n H.pos H.mono i).trans hu),hu⟩,rfl⟩,hn⟩
  have affected : ∀ m ∈ A, a ≤ m ∧ (m ≤ a*T → e ≤ m.factorization p) := by
    intro m hm
    obtain ⟨hm,hn⟩ := mem_filter.mp hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have h (hi : n i ≤ a*T) : e ≤ (n i).factorization p :=
      le_of_not_gt fun h => hn (per i hi h)
    refine ⟨?_,h⟩
    by_contra! hl
    have hk : i < k := H.mono.lt_iff_lt.mp hl
    exact (first i hk).not_ge (h (hl.le.trans (Nat.le_mul_of_pos_right _ ht0)))
  have card : A.card ≤ w^6 := by
    calc
      _ ≤ selectedIndexCount n U := (card_filter_le _ _).trans card_image_le
      _ ≤ H.q * w^5 := H.count bound
      _ ≤ w^6 := by rw [show w^6 = w*w^5 by ring]; gcongr
  have card' : 2 * (A.card * (2*w+1)) < (pool w p).card :=
    lt_of_le_of_lt (by gcongr) (pool_card size)
  obtain ⟨s,hs,t,ht,good⟩ := isolate A (pool w p) a X w T ha ht0
    (width_bound (by omega) lo)
    (fun _ h => ⟨(pool_spec h).1,(pool_spec h).2.1⟩) card'
    (fun m h => (affected m h).1) (by
      intro m hm hsmall s hs t _
      exact center_clear hp (pool_spec hs).1 (pool_spec hs).2.2.2
        (ha.trans_le (affected m hm).1) ha hx ((affected m hm).2 hsmall) le_rfl hv)
  let x := a*t
  let y := x+X*s
  have htx : w ≤ x := hw'.le.trans (Nat.le_mul_of_pos_right _ (pool_spec ht).1.pos)
  have hxy : x ≤ y := Nat.le_add_right _ _
  have hu : y+w+1 ≤ U := by
    have ht' : t ≤ T := (pool_spec ht).2.1
    have hs' : s ≤ T := (pool_spec hs).2.1
    unfold y x U
    gcongr
  have hy := htx.trans hxy
  have bx : x+w+1 < 2^(w^5) := lt_of_le_of_lt (by omega : x+w+1 ≤ U) bound
  have by' := lt_of_le_of_lt hu bound
  have left (j : ℕ) : Hits (n k) a X ((j:ℤ)-w) s t ↔ n k ∣ y-w+j :=
    hit_cast hy
  have component (i j : ℕ) (hj : j ≤ 2*w) (hex : i ≠ k ∨ j ≠ w) :
      fibLambertCoeff (n i) (x-w+j) = fibLambertCoeff (n i) (y-w+j) := by
    by_cases hd : 4*n i ∣ X
    · obtain ⟨z,hz⟩ := hd
      have eq : y-w+j = (x-w+j)+(z*s)*(4*n i) := by
        dsimp [y]
        rw [hz, Nat.add_comm x, Nat.add_sub_assoc htx]
        ring
      rw [eq, fibLambertCoeff_add_period_mul]
    have both : ¬ n i ∣ x-w+j ∧ ¬ n i ∣ y-w+j := by
      by_cases hsmall : n i ≤ U
      · have h := good (n i) (hin i hsmall hd) j hj
        constructor
        · have e : n i ≠ a ∨ j ≠ w := hex.imp (fun h => H.mono.injective.ne h) id
          have h' := h.1 e
          rw [hit_cast (by simpa using htx : w ≤ a*t + 0*0)] at h'
          simpa [x] using h'
        · exact fun h' => h.2 ((hit_cast hy).mpr h')
      · have hg : 0 < x-w+j := by
          have : a ≤ x := Nat.le_mul_of_pos_right _ (pool_spec ht).1.pos
          omega
        constructor <;> intro h <;> have := Nat.le_of_dvd (by omega) h <;> omega
    rw [fibLambertCoeff_eq_zero_of_not_dvd _ _ both.1,
      fibLambertCoeff_eq_zero_of_not_dvd _ _ both.2]
  have equality := rig x y htx hy bx by' (fun j hj heq =>
    selectedFibLambertCoeff_eq_of_all_components_eq n H.pos H.mono
      (fun i => component i j hj (.inr heq)))
  have nd : ¬4*a ∣ X := by
    intro h
    exact hv.not_ge ((Nat.factorization_le_iff_dvd ha.ne' hx.ne').mpr
      ((dvd_mul_left a 4).trans h) p)
  have hak : n k ≤ U := by
    have : a ≤ x := Nat.le_mul_of_pos_right _ (pool_spec ht).1.pos
    change a ≤ U
    omega
  have no : ¬ n k ∣ y := by
    have h := (good (n k) (hin k hak nd) w (by omega)).2
    rw [left, Nat.sub_add_cancel hy] at h
    exact h
  apply selectedFibLambertCoeff_ne_of_one_component_ne n H.pos H.mono (K := k)
    (a := x) (b := y) _ _ equality
  · rw [fibLambertCoeff_eq_zero_of_not_dvd _ _ no]
    exact nonzero_at_prime ha (pool_spec ht).1 (pool_spec ht).2.2.1
  · intro i hi
    simpa only [Nat.sub_add_cancel htx, Nat.sub_add_cancel hy] using
      component i w (by omega) (.inl hi)
end JSP230

namespace JSP230
open Filter Research Finset
variable {n : ℕ → ℕ}

/-- All odd parts divide one odd integer. Otherwise a late first occurrence
of an odd prime power furnishes the isolated discrepancy above. -/
theorem common_odd_multiple (H : Sparse n) (rig : ∀ᶠ w in atTop, Rigid n w) :
    ∃ L : ℕ, 0 < L ∧ ¬ 2 ∣ L ∧ ∀ i, ordCompl[2] (n i) ∣ L := by
  obtain ⟨W,hW⟩ := eventually_atTop.1
    (rig.and (many_primes.and (eventually_ge_atTop (max 120 H.q))))
  let B := 2^(4*W)
  let M := ∏ i ∈ range B, n i
  have hm : 0 < M := prod_pos fun i _ => H.pos i
  refine ⟨ordCompl[2] M, Nat.ordCompl_pos _ hm.ne',
    Nat.not_dvd_ordCompl Nat.prime_two hm.ne', ?_⟩
  intro i
  refine Nat.dvd_ordCompl_of_dvd_not_dvd ?_ (Nat.not_dvd_ordCompl Nat.prime_two (H.pos i).ne')
  apply (Nat.factorization_prime_le_iff_dvd (Nat.ordCompl_pos 2 (H.pos i).ne').ne' hm.ne').mp
  intro p hp
  by_cases he : p = 2
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl Nat.prime_two (H.pos i).ne')]
    exact Nat.zero_le _
  refine le_trans ((Nat.factorization_le_iff_dvd (Nat.ordCompl_pos 2 (H.pos i).ne').ne'
    (H.pos i).ne').mpr (Nat.ordCompl_dvd _ _) p) ?_
  by_contra! h
  have hex : ∃ k, M.factorization p < (n k).factorization p := ⟨i,h⟩
  let k := Nat.find hex
  have hk : M.factorization p < (n k).factorization p := Nat.find_spec hex
  have hl : B ≤ k := by
    by_contra! hb
    have hd : n k ∣ M := dvd_prod_of_mem n (mem_range.mpr hb)
    exact hk.not_ge ((Nat.factorization_le_iff_dvd (H.pos k).ne' hm.ne').mpr hd p)
  let w := Nat.log 2 (n k) / 4
  have base : B ≤ n k := hl.trans (H.mono.id_le k)
  have loglo : 4*W ≤ Nat.log 2 (n k) := Nat.le_log_of_pow_le (by decide) base
  obtain ⟨hr,hpi,hw⟩ := hW w (by unfold w; omega)
  apply no_record H k p w hp he (by omega) (by omega) hr hpi
  · exact Nat.pow_le_of_le_log (H.pos k).ne' (by unfold w; omega)
  · exact Nat.lt_pow_of_log_lt (by decide) (by unfold w; omega)
  · omega
  · intro j hj
    exact lt_of_le_of_lt (le_of_not_gt (Nat.find_min hex hj)) hk
end JSP230
