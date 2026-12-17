import JSP230

#check JSP230.erdos_267
#print axioms JSP230.gap_iff
#print axioms JSP230.real_gap
#print axioms JSP230.erdos_267

-- A separate type check in the notation of the Formal Conjectures question.
example : ∀ᵉ (n : ℕ → ℕ) (c > (1 : ℚ)), StrictMono n → (∀ k, c ≤ n (k+1) / n k) →
    Irrational (∑' k, 1 / (Nat.fib <| n k)) := JSP230.erdos_267

-- Check the proof graph independently of source names on disk.
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := [`JSP230.erdos_267]
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  repeat
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      if let some idx := env.getModuleIdxFor? n then
        let mod := env.header.moduleNames[idx.toNat]!
        if mod.getRoot != `JSP230 then continue
      used := used.insert n
      todo := ci.getUsedConstantsAsSet.toList ++ todo
  for n in [`Research.erdos_problem_267, `Research.irrational_reciprocal_fib_of_ratio_gap,
            `Research.boundedOrder_scaledGolden_contradiction,
            `Research.exists_complete_selected_dyadic_tail_of_pair_of_unboundedOrder] do
    if env.contains n then throwError "Unexpected upstream declaration {n}"
  for n in [`JSP230.no_rectangle, `JSP230.isolate, `JSP230.no_record,
            `JSP230.common_odd_multiple, `JSP230.double_step, `JSP230.extract,
            `Research.selected_sandwiched_mismatch_pair_obstruction,
            `Research.irrational_of_covered_config_finite_remainder] do
    unless used.contains n do throwError "Missing proof dependency {n}"
  logInfo "Proof graph checked. Both replacement arguments are used and upstream endpoints are absent."
