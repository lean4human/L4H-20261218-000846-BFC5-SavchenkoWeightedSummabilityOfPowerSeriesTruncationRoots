-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne

open D5.S3.Analytic.PowerSeries.SavchenkoConjectureOne

theorem wishpool_solution : wishpool_target_prop := by
  intro f hf h0 hs hmass hsupp m θ hm hfm hbefore hroot α hα
  have hmassShift : tsum (fun k : ℕ => f (k + 1)) = tsum f := by
    simpa [h0] using hs.sum_add_tsum_nat_add 1
  have hmassAll : tsum f ≤ 1 := hmassShift ▸ hmass
  have existsPositive : ∃ k : ℕ, 0 < f k := ⟨m, hfm⟩
  have hfirst : firstPositive f hsupp = m := by
    change Nat.find existsPositive = m
    refine (Nat.find_eq_iff existsPositive).2 ⟨hfm, ?_⟩
    intro k hk
    simpa only [hbefore k hk] using (lt_irrefl (0 : ℝ))
  have htheta (n : ℕ) (hn : m ≤ n) : theta f n = θ n := by
    classical
    let sectionValue (x : ℝ) : ℝ :=
      Finset.sum (Finset.range (n + 1)) (fun k => f k * x ^ k)
    let isRoot (t : ℝ) : Prop := 0 < t ∧ sectionValue (1 + t) = 1
    have hex : ∃ t, isRoot t := ⟨θ n, hroot n hn⟩
    have hchoose : theta f n = Classical.choose hex := by
      change (if h : ∃ t, isRoot t then Classical.choose h else 0) = Classical.choose hex
      rw [dite_eq_left hex]
    have hchosen : 0 < theta f n ∧ sectionValue (1 + theta f n) = 1 := by
      rw [hchoose]
      exact Classical.choose_spec hex
    have hgiven : 0 < θ n ∧ sectionValue (1 + θ n) = 1 := hroot n hn
    have hstrict : StrictMonoOn sectionValue (Set.Ici 0) := by
      intro x hx y _ hxy
      change 0 ≤ x at hx
      dsimp only [sectionValue]
      exact Finset.sum_lt_sum
        (fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le k) (hf k))
        ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hm.ne') hfm⟩
    have hbase : 1 + theta f n = 1 + θ n :=
      hstrict.injOn
        (show 0 ≤ 1 + theta f n from add_nonneg zero_le_one hchosen.1.le)
        (show 0 ≤ 1 + θ n from add_nonneg zero_le_one hgiven.1.le)
        (hchosen.2.trans hgiven.2.symm)
    exact add_left_cancel hbase
  have hcanonical := conjecture_one hf h0 hs hmassAll hsupp hα
  change Summable (fun j : ℕ =>
    ((j + firstPositive f hsupp : ℕ) : ℝ) ^ α * theta f (j + firstPositive f hsupp)) ↔
      _ at hcanonical
  rw [hfirst] at hcanonical
  have hsequence :
      (fun j : ℕ => ((j + m : ℕ) : ℝ) ^ α * theta f (j + m)) =
        (fun j : ℕ => ((j + m : ℕ) : ℝ) ^ α * θ (j + m)) := by
    funext j
    rw [htheta (j + m) (by omega)]
  rw [hsequence] at hcanonical
  exact hcanonical
