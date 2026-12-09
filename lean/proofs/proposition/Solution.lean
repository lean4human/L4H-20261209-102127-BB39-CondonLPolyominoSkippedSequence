-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.Combinatorics.Polyomino.LPolyominoSkippedSequence

open D5.S3.Combinatorics.Polyomino.LPolyominoSkippedSequence

private theorem condonLPolyomino_skipped_eq (x k : ℕ) :
    CondonLPolyomino.skipped x k = skip x k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k ≤ 1
    · rw [CondonLPolyomino.skipped, dif_pos hk, skip, dif_pos hk]
    · have earlier_eq :
          (∃ (i : ℕ) (_hi : 1 ≤ i ∧ i < k), CondonLPolyomino.skipped x i = k) ↔
            (∃ (i : ℕ) (_hi : 1 ≤ i ∧ i < k), skip x i = k) := by
        constructor
        · rintro ⟨i, hi, hval⟩
          exact ⟨i, hi, (ih i hi.2).symm.trans hval⟩
        · rintro ⟨i, hi, hval⟩
          exact ⟨i, hi, (ih i hi.2).trans hval⟩
      conv_lhs => rw [CondonLPolyomino.skipped, dif_neg hk]
      conv_rhs => rw [skip, dif_neg hk]
      exact congrArg₂ Nat.add (ih (k - 1) (by omega)) (if_congr earlier_eq rfl rfl)

theorem wishpool_solution : wishpool_target_prop := by
  intro n N hn hN
  rw [condonLPolyomino_skipped_eq]
  exact result n N hn hN
