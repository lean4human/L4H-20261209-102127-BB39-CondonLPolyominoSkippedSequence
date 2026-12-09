import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Lattice.Nat

/-!
The definitions follow *Polyomino Density*, arXiv:2608.29231v1, §§1, 2.1, 4.4 and 6.3.
Adapted from TrureTuring's `LPolyominoSkippedSequence` (Apache-2.0).
-/

open scoped Classical

abbrev CondonLPolyomino.Cell := ℤ × ℤ

/-- The bottom row starts at `(0, 0)` and the top cell is at `(0, 1)`. -/
def CondonLPolyomino.shape (n : ℕ) : Finset Cell :=
  ((Finset.range (n - 1)).image fun i : ℕ => ((i : ℤ), (0 : ℤ))) ∪ {(0, 1)}

def CondonLPolyomino.adjacent (p q : Cell) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
    (p.2 + 1 = q.2 ∧ p.1 = q.1) ∨ (q.2 + 1 = p.2 ∧ p.1 = q.1)

/-- Two cells of a nonempty board can be joined by an edge path inside the board. -/
def CondonLPolyomino.isBoard (P : Finset Cell) : Prop :=
  P.Nonempty ∧ ∀ c ∈ P, ∀ c' ∈ P,
    Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ adjacent a b) c c'

/-- Candidate translations are cell differences, filtered by containment of the copy. -/
noncomputable def CondonLPolyomino.instances (P p : Finset Cell) : Finset Cell := by
  classical
  exact (P.biUnion fun u => p.image fun c => u - c).filter fun v => ∀ c ∈ p, c + v ∈ P

noncomputable def CondonLPolyomino.instanceMinimum (p : Finset Cell) (N : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ P : Finset Cell, isBoard P ∧ N ≤ (instances P p).card ∧ P.card = s}

/-- The source sequence starts at position one. -/
noncomputable def CondonLPolyomino.skipped (x k : ℕ) : ℕ :=
  if h : k ≤ 1 then x else
    skipped x (k - 1) +
      if ∃ (i : ℕ) (_hi : 1 ≤ i ∧ i < k), skipped x i = k then 1 else 2
termination_by k
decreasing_by all_goals omega

/-- Condon, Dugan, Goldman and Williams, arXiv:2608.29231v1, §6.3, p. 28. -/
def wishpool_target_prop : Prop :=
  ∀ n N : ℕ, 3 ≤ n → 1 ≤ N →
    CondonLPolyomino.instanceMinimum (CondonLPolyomino.shape n) N =
      CondonLPolyomino.skipped n N
