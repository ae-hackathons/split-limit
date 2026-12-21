import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace Tight
open Matrix

-- Counts on the seven nonzero points of a binary three-space.
theorem incidence (n : ℕ) (h : 7*8 ≤ 4*n) : 14 ≤ n := by omega

theorem multiplicity (m : ℕ) (h : 4*8 = 2*14 + 2*m) : m = 2 := by omega

-- The seven weights are indexed by 001,...,111. The variables count
-- occurrences of nonzero linear functionals, in that same order.
set_option maxHeartbeats 3000000 in
theorem tight_plane (a b c d e f g : ℕ) (h : a+b+c+d+e+f+g ≤ 15)
    (i : 8 ≤ a+c+e+g) (j : 8 ≤ b+c+f+g) (k : 8 ≤ a+b+e+f)
    (l : 8 ≤ d+e+f+g) (m : 8 ≤ a+c+d+f) (n : 8 ≤ b+c+d+e) (o : 8 ≤ a+b+d+g) :
    let A := a+c+e+g
    let B := b+c+f+g
    let C := a+b+e+f
    let D := d+e+f+g
    let E := a+c+d+f
    let F := b+c+d+e
    let G := a+b+d+g
    A+B+C=24 ∨ A+D+E=24 ∨ A+F+G=24 ∨ B+D+F=24 ∨ B+E+G=24 ∨
      C+D+G=24 ∨ C+E+F=24 := by
  dsimp
  omega

theorem groups (a b c : ℕ) (x : a+b=8) (y : a+c=8) (z : b+c=8) :
    a=4 ∧ b=4 ∧ c=4 := by omega

theorem subset_sizes (p q r : ℕ) (a : 5 ≤ p+q+r) (b : p+q ≤ r+3)
    (c : p+r ≤ q+3) (d : q+r ≤ p+3) :
    1 ≤ p ∧ p ≤ 3 ∧ 1 ≤ q ∧ q ≤ 3 ∧ 1 ≤ r ∧ r ≤ 3 := by omega

variable {K : Type} [Field K]
abbrev Sq (K : Type) := Matrix (Fin 8) (Fin 8) K

theorem duality (B C U : Sq K) (h : U * (B * C.transpose) = 1) :
    C.transpose * U * B = 1 := by
  rw [← Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc]
  exact Matrix.mul_eq_one_comm.mp h

theorem shared_columns (B : Matrix (Fin 8) (Fin 3) K)
    (P Q : Matrix (Fin 3) (Fin 8) K) :
    (Matrix.fromCols (B*P) (B*Q)).rank ≤ 3 := by
  rw [← Matrix.mul_fromCols]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_le_card_width B |>.trans (by simp))


-- Rank cannot increase by more than the number of extra columns.
theorem gap_bound {n k : ℕ} (B : Matrix (Fin 64) (Fin n) K)
    (U : Matrix (Fin 64) (Fin k) K)
    (L : Matrix (Fin n ⊕ Fin k) (Fin 8) K) :
    (Matrix.fromCols B (Matrix.fromCols B U * L)).rank ≤ B.rank + k := by
  let I : Matrix (Fin n ⊕ Fin k) (Fin n) K :=
    Matrix.fromRows 1 0
  have h : Matrix.fromCols B U * I = B := by
    simp [I, Matrix.fromCols_mul_fromRows]
  have e : Matrix.fromCols B (Matrix.fromCols B U * L) =
      Matrix.fromCols B U * Matrix.fromCols I L := by rw [Matrix.mul_fromCols, h]
  rw [e]
  apply le_trans (Matrix.rank_mul_le_left _ _)
  have r : Set.range (Matrix.fromCols B U).col = Set.range B.col ∪ Set.range U.col := by
    ext x
    constructor
    · rintro ⟨i | j,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr j,rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols,r,Submodule.span_union]
  apply le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols]
  exact Nat.add_le_add_left (Matrix.rank_le_card_width U |>.trans (by simp)) _

-- A binary invertible 2 by 2 change of basis gives one of three
-- unordered pairs of rank-one projectors. Store just the first projector.
def projector (a b c d : Bool) := (a && d, a && b, c && d, c && b)
theorem basis_choices :
    ∀ a b c d : Bool, (a && d) ≠ (b && c) →
    projector a b c d ∈ [(true,false,false,false),(false,false,false,true),
      (true,true,false,false),(false,true,false,true),
      (true,false,true,false),(false,false,true,true)] := by decide
end Tight
