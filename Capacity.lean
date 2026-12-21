import Transport
namespace Capacity
open Finset

-- With m visible forms on a four-dimensional test space.
theorem budget (m : Four.V → ℤ) (zero : m 0 = 0) :
    ∑ x : Four.V, Four.weight m x = 8 * ∑ a, m a := by
  have h := Four.transform m zero 0
  have one (x : Four.V) : Four.sign x 0 = 1 := by simp [Four.sign,Four.dot]
  simpa [one] using h

-- Occupants outside a fixed three-space belong to exactly one of its
-- 31 nonzero quotient classes. A lower estimate m for the occupancy is enough.
theorem total_bound (outside cap : Fin 31 → ℤ) (inside m : ℤ)
    (hm : m ≤ inside)
    (size : inside + ∑ i, outside i = 16)
    (safe : ∀ i, outside i + inside ≤ cap i + 3) :
    16 - m ≤ (∑ i, cap i) - 31 * (m - 3) := by
  have h := sum_le_sum (s := (univ : Finset (Fin 31)))
    (f := fun i => outside i + inside) (g := fun i => cap i + 3)
    (fun i _ => safe i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  omega

-- Each nonzero dual slice sees 16 cosets in the quotient.
theorem slice_bound (outside cap : Fin 16 → ℤ) (inside m r : ℤ)
    (hm : m ≤ inside) (rank : r ≤ ∑ i, outside i)
    (safe : ∀ i, outside i + inside ≤ cap i + 3) :
    r ≤ (∑ i, cap i) - 16 * (m - 3) := by
  have h := sum_le_sum (s := (univ : Finset (Fin 16)))
    (f := fun i => outside i + inside) (g := fun i => cap i + 3)
    (fun i _ => safe i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  omega

theorem four_possible (outside cap : ℤ) (hu : 0 ≤ outside)
    (h : outside + 4 ≤ cap + 3) : 1 ≤ cap := by omega

-- A doubled mask leaves 14 other positions. For each of them the
-- two-element classes of its 13 neighbors must fit, plus the base plane.
theorem neighbors (size : ℕ) (h : 3 + 2 * (16-3) ≤ size) : 29 ≤ size := by omega

-- A separating linear functional excludes any lift in the extra B coordinate.
theorem no_lift {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (L : V →ₗ[F] F) (target : V) (cols : Fin 16 → V) (free : Fin 8 → V)
    (hit : L target = 1) (zero : ∀ i, L (cols i) = 0)
    (ann : ∀ i, L (free i) = 0) (b : Fin 16 → F) (u : Fin 8 → F) :
    target + (∑ i, u i • free i) ≠ ∑ i, b i • cols i := by
  intro eq
  have h := congrArg L eq
  simp [map_sum,hit,zero,ann] at h

theorem limit (k cost : ℕ) (old : k ≤ 27)
    (budget : cost + k ≤ 48) (required : k = 27 → 22 ≤ cost) : k ≤ 26 := by
  by_contra h
  have := required (by omega)
  omega

-- Project C first. In the B coordinate reserved for b0 we have a
-- target plus a correction, with all the original a,c pairs unchanged.
theorem slice_obstruction {F : Type} [Field F]
    (a c : Fin 16 → Fin 8 → F) (b : Fin 16 → F) (t q h u : Fin 8 → F)
    (L : (Fin 8 → Fin 8 → F) →ₗ[F] F)
    (hit : L (fun i k => t i * q k) = 1)
    (zero : ∀ j, L (fun i k => a j i * c j k) = 0)
    (ann : ∀ w : Fin 8 → F, L (fun i k => h i * w k) = 0)
    (slice : ∀ i k, t i * q k + h i * u k = ∑ j, a j i * b j * c j k) :
    False := by
  have eq : (fun i k => t i * q k) + (fun i k => h i * u k) =
      ∑ j, b j • (fun i k => a j i * c j k) := by
    funext i k
    simp only [Pi.add_apply, sum_apply, Pi.smul_apply, smul_eq_mul, slice]
    apply sum_congr rfl
    intro j _
    ring
  have bad := congrArg L eq
  simp only [map_add, hit, ann, map_sum, map_smul, zero, smul_zero, sum_const_zero,
    add_zero] at bad
  exact one_ne_zero bad

-- Restoring one binary rank-one term from any successful shift.
theorem restore {V : Type} [AddCommGroup V] (two : ∀ x : V, x + x = 0)
    (s d : V) (p : Fin 16 → V) (h : s + d = ∑ i, p i) :
    s = d + ∑ i, p i := by
  rw [← h, add_comm s d, ← add_assoc, two, zero_add]
end Capacity
