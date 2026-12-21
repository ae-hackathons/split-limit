import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Basic

/-! Algebra behind the parity filters. A probe is an integer trilinear
functional. Its coefficients reduce to the separating row over F₂. -/
namespace Barrier
variable {V : Type} [AddCommGroup V]

structure Probe (V : Type) [AddCommGroup V] where
  f : V → V → V → ℤ
  left : ∀ a b c d, f (a+b) c d = f a c d + f b c d
  mid : ∀ a b c d, f a (b+c) d = f a b d + f a c d
  right : ∀ a b c d, f a b (c+d) = f a b c + f a b d

variable (P : Probe V)

def Tangent (a b c : V) : Prop :=
  (∀ x, 2 ∣ P.f x b c) ∧ (∀ y, 2 ∣ P.f a y c) ∧ (∀ z, 2 ∣ P.f a b z)

theorem expansion (a b c x y z : V) :
    P.f (a+(x+x)) (b+(y+y)) (c+(z+z)) =
    P.f a b c + 2 * (P.f x b c + P.f a y c + P.f a b z) +
    4 * (P.f x y c + P.f x b z + P.f a y z + 2 * P.f x y z) := by
  simp only [P.left, P.mid, P.right]
  ring

theorem stable {a b c : V} (h : Tangent P a b c) (x y z : V) :
    4 ∣ P.f (a+(x+x)) (b+(y+y)) (c+(z+z)) - P.f a b c := by
  obtain ⟨p,hp⟩ := h.1 x
  obtain ⟨q,hq⟩ := h.2.1 y
  obtain ⟨r,hr⟩ := h.2.2 z
  rw [expansion,hp,hq,hr]
  omega

theorem split (a u b c : V)
    (hb : ∀ x z, 2 ∣ P.f x b z) (hc : ∀ x y, 2 ∣ P.f x y c)
    (x y z x' y' z' : V) :
    4 ∣ P.f (u+(x+x)) (b+(y+y)) (c+(z+z)) +
      P.f (a-u+(x'+x')) (b+(y'+y')) (c+(z'+z')) - P.f a b c := by
  have h (v : V) : Tangent P v b c := ⟨fun t => hb t c,hc v,hb v⟩
  have h₁ := stable P (h u) x y z
  have h₂ := stable P (h (a-u)) x' y' z'
  have h₃ := P.left u (a-u) b c
  rw [add_sub_cancel] at h₃
  omega

theorem zeroTerm (x y z : V) (h : 2 ∣ P.f x y z) :
    4 ∣ P.f (x+x) y z := by
  rw [P.left]
  omega

open Finset
variable {ι : Type} [Fintype ι]

theorem family (a b c x y z : ι → V) (h : ∀ i, Tangent P (a i) (b i) (c i)) :
    4 ∣ (∑ i, P.f (a i+(x i+x i)) (b i+(y i+y i)) (c i+(z i+z i))) -
      ∑ i, P.f (a i) (b i) (c i) := by
  rw [← sum_sub_distrib]
  exact dvd_sum fun i _ => stable P (h i) _ _ _

-- Integer coefficients with the same parity can be interchanged
-- against even probe values, even when their signs differ.
theorem inside (a b v : ι → ℤ) (ha : ∀ i, 2 ∣ a i - b i) (hv : ∀ i, 2 ∣ v i) :
    4 ∣ (∑ i, a i * v i) - ∑ i, b i * v i := by
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  obtain ⟨p,hp⟩ := ha i
  obtain ⟨q,hq⟩ := hv i
  rw [← sub_mul, hp, hq]
  exact ⟨p*q, by ring⟩

theorem obstruction (target old proposed : ℤ) (e : ¬ 4 ∣ old-target)
    (stableCost : 4 ∣ proposed-old) : ¬ 4 ∣ proposed-target := by
  omega

-- A projection fixing the original first factors and killing the
-- outlying first factor gives a four-term decomposition.
theorem project {W : Type} [AddCommGroup W] (p : W →+ W)
    (old new : ι → W) (extra : W)
    (fixed : ∀ i, p (old i) = old i) (killed : p extra = 0)
    (h : (∑ i, old i) = (∑ i, new i) + extra) :
    (∑ i, old i) = ∑ i, p (new i) := by
  have hp := congrArg p h
  simpa only [map_add,map_sum,fixed,killed,add_zero] using hp

-- Contracting with a functional detecting an outside factor gives
-- a subset sum in the pair space.
theorem isolate {W : Type} [AddCommGroup W] (q : W →+ W)
    (old new : ι → W) (extra : W)
    (killed : ∀ i, q (old i) = 0) (fixed : q extra = extra)
    (h : (∑ i, old i) = (∑ i, new i) + extra) :
    extra = -(∑ i, q (new i)) := by
  have hp := congrArg q h
  simp only [map_add,map_sum,killed,fixed,sum_const_zero] at hp
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hp.symm)
end Barrier
