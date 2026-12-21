import Tight
import Mathlib.Tactic.Ring

namespace Four
open Matrix Finset

-- Remove one summand from a slice with k + 1 active products.
theorem remove_one {K : Type} [Field K] {k : ℕ}
    (M T : Tight.Sq K) (B : Matrix (Fin 8) (Fin k) K)
    (C : Matrix (Fin k) (Fin 8) K) (h : M = T + B*C) :
    (M-T).rank ≤ k := by
  rw [h,add_sub_cancel_left]
  exact (Matrix.rank_mul_le_left _ _).trans (B.rank_le_card_width.trans (by simp))

abbrev V := Fin 16

def dot (x a : V) : ℕ :=
  let z := x.val &&& a.val
  (z + z / 2 + z / 4 + z / 8) % 2

def sign (x a : V) : ℤ := 1 - 2 * (dot x a : ℤ)

set_option maxHeartbeats 5000000 in
theorem character :
    ∀ a b : V, b ≠ 0 →
      (∑ x : V, sign x a * (dot x b : ℤ)) =
        if a = 0 then 8 else if a = b then -8 else 0 := by
  decide +kernel

def weight (m : V → ℤ) (x : V) : ℤ := ∑ b : V, dot x b * m b

theorem transform (m : V → ℤ) (hm : m 0 = 0) (a : V) :
    (∑ x : V, sign x a * weight m x) =
    if a = 0 then 8 * ∑ b : V, m b else -8 * m a := by
  unfold weight
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have aux (b : V) :
      (∑ x : V, sign x a * (dot x b : ℤ) * m b) =
      if a = 0 then 8 * m b else if a = b then -8 * m b else 0 := by
    rw [← Finset.sum_mul]
    by_cases hb : b = 0
    · simp [hb,hm]
    rw [character a b hb]
    split_ifs <;> simp
  simp_rw [aux]
  by_cases ha : a = 0 <;> simp [ha, Finset.mul_sum]

theorem budget (m : V → ℤ) (hm : m 0 = 0) (n : ∑ b : V, m b = 12) :
    ∑ x : V, weight m x = 96 := by
  have h := transform m hm 0
  have one (x : V) : sign x 0 = 1 := by simp [sign,dot]
  simpa [one,n] using h

-- If the missing forms are independent there are four unit patterns.
-- For a repeated form among three independent forms, two unit patterns
-- and zero each have two preimages. Discard the zero direction.
theorem four_hits (hits : ℕ) (h : 4 ≤ hits ∨ 3*2 ≤ hits+1) :
    4 ≤ hits := by omega

theorem excess_budget (m : V → ℤ) (hm : m 0 = 0) (n : ∑ b : V, m b = 12)
    (r : V → ℤ) (h : ∀ x, r x ≤ weight m x) :
    ∑ x, r x ≤ 96 ∧ ∑ x, (weight m x - r x) = 96 - ∑ x, r x := by
  constructor
  · rw [← budget m hm n]
    exact Finset.sum_le_sum fun i _ => h i
  rw [sum_sub_distrib, budget m hm n]

-- A repeated basis vector would saturate all triples containing it.
theorem repetition_impossible (count : ℕ) (reported : count ≤ 336)
    (needed : Nat.choose 7 2 * (7*6*4/6) ≤ count) : False := by
  have h : Nat.choose 7 2 * (7*6*4/6) = 588 := by decide
  omega

theorem extension_impossible {α : Type} [DecidableEq α] (terms basis extras : Finset α)
    (nt : terms.card = 16) (nb : basis.card = 8) (ne : extras.card < 8)
    (cover : terms ⊆ basis ∪ extras) : False := by
  have h := (card_le_card cover).trans (card_union_le basis extras)
  omega

theorem slice_impossible {α : Type} [DecidableEq α] (terms pool : Finset α)
    (active : α → Prop) [DecidablePred active] (r : ℕ)
    (cover : terms ⊆ pool) (needed : r ≤ (terms.filter active).card)
    (short : (pool.filter active).card < r) : False := by
  have h : terms.filter active ⊆ pool.filter active := by
    intro a ha
    have e := mem_filter.mp ha
    exact mem_filter.mpr ⟨cover e.1, e.2⟩
  exact (Nat.not_lt_of_ge (needed.trans (card_le_card h))) short

theorem retained_limit (retained total : ℕ) (h : retained ≤ 32)
    (size : total ≤ 48) (obstruction : retained = 32 → 17 ≤ total - retained) :
    retained ≤ 31 := by
  by_contra hn
  have eq : retained = 32 := by omega
  have := obstruction eq
  omega
end Four
