import Integral
namespace Orbit

def L₀ := mat [2,0,0,1, 0,2,0,1, 0,0,2,1, 0,0,0,1]
def L₁ := mat [2,1,1,1, 0,1,0,0, 0,0,1,0, 0,0,0,1]
def K₀ := mat [1,0,0,-1, 0,1,0,-1, 0,0,1,-1, 0,0,0,2]
def K₁ := mat [1,-1,-1,-1, 0,2,0,0, 0,0,2,0, 0,0,0,2]
def K₂ : Z := (2 : ℤ) • (1 : Z)

def retained := stars.flatMap fun s => [s.2.1,s.2.2]
def large : List Nat := [0,4,5,7,10,15,17,19,23,25,28,32,35,40,44,45]
def da (i : Nat) : ℤ := if i ∈ large then 32 else 16
def dc (i : Nat) : ℤ := if i ∈ large then 8 else 16
def check (n : ℤ) (M : Z) := decide (∀ i j, n ∣ M i j)
def good (i : Nat) : Bool :=
  let t := factors[i]?.getD []
  check (da i) (K₀ * mat t * L₁) &&
  check 16 (K₁ * mat (t.drop 16)) &&
  check (dc i) (K₂ * mat (t.drop 32) * L₀)

theorem length32 : retained.length = 32 ∧ retained.Nodup := by decide +kernel

theorem sizes (i : Nat) : da i * 16 * dc i = 4096 := by
  unfold da dc
  split <;> decide

theorem factors_out (n : ℤ) (M : Z) (h : check n M = true) :
    ∃ U : Z, M = n • U := by
  have h' : ∀ i j, n ∣ M i j := of_decide_eq_true h
  choose u hu using h'
  exact ⟨Matrix.of u, by ext i j; exact hu i j⟩

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 30000 in
theorem construction : retained.all good = true := by decide +kernel
end Orbit
