import Orbit
namespace Orbit

-- Each factor is scaled by eight in the data. The three coefficients
-- taking integer matrices to those scaled factors must multiply to 512.
def Converts (A B C : Q) : Prop :=
  ∃ (a b c : ℚ) (L M N : Z), a*b*c = 512 ∧
    A = a • lift L ∧ B = b • lift M ∧ C = c • lift N

theorem rotation {A B C : Q} (h : Converts A B C) : Converts B C A := by
  obtain ⟨a,b,c,L,M,N,hp,ha,hb,hc⟩ := h
  exact ⟨b,c,a,M,N,L,by rw [← hp]; ring,hb,hc,ha⟩

theorem cyclicFit (A B C : Z) (X Y Z' U V W : Q)
    (hy : V*Y = 1) (hz : W*Z' = 1)
    (h : Converts (X*lift A*V) (Y*lift B*W) (Z'*lift C*U)) :
    Fits X U (A*B*C) := by
  obtain ⟨a,b,c,L,M,N,hp,ha,hb,hc⟩ := h
  refine ⟨L*M*N, ?_⟩
  rw [lift_mul,lift_mul, ← sandwich _ _ _ _ _ _ _ _ _ hy hz,ha,hb,hc]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,lift_mul,← mul_assoc,hp]
  rw [show c*b*a = 512 by rw [← hp]; ring]

def ConvertsAt (X Y Z' U V W : Q) (i : Nat) :=
  let t := factors[i]?.getD []
  Converts (X*lift (mat t)*V) (Y*lift (mat (t.drop 16))*W) (Z'*lift (mat (t.drop 32))*U)

theorem orbit_bound (keep : Nat → Bool) (X Y Z' U V W : Q)
    (hx : U*X = 1) (hy : V*Y = 1) (hz : W*Z' = 1)
    (h : ∀ i, keep i = true → ConvertsAt X Y Z' U V W i) :
    ((List.range 48).filter keep).length + (stars.filter fun s => keep s.1).length ≤ 32 := by
  apply atMost32 keep (fun d => if d then Y else X) (fun d => if d then V else U)
  · intro d
    cases d
    · exact hx
    · exact hy
  intro i hi d
  have ht := h i hi
  unfold ConvertsAt at ht
  dsimp only at ht
  cases d
  · exact cyclicFit _ _ _ _ _ _ _ _ _ hy hz ht
  · exact cyclicFit _ _ _ _ _ _ _ _ _ hz hx (rotation ht)

def bxor (a b : ℤ) := a + b - 2*a*b

theorem lowXor (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    bxor a b = (if a = b then 0 else 1) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

theorem mulGate (a b c d : ℤ) :
    4 ∣ (a+2*b)*(c+2*d) - (a*c+2*bxor (b*c) (a*d)) := by
  refine ⟨b*d+b*c*(a*d), ?_⟩
  unfold bxor
  ring

theorem addGate (a b c d : ℤ) :
    4 ∣ (a+2*b)+(c+2*d) - (bxor a c+2*bxor (bxor b d) (a*c)) := by
  refine ⟨b*d+(bxor b d)*(a*c), ?_⟩
  unfold bxor
  ring
end Orbit
