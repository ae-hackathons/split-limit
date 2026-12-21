import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Orbit
open Matrix
abbrev Z := Matrix (Fin 4) (Fin 4) ℤ
abbrev Q := Matrix (Fin 4) (Fin 4) ℚ

def lift (A : Z) : Q := A.map (Int.castRingHom ℚ)

theorem lift_mul (A B : Z) : lift (A*B) = lift A * lift B := Matrix.map_mul

theorem lift_tr (A : Z) : (lift A).trace = (A.trace : ℚ) := by
  simp [lift, Matrix.trace, Matrix.diag]

theorem sandwich (A B C X Y Z' U V W : Q)
    (hy : V*Y = 1) (hz : W*Z' = 1) :
    (X*A*V)*(Y*B*W)*(Z'*C*U) = X*(A*B*C)*U := by
  simp only [mul_assoc, ← mul_assoc V Y, ← mul_assoc W Z', hy, hz, one_mul]

theorem invariant (P R X Y : Q) (h : Y*X = 1) :
    ((X*P*Y)*(X*R*Y)).trace = (P*R).trace := by
  rw [show (X*P*Y)*(X*R*Y) = X*(P*R)*Y by
    simp only [mul_assoc, ← mul_assoc Y X, h, one_mul]]
  rw [Matrix.trace_mul_cycle,h,one_mul]

-- The matrices are stored with denominator 8, so a cyclic product has scale 512.
def Fits (X Y : Q) (P : Z) :=
  ∃ A : Z, X * lift P * Y = (512 : ℚ) • lift A

theorem incompatible (P R : Z) (X Y : Q) (h : Y*X = 1)
    (half : (P*R).trace = 131072) : ¬ (Fits X Y P ∧ Fits X Y R) := by
  rintro ⟨⟨A,ha⟩,⟨B,hb⟩⟩
  have t := invariant (lift P) (lift R) X Y h
  rw [ha,hb,smul_mul_assoc,mul_smul_comm,← lift_mul,← lift_mul,
    trace_smul,trace_smul,lift_tr,lift_tr,half] at t
  have u : 2 * (A*B).trace = 1 := by
    apply (Int.cast_inj (α := ℚ)).mp
    simp only [smul_eq_mul] at t
    push_cast at *
    linarith
  omega

def mat (v : List ℤ) : Z := Matrix.of fun i j => v[4*i.val+j.val]?.getD 0

set_option maxHeartbeats 4000000 in
def factors : List (List ℤ) := [
  [-8, 8, 8, 8, -8, 8, 8, 8, 8, -8, -8, -8, -8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, 0, 0, 2, -2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 2, -2],
  [-8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 0, 8, 0, 8, 0, -8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0],
  [0, 0, 8, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4, 0, 4, 0, 4, 0, 0, 0, 0],
  [0, 0, -8, -8, 0, 0, -8, -8, 0, 0, 8, -8, 0, 0, 8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 8, 0, -8, 0, 0, 0, 0, 0, -4, -4, 0, 0, 2, 2, 2, 2, 2, 2, -2, -2],
  [-8, -8, -8, 8, 8, 8, 8, -8, -8, -8, -8, 8, -8, -8, -8, 8, 8, 0, -8, -8, 8, 0, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2],
  [8, 8, -8, 8, -8, -8, 8, -8, -8, -8, 8, -8, 8, 8, -8, 8, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 8, 0, 8, 0, 2, 0, -2, 0, -2, 0, 2, 0, 2, 0, -2, 0, 0, 0, 0],
  [0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, -4, 0, 4, 0],
  [-8, -8, -8, 8, 8, 8, 8, -8, -8, -8, -8, 8, 8, 8, 8, -8, 8, 0, 0, -8, 0, 0, 0, 0, 8, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2],
  [0, 0, 8, 8, 0, 0, -8, -8, 8, -8, 0, 0, 8, -8, 0, 0, -8, -8, 8, 8, 8, 8, -8, -8, 8, -8, -8, -8, 8, -8, -8, -8, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1],
  [8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, -8, -8, -8, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0],
  [-8, -8, -8, 8, 8, 8, 8, -8, 8, 8, 8, -8, -8, -8, -8, 8, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, -8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0],
  [0, 8, 0, 8, -8, 0, 8, 0, 0, 8, 0, 8, -8, 0, 8, 0, -8, -8, -8, 8, 8, -8, -8, -8, 8, 8, 8, -8, 8, -8, -8, -8, 2, 0, 2, 0, -2, 0, -2, 0, 1, 1, 1, 1, 1, -1, 1, -1],
  [0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 8, 0, -8, -8, 0, 0, 0, 0, -8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4, 0, 4, 0, 4, 0, 0, 0, 0, 0],
  [0, 0, 8, 0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, -8, 0, -8, 0, 8, 0, 0, 0, 0, 0, 4, 4, 0, 0, -4, -4, 0, 0, 0, 0, 0, 0],
  [-8, 0, -8, 0, -8, 0, 8, 0, 8, 0, 8, 0, -8, 0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 2, -2, -2, -2, -2, -2, 2, -2, 2, 2, -2, 2, 2, -2, -2, -2],
  [-8, -8, 8, -8, 8, 8, -8, 8, -8, -8, 8, -8, 8, 8, -8, 8, 8, 0, 0, -8, 0, 0, 0, 0, -8, 0, 0, 8, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0],
  [8, 8, 0, 0, 8, 8, 0, 0, -8, 8, 0, 0, -8, 8, 0, 0, 0, -8, -8, 0, 8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, -2, -2, 2, 2, 2, 2, 2, 2],
  [-8, 8, 8, 8, -8, 8, 8, 8, 8, -8, -8, -8, 8, -8, -8, -8, 0, 0, 0, 0, 8, 0, -8, 0, 0, 0, 0, 0, 8, 0, -8, 0, 0, 2, 0, -2, 0, -2, 0, 2, 0, 0, 0, 0, 0, 2, 0, -2],
  [0, 8, 0, 8, -8, 0, 8, 0, 0, -8, 0, -8, 8, 0, -8, 0, 8, -8, -8, -8, 8, 8, -8, 8, -8, 8, 8, 8, 8, 8, -8, 8, 0, -2, 0, 2, 0, 2, 0, -2, -1, -1, 1, 1, 1, -1, -1, 1],
  [-8, 8, -8, -8, -8, 8, -8, -8, 8, -8, 8, 8, 8, -8, 8, 8, 0, 0, 0, 0, -8, 0, 8, 0, 0, 0, 0, 0, 8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0],
  [0, 0, 8, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 4, -4, 0, 0, 0, 0],
  [8, 0, 8, 0, 0, -8, 0, 8, 8, 0, 8, 0, 0, -8, 0, 8, 8, 8, 8, -8, -8, 8, 8, 8, 8, 8, 8, -8, 8, -8, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, -1, -1, -1, -1],
  [0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, 0, 8, 0, -8, -8, 0, 0, 0, 0, 8, 0, -8, -8, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, -4, 0, 4],
  [8, -8, 8, 8, -8, 8, -8, -8, 8, -8, 8, 8, 8, -8, 8, 8, 8, 0, -8, -8, -8, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0],
  [8, 8, 0, 0, -8, -8, 0, 0, 0, 0, 8, -8, 0, 0, 8, -8, 8, 8, -8, -8, 8, 8, -8, -8, -8, 8, 8, 8, 8, -8, -8, -8, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1],
  [8, -8, 8, 8, 8, -8, 8, 8, 8, -8, 8, 8, -8, 8, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, -8, -8, 0, -8, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0],
  [0, 8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, -8, -8, 0, 0, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 0, 0, 0, 0, 0, 0, -4, -4, 0, 0, 0, 0],
  [0, 0, -8, -8, 0, 0, -8, -8, -8, 8, 0, 0, 8, -8, 0, 0, -8, 8, 8, 8, 8, -8, -8, -8, -8, -8, -8, -8, -8, -8, -8, -8, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1],
  [8, -8, -8, -8, -8, 8, 8, 8, -8, 8, 8, 8, -8, 8, 8, 8, 0, -8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, -2, 2, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0],
  [0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, -8, 0, 0, 8, 8, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, -4, -4, 0, 0],
  [0, 8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 8, 0, 0, -8, -8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0],
  [-8, 0, -8, 0, 0, 8, 0, -8, 8, 0, 8, 0, 0, -8, 0, 8, -8, 8, 8, 8, -8, -8, 8, -8, -8, 8, 8, 8, 8, 8, -8, 8, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, -1, -1, 1, 1],
  [-8, -8, 8, -8, 8, 8, -8, 8, 8, 8, -8, 8, 8, 8, -8, 8, 0, -8, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, -2, -2, 0, 0, 2, 2, 0, 0, 0, 0],
  [0, 0, 8, 8, 0, 0, -8, -8, 0, 0, -8, 8, 0, 0, 8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, -8, 0, -8, 0, -8, 0, 0, 0, 0, 0, 0, -4, 4, 2, -2, 2, -2, -2, 2, 2, -2],
  [8, 8, 0, 0, 8, 8, 0, 0, 0, 0, 8, -8, 0, 0, -8, 8, 8, -8, -8, -8, 8, -8, -8, -8, 8, 8, 8, 8, -8, -8, -8, -8, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1],
  [8, -8, 8, 8, 8, -8, 8, 8, 8, -8, 8, 8, 8, -8, 8, 8, 0, -8, -8, 0, 0, 0, 0, 0, 0, -8, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0],
  [0, -8, 0, 0, 0, -8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, -8, -8, -8, 0, 0, 0, 0, 0, -8, -8, -8, 0, 4, 0, -4, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0],
  [0, 8, 0, 8, 0, 8, 0, -8, 0, 8, 0, 8, 0, -8, 0, 8, 0, 0, 0, 0, 8, 0, -8, -8, 0, 0, 0, 0, 0, -8, -8, -8, -2, 2, -2, -2, 2, 2, 2, -2, -2, 2, -2, -2, -2, -2, -2, 2],
  [0, -8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, -4, 0, 4, 0, 0, 0, 0, 0, -4, 0, 4, 0, 0, 0, 0, 0],
  [8, 8, 0, 0, -8, -8, 0, 0, -8, 8, 0, 0, 8, -8, 0, 0, -8, 0, 0, 8, 0, -8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0, -2, 2, 2, -2, -2, 2, -2, 2],
  [8, -8, -8, -8, 8, -8, -8, -8, 8, -8, -8, -8, 8, -8, -8, -8, 0, 8, 8, 0, 0, 0, 0, 0, 0, -8, -8, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0],
  [0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, -8, 8, 0, 0, -8, 0, 0, 0, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, 0, -4, 4],
  [-8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4],
  [8, 0, 8, 0, 8, 0, -8, 0, 8, 0, 8, 0, -8, 0, 8, 0, -8, 0, 8, 8, 0, 0, 0, 0, 0, -8, -8, -8, 0, 0, 0, 0, -2, 2, -2, -2, -2, -2, -2, 2, 2, 2, 2, -2, -2, 2, -2, -2],
  [-8, -8, 8, -8, -8, -8, 8, -8, 8, 8, -8, 8, -8, -8, 8, -8, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, -2, -2, 0, 0, 2, 2, 0, 0, -2, -2, 0, 0, 0, 0, 0, 0],
  [8, 8, 8, -8, 8, 8, 8, -8, 8, 8, 8, -8, -8, -8, -8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, -8, -8, 0, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0],
  [-8, 0, 0, 0, -8, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 8, 0, -8, 0, 8, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
  [0, 8, 0, 8, 0, 8, 0, -8, 0, -8, 0, -8, 0, 8, 0, -8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 2, -2, -2, -2, 2, 2, -2, 2, 2, -2, -2, -2, -2, -2, 2, -2]
]

def proj (i : Nat) (rot : Bool) : Z :=
  let u := factors[i]?.getD []
  let a := mat u
  let b := mat (u.drop 16)
  let c := mat (u.drop 32)
  if rot then b*c*a else a*b*c

def stars : List (Nat × Nat × Nat) :=
  [(3,12,6),(8,7,36),(11,45,29),(14,26,4),(16,19,9),(18,30,20),
   (21,23,46),(24,40,22),(27,15,5),(31,32,25),(33,38,17),(34,10,2),
   (37,1,41),(39,42,35),(43,13,44),(47,28,0)]

def clash (i j : Nat) : Bool :=
  decide ((proj i false * proj j false).trace = 131072) ||
  decide ((proj i true * proj j true).trace = 131072)

def valid (s : Nat × Nat × Nat) := clash s.1 s.2.1 && clash s.1 s.2.2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem certificate : stars.all valid = true := by decide +kernel

def unpack (s : Nat × Nat × Nat) := [s.1,s.2.1,s.2.2]

theorem partition : (stars.flatMap unpack).Perm (List.range 48) := by
  decide +kernel

def IntegralPair (X Y : Bool → Q) (i : Nat) :=
  ∀ d, Fits (X d) (Y d) (proj i d)

theorem conflict {i j : Nat} (h : clash i j = true) (X Y : Bool → Q)
    (hinv : ∀ d, Y d * X d = 1) (hi : IntegralPair X Y i)
    (hj : IntegralPair X Y j) : False := by
  simp only [clash,Bool.or_eq_true,decide_eq_true_eq] at h
  cases h with
  | inl h => exact incompatible _ _ _ _ (hinv false) h ⟨hi false, hj false⟩
  | inr h => exact incompatible _ _ _ _ (hinv true) h ⟨hi true, hj true⟩

theorem countBound (keep : Nat → Bool) (X Y : Bool → Q)
    (hinv : ∀ d, Y d * X d = 1)
    (ok : ∀ i, keep i = true → IntegralPair X Y i)
    (l : List (Nat × Nat × Nat)) (h : l.all valid = true) :
    ((l.flatMap unpack).filter keep).length +
    (l.filter fun s => keep s.1).length ≤ 2*l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.all_cons,Bool.and_eq_true,valid] at h
    specialize ih h.2
    have hh : ((unpack s).filter keep).length + (if keep s.1 then 1 else 0) ≤ 2 := by
      cases hc : keep s.1 with
      | false =>
        simp only [unpack,List.filter_cons,hc,Bool.false_eq_true,if_false]
        cases h₁ : keep s.2.1 <;> cases h₂ : keep s.2.2 <;> simp
      | true =>
        have hn (j : Nat) (hj : clash s.1 j = true) : keep j = false := by
          cases he : keep j with
          | false => rfl
          | true => exact (conflict hj X Y hinv (ok _ hc) (ok _ he)).elim
        simp [unpack,hc,hn _ h.1.1,hn _ h.1.2]
    rw [List.flatMap_cons,List.filter_append,List.length_append,List.filter_cons,
      List.length_cons]
    split <;> simp_all only [List.length_cons,if_true,if_false] <;> omega

theorem atMost32 (keep : Nat → Bool) (X Y : Bool → Q)
    (hinv : ∀ d, Y d * X d = 1)
    (ok : ∀ i, keep i = true → IntegralPair X Y i) :
    ((List.range 48).filter keep).length + (stars.filter fun s => keep s.1).length ≤ 32 := by
  have h := countBound keep X Y hinv ok stars certificate
  rw [(partition.filter keep).length_eq] at h
  exact h

-- A seven-slice binary net. Each product appears on at most four slices.
theorem net_tight (r : ℕ) (w : Fin 7 → ℕ)
    (h : ∀ i, 8 ≤ w i) (cnt : ∑ i, w i ≤ 4 * r) :
    14 ≤ r ∧ (r ≤ 14 → ∀ j, w j = 8) := by
  have lo : ∑ _i : Fin 7, (8 : ℕ) ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => h i
  simp at lo
  constructor
  · omega
  · intro hr j
    by_contra hn
    have hj := h j
    have hs : ∑ _i : Fin 7, (8 : ℕ) < ∑ i, w i :=
      Finset.sum_lt_sum (fun i _ => h i) ⟨j, Finset.mem_univ _, by omega⟩
    simp at hs
    omega

-- Removing an active rank-one summand from a tight invertible slice
-- leaves a singular map. Apply a left inverse to a nonzero kernel vector.
theorem tight_slice {V : Type} [AddCommGroup V] (M N : V → V)
    (inv : ∀ x, N (M x) = x) (nz : N 0 = 0)
    (b : V) (c : V → Bool) (x : V) (hx : x ≠ 0)
    (kernel : M x = if c x then b else 0) : c (N b) = true := by
  have h := inv x
  rw [kernel] at h
  cases ht : c x with
  | true => simp [ht] at h; rw [h, ht]
  | false => simp [ht, nz] at h; exact (hx h.symm).elim

end Orbit
