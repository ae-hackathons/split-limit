import Four
import Mathlib.Tactic.Linarith

namespace Retain
open Finset
variable {F : Type} [Field F] {I J K : Type} [Fintype I] [Fintype J]
-- Functionals on the coefficient spaces of the two selected modes.
def pair {ι : Type} [Fintype ι] (x a : ι → F) := ∑ i, x i * a i
def cut {ι : Type} [Fintype ι] (x a b : ι → F) (i : ι) := b i - a i * pair x b

theorem cut_fixed {ι : Type} [Fintype ι] (x a b : ι → F) (h : pair x b = 0) :
    cut x a b = b := by funext i; simp [cut,h]

theorem cut_zero {ι : Type} [Fintype ι] (x a : ι → F) (h : pair x a = 1) :
    cut x a a = 0 := by funext i; simp [cut,h]

abbrev Tensor (I J K F : Type) := I → J → K → F
def atom (a : I → F) (b : J → F) (c : K → F) : Tensor I J K F :=
  fun i j k => a i * b j * c k

-- Both maps are linear in the tensor. Entries use ordinary sums over F.
def left (x u : I → F) (T : Tensor I J K F) (i : I) (j : J) (k : K) :=
  T i j k - u i * ∑ l, x l * T l j k

def middle (y v : J → F) (T : Tensor I J K F) (i : I) (j : J) (k : K) :=
  T i j k - v j * ∑ l, y l * T i l k

theorem project_atom (x u a : I → F) (y v b : J → F) (c : K → F) :
    middle y v (left x u (atom a b c)) = atom (cut x u a) (cut y v b) c := by
  have h : left x u (atom a b c) = atom (cut x u a) b c := by
    funext i j k
    simp only [left,atom,cut,pair,sub_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [h]
  funext i j k
  simp only [middle,atom,cut,pair,mul_sub,sub_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem project_sum {α : Type} (s : Finset α) (T : α → Tensor I J K F)
    (x u : I → F) (y v : J → F) :
    middle y v (left x u (∑ i ∈ s, T i)) = ∑ i ∈ s, middle y v (left x u (T i)) := by
  have h : left x u (∑ i ∈ s, T i) = ∑ i ∈ s, left x u (T i) := by
    funext i j k
    simp only [left,Finset.sum_apply,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm (s := univ)]
  rw [h]
  funext i j k
  simp only [middle,Finset.sum_apply,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (s := univ)]

omit [Fintype J] in
theorem find_pivot {α : Type} (s : Finset α)
    (a : α → I → F) (b : α → J → F) (c : α → K → F)
    (core : Tensor I J K F) (u x : I → F) (v : J → F) (w : K → F)
    (j : J) (k : K) (hv : v j ≠ 0) (hw : w k ≠ 0)
    (hx : ∑ i, x i * core i j k = 0) (hu : pair x u = 1)
    (h : core + atom u v w = ∑ i ∈ s, atom (a i) (b i) (c i)) :
    ∃ p ∈ s, pair x (a p) ≠ 0 := by
  have contract (a' : I → F) (b' : J → F) (c' : K → F) :
      (∑ i, x i * atom a' b' c' i j k) = pair x a' * b' j * c' k := by
    simp only [atom,pair,sum_mul,mul_assoc]
  by_contra! hn
  have h' := congrArg (fun t : Tensor I J K F => ∑ i, x i * t i j k) h
  simp only [Pi.add_apply,mul_add,sum_add_distrib,hx,contract,hu,zero_add,one_mul,
    Finset.sum_apply,Finset.mul_sum] at h'
  rw [Finset.sum_comm, Finset.sum_eq_zero] at h'
  · exact mul_ne_zero hv hw h'
  · intro p hp
    rw [contract,hn p hp,zero_mul,zero_mul]

-- The singleton step: a decomposition of core plus one leaf gives
-- a decomposition of core with one fewer term. x,y isolate that leaf.
theorem delete_pivot {α : Type} [DecidableEq α] (s : Finset α) (p : α) (hp : p ∈ s)
    (a : α → I → F) (b : α → J → F) (c : α → K → F)
    (core : Tensor I J K F) (u x : I → F) (v y : J → F) (w : K → F)
    (hx : ∀ j k, ∑ i, x i * core i j k = 0)
    (hy : ∀ i k, ∑ j, y j * core i j k = 0)
    (hit : pair x (a p) = 1) (leaf : pair y v = 1)
    (h : core + atom u v w = ∑ i ∈ s, atom (a i) (b i) (c i)) :
    core = ∑ i ∈ s.erase p, atom (cut x (a p) (a i)) (cut y v (b i)) (c i) := by
  have hc : left x (a p) (core + atom u v w) = core + left x (a p) (atom u v w) := by
    funext i j k
    simp only [left,Pi.add_apply,mul_add,sum_add_distrib,hx,zero_add]
    ring
  have hh := congrArg (fun t => middle y v (left x (a p) t)) h
  dsimp only at hh
  rw [project_sum, hc] at hh
  have hz : middle y v (core + left x (a p) (atom u v w)) =
      core + middle y v (left x (a p) (atom u v w)) := by
    funext i j k
    simp only [middle,Pi.add_apply,mul_add,sum_add_distrib,hy,zero_add]
    ring
  rw [hz,project_atom,cut_zero _ _ leaf,← add_sum_erase _ _ hp] at hh
  simp only [project_atom,cut_zero _ _ hit] at hh
  have h₁ : atom (cut x (a p) u) (0 : J → F) w = 0 := by funext i j k; simp [atom]
  have h₂ : atom (0 : I → F) (cut y v (b p)) (c p) = 0 := by funext i j k; simp [atom]
  simpa only [h₁,h₂,zero_add,add_zero] using hh

-- A lower bound on the core, stated by quantifying over all finite sums.
def Needs (T : Tensor I J K F) (n : ℕ) : Prop :=
  ∀ (α : Type) (s : Finset α) (a : α → I → F) (b : α → J → F) (c : α → K → F),
    T = ∑ i ∈ s, atom (a i) (b i) (c i) → n ≤ s.card

theorem one_more (binary : ∀ r : F, r ≠ 0 → r = 1)
    (core : Tensor I J K F) (u x : I → F) (v y : J → F) (w : K → F)
    (j : J) (k : K) (hv : v j ≠ 0) (hw : w k ≠ 0)
    (hx : ∀ l m, ∑ i, x i * core i l m = 0)
    (hy : ∀ i m, ∑ l, y l * core i l m = 0)
    (hu : pair x u = 1) (leaf : pair y v = 1) (n : ℕ) (bound : Needs core n) :
    Needs (core + atom u v w) (n+1) := by
  classical
  intro α s a b c h
  obtain ⟨p,hp,hp'⟩ := find_pivot s a b c core u x v w j k hv hw (hx j k) hu h
  have he := delete_pivot s p hp a b c core u x v y w hx hy (binary _ hp') leaf h
  have le := bound α (s.erase p) (fun i => cut x (a p) (a i)) (fun i => cut y v (b i)) c he
  rw [card_erase_of_mem hp] at le
  have := card_pos.mpr (show s.Nonempty from ⟨p,hp⟩)
  omega

theorem price (n t k r e f bonus : ℕ)
    (rank : 17 + (k + bonus) + e ≤ n + (r-f)) (hf : f ≤ r)
    (budget : t+r ≤ k+bonus+e+f) : 17+t ≤ n := by omega

theorem conclusion (m n : ℕ) (cap : n ≤ 48) (upper : m ≤ 32)
    (h : 28 ≤ m → 17 + (32-m) ≤ n-m) : m ≤ 27 := by
  by_contra hn
  have := h (by omega)
  omega
end Retain
