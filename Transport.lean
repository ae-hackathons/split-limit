import Retain

namespace Transport
open Finset Retain
variable {F : Type} [Field F] {I J K U V W : Type}
  [Fintype I] [Fintype J] [Fintype K]

def map3 (P : U → I → F) (Q : V → J → F) (R : W → K → F)
    (T : Tensor I J K F) : Tensor U V W F :=
  fun u v w => ∑ i, P u i * ∑ j, Q v j * ∑ k, R w k * T i j k

theorem atom_map (P : U → I → F) (Q : V → J → F) (R : W → K → F)
    (a : I → F) (b : J → F) (c : K → F) :
    map3 P Q R (atom a b c) =
    atom (fun u => pair (P u) a) (fun v => pair (Q v) b) (fun w => pair (R w) c) := by
  funext u v w
  simp only [map3,atom,pair,mul_assoc,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem sum_map {α : Type} (s : Finset α) (P : U → I → F) (Q : V → J → F)
    (R : W → K → F) (T : α → Tensor I J K F) :
    map3 P Q R (∑ i ∈ s, T i) = ∑ i ∈ s, map3 P Q R (T i) := by
  funext u v w
  simp only [map3,sum_apply,mul_sum]
  simp_rw [sum_comm (s := univ) (t := s)]

theorem transport (P : U → I → F) (Q : V → J → F) (R : W → K → F)
    (T : Tensor I J K F) (n : ℕ) (h : Needs (map3 P Q R T) n) : Needs T n := by
  intro α s a b c eq
  apply h α s (fun t u => pair (P u) (a t)) (fun t v => pair (Q v) (b t))
    (fun t w => pair (R w) (c t))
  rw [eq,sum_map]
  exact sum_congr rfl fun _ _ => atom_map ..

theorem equivalent [Fintype U] [Fintype V] [Fintype W]
    (P : U → I → F) (Q : V → J → F) (R : W → K → F)
    (A : I → U → F) (B : J → V → F) (C : K → W → F)
    (T : Tensor I J K F) (D : Tensor U V W F) (n : ℕ)
    (fwd : map3 P Q R T = D) (back : map3 A B C D = T) :
    Needs T n ↔ Needs D n := by
  constructor
  · intro h
    exact transport A B C D n (back.symm ▸ h : Needs (map3 A B C D) n)
  · intro h
    exact transport P Q R T n (fwd.symm ▸ h : Needs (map3 P Q R T) n)

omit [Fintype J] [Fintype K] in
theorem pivot_bound (binary : ∀ r : F, r ≠ 0 → r = 1)
    (core : Tensor I J K F) (u x : I → F) (v : J → F) (w : K → F)
    (j : J) (k : K) (hv : v j ≠ 0) (hw : w k ≠ 0)
    (hx : ∀ l m, ∑ i, x i * core i l m = 0)
    (hu : pair x u = 1) (n : ℕ)
    (bound : ∀ p, pair x p = 1 → Needs (core + atom (cut x p u) v w) n) :
    Needs (core + atom u v w) (n+1) := by
  classical
  intro α s a b c h
  obtain ⟨p,hp,hit⟩ := find_pivot s a b c core u x v w j k hv hw (hx j k) hu h
  have act (a' : I → F) (b' : J → F) (c' : K → F) :
      left x (a p) (atom a' b' c') = atom (cut x (a p) a') b' c' := by
    funext i l m
    simp only [left,atom,cut,pair,sub_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  have he : core + atom (cut x (a p) u) v w =
      ∑ i ∈ s.erase p, atom (cut x (a p) (a i)) (b i) (c i) := by
    have hc : left x (a p) (core + atom u v w) =
        core + left x (a p) (atom u v w) := by
      funext i l m
      simp only [left,Pi.add_apply,mul_add,sum_add_distrib,hx,zero_add]
      ring
    have hs : left x (a p) (∑ i ∈ s, atom (a i) (b i) (c i)) =
        ∑ i ∈ s, left x (a p) (atom (a i) (b i) (c i)) := by
      funext i l m
      simp only [left,sum_apply,sum_sub_distrib,mul_sum]
      rw [sum_comm (s := univ)]
    have hh := congrArg (left x (a p)) h
    rw [hc,hs,← add_sum_erase _ _ hp] at hh
    have hz : atom (0 : I → F) (b p) (c p) = 0 := by funext i l m; simp [atom]
    simpa only [act,cut_zero _ _ (binary _ hit),hz,zero_add] using hh
  have le := bound (a p) (binary _ hit) α (s.erase p)
    (fun i => cut x (a p) (a i)) b c he
  rw [card_erase_of_mem hp] at le
  have := card_pos.mpr (show s.Nonempty from ⟨p,hp⟩)
  omega

end Transport
