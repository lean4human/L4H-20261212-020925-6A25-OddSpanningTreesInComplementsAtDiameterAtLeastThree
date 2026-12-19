import Incidence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

open scoped BigOperators

namespace OddTree

def AllowedForest {V : Type*} {r : V} (H : SimpleGraph V) (F : RootForest r) : Prop :=
  ∀ e ∈ F.1, H.Adj e.1 e.2

theorem allowed_iff {V : Type*} {r : V} (H : SimpleGraph V) (F : RootForest r) :
    AllowedForest H F ↔ forestGraph F.1 ≤ H := by
  constructor
  · intro h i j ha
    rcases ha with ⟨_,hij|hji⟩
    · exact h (i,j) hij
    · exact (h (j,i) hji).symm
  · intro h e he
    rcases e with ⟨i,j⟩
    exact h (rootForest_edge_adj F he)

theorem exists_odd_tree_iff {V : Type*} [Fintype V] (r : V) (H : SimpleGraph V) :
    (∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧ ∀ v, Odd (Nat.card (T.neighborSet v))) ↔
    (∃ F : RootForest r, AllowedForest H F ∧
      ∀ v, Odd (Nat.card ((forestGraph F.1).neighborSet v))) := by
  constructor
  · rintro ⟨T,hHT,hT,hod⟩
    let F := rootedOrientation T r hT
    have hF : forestGraph F.1=T := rootedOrientation_graph T r hT
    refine ⟨F,(allowed_iff H F).mpr (hF.symm ▸ hHT),?_⟩
    rw [hF]
    exact hod
  · rintro ⟨F,hF,hod⟩
    exact ⟨forestGraph F.1,(allowed_iff H F).mp hF,rootForest_tree F,hod⟩

def weight {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (s : V→Bool) (i j : V) : ℤ :=
  if H.Adj i j then sign (s i)*sign (s j) else 0

theorem weight_symm {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (s : V→Bool) (i j : V) :
    weight H s i j = weight H s j i := by
  simp [weight,H.adj_comm,mul_comm]

theorem weight_diag {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj] (s : V→Bool) (i : V) :
    weight H s i i=0 := by simp [weight]

def laplacian {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (s : V→Bool) : Matrix V V ℤ :=
  fun i j => if i=j then ∑ v, weight H s i v else -weight H s i j

theorem laplacian_colsum {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (s : V→Bool) (j : V) : ∑ i, laplacian H s i j = 0 := by
  have h : ∑ i, laplacian H s i j = ∑ i, ((if i=j then ∑ v, weight H s j v else 0) - weight H s i j) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : i=j
    · subst i
      simp [laplacian,weight_diag]
    · simp [laplacian,hij]
  rw [h,Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j)]
  apply sub_eq_zero.mpr
  exact Finset.sum_congr rfl (fun i _ => weight_symm H s j i)

theorem root_minor_index (n : ℕ) {h : ({(0:Fin (n+1))}ᶜ : Finset (Fin (n+1))).card=n} :
    (({(0:Fin (n+1))}ᶜ : Finset (Fin (n+1))).orderEmbOfFin h : Fin n → Fin (n+1)) = Fin.succ := by
  funext i
  rw [Finset.orderEmbOfFin_compl_singleton_apply,Fin.succAbove_zero]
  rfl


end OddTree
