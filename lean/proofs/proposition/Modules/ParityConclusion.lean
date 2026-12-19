import Laplacian

open scoped BigOperators

namespace OddTree

noncomputable def rootMinor {n : ℕ} (H : SimpleGraph (Fin (n+1))) [DecidableRel H.Adj]
    (s : Fin (n+1) → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  (laplacian H s).submatrix Fin.succ Fin.succ

noncomputable def treeTerm {n : ℕ} (H : SimpleGraph (Fin (n+1)))
    (F : RootForest (0:Fin (n+1))) (s : Fin (n+1)→Bool) : ℤ :=
  open Classical in
  if AllowedForest H F then ∏ e∈F.1, sign (s e.1)*sign (s e.2) else 0

open Classical in

theorem filtered_tree_term {n : ℕ} (H : SimpleGraph (Fin (n+1)))
    (F : RootForest (0:Fin (n+1))) :
    (∑ s : Fin (n+1)→Bool, (∏ v, sign (s v)) * treeTerm H F s) =
      if AllowedForest H F ∧ (∀ v, Odd (Nat.card ((forestGraph F.1).neighborSet v)))
      then (2:ℤ)^(n+1) else 0 := by
  classical
  by_cases hF : AllowedForest H F
  · simp only [treeTerm,hF,ite_true,true_and]
    simp_rw [edge_product_character F,←Finset.prod_mul_distrib,←pow_succ']
    simpa using sum_sign_character (fun v => Nat.card ((forestGraph F.1).neighborSet v))
  · simp [treeTerm,hF]

open Classical in

theorem odd_tree_criterion_of_expansion {n : ℕ} (H : SimpleGraph (Fin (n+1)))
    [DecidableRel H.Adj]
    (hexp : ∀ s : Fin (n+1)→Bool, (rootMinor H s).det =
      ∑ F : RootForest (0:Fin (n+1)), treeTerm H F s) :
    (∃ T : SimpleGraph (Fin (n+1)), T ≤ H ∧ T.IsTree ∧
      ∀ v, Odd (Nat.card (T.neighborSet v))) ↔
    0 < ∑ s : Fin (n+1)→Bool, (∏ v, sign (s v))*(rootMinor H s).det := by
  classical
  rw [exists_odd_tree_iff 0 H]
  simp_rw [hexp,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [filtered_tree_term]
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨F,hF⟩
      exact ⟨F,by rw [ite_eq_left hF]; positivity⟩
    · rintro ⟨F,hF⟩
      exact ⟨F,by by_contra h; rw [ite_eq_right h] at hF; omega⟩
  · intro F _
    split <;> positivity


end OddTree
