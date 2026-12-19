import ParityConclusion
import D5.S3.Combinatorics.Graph.DirectedAllMinorsMatrixTree

open scoped BigOperators

namespace OddTree

theorem treeTerm_eq_signed_product {n : ℕ} (H : SimpleGraph (Fin (n+1)))
    [DecidableRel H.Adj] (F : RootForest (0:Fin (n+1))) (s : Fin (n+1)→Bool) :
    (-1:ℤ)^n * (∏ e∈F.1, laplacian H s e.1 e.2) = treeTerm H F s := by
  classical
  by_cases hF : AllowedForest H F
  · have hprod : (∏ e∈F.1, laplacian H s e.1 e.2) =
        ∏ e∈F.1, (-1:ℤ) * (sign (s e.1)*sign (s e.2)) := by
      apply Finset.prod_congr rfl
      intro e he
      simp [laplacian,F.2.1 e he,weight,hF e he]
    have hc := forest_edgeCard F
    rw [Fintype.card_fin] at hc
    have hcard : F.1.card=n := by omega
    rw [hprod,Finset.prod_mul_distrib,Finset.prod_const,hcard,←mul_assoc,←mul_pow]
    simp [treeTerm,hF]
  · have hw : ∃ e∈F.1, ¬H.Adj e.1 e.2 := by
      simpa [AllowedForest] using hF
    obtain ⟨e,he,ha⟩ := hw
    have hz : laplacian H s e.1 e.2=0 := by
      simp [laplacian,F.2.1 e he,weight,ha]
    rw [Finset.prod_eq_zero he hz]
    simp [treeTerm,hF]

open Classical in

theorem root_minor_expansion {n : ℕ} (H : SimpleGraph (Fin (n+1)))
    [DecidableRel H.Adj] (s : Fin (n+1)→Bool) :
    (rootMinor H s).det = ∑ F : RootForest (0:Fin (n+1)), treeTerm H F s := by
  classical
  obtain ⟨matching,_,hdet⟩ :=
    D5.S3.Combinatorics.Graph.DirectedAllMinorsMatrixTree.directed_all_minors_matrix_tree
      (laplacian H s) ({0}:Finset (Fin (n+1))) ({0}:Finset (Fin (n+1)))
      (k:=1) (by simp) (by simp) (by omega) (laplacian_colsum H s)
  change ((laplacian H s).submatrix
    (({0}ᶜ:Finset (Fin (n+1))).orderEmbOfFin (by simp [Finset.card_compl]))
    (({0}ᶜ:Finset (Fin (n+1))).orderEmbOfFin (by simp [Finset.card_compl]))).det = _ at hdet
  rw [root_minor_index n] at hdet
  change RootForest (0:Fin (n+1)) → Equiv.Perm (Fin 1) at matching
  change (rootMinor H s).det = ∑ F : RootForest (0:Fin (n+1)),
    (((-1:ℤ)^(n+1+1+(∑ u∈({0}:Finset (Fin (n+1))),u.val)+
      (∑ w∈({0}:Finset (Fin (n+1))),w.val)) * (Equiv.Perm.sign (matching F):ℤ)) : ℤ) *
      ∏ e∈F.1, laplacian H s e.1 e.2 at hdet
  rw [hdet]
  apply Finset.sum_congr rfl
  intro F _
  have hm : matching F=(1:Equiv.Perm (Fin 1)) := Subsingleton.elim _ _
  rw [hm]
  simp only [Finset.sum_singleton,Fin.val_zero,add_zero,Equiv.Perm.sign_one,Units.val_one,
    mul_one]
  change (-1:ℤ)^(n+1+1) * (∏ e∈F.1, laplacian H s e.1 e.2) = treeTerm H F s
  rw [Nat.add_assoc,pow_add]
  norm_num
  exact treeTerm_eq_signed_product H F s

theorem odd_tree_criterion {n : ℕ} (H : SimpleGraph (Fin (n+1)))
    [DecidableRel H.Adj] :
    (∃ T : SimpleGraph (Fin (n+1)), T ≤ H ∧ T.IsTree ∧
      ∀ v, Odd (Nat.card (T.neighborSet v))) ↔
    0 < ∑ s : Fin (n+1)→Bool, (∏ v, sign (s v))*(rootMinor H s).det :=
  odd_tree_criterion_of_expansion H (root_minor_expansion H)


end OddTree
