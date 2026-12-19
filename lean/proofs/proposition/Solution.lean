-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import MatrixTree

open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  intro n G _ _ _
  have h := OddTree.odd_tree_criterion Gᶜ
  convert h using 1
  apply Iff.of_eq

  congr 1
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply congrArg Matrix.det
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [OddTree.rootMinor,Matrix.submatrix_apply,OddTree.laplacian,ite_true]
    apply Finset.sum_congr rfl
    intro v _
    rfl
  · have hs : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
    simp only [OddTree.rootMinor,Matrix.submatrix_apply,OddTree.laplacian,ite_eq_right hij,ite_eq_right hs]
    rfl
