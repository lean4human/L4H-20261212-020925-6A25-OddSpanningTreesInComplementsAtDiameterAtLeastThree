import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
    G.Connected →
    (∃ u v : Fin (n + 1), u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ w : Fin (n + 1), ¬ (G.Adj u w ∧ G.Adj w v))) →
    let sign (bit : Bool) : ℤ := if bit then 1 else -1
    let weight (signs : Fin (n + 1) → Bool) (u v : Fin (n + 1)) : ℤ :=
      if u ≠ v ∧ ¬ G.Adj u v then sign (signs u) * sign (signs v) else 0
    let laplacianMinor (signs : Fin (n + 1) → Bool) : Matrix (Fin n) (Fin n) ℤ :=
      fun i j =>
        if i = j then Finset.univ.sum (fun v => weight signs i.succ v)
        else -(weight signs i.succ j.succ)
    (∃ T : SimpleGraph (Fin (n + 1)), T ≤ Gᶜ ∧ T.IsTree ∧
      (∀ v : Fin (n + 1), Odd (Nat.card (T.neighborSet v)))) ↔
      0 < Finset.univ.sum (fun signs : Fin (n + 1) → Bool =>
        (Finset.univ.prod (fun v => sign (signs v))) * Matrix.det (laplacianMinor signs))
