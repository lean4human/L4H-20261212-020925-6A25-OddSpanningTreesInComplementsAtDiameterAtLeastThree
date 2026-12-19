import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

open scoped BigOperators

namespace OddTree

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by cases b <;> decide

theorem sign_sum_pow (d : ℕ) :
    (∑ b : Bool, sign b^(d+1)) = if Odd d then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [sign, Bool.false_eq_true, ite_false, ite_true, one_pow]
  by_cases hd : Odd d
  · have he : Even (d+1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hd)
    rw [he.neg_one_pow]
    simp [hd]
  · have ho : Odd (d+1) := Nat.odd_add_one.mpr hd
    rw [ho.neg_one_pow]
    simp [hd]

theorem sum_sign_character {V : Type*} [Fintype V] [DecidableEq V] (d : V→ℕ) :
    (∑ s : V→Bool, ∏ v : V, sign (s v)^(d v+1)) =
      if ∀ v, Odd (d v) then (2:ℤ)^(Fintype.card V) else 0 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool))
    (fun v b => sign b^(d v+1))
  simp only [Fintype.piFinset_univ] at h
  rw [←h]
  simp_rw [sign_sum_pow]
  by_cases hd : ∀ v, Odd (d v)
  · simp [hd]
  · push Not at hd
    obtain ⟨v,hv⟩ := hd
    rw [ite_eq_right (fun h => hv (h v))]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])


end OddTree
