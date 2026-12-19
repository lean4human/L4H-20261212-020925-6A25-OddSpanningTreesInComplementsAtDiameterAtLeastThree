import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

open scoped BigOperators

namespace OddTree

abbrev forestGraph {V : Type*} (F : Finset (V×V)) : SimpleGraph V :=
  SimpleGraph.fromRel (fun i j => (i,j)∈F)

abbrev ForestSpec {V : Type*} (U W : Finset V) (F : Finset (V×V)) : Prop :=
  (∀ edge ∈ F, edge.1 ≠ edge.2) ∧
  (forestGraph F).IsAcyclic ∧
  (∀ v, ∃! u, u∈U ∧ (forestGraph F).Reachable v u) ∧
  (∀ v, ∃! w, w∈W ∧ (forestGraph F).Reachable v w) ∧
  (∀ i j, (i,j)∈F → ∀ u∈U, (forestGraph F).Reachable u i →
    (forestGraph F).dist u i < (forestGraph F).dist u j)

abbrev RootForest {V : Type*} (r : V) := {F : Finset (V×V) // ForestSpec {r} {r} F}

theorem rootForest_tree {V : Type*} {r : V} (F : RootForest r) :
    (forestGraph F.1).IsTree := by
  refine ⟨?_,F.2.2.1⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨r,?_⟩
  intro v
  obtain ⟨u,hu,_⟩ := F.2.2.2.1 v
  have hu' : u=r := Finset.mem_singleton.mp hu.1
  subst u
  exact hu.2.symm

theorem rootForest_edge_adj {V : Type*} {r : V} (F : RootForest r) {i j : V}
    (h : (i,j)∈F.1) : (forestGraph F.1).Adj i j :=
  ⟨F.2.1 (i,j) h,Or.inl h⟩

theorem rootForest_edge_depth {V : Type*} {r : V} (F : RootForest r) {i j : V}
    (h : (i,j)∈F.1) :
    (forestGraph F.1).dist r i<(forestGraph F.1).dist r j :=
  F.2.2.2.2.2 i j h r (Finset.mem_singleton_self r) ((rootForest_tree F).connected r i)

theorem rootForest_no_reverse {V : Type*} {r : V} (F : RootForest r) {i j : V}
    (h : (i,j)∈F.1) : (j,i)∉F.1 := by
  intro h'
  exact (lt_asymm (rootForest_edge_depth F h) (rootForest_edge_depth F h')).elim

noncomputable def orientTree {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) :
    Finset (V×V) :=
  open Classical in
  Finset.univ.filter (fun e => T.Adj e.1 e.2 ∧ T.dist r e.1<T.dist r e.2)

theorem mem_orientTree {V : Type*} [Fintype V] (T : SimpleGraph V) (r i j : V) :
    (i,j)∈orientTree T r ↔ T.Adj i j ∧ T.dist r i<T.dist r j := by
  classical
  simp [orientTree]

theorem orientTree_graph {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V)
    (hT : T.IsTree) : forestGraph (orientTree T r)=T := by
  ext i j
  constructor
  · rintro ⟨_,h|h⟩
    · exact ((mem_orientTree T r i j).mp h).1
    · exact ((mem_orientTree T r j i).mp h).1.symm
  · intro h
    refine ⟨h.ne,?_⟩
    rcases lt_or_gt_of_ne (hT.dist_ne_of_adj r h) with hlt|hgt
    · exact Or.inl ((mem_orientTree T r i j).mpr ⟨h,hlt⟩)
    · exact Or.inr ((mem_orientTree T r j i).mpr ⟨h.symm,hgt⟩)

noncomputable def rootedOrientation {V : Type*} [Fintype V] (T : SimpleGraph V)
    (r : V) (hT : T.IsTree) : RootForest r := by
  let F := orientTree T r
  have hG : forestGraph F=T := orientTree_graph T r hT
  have hr (v : V) : ∃! u, u∈({r}:Finset V) ∧ (forestGraph F).Reachable v u := by
    refine ⟨r,⟨Finset.mem_singleton_self r,?_⟩,?_⟩
    · rw [hG]
      exact hT.connected v r
    · intro y hy
      exact Finset.mem_singleton.mp hy.1
  refine ⟨F,?_,?_,hr,hr,?_⟩
  · intro e he
    rcases e with ⟨i,j⟩
    exact ((mem_orientTree T r i j).mp he).1.ne
  · rw [hG]
    exact hT.isAcyclic
  · intro i j he u hu _
    have heq := Finset.mem_singleton.mp hu
    subst u
    rw [hG]
    exact ((mem_orientTree T r i j).mp he).2

theorem rootedOrientation_graph {V : Type*} [Fintype V] (T : SimpleGraph V)
    (r : V) (hT : T.IsTree) : forestGraph (rootedOrientation T r hT).1 = T :=
  orientTree_graph T r hT


end OddTree
