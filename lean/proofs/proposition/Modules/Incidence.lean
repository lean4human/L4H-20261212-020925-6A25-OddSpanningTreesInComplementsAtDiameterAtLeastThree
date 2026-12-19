import RootForest
import FourierFilter

open scoped BigOperators

namespace OddTree

theorem forest_edgeCard {V : Type*} [Fintype V] {r : V} (F : RootForest r) :
    F.1.card+1=Fintype.card V := by
  classical
  have hmap : F.1.image (fun e => s(e.1,e.2)) = (forestGraph F.1).edgeFinset := by
    ext e
    obtain ⟨⟨i,j⟩,rfl⟩ := Sym2.mk_surjective e
    rw [SimpleGraph.mem_edgeFinset]
    constructor
    · rintro h
      obtain ⟨⟨a,b⟩,hab,h⟩ := Finset.mem_image.mp h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact rootForest_edge_adj F hab
      · exact (rootForest_edge_adj F hab).symm
    · rintro ⟨_,h|h⟩
      · exact Finset.mem_image.mpr ⟨(i,j),h,rfl⟩
      · exact Finset.mem_image.mpr ⟨(j,i),h,Sym2.eq_swap⟩
  have hinj : Set.InjOn (fun (e : V×V) => s(e.1,e.2)) (F.1 : Set (V×V)) := by
    intro a ha b hb h
    rcases a with ⟨i,j⟩
    rcases b with ⟨k,l⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact (rootForest_no_reverse F ha hb).elim
  have hc := Finset.card_image_of_injOn hinj
  rw [hmap] at hc
  rw [←hc]
  exact (rootForest_tree F).card_edgeFinset

noncomputable def firstIncident {V : Type*} (F : Finset (V×V)) (v : V) : Finset (V×V) :=
  open Classical in F.filter (fun e => e.1=v)

noncomputable def lastIncident {V : Type*} (F : Finset (V×V)) (v : V) : Finset (V×V) :=
  open Classical in F.filter (fun e => e.2=v)

theorem neighbor_card_incident {V : Type*} [Fintype V] {r : V} (F : RootForest r) (v : V) :
    Nat.card ((forestGraph F.1).neighborSet v)=
      (firstIncident F.1 v).card+(lastIncident F.1 v).card := by
  classical
  let A := (firstIncident F.1 v).image Prod.snd
  let B := (lastIncident F.1 v).image Prod.fst
  have hA : A.card=(firstIncident F.1 v).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    exact Prod.ext (he'.trans hf'.symm) h
  have hB : B.card=(lastIncident F.1 v).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    exact Prod.ext h (he'.trans hf'.symm)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨⟨i,j⟩,hij,hj⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨k,l⟩,hkl,hk⟩ := Finset.mem_image.mp hv
    have hi := (Finset.mem_filter.mp hij).2
    have hl := (Finset.mem_filter.mp hkl).2
    change i=v at hi
    change j=u at hj
    change k=u at hk
    change l=v at hl
    subst i j k l
    exact rootForest_no_reverse F (Finset.mem_filter.mp hij).1 (Finset.mem_filter.mp hkl).1
  have he : (forestGraph F.1).neighborFinset v=A∪B := by
    ext u
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_union]
    constructor
    · rintro ⟨_,h|h⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨(v,u),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩)
    · rintro (h|h)
      · obtain ⟨⟨i,j⟩,hij,hj⟩ := Finset.mem_image.mp h
        have hi := (Finset.mem_filter.mp hij).2
        change i=v at hi
        change j=u at hj
        subst i j
        exact rootForest_edge_adj F (Finset.mem_filter.mp hij).1
      · obtain ⟨⟨i,j⟩,hij,hi⟩ := Finset.mem_image.mp h
        have hj := (Finset.mem_filter.mp hij).2
        change i=u at hi
        change j=v at hj
        subst i j
        exact (rootForest_edge_adj F (Finset.mem_filter.mp hij).1).symm
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    ←SimpleGraph.card_neighborFinset_eq_degree]
  rw [he,Finset.card_union_of_disjoint hdis,hA,hB]

theorem edge_product_character {V : Type*} [Fintype V]
    {r : V} (F : RootForest r) (s : V→Bool) :
    (∏ e∈F.1, sign (s e.1)*sign (s e.2))=
      ∏ v : V, sign (s v)^(Nat.card ((forestGraph F.1).neighborSet v)) := by
  classical
  rw [Finset.prod_mul_distrib]
  rw [←Finset.prod_fiberwise F.1 Prod.fst (fun e => sign (s e.1)),
    ←Finset.prod_fiberwise F.1 Prod.snd (fun e => sign (s e.2)),
    ←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [neighbor_card_incident F v,pow_add]
  congr 1
  · unfold firstIncident
    apply Finset.prod_eq_pow_card
    intro e he
    rw [(Finset.mem_filter.mp he).2]
  · unfold lastIncident
    apply Finset.prod_eq_pow_card
    intro e he
    rw [(Finset.mem_filter.mp he).2]


end OddTree
