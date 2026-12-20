import StemRoots

namespace StemAntichain

open SimpleGraph

/-- Join the chosen vertices of two disjoint graphs. -/
def edgeJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) :
    SimpleGraph (V ⊕ W) :=
  G.sum H ⊔ edge (.inl v) (.inr w)

theorem edgeJoin_isTree {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree) (v : V) (w : W) :
    (edgeJoin G H v w).IsTree := by
  obtain ⟨hcG, hG⟩ := isTree_iff_connected_and_card.mp hG
  obtain ⟨hcH, hH⟩ := isTree_iff_connected_and_card.mp hH
  refine isTree_iff_connected_and_card.mpr ⟨hcG.sum_sup_edge hcH, ?_⟩
  have hadj : s(Sum.inl v, Sum.inr w) ∉ (G.sum H).edgeSet := by simp
  have he : (edgeJoin G H v w).edgeSet =
      insert s(Sum.inl v, Sum.inr w) (G.sum H).edgeSet := by
    unfold edgeJoin
    rw [edgeSet_sup, edgeSet_edge_of_ne (by simp), Set.union_comm, Set.singleton_union]
  have hsum : Nat.card (G.sum H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet :=
    (Nat.card_congr (edgeSetSumEquiv (G := G) (H := H))).trans Nat.card_sum
  rw [he, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hadj, ← Nat.card_coe_set_eq, hsum,
    Nat.card_sum]
  omega

def Vertex : Rooted → Type
  | .leaf => Unit
  | .unary a => Unit ⊕ Vertex a
  | .binary a b => (Unit ⊕ Vertex a) ⊕ Vertex b

instance vertexFintype (t : Rooted) : Fintype (Vertex t) :=
  match t with
  | .leaf => inferInstanceAs (Fintype Unit)
  | .unary a =>
    letI := vertexFintype a
    inferInstanceAs (Fintype (Unit ⊕ Vertex a))
  | .binary a b =>
    letI := vertexFintype a
    letI := vertexFintype b
    inferInstanceAs (Fintype ((Unit ⊕ Vertex a) ⊕ Vertex b))


def root : (t : Rooted) → Vertex t
  | .leaf => ()
  | .unary _ => .inl ()
  | .binary _ _ => .inl (.inl ())

def graph : (t : Rooted) → SimpleGraph (Vertex t)
  | .leaf => ⊥
  | .unary a => edgeJoin (⊥ : SimpleGraph Unit) (graph a) () (root a)
  | .binary a b =>
    edgeJoin (edgeJoin (⊥ : SimpleGraph Unit) (graph a) () (root a)) (graph b)
      (.inl ()) (root b)

theorem vertex_card (t : Rooted) : Nat.card (Vertex t) = size t := by
  induction t with
  | leaf => simp [Vertex, size, Nat.card_eq_fintype_card]
  | unary a ih =>
    rw [Vertex, Nat.card_sum, ih]
    simp [size, Nat.card_eq_fintype_card, Nat.add_comm]
  | binary a b iha ihb =>
    rw [Vertex, Nat.card_sum, Nat.card_sum, iha, ihb]
    simp [size, Nat.card_eq_fintype_card, Nat.add_assoc, Nat.add_comm]

theorem graph_isTree (t : Rooted) : (graph t).IsTree := by
  have hUnit : (⊥ : SimpleGraph Unit).IsTree := IsTree.of_subsingleton
  induction t with
  | leaf => exact hUnit
  | unary a ih => exact edgeJoin_isTree hUnit ih () (root a)
  | binary a b iha ihb =>
    exact edgeJoin_isTree (edgeJoin_isTree hUnit iha () (root a)) ihb (.inl ()) (root b)


end StemAntichain
