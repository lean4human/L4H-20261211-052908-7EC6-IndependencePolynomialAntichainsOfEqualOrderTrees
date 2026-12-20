import StemEvaluate

namespace StemAntichain

open SimpleGraph Finset

noncomputable def full {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℝ) : ℝ :=
  evaluate G (fun _ => True) x

noncomputable def withoutRoot {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (x : ℝ) : ℝ :=
  evaluate G (fun S => v ∉ S) x

theorem full_edgeJoin {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) (x : ℝ) :
    full (edgeJoin G H v w) x = withoutRoot G v x * full H x +
      (full G x - withoutRoot G v x) * withoutRoot H w x := by
  simpa [full, withoutRoot] using evaluate_edgeJoin G H v w (fun _ => True) (fun _ => True) x

theorem omit_edgeJoin_left {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) (x : ℝ) :
    withoutRoot (edgeJoin G H v w) (Sum.inl v) x = withoutRoot G v x * full H x := by
  simpa [full, withoutRoot] using evaluate_edgeJoin G H v w (fun S => v ∉ S) (fun _ => True) x

private theorem unit_subsets :
    (univ : Finset (Finset Unit)) = {∅, {()}} := by decide

theorem full_unit (x : ℝ) : full (⊥ : SimpleGraph Unit) x = 1 + x := by
  classical
  unfold full evaluate
  rw [unit_subsets, sum_insert (by simp), sum_singleton]
  simp [contribution, independent]

theorem omit_unit (x : ℝ) : withoutRoot (⊥ : SimpleGraph Unit) () x = 1 := by
  classical
  unfold withoutRoot evaluate
  rw [unit_subsets, sum_insert (by simp), sum_singleton]
  simp [contribution, independent]

theorem graph_weights (t : Rooted) (x : ℝ) :
    full (graph t) x = (weights x t).1 ∧
      withoutRoot (graph t) (root t) x = (weights x t).2 := by
  induction t with
  | leaf => exact ⟨full_unit x, omit_unit x⟩
  | unary t ih =>
    change full (edgeJoin (⊥ : SimpleGraph Unit) (graph t) () (root t)) x = _ ∧
      withoutRoot (edgeJoin (⊥ : SimpleGraph Unit) (graph t) () (root t)) (.inl ()) x = _
    rw [full_edgeJoin, omit_edgeJoin_left, full_unit, omit_unit, ih.1, ih.2]
    simp only [weights]
    constructor <;> ring
  | binary l r ihl ihr =>
    change full (edgeJoin (edgeJoin (⊥ : SimpleGraph Unit) (graph l) () (root l)) (graph r)
        (.inl ()) (root r)) x = _ ∧
      withoutRoot (edgeJoin (edgeJoin (⊥ : SimpleGraph Unit) (graph l) () (root l)) (graph r)
        (.inl ()) (root r)) (.inl (.inl ())) x = _
    rw [full_edgeJoin, omit_edgeJoin_left, full_edgeJoin, omit_edgeJoin_left, full_unit, omit_unit,
      ihl.1, ihl.2, ihr.1, ihr.2]
    simp only [weights, omit_edgeJoin_left, omit_unit, ihl.1]
    constructor <;> ring

theorem full_relabel {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : ℝ) :
    full G x = full H x := by
  classical
  unfold full evaluate
  refine Fintype.sum_equiv e.toEquiv.finsetCongr _ _ fun S => ?_
  have hIndependent : independent G S ↔ independent H (S.map e.toEquiv.toEmbedding) := by
    constructor
    · intro h u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      exact h a ha b hb (e.map_adj_iff.mp huv)
    · intro h a ha b hb hab
      exact h (e a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        (e b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (e.map_adj_iff.mpr hab)
  simp [contribution, Equiv.finsetCongr, hIndependent]


end StemAntichain
