import StemGraph

namespace StemAntichain

open SimpleGraph Finset

def independent {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b

theorem independent_edgeJoin {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) (w : W) (L : Finset V) (R : Finset W) :
    independent (edgeJoin G H v w) (L.disjSum R) ↔
      independent G L ∧ independent H R ∧ (v ∉ L ∨ w ∉ R) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb hab
      exact h (.inl a) (by simpa) (.inl b) (by simpa)
        (show (edgeJoin G H v w).Adj (.inl a) (.inl b) from Or.inl hab)
    · intro a ha b hb hab
      exact h (.inr a) (by simpa) (.inr b) (by simpa)
        (show (edgeJoin G H v w).Adj (.inr a) (.inr b) from Or.inl hab)
    · by_contra! hb
      exact h (.inl v) (by simpa using hb.1) (.inr w) (by simpa using hb.2)
        (show (edgeJoin G H v w).Adj (.inl v) (.inr w) from
          Or.inr (by simp [edge_adj]))
  · rintro ⟨hG, hH, hroot⟩ (a | a) ha (b | b) hb hab
    · rcases hab with hab | he
      · exact hG a (by simpa using ha) b (by simpa using hb) hab
      · simp [edge_adj] at he
    · rcases hab with hab | he
      · exact not_adj_sum_inl_inr a b hab
      · obtain ⟨rfl, rfl⟩ : a = v ∧ b = w := by simpa [edge_adj] using he
        exact hroot.elim (fun h => h (by simpa using ha)) (fun h => h (by simpa using hb))
    · rcases hab with hab | he
      · exact not_adj_sum_inl_inr b a hab.symm
      · obtain ⟨rfl, rfl⟩ : a = w ∧ b = v := by simpa [edge_adj] using he
        exact hroot.elim (fun h => h (by simpa using hb)) (fun h => h (by simpa using ha))
    · rcases hab with hab | he
      · exact hH a (by simpa using ha) b (by simpa using hb) hab
      · simp [edge_adj] at he

noncomputable def contribution {V : Type*} (G : SimpleGraph V)
    (allowed : Finset V → Prop) (x : ℝ) (S : Finset V) : ℝ :=
  letI := Classical.propDecidable
  if independent G S ∧ allowed S then x ^ S.card else 0

noncomputable def evaluate {V : Type*} [Fintype V] (G : SimpleGraph V)
    (allowed : Finset V → Prop) (x : ℝ) : ℝ :=
  ∑ S : Finset V, contribution G allowed x S

private theorem join_contribution {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) (w : W) (a : Finset V → Prop) (b : Finset W → Prop) (x : ℝ)
    (L : Finset V) (R : Finset W) :
    contribution (edgeJoin G H v w) (fun S => a S.toLeft ∧ b S.toRight) x (L.disjSum R) =
      contribution G (fun S => a S ∧ v ∉ S) x L * contribution H b x R +
      (contribution G a x L - contribution G (fun S => a S ∧ v ∉ S) x L) *
        contribution H (fun S => b S ∧ w ∉ S) x R := by
  classical
  simp only [contribution, independent_edgeJoin, Finset.toLeft_disjSum, Finset.toRight_disjSum,
    Finset.card_disjSum, pow_add]
  by_cases hG : independent G L <;> by_cases hH : independent H R <;>
    by_cases ha : a L <;> by_cases hb : b R <;>
    by_cases hv : v ∈ L <;> by_cases hw : w ∈ R <;>
    simp [hG, hH, ha, hb, hv, hw]

theorem evaluate_edgeJoin {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (a : Finset V → Prop) (b : Finset W → Prop) (x : ℝ) :
    evaluate (edgeJoin G H v w) (fun S => a S.toLeft ∧ b S.toRight) x =
      evaluate G (fun S => a S ∧ v ∉ S) x * evaluate H b x +
      (evaluate G a x - evaluate G (fun S => a S ∧ v ∉ S) x) *
        evaluate H (fun S => b S ∧ w ∉ S) x := by
  classical
  unfold evaluate
  rw [← Fintype.sum_equiv Finset.sumEquiv.toEquiv.symm
    (fun p => contribution (edgeJoin G H v w) (fun S => a S.toLeft ∧ b S.toRight) x
      (p.1.disjSum p.2)) _ (by intro p; rfl), Fintype.sum_prod_type]
  simp_rw [join_contribution, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib]


end StemAntichain
