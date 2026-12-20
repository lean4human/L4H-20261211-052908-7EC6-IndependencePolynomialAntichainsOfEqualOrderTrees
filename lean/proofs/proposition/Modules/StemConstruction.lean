import StemGraphWeights

namespace StemAntichain

open SimpleGraph

def familyTree {k : ℕ} (m : ℕ) (i : Fin k) : Rooted :=
  match attachments k i with
  | [] => .leaf
  | t :: ts => backbone m t ts

theorem familyTree_size {k : ℕ} (m : ℕ) (i : Fin k) :
    size (familyTree m i) = 11 * k + (m + 2) * k := by
  have hsum : ((attachments k i).map size).sum = 11 * k := by
    simp [attachments, example_orders.1, example_orders.2, List.sum_replicate]
    omega
  have hlen := attachments_length i.isLt.le
  unfold familyTree
  generalize attachments k i = ts at hsum hlen ⊢
  cases ts with
  | nil =>
    have hi := i.isLt
    simp only [List.length_nil] at hlen
    omega
  | cons t ts =>
    rw [backbone_size, hsum]
    simp only [List.length_cons] at hlen
    rw [hlen]

theorem familyTree_eval {k : ℕ} (m : ℕ) (i : Fin k) (x s : ℝ) (hs : s ≠ 0) :
    (backboneWeights x s m (attachments k i)).1 =
      (weights x (familyTree m i)).1 / (s^(m+1))^k := by
  have hlen := attachments_length i.isLt.le
  unfold familyTree
  generalize attachments k i = ts at hlen ⊢
  cases ts with
  | nil =>
    have hi := i.isLt
    simp only [List.length_nil] at hlen
    omega
  | cons t ts =>
    rw [backbone_weights_eq x s hs]
    simp only [List.length_cons] at hlen
    simp only [hlen]

theorem familyTree_orders (k : ℕ) :
    ∃ m, ∀ (i j : Fin k), i < j →
      (weights (-(19 / 400) : ℝ) (familyTree m j)).1 <
        (weights (-(19 / 400) : ℝ) (familyTree m i)).1 ∧
      (weights (-(5 / 36) : ℝ) (familyTree m i)).1 <
        (weights (-(5 / 36) : ℝ) (familyTree m j)).1 := by
  obtain ⟨m, h⟩ := uniform_opposite_orders k
  refine ⟨m, fun i j hij => ?_⟩
  obtain ⟨ha, hb⟩ := h i j hij
  simp only [familyTree_eval _ _ _ _ (by norm_num : (19 / 20 : ℝ) ≠ 0)] at ha
  simp only [familyTree_eval _ _ _ _ (by norm_num : (5 / 6 : ℝ) ≠ 0)] at hb
  exact ⟨(div_lt_div_iff_of_pos_right (by positivity)).1 ha,
    (div_lt_div_iff_of_pos_right (by positivity)).1 hb⟩

theorem full_eq_powerset {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    full G x =
      Finset.sum ((Finset.univ : Finset V).powerset) fun vertices =>
        @ite ℝ (∀ u ∈ vertices, ∀ v ∈ vertices, ¬G.Adj u v)
          (Classical.propDecidable _) (x ^ vertices.card) 0 := by
  classical
  unfold full evaluate
  rw [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro t _
  unfold contribution independent
  by_cases ht : ∀ u ∈ t, ∀ v ∈ t, ¬G.Adj u v <;> simp [ht]

theorem rooted_antichains :
    ∀ k : ℕ, 0 < k →
    ∃ n : ℕ, 0 < n ∧
      ∃ (trees : Fin k → SimpleGraph (Fin n)) (greatestRoot : Fin k → ℝ),
        (∀ i : Fin k,
          (trees i).IsTree ∧
          IsGreatest {x : ℝ | full (trees i) x = 0} (greatestRoot i)) ∧
        ∀ i j : Fin k, i ≠ j →
          ¬ (∀ x ∈ Set.Icc (greatestRoot j) (0 : ℝ), full (trees j) x ≤ full (trees i) x) := by
  classical
  intro k hk
  obtain ⟨m, hm⟩ := familyTree_orders k
  let n := 11 * k + (m + 2) * k
  have hn : 0 < n := by dsimp [n]; positivity
  let e (i : Fin k) : Vertex (familyTree m i) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, vertex_card, familyTree_size])
  let G (i : Fin k) : SimpleGraph (Fin n) :=
    (graph (familyTree m i)).comap (e i).symm
  let iso (i : Fin k) : graph (familyTree m i) ≃g G i :=
    ⟨e i, by intro a b; simp [G]⟩
  have heval (i : Fin k) (x : ℝ) :
      full (G i) x = (weights x (familyTree m i)).1 :=
    (full_relabel (iso i) x).symm.trans (graph_weights _ _).1
  have groot (i : Fin k) : ∃ a : ℝ, a < -(4/27 : ℝ) ∧
      IsGreatest {x : ℝ | full (G i) x = 0} a := by
    simpa only [heval] using largest_weights_zero (familyTree m i)
  choose rootValue hbound hroot using groot
  refine ⟨n, hn, G, rootValue, fun i => ⟨(iso i).isTree_iff.mp (graph_isTree _), hroot i⟩, ?_⟩
  intro i j hij hle
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · have hw := hle (-(5 / 36 : ℝ)) ⟨by linarith [hbound j], by norm_num⟩
    simp only [heval] at hw
    exact (hm i j hij').2.not_ge hw
  · have hw := hle (-(19 / 400 : ℝ)) ⟨by linarith [hbound j], by norm_num⟩
    simp only [heval] at hw
    exact (hm j i hji').1.not_ge hw

end StemAntichain
