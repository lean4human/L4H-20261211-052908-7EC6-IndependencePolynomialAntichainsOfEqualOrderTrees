import StemFamily

open Set

namespace StemAntichain

theorem weights_continuous (t : Rooted) :
    Continuous (fun x : ℝ => (weights x t).1) ∧
      Continuous (fun x : ℝ => (weights x t).2) := by
  induction t with
  | leaf =>
    exact ⟨continuous_const.add continuous_id, continuous_const⟩
  | unary t ih =>
    exact ⟨ih.1.add (continuous_id.mul ih.2), ih.1⟩
  | binary l r ihl ihr =>
    exact ⟨(ihl.1.mul ihr.1).add (continuous_id.mul (ihl.2.mul ihr.2)), ihl.1.mul ihr.1⟩

theorem weights_at_zero (t : Rooted) : weights (0 : ℝ) t = (1, 1) := by
  induction t with
  | leaf => simp [weights]
  | unary t ih => simp [weights, ih]
  | binary l r ihl ihr => simp [weights, ihl, ihr]

private theorem largest_zero_after {f : ℝ → ℝ} (hf : Continuous f)
    {b : ℝ} (hb : b < 0) (hneg : f b < 0)
    (hpos : ∀ y, 0 ≤ y → 0 < f y) :
    ∃ a : ℝ, b < a ∧ a < 0 ∧ f a = 0 ∧ ∀ y, a < y → 0 < f y := by
  let zeros := Icc b 0 ∩ f ⁻¹' ({0} : Set ℝ)
  have hcompact : IsCompact zeros :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hnonempty : zeros.Nonempty := by
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc hb.le hf.continuousOn
      (show 0 ∈ Icc (f b) (f 0) from ⟨hneg.le, (hpos 0 le_rfl).le⟩)
    exact ⟨a, ha, hfa⟩
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isGreatest hnonempty
  have hfa : f a = 0 := ha.2
  have hba : b < a := ha.1.1.lt_of_ne fun eq => hneg.ne (eq ▸ hfa)
  have ha0 : a < 0 := ha.1.2.lt_of_ne fun eq => (hpos 0 le_rfl).ne' (eq ▸ hfa)
  refine ⟨a, hba, ha0, hfa, ?_⟩
  intro y hay
  by_cases hy : 0 ≤ y
  · exact hpos y hy
  by_contra! hn
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc (le_of_not_ge hy) hf.continuousOn
    (show 0 ∈ Icc (f y) (f 0) from ⟨hn, (hpos 0 le_rfl).le⟩)
  have hm : z ∈ zeros := ⟨⟨hba.le.trans (hay.le.trans hz.1), hz.2⟩, hfz⟩
  exact (hay.trans_le hz.1).not_ge (hmax hm)

theorem weights_greatest_root (t : Rooted) :
    ∃ a : ℝ, a < 0 ∧ (weights a t).1 = 0 ∧
      (∀ y, a < y → 0 < (weights y t).1) ∧
      (∀ y, a ≤ y → 0 < (weights y t).2) := by
  have pos (t : Rooted) (y : ℝ) (hy : 0 ≤ y) : 0 < (weights y t).1 := by
    obtain ⟨hq, hp⟩ := weights_positive t y (by linarith)
    linarith
  induction t with
  | leaf =>
    refine ⟨-1, by norm_num, by norm_num [weights], ?_, ?_⟩
    · intro y hy
      simp only [weights]
      linarith
    · simp [weights]
  | unary t ih =>
    obtain ⟨a, ha, hzero, hp, hq⟩ := ih
    have hn : (weights a (.unary t)).1 < 0 := by
      simp only [weights, hzero, zero_add]
      exact mul_neg_of_neg_of_pos ha (hq a le_rfl)
    obtain ⟨b, hab, hb, hzero, hpos⟩ :=
      largest_zero_after (weights_continuous (.unary t)).1 ha hn (pos (.unary t))
    exact ⟨b, hb, hzero, hpos, fun y hy => hp y (hab.trans_le hy)⟩
  | binary l r ihl ihr =>
    obtain ⟨a, ha, hza, hpa, hqa⟩ := ihl
    obtain ⟨b, hb, hzb, hpb, hqb⟩ := ihr
    let c := max a b
    have hc : c < 0 := max_lt_iff.mpr ⟨ha, hb⟩
    have hzero : (weights c l).1 * (weights c r).1 = 0 := by
      rcases le_total a b with h | h
      · simp [c, max_eq_right h, hzb]
      · simp [c, max_eq_left h, hza]
    have hn : (weights c (.binary l r)).1 < 0 := by
      simp only [weights, hzero, zero_add]
      exact mul_neg_of_neg_of_pos hc
        (mul_pos (hqa c (le_max_left _ _)) (hqb c (le_max_right _ _)))
    obtain ⟨d, hcd, hd, hzero, hpos⟩ :=
      largest_zero_after (weights_continuous (.binary l r)).1 hc hn (pos (.binary l r))
    refine ⟨d, hd, hzero, hpos, ?_⟩
    intro y hy
    have hcy := hcd.trans_le hy
    exact mul_pos (hpa y ((le_max_left _ _).trans_lt hcy))
      (hpb y ((le_max_right _ _).trans_lt hcy))

theorem largest_weights_zero (t : Rooted) :
    ∃ a : ℝ, a < -(4 / 27 : ℝ) ∧ IsGreatest {x | (weights x t).1 = 0} a := by
  obtain ⟨a, _, hzero, hpos, _⟩ := weights_greatest_root t
  have hb : a < -(4 / 27 : ℝ) := by
    by_contra! hn
    obtain ⟨hq, hp⟩ := weights_positive t a hn
    linarith
  exact ⟨a, hb, hzero, fun y hy => le_of_not_gt fun h => (hpos y h).ne' hy⟩


end StemAntichain
