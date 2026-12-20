import StemTree

open Filter Topology

namespace StemAntichain

def attachments (k j : ℕ) : List Rooted :=
  List.replicate j exampleA ++ List.replicate (k - j) exampleB

theorem attachments_length {k j : ℕ} (hj : j ≤ k) :
    (attachments k j).length = k := by
  simp [attachments]
  omega

theorem attachment_limit {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hsum : r + s = 1) {k j : ℕ} (hj : j ≤ k) :
    Tendsto (fun m => (backboneWeights (-r * s) s m (attachments k j)).1) atTop
      (𝓝 ((stemAmplitude r s exampleA)^j * (stemAmplitude r s exampleB)^(k - j) *
        (pathWeights (-r) k).1)) := by
  have h := (backbone_limits hr hrs hsum (attachments k j)).1
  rw [attachments_length hj] at h
  simpa [attachments, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    using h

theorem stemAmplitude_positive {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hsmall : r ≤ 1 / 6) (hactivity : -(4 / 27 : ℝ) ≤ -r * s) (t : Rooted) :
    0 < stemAmplitude r s t := by
  obtain ⟨hq, hratio⟩ := weights_positive t (-r * s) hactivity
  have hps : (0 : ℝ) < (2 / 3 - r) := by linarith
  have hmul := mul_pos hps hq
  have hamp : 0 < amplitude r s t := by
    dsimp [amplitude]
    nlinarith only [hmul, hratio]
  exact div_pos (mul_pos (hr.trans_lt hrs) hamp) (sub_pos.mpr hrs)

private theorem powers_split {a b : ℝ} (hb : 0 < b) {k j : ℕ} (hj : j ≤ k) :
    a^j * b^(k - j) = b^k * (a / b)^j := by
  rw [div_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ hb.ne')).2
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj, mul_comm]

theorem eventual_decrease {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsmall : r ≤ 1/6)
    (hsum : r + s = 1) (hactivity : -(4 / 27 : ℝ) ≤ -r * s)
    (hcompare : stemAmplitude r s exampleA < stemAmplitude r s exampleB)
    {k i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    ∀ᶠ m in atTop, (backboneWeights (-r * s) s m (attachments k j)).1 <
      (backboneWeights (-r * s) s m (attachments k i)).1 := by
  have hi := hij.le.trans hj
  have hA := stemAmplitude_positive hr hrs hsmall hactivity exampleA
  have hB := stemAmplitude_positive hr hrs hsmall hactivity exampleB
  obtain ⟨hq, hb⟩ := pathWeights_positive (-r) (by linarith : -(1 / 4 : ℝ) ≤ -r) k
  have hp : 0 < (pathWeights (-r) k).1 := by linarith
  apply (attachment_limit hr hrs hsum hj).eventually_lt (attachment_limit hr hrs hsum hi)
  rw [powers_split hB hj, powers_split hB hi]
  apply mul_lt_mul_of_pos_right _ hp
  apply mul_lt_mul_of_pos_left _ (pow_pos hB _)
  exact pow_right_strictAnti₀ (div_pos hA hB) ((div_lt_one hB).2 hcompare) hij

theorem eventual_increase {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hsmall : r ≤ 1/6)
    (hsum : r + s = 1) (hactivity : -(4 / 27 : ℝ) ≤ -r * s)
    (hcompare : stemAmplitude r s exampleB < stemAmplitude r s exampleA)
    {k i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    ∀ᶠ m in atTop, (backboneWeights (-r * s) s m (attachments k i)).1 <
      (backboneWeights (-r * s) s m (attachments k j)).1 := by
  have hi := hij.le.trans hj
  have hB := stemAmplitude_positive hr hrs hsmall hactivity exampleB
  obtain ⟨hq, hb⟩ := pathWeights_positive (-r) (by linarith : -(1 / 4 : ℝ) ≤ -r) k
  have hp : 0 < (pathWeights (-r) k).1 := by linarith
  apply (attachment_limit hr hrs hsum hi).eventually_lt (attachment_limit hr hrs hsum hj)
  rw [powers_split hB hi, powers_split hB hj]
  apply mul_lt_mul_of_pos_right _ hp
  apply mul_lt_mul_of_pos_left _ (pow_pos hB _)
  exact pow_right_strictMono₀ ((one_lt_div hB).2 hcompare) hij


end StemAntichain
