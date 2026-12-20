import StemOrder

open Filter Topology

namespace StemAntichain

theorem amplitudes_at_first :
    stemAmplitude (1 / 20) (19 / 20) exampleA <
      stemAmplitude (1 / 20) (19 / 20) exampleB := by
  norm_num [stemAmplitude, amplitude, weights, exampleA, exampleB]

theorem amplitudes_at_second :
    stemAmplitude (1 / 6) (5 / 6) exampleB <
      stemAmplitude (1 / 6) (5 / 6) exampleA := by
  norm_num [stemAmplitude, amplitude, weights, exampleA, exampleB]

theorem uniform_opposite_orders (k : ℕ) :
    ∃ m, ∀ (i j : Fin k), i < j →
      (backboneWeights (-(19 / 400)) (19 / 20) m (attachments k j)).1 <
        (backboneWeights (-(19 / 400)) (19 / 20) m (attachments k i)).1 ∧
      (backboneWeights (-(5 / 36)) (5 / 6) m (attachments k i)).1 <
        (backboneWeights (-(5 / 36)) (5 / 6) m (attachments k j)).1 := by
  have h (i j : Fin k) :
      ∀ᶠ m in atTop, i < j →
        (backboneWeights (-(19 / 400)) (19 / 20) m (attachments k j)).1 <
          (backboneWeights (-(19 / 400)) (19 / 20) m (attachments k i)).1 ∧
        (backboneWeights (-(5 / 36)) (5 / 6) m (attachments k i)).1 <
          (backboneWeights (-(5 / 36)) (5 / 6) m (attachments k j)).1 := by
    by_cases hij : i < j
    · simp only [hij, true_implies]
      have ha := eventual_decrease (r := 1 / 20) (s := 19 / 20)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        amplitudes_at_first hij j.isLt.le
      have hb := eventual_increase (r := 1 / 6) (s := 5 / 6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        amplitudes_at_second hij j.isLt.le
      convert ha.and hb using 1; norm_num
    · exact .of_forall (fun _ hc => (hij hc).elim)
  exact (eventually_all.2 fun i => eventually_all.2 fun j => h i j).exists


end StemAntichain
