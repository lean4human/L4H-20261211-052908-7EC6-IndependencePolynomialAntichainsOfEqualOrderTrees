import StemWeights

open Filter Topology

namespace StemAntichain

def stem (t : Rooted) : ℕ → Rooted
  | 0 => t
  | n + 1 => Rooted.unary (stem t n)

private theorem stem_rec (t : Rooted) (x : ℝ) (n : ℕ) :
    (weights x (stem t (n + 2))).1 =
      (weights x (stem t (n + 1))).1 + x * (weights x (stem t n)).1 := rfl

theorem stem_closed_form (t : Rooted) {r s : ℝ} (hsum : r + s = 1) (hne : s ≠ r) (n : ℕ) :
    (weights (-r * s) (stem t n)).1 =
      (s * amplitude r s t / (s - r)) * s^n +
      ((weights (-r * s) t).1 - s * amplitude r s t / (s - r)) * r^n := by
  let x := -r * s
  let p := (weights x t).1
  let q := (weights x t).2
  let a := s * (p - r * q) / (s - r)
  let b := p - a
  change (weights x (stem t n)).1 = a * s^n + b * r^n
  have hr : r ^ 2 = r + x := by dsimp [x]; nlinarith [congrArg (r * ·) hsum]
  have hs : s ^ 2 = s + x := by dsimp [x]; nlinarith [congrArg (s * ·) hsum]
  have hbalance : a * (s - r) = s * (p - r * q) := by
    dsimp [a]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  induction n using Nat.twoStepInduction with
  | zero => simp [p, b, stem]
  | one =>
    change p + x * q = _
    simp only [pow_one]
    dsimp [b]
    have hp := congrArg (p * ·) hsum
    dsimp [x]
    nlinarith only [hbalance, hp]
  | more n ih₁ ih₂ =>
    rw [stem_rec, ih₁, ih₂]
    simp only [pow_add, pow_one]
    rw [hr, hs]
    ring

theorem stem_fst_tendsto (t : Rooted) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hsum : r + s = 1) :
    Tendsto (fun n : ℕ => (weights (-r * s) (stem t n)).1 / s^n) atTop
      (𝓝 (s * amplitude r s t / (s - r))) := by
  let a := s * amplitude r s t / (s - r)
  let b := (weights (-r * s) t).1 - a
  have hs : 0 < s := hr.trans_lt hrs
  have decays := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr hs.le) ((div_lt_one hs).2 hrs)
  have tends : Tendsto (fun n : ℕ => a + b * (r / s)^n) atTop (𝓝 a) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.mul decays)
  refine tends.congr' (.of_forall fun n => ?_)
  change _ = (weights (-r * s) (stem t n)).1 / s^n
  rw [stem_closed_form t hsum (ne_of_gt hrs)]
  change a + b * (r / s)^n = (a * s^n + b * r^n) / s^n
  rw [div_pow]
  field_simp

theorem stem_snd_succ_tendsto (t : Rooted) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hsum : r + s = 1) :
    Tendsto (fun n : ℕ => (weights (-r * s) (stem t (n + 1))).2 / s^(n+1)) atTop
      (𝓝 ((s * amplitude r s t / (s - r)) / s)) := by
  refine ((stem_fst_tendsto t hr hrs hsum).div_const s).congr' (.of_forall fun n => ?_)
  change (weights (-r * s) (stem t n)).1 / s^n / s =
    (weights (-r * s) (stem t n)).1 / s^(n + 1)
  rw [pow_succ, div_div]


end StemAntichain
