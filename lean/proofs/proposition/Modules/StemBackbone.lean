import StemLimits

open Filter Topology

namespace StemAntichain

def pathWeights (y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 =>
    let (p, q) := pathWeights y n
    (p + y * q, p)

theorem pathWeights_positive (y : ℝ) (hy : -(1 / 4 : ℝ) ≤ y) (n : ℕ) :
    0 < (pathWeights y n).2 ∧ (1 / 2 : ℝ) * (pathWeights y n).2 ≤ (pathWeights y n).1 := by
  induction n with
  | zero => norm_num [pathWeights]
  | succ n ih =>
    rcases h : pathWeights y n with ⟨p, q⟩
    rw [h] at ih
    obtain ⟨hq, hb⟩ := ih
    change 0 < q at hq
    change (1 / 2 : ℝ) * q ≤ p at hb
    have hp : 0 < p := by linarith
    have hlo := mul_le_mul_of_nonneg_right hy hq.le
    simp only [pathWeights, h]
    exact ⟨hp, by linarith⟩

/-- Conditional weights along a backbone, after dividing out the positive stem powers. -/
noncomputable def backboneWeights (x s : ℝ) (m : ℕ) : List Rooted → ℝ × ℝ
  | [] => (1, 1)
  | t :: ts =>
    let (p, q) := weights x (stem t (m + 1))
    let (a, b) := backboneWeights x s m ts
    (p / s^(m + 1) * a + x * (q / s^(m + 1) * b), p / s^(m + 1) * a)

noncomputable def stemAmplitude (r s : ℝ) (t : Rooted) : ℝ :=
  s * amplitude r s t / (s - r)

theorem backbone_limits {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hsum : r + s = 1) (ts : List Rooted) :
    let x := -r * s
    let c := (ts.map (stemAmplitude r s)).prod
    let path := pathWeights (-r) ts.length
    Tendsto (fun m : ℕ => (backboneWeights x s m ts).1) atTop (𝓝 (c * path.1)) ∧
    Tendsto (fun m : ℕ => (backboneWeights x s m ts).2) atTop (𝓝 (c * path.2)) := by
  have hs : 0 < s := hr.trans_lt hrs
  induction ts with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, backboneWeights, pathWeights,
      mul_one]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | cons t ts ih =>
    dsimp only at ih
    obtain ⟨hFirst, hSecond⟩ := ih
    have hp := (stem_fst_tendsto t hr hrs hsum).comp (tendsto_add_atTop_nat 1)
    have hq := stem_snd_succ_tendsto t hr hrs hsum
    have hP := hp.mul hFirst
    have hQ := hq.mul hSecond
    have hTotal := hP.add (tendsto_const_nhds.mul hQ :
      Tendsto (fun m : ℕ => (-r * s) *
        ((weights (-r * s) (stem t (m + 1))).2 / s^(m + 1) *
          (backboneWeights (-r * s) s m ts).2)) atTop _)
    simp only [List.map_cons, List.prod_cons, List.length_cons, backboneWeights, pathWeights]
    constructor
    · convert hTotal using 1
      · funext m
        rfl
      · congr 1
        simp only [stemAmplitude]
        field_simp
    · convert hP using 1
      · funext m
        rfl
      · congr 1
        simp only [stemAmplitude]
        ring


end StemAntichain
