import Mathlib

namespace StemAntichain

/-- Rooted trees with at most two children per vertex. -/
inductive Rooted
  | leaf
  | unary (child : Rooted)
  | binary (left right : Rooted)

open Rooted

def size : Rooted → ℕ
  | leaf => 1
  | unary child => size child + 1
  | binary left right => size left + size right + 1

/-- The full evaluation and the evaluation after deleting the root. -/
def weights {R : Type*} [CommRing R] (x : R) : Rooted → R × R
  | leaf => (1 + x, 1)
  | unary child =>
    let (p, q) := weights x child
    (p + x * q, p)
  | binary left right =>
    let (p₁, q₁) := weights x left
    let (p₂, q₂) := weights x right
    (p₁ * p₂ + x * (q₁ * q₂), p₁ * p₂)

def exampleA : Rooted :=
  binary leaf (binary leaf (binary leaf (binary (unary leaf) (unary leaf))))

def exampleB : Rooted :=
  binary (unary (unary leaf)) (binary (binary leaf leaf) (binary leaf leaf))

theorem example_orders : size exampleA = 11 ∧ size exampleB = 11 := by
  decide

def amplitude {R : Type*} [CommRing R] (r s : R) (t : Rooted) : R :=
  let (p, q) := weights (-r * s) t
  p - r * q

theorem exact_amplitude_differences :
    amplitude (1 / 20 : ℚ) (19 / 20) exampleA -
        amplitude (1 / 20 : ℚ) (19 / 20) exampleB =
      -99921132138559 / 32768000000000000000 ∧
    amplitude (1 / 6 : ℚ) (5 / 6) exampleA -
        amplitude (1 / 6 : ℚ) (5 / 6) exampleB =
      6222625 / 470184984576 := by
  norm_num [amplitude, weights, exampleA, exampleB]

theorem weights_positive (t : Rooted) (x : ℝ) (hx : -(4 / 27 : ℝ) ≤ x) :
    0 < (weights x t).2 ∧ (2 / 3 : ℝ) * (weights x t).2 ≤ (weights x t).1 := by
  induction t with
  | leaf =>
    simp only [weights]
    constructor <;> linarith
  | unary child ih =>
    rcases h : weights x child with ⟨p, q⟩
    rw [h] at ih
    rcases ih with ⟨hq, hbound⟩
    change 0 < q at hq
    change (2 / 3 : ℝ) * q ≤ p at hbound
    have hp : 0 < p := by linarith
    have hq' : q ≤ (3 / 2 : ℝ) * p := by linarith
    have hlo := mul_le_mul_of_nonneg_right hx hq.le
    simp only [weights, h]
    exact ⟨hp, by nlinarith⟩
  | binary left right ihLeft ihRight =>
    rcases h₁ : weights x left with ⟨p₁, q₁⟩
    rcases h₂ : weights x right with ⟨p₂, q₂⟩
    rw [h₁] at ihLeft
    rw [h₂] at ihRight
    rcases ihLeft with ⟨hq₁, hb₁⟩
    rcases ihRight with ⟨hq₂, hb₂⟩
    change 0 < q₁ at hq₁
    change 0 < q₂ at hq₂
    change (2 / 3 : ℝ) * q₁ ≤ p₁ at hb₁
    change (2 / 3 : ℝ) * q₂ ≤ p₂ at hb₂
    have hp₁ : 0 < p₁ := by linarith
    have hp₂ : 0 < p₂ := by linarith
    have hq₁' : q₁ ≤ (3 / 2 : ℝ) * p₁ := by linarith
    have hq₂' : q₂ ≤ (3 / 2 : ℝ) * p₂ := by linarith
    have hprod := mul_le_mul hq₁' hq₂' hq₂.le (by positivity)
    have hscale := mul_le_mul_of_nonpos_left hprod (show -(4 / 27 : ℝ) ≤ 0 by norm_num)
    have hlo := mul_le_mul_of_nonneg_right hx (mul_pos hq₁ hq₂).le
    simp only [weights, h₁, h₂]
    exact ⟨mul_pos hp₁ hp₂, by nlinarith⟩


end StemAntichain
