import StemBackbone

namespace StemAntichain

def backbone (m : ℕ) : Rooted → List Rooted → Rooted
  | t, [] => Rooted.unary (stem t (m + 1))
  | t, u :: us => Rooted.binary (stem t (m + 1)) (backbone m u us)

theorem stem_size (t : Rooted) (m : ℕ) : size (stem t m) = size t + m := by
  induction m with
  | zero => simp [stem]
  | succ m ih => simp [stem, size, ih, Nat.add_assoc]

theorem backbone_size (m : ℕ) (t : Rooted) (ts : List Rooted) :
    size (backbone m t ts) =
      ((t :: ts).map size).sum + (m + 2) * (ts.length + 1) := by
  induction ts generalizing t with
  | nil => simp [backbone, size, stem_size, Nat.add_assoc]
  | cons u us ih =>
    simp only [backbone, size, stem_size, ih, List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.mul_succ (m + 2) (us.length + 1)]
    omega

theorem backbone_weights_eq (x s : ℝ) (hs : s ≠ 0) (m : ℕ)
    (t : Rooted) (ts : List Rooted) :
    backboneWeights x s m (t :: ts) =
      let p := weights x (backbone m t ts)
      let scale := (s^(m + 1))^(ts.length + 1)
      (p.1 / scale, p.2 / scale) := by
  induction ts generalizing t with
  | nil =>
    simp only [backboneWeights, backbone, weights, List.length_nil, zero_add, pow_one, mul_one]
    congr 1
    ring
  | cons u us ih =>
    rw [backboneWeights, ih u]
    simp only [backbone, weights, List.length_cons, pow_succ _ (_ + 1)]
    apply Prod.ext <;> dsimp only
    · field_simp
    · field_simp


end StemAntichain
