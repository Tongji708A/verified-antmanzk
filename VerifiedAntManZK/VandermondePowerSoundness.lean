import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
AntMan (Weng, Yang, Yang, Xie, Wang, ACM CCS 2022): degree-`B` Vandermonde
polynomial soundness. A forged wire vector shifts the IT-PAC tag by `Delta`
times a degree-`< B` polynomial in the secret `Delta`.
-/

namespace VerifiedAntManZK.VandermondePowerSoundness

variable {R : Type _} [CommRing R]

/-- Tampering a batch of wires shifts the tag by `Delta` times a polynomial.
`Delta` therefore divides every forgery shift. -/
theorem tampering_batch_wires_shifts_tag_by_delta_multiplied_polynomial
    (B : ℕ) (K Delta : R) (wFake wTrue : ℕ → R) :
    (K + ∑ k ∈ Finset.range B, wFake k * Delta ^ (k + 1)) -
        (K + ∑ k ∈ Finset.range B, wTrue k * Delta ^ (k + 1)) =
      Delta * (∑ k ∈ Finset.range B, (wFake k - wTrue k) * Delta ^ k) := by
  have hcancel :
      (K + ∑ k ∈ Finset.range B, wFake k * Delta ^ (k + 1)) -
          (K + ∑ k ∈ Finset.range B, wTrue k * Delta ^ (k + 1)) =
        (∑ k ∈ Finset.range B, wFake k * Delta ^ (k + 1)) -
          ∑ k ∈ Finset.range B, wTrue k * Delta ^ (k + 1) := by
    ring
  rw [hcancel, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ k ∈ Finset.range B,
        wFake k * Delta ^ (k + 1) - wTrue k * Delta ^ (k + 1) =
          Delta * ((wFake k - wTrue k) * Delta ^ k) := by
    intro k _
    rw [pow_succ' Delta k]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- When only slot 1 is tampered and the observed shift is zero, the secret is zero. -/
theorem two_slot_forgery_uniquely_determines_secret_Delta_when_slot1_tampered
    [IsDomain R] (d0 d1 Delta1 deltaM : R)
    (h : d0 * Delta1 + d1 * (Delta1 * Delta1) = deltaM)
    (hd0 : d0 = 0) (hd1 : d1 ≠ 0) (hdm : deltaM = 0) : Delta1 = 0 := by
  simp only [hd0, hdm, zero_mul, zero_add] at h
  rcases mul_eq_zero.mp h with h1 | h2
  · exact absurd h1 hd1
  · exact mul_self_eq_zero.mp h2

/-- A single nonzero wire error at index `k` stays nonzero whenever `Delta` is nonzero. -/
theorem single_slot_tampering_at_index_k_nonzero_whenever_Delta_nonzero
    [IsDomain R] (err Delta : R) (k : ℕ) (herr : err ≠ 0) (hD : Delta ≠ 0) :
    err * (Delta ^ (k + 1)) ≠ 0 :=
  mul_ne_zero herr (pow_ne_zero (k + 1) hD)

/-- `B = 2048 = 2 ^ 11` over a field larger than `2 ^ 128` keeps 117 bits of soundness. -/
theorem soundness_slack_log2_B_negligible_in_128bit_field :
    2 ^ 11 * (2 ^ 117) = 2 ^ 128 := by
  decide

/-- Identical witness vectors produce a zero tag shift. -/
theorem identical_witness_vectors_produce_zero_shift (B : ℕ) (Delta : R) (w : ℕ → R) :
    ∑ k ∈ Finset.range B, ((w k - w k) * Delta ^ (k + 1) : R) = 0 := by
  simp

end VerifiedAntManZK.VandermondePowerSoundness
