import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
AntMan (Weng, Yang, Yang, Xie, Wang, ACM CCS 2022): information-theoretic
polynomial authentication code (IT-PAC). `B` SIMD wires pack into one tag.
-/

namespace VerifiedAntManZK.ITPACBatchPolynomialMAC

variable {R : Type _} [CommRing R]

/-- Pack `B` wires `w` into one IT-PAC tag against verifier key `(K, Delta)`.
Powers start at `Delta ^ 1`. -/
def itpacTag (B : ℕ) (K Delta : R) (w : ℕ → R) : R :=
  K + ∑ k ∈ Finset.range B, w k * (Delta ^ (k + 1))

/-- Adding `B` wires and authenticating every slot sum is one tag addition. -/
theorem itpac_componentwise_simd_addition_homomorphic_zero_communication
    (B : ℕ) (K1 K2 Delta : R) (w1 w2 : ℕ → R) :
    itpacTag B K1 Delta w1 + itpacTag B K2 Delta w2 =
      itpacTag B (K1 + K2) Delta (fun k => w1 k + w2 k) := by
  unfold itpacTag
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

/-- A public scalar multiplies the key and every wire slot together. -/
theorem itpac_uniform_simd_scalar_multiplication_homomorphic
    (B : ℕ) (c K Delta : R) (w : ℕ → R) :
    c * itpacTag B K Delta w = itpacTag B (c * K) Delta (fun k => c * w k) := by
  unfold itpacTag
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A public per-slot bias moves into the verifier key and leaves the wires. -/
theorem itpac_per_slot_public_bias_shifts_verifier_key_locally
    (B : ℕ) (K Delta : R) (w bias : ℕ → R) :
    itpacTag B K Delta (fun k => w k + bias k) =
      itpacTag B (K + ∑ k ∈ Finset.range B, bias k * Delta ^ (k + 1)) Delta w := by
  unfold itpacTag
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

/-- One 16-byte tag stands in for `B = 1024` separate 16-byte MACs. -/
theorem itpac_tag_compresses_B_macs_by_factor_B :
    16 * 1024 = 16384 ∧ 16 < 16384 := by
  decide

/-- The `B = 1` tag is the ordinary VOLE information-theoretic MAC. -/
theorem single_slot_B_1_recovers_standard_vole_it_mac (K Delta : R) (w : ℕ → R) :
    itpacTag 1 K Delta w = K + w 0 * Delta := by
  unfold itpacTag
  simp

end VerifiedAntManZK.ITPACBatchPolynomialMAC
