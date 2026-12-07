import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
AntMan (Weng, Yang, Yang, Xie, Wang, ACM CCS 2022): IT-PAC powers must start
at `Delta ^ 1`. Indexing from `Delta ^ 0 = 1` leaves SIMD slot 0 unauthenticated,
so a constant shift of the tag forges that slot for every secret `Delta`.
A field no larger than the batch likewise has no unused nonzero root.
-/

namespace VerifiedAntManZK.AntManZKSoundnessExtractor

variable {R : Type _} [CommRing R]

/-- Buggy 0-indexed IT-PAC tag. The `k = 0` term is `w 0 * Delta ^ 0 = w 0`. -/
def buggyTag (B : ℕ) (K Delta : R) (w : ℕ → R) : R :=
  K + ∑ k ∈ Finset.range B, w k * (Delta ^ k)

/-- Adding `err` to the tag is accepted as `w 0 + err` for every `Delta`. -/
theorem buggy_zero_indexed_delta_power_allows_unconditional_slot0_forgery_without_knowing_Delta
    (K Delta err : R) (w : ℕ → R) :
    let M_forged := buggyTag 2 K Delta w + err
    M_forged = buggyTag 2 K Delta (fun k => if k = 0 then w 0 + err else w k) := by
  unfold buggyTag
  simp [Finset.sum_range_succ]
  ring

/-- AntMan's 1-indexed tag. Slot 0 is multiplied by `Delta`, not by `1`. -/
def goodTag (K Delta : ℤ) (w0 w1 : ℤ) : ℤ :=
  K + w0 * Delta + w1 * (Delta * Delta)

/-- A unit shift of `w0` matches a tag shift only when the guess equals `Delta`. -/
theorem antman_1_indexed_delta_power_blocks_constant_shift_forgery
    (K Delta w0 w1 c_guess : ℤ) :
    (goodTag K Delta w0 w1 + c_guess) =
        goodTag K Delta (w0 + 1) w1 ↔
      c_guess = Delta := by
  unfold goodTag
  constructor <;> intro h <;> linarith

/-- Over a prime field of size `5`, a degree-`4` difference polynomial vanishes
on every nonzero residue when the batch size is `4`. -/
theorem small_field_F5_with_batch_B_4_exhausts_all_nonzero_roots :
    ∀ D ∈ ({1, 2, 3, 4} : Finset ℤ),
      (D - 1) * (D - 2) * (D - 3) * (D - 4) = 0 := by
  decide

/-- A 128-bit field is far larger than an AntMan batch of size `2048`. -/
theorem large_128bit_field_vastly_exceeds_batch_2048 : 2048 < 2 ^ 128 := by
  decide

end VerifiedAntManZK.AntManZKSoundnessExtractor
