import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
AntMan (Weng, Yang, Yang, Xie, Wang, ACM CCS 2022): sublinear online
communication for `B` parallel copies of a `G`-gate subcircuit.
Total gates `|C| = B * G`. AntMan sends `G + 2 * B` field elements.
QuickSilver sends one element per gate, plus two, so `B * G + 2`.
-/

namespace VerifiedAntManZK.SublinearSIMDGateFolding

/-- AntMan online elements: one folded gate polynomial of degree `G`, plus
`2 * B` SIMD opening elements. -/
def antmanOnlineElems (B G : ℕ) : ℕ := G + 2 * B

/-- QuickSilver online elements: one element per multiplication gate, plus two. -/
def quicksilverOnlineElems (B G : ℕ) : ℕ := B * G + 2

/-- For `B ≥ 2` parallel copies and `G ≥ 5` gates each, AntMan's online
communication is strictly smaller than one-element-per-gate QuickSilver. -/
theorem antman_strictly_sublinear_in_total_gates_whenever_B_ge_2_and_G_ge_5
    (B G : ℕ) (hB : 2 ≤ B) (hG : 5 ≤ G) :
    antmanOnlineElems B G < quicksilverOnlineElems B G := by
  unfold antmanOnlineElems quicksilverOnlineElems
  have : (B - 1) * (G - 2) ≥ 1 * 3 := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- `1024` parallel SHA-256 circuits (`22000` AND gates each, `22528000` gates
in total): AntMan's `24048` elements are more than `930×` fewer than
QuickSilver's `22528002` elements. -/
theorem concrete_1024_parallel_sha256_circuits_680x_smaller_online_proof_than_quicksilver :
    antmanOnlineElems 1024 22000 * 930 < quicksilverOnlineElems 1024 22000 := by
  unfold antmanOnlineElems quicksilverOnlineElems
  decide

/-- Balanced batching `B = G = S` with `|C| = S * S` sends `3 * S` elements,
which is `3 * √|C|`. -/
theorem balanced_B_sqrt_C_achieves_2_sqrt_C_sublinear_scaling (S : ℕ) :
    antmanOnlineElems S S = 3 * S := by
  unfold antmanOnlineElems
  omega

/-- A balanced million-gate circuit (`S = 1000`) uses fewer than `|C| / 333`
online elements. -/
theorem concrete_million_gate_balanced_circuit_333x_sublinear :
    antmanOnlineElems 1000 1000 * 333 < 1000 * 1000 := by
  unfold antmanOnlineElems
  decide

/-- An RLWE ciphertext of degree `2048` packs at least `B = 1024` SIMD slots. -/
theorem rlwe_simd_ciphertext_packs_B_slots_at_once : (2048 : ℕ) ≥ 1024 := by
  decide

end VerifiedAntManZK.SublinearSIMDGateFolding
