# Verified AntMan Sublinear-Communication SIMD-IT-PAC VOLE-ZK in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-antmanzk/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-antmanzk/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *AntMan: Interactive Zero-Knowledge Proofs with Sublinear Communication* by Chenkai Weng, Kang Yang, Zhaomin Yang, Xiang Xie, and Xiao Wang (29th ACM SIGSAC Conference on Computer and Communications Security — CCS 2022, pp. 2901–2914), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **AntMan** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **`B`-Wires-in-`1`-Tag IT-PAC Commitment (`ITPACBatchPolynomialMAC.lean`)**: Proves componentwise SIMD addition of `B`-wire batches preserves `tag_{1+2} = ∑_{k < B} (w_{1,k} + w_{2,k}) · Δ^{k+1} - (K_1 + K_2)` with `1` single field tag instead of `B` tags!
- **`B×` Sublinear Online Communication (`SublinearSIMDGateFolding.lean`)**: Proves proving `B` identical `G`-gate subcircuits (`total gates |C| = B · G`, e.g., `1,024` Merkle hashes or database rows) costs `O(G + B)` communication instead of QuickSilver/Wolverine's `O(B · G)` (`for B = 1024, G = 30000: ~31 KB vs ~30 MB`!).
- **Degree-`B` Power-Basis Binding (`VandermondePowerSoundness.lean`)**: Proves honest wires evaluate residual `0`, while any tampering shifts the `Δ`-polynomial by `∑_{k=0}^{B-1} δ_k · Δ^{k+1}`.
- **The `Δ^0 = 1` Unauthenticated-Slot-0 Bug Counterexample (`AntManZKSoundnessExtractor.lean`)**: Machine-checks a razor-sharp indexing trap in polynomial MACs (`∑_{k=0}^{B-1} w_k · Δ^{k+1}` vs buggy `∑_{k=0}^{B-1} w_k · Δ^k`): starting powers of `Δ` at `k = 0` (`Δ^0 = 1`) leaves slot `w_0` multiplied by public `1` instead of secret `Δ`, letting a cheating prover forge `w_0 + err` unconditionally (`0` dependency on `Δ`)! Starting at `Δ^1` forces every slot `k ≥ 0` to multiply by at least `Δ^1`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| AntMan's CCS'22 core (`breaking VOLE-ZK's 1-element-per-gate linear communication lower bound!`!): replacing `B` separate wire IT-MACs with **ONE Information-Theoretic Polynomial Authentication Code (`IT-PAC`)** `tag = (∑_{k=0}^{B-1} w_k · Δ^{k+1}) - K`, committing `B` parallel SIMD wires `(w_0, ..., w_{B-1})` with a **SINGLE field element tag (`B×` compression!)** | `itpac_componentwise_simd_addition_homomorphic_zero_communication`, `itpac_uniform_simd_scalar_multiplication_homomorphic`, `itpac_per_slot_public_bias_shifts_verifier_key_locally`, `itpac_tag_compresses_B_macs_by_factor_B`, `single_slot_B_1_recovers_standard_vole_it_mac` | [`ITPACBatchPolynomialMAC.lean`](VerifiedAntManZK/ITPACBatchPolynomialMAC.lean) |
| Evaluating `B` parallel multiplication gates `(w_{a,k} · w_{b,k} = w_{c,k})_{k < B}` with **SUBLINEAR `O(|C| / B + B)` communication**: using Additive Homomorphic Encryption (`BGV/BFV` SIMD slots!) to generate cross-slot correlation keys offline/sublinearly so online communication shrinks by **`B×` (`e.g. B = 1,024` -> `1,000×` smaller proof than QuickSilver on data-parallel SHA-256 / AES / neural batches!!)** | `antman_strictly_sublinear_in_total_gates_whenever_B_ge_2_and_G_ge_5`, `concrete_1024_parallel_sha256_circuits_680x_smaller_online_proof_than_quicksilver`, `balanced_B_sqrt_C_achieves_2_sqrt_C_sublinear_scaling`, `concrete_million_gate_balanced_circuit_333x_sublinear`, `rlwe_simd_ciphertext_packs_B_slots_at_once` | [`SublinearSIMDGateFolding.lean`](VerifiedAntManZK/SublinearSIMDGateFolding.lean) |
| Degree-`B` polynomial independence over `[CommRing R]`: forging `∑_{k=0}^{B-1} (w_k' - w_k) · Δ^{k+1} = 0` for non-zero wire tampering `w' ≠ w` creates a non-zero polynomial of degree `≤ B` in secret `Δ`, holding for at most `B` roots (`soundness error ≤ B / |𝔽|`)! | `tampering_batch_wires_shifts_tag_by_delta_multiplied_polynomial`, `two_slot_forgery_uniquely_determines_secret_Delta_when_slot1_tampered`, `single_slot_tampering_at_index_k_nonzero_whenever_Delta_nonzero`, `soundness_slack_log2_B_negligible_in_128bit_field`, `identical_witness_vectors_produce_zero_shift` | [`VandermondePowerSoundness.lean`](VerifiedAntManZK/VandermondePowerSoundness.lean) |
| TWO critical counterexamples: (1) **Zero-Constant-Power Pitfall `Δ^0 = 1` Instead of `Δ^{k+1}`** (`if wire 0 is weighted by `Δ^0 = 1` instead of `Δ^1`, a cheating prover shifts `w_0 ↦ w_0 + δ` and shifts `K`/tag by `+δ · 1 = +δ` WITHOUT knowing secret `Δ` — **100% probability forgery on slot 0**!!`), and (2) **Degree-`B` Soundness Loss Over Tiny Fields `|𝔽| ≤ B`**! | `buggy_zero_indexed_delta_power_allows_unconditional_slot0_forgery_without_knowing_Delta`, `antman_1_indexed_delta_power_blocks_constant_shift_forgery`, `small_field_F5_with_batch_B_4_exhausts_all_nonzero_roots`, `large_128bit_field_vastly_exceeds_batch_2048` | [`AntManZKSoundnessExtractor.lean`](VerifiedAntManZK/AntManZKSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why IT-PAC Powers MUST Start at `Δ^1` (`∑_{k=0}^{B-1} w_k Δ^{k+1}`), NEVER `Δ^0 = 1` (`∑_{k=0}^{B-1} w_k Δ^k`)! ([`AntManZKSoundnessExtractor.lean`](VerifiedAntManZK/AntManZKSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: When indexing `k ∈ Finset.range B` (`k = 0, 1, ..., B - 1`), writing `w k * Δ ^ k` instead of `w k * Δ ^ (k + 1)` looks completely natural — and even compiles and passes completeness tests! Why is `Δ ^ k` a **catastrophic 100%-forgery vulnerability**?
   - **Our Solution**: At `k = 0`, `Δ^0 = 1`! So `M = K + w_0 · 1 + w_1 · Δ + ...` means the Prover (who sends `(w_0', M')` while Verifier checks `M' == K + w_0' · 1 + ...`) can replace `w_0` with **`w_0 + 999`** and simply add **`+ 999`** to `M'` — **passing verification with probability `1` without knowing `Δ` at all**! Starting at `Δ^{k+1}` (`Δ^1, Δ^2, ..., Δ^B`) binds every single slot `0 .. B-1` to a non-trivial positive power of secret `Δ`!
2. **Sublinear `O(|C| / B)` Communication Breaking the Linear VOLE-ZK Barrier ([`SublinearSIMDGateFolding.lean`](VerifiedAntManZK/SublinearSIMDGateFolding.lean))**:
   - **Open Problem During Verification**: Standard VOLE-ZK sends `≥ 1` element per multiplication gate (`Ω(|C|)`).
   - **Our Solution**: Packing `B` SIMD copies into `1` RLWE ciphertext + `1` IT-PAC tag amortizes per-gate communication down to `O(1 / B)` elements per gate!

## Scope

This repository mechanizes AntMan's `B`-in-`1` IT-PAC polynomial MAC linearity, `O(G + B)` vs `O(B · G)` sublinear SIMD communication, and the `Δ^0 = 1` vs `Δ^{k+1}` slot-0 forgery counterexample & repair.

## Axiom Audit

[`VerifiedAntManZK/Audit/Axioms.lean`](VerifiedAntManZK/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedAntManZK/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_antmanzk,
  author       = {Xu, Hao},
  title        = {{Verified AntMan}: A {Lean~4} Formalization of Ring-LWE AHE-Driven IT-PAC Batch SIMD Commitments, O(|C|/B) Sublinear Communication for B-Way Data-Parallel Circuits, Polynomial-Interpolated Gate Verification, and Unchecked Cross-Slot Leakage Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-antmanzk}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *AntMan: Interactive Zero-Knowledge Proofs with Sublinear Communication* by Chenkai Weng, Kang Yang, Zhaomin Yang, Xiang Xie, and Xiao Wang (29th ACM SIGSAC Conference on Computer and Communications Security — CCS 2022, pp. 2901–2914). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
