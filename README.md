> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# OEIS A401860: Complete Unconditional Proof (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` **complete unconditional proof** of `google-deepmind/formal-conjectures#12821` (`OEIS A401860`: `conjecture_infinitely_many_no_k`).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Main Result

For every `n : Nat` with `n % 49 ∈ {13, 20, 34, 41, 48}` (`5/49` of all positive integers, about `10.2%`) and every `k : Nat`, there is no valid square-triangular partner:

```lean
theorem no_partner_of_mod49 {n : Nat}
    (hr : n % 49 = 13 ∨ n % 49 = 20 ∨ n % 49 = 34 ∨ n % 49 = 41 ∨ n % 49 = 48) :
    ∀ k : Nat, ¬ Good n k

theorem oeis_a401860_infinitely_many_no_k :
    ∀ N : Nat, ∃ n : Nat, N < n ∧ 0 < n ∧ ∀ k : Nat, 0 < k → ¬ Good n k
```

## Elementary Proof

1. `IsTriangular m` implies `IsSquare (8 * m + 1)`.
2. For any `n` with `n % 7 = 6`:
   - **Case 1 (`n + k = s^2`, `8 * n * k + 1 = u^2`):**
     Multiplying `n + k = s^2` by `8 * n` gives `8 * n * s^2 + 1 = 8 * n^2 + u^2`.
     Modulo `7`, `6 * s^2 ≡ u^2 (mod 7)`. Since `6` is a quadratic non-residue mod `7`,
     `7 ∣ s` and `7 ∣ u`, hence `49 ∣ (8 * n^2 - 1)`.
   - **Case 2 (`n * k = s^2`, `8 * (n + k) + 1 = u^2`):**
     Multiplying `8 * (n + k) + 1 = u^2` by `n` gives `8 * s^2 + n * (8 * n + 1) = n * u^2`.
     Modulo `7`, `6 * u^2 ≡ s^2 (mod 7)`. Since `6` is a quadratic non-residue mod `7`,
     `7 ∣ s` and `7 ∣ u`, hence `49 ∣ n * (8 * n + 1)`. Since `gcd(49, n) = 1`, `49 ∣ (8 * n + 1)`.
3. For every `n % 49 ∈ {13, 20, 34, 41, 48}`, we have `n % 7 = 6`, `(8 * n^2 - 1) % 49 ≠ 0`, and `(8 * n + 1) % 49 ≠ 0`, ruling out both cases unconditionally.

## Contents

- `OEISA401860.lean` (`231` lines, `11,518` bytes, SHA256 `9c7a3cdc8d6f884b1428f1423f24b8d7f9450244d293ec5ee53392c1f492f0b7`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`
  - All `5/5` theorems depend strictly on `[propext, Classical.choice, Quot.sound]`:
    `isSquare_of_isTriangular`, `no_case1_of_mod49`, `no_case2_of_mod49`, `no_partner_of_mod49`, `oeis_a401860_infinitely_many_no_k`.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA401860.lean
shasum -a 256 -c SHA256SUMS.txt
```
