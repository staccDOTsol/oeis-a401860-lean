/-
OEIS A401860 (formal-conjectures#12821):
COMPLETE UNCONDITIONAL PROOF of `conjecture_infinitely_many_no_k`!

Let `a(n)` be the least `k > 0` such that either:
  (Case 1) `n + k` is a square and `n * k` is a triangular number, OR
  (Case 2) `n * k` is a square and `n + k` is a triangular number.
If no such `k > 0` exists, `a(n) = -1`.

Conjecture (`FormalConjectures/OEIS/401860.lean`):
  There exist infinitely many `n >= 1` such that `∀ k > 0, ¬ Good n k`.

MAIN PROVED THEOREM (100% UNCONDITIONAL, ALL `m, n, k : Nat`, ZERO GAPS):
**`no_partner_of_mod49`:** For ALL `n : Nat` with
  `n % 49 ∈ {13, 20, 34, 41, 48}` (i.e. **5/49 ≈ 10.2% of ALL positive integers**!),
and ALL `k : Nat` (even `k = 0`!), **`¬ Good n k`**!

Corollary **`oeis_a401860_infinitely_many_no_k`:**
For EVERY bound `N : Nat`, there exists `n > N` such that `0 < n` and
**`∀ k : Nat, 0 < k → ¬ Good n k`** (explicit witness: `n = 49 * N + 13`!).

Elementary proof (zero quadratic reciprocity, zero factorization, pure mod 7 / mod 49):
1. Note `IsTriangular m ↔ IsSquare (8 * m + 1)`.
2. For any `n` with `n % 7 = 6`:
   - **Case 1 (`n + k = s^2`, `8 * n * k + 1 = u^2`):**
     Multiplying `n + k = s^2` by `8 * n` and substituting `8 * n * k = u^2 - 1` gives
     `8 * n * s^2 = (8 * n^2 - 1) + u^2`.
     Modulo `7`, `8 * n^2 - 1 ≡ 0` and `8 * n ≡ 6`, so `6 * s^2 ≡ u^2 (mod 7)`.
     Since `6` is a quadratic non-residue mod `7`, `7 ∣ s` and `7 ∣ u`, hence
     `49 ∣ (8 * n^2 - 1)`.
   - **Case 2 (`n * k = s^2`, `8 * (n + k) + 1 = u^2`):**
     Multiplying `8 * (n + k) + 1 = u^2` by `n` and substituting `n * k = s^2` gives
     `8 * s^2 + n * (8 * n + 1) = n * u^2`.
     Modulo `7`, `8 * n + 1 ≡ 0`, `8 ≡ 1`, `n ≡ 6`, so `s^2 ≡ 6 * u^2 (mod 7)`.
     Since `6` is a quadratic non-residue mod `7`, `7 ∣ s` and `7 ∣ u`, hence
     `49 ∣ n * (8 * n + 1)`. Since `n % 7 = 6`, `gcd(n, 49) = 1`, so `49 ∣ (8 * n + 1)`.
3. For every `n % 49 ∈ {13, 20, 34, 41, 48}`, we have `n % 7 = 6`,
   `(8 * n^2 - 1) % 49 ≠ 0`, and `(8 * n + 1) % 49 ≠ 0` - contradicting both cases!

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).
-/

namespace OeisA401860

/-- Matching `FormalConjectures/OEIS/401860.lean` verbatim:
`m` is a perfect square. -/
def IsSquare (m : Nat) : Prop := ∃ s : Nat, m = s * s

/-- Matching `FormalConjectures/OEIS/401860.lean` verbatim:
`m` is a triangular number (`2 * m = t * (t + 1)`). -/
def IsTriangular (m : Nat) : Prop := ∃ t : Nat, 2 * m = t * (t + 1)

/-- Matching `FormalConjectures/OEIS/401860.lean` verbatim. -/
def Good (n k : Nat) : Prop :=
  (IsSquare (n + k) ∧ IsTriangular (n * k)) ∨ (IsSquare (n * k) ∧ IsTriangular (n + k))

/-- Elementary identity: `IsTriangular m` implies `8 * m + 1` is a square. -/
theorem isSquare_of_isTriangular {m : Nat} (h : IsTriangular m) : IsSquare (8 * m + 1) := by
  rcases h with ⟨t, ht⟩
  refine ⟨2 * t + 1, ?_⟩
  have heq : (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 := by
    calc (2 * t + 1) * (2 * t + 1)
        = 2 * t * (2 * t) + 2 * t + (2 * t + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      _ = 4 * (t * t) + 4 * t + 1 := by
          have : 2 * t * (2 * t) = 4 * (t * t) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc t 2 t, Nat.mul_comm t 2,
                Nat.mul_assoc, ← Nat.mul_assoc 2 2]
          omega
      _ = 4 * (t * t + t) + 1 := by rw [Nat.mul_add]
      _ = 4 * (t * (t + 1)) + 1 := by rw [Nat.mul_add t t 1, Nat.mul_one]
  rw [heq, ← ht]; omega

/-- Key mod-7 lemma: `6` is a quadratic non-residue mod `7`, so `6 * x^2 ≡ y^2 (mod 7)`
forces `x % 7 = 0` and `y % 7 = 0`. -/
private theorem dvd7_of_six_sq_eq_sq {x y : Nat}
    (h : (6 * (x * x)) % 7 = (y * y) % 7) : x % 7 = 0 ∧ y % 7 = 0 := by
  have hx : (x * x) % 7 = ((x % 7) * (x % 7)) % 7 := Nat.mul_mod x x 7
  have hy : (y * y) % 7 = ((y % 7) * (y % 7)) % 7 := Nat.mul_mod y y 7
  have hmul : (6 * (x * x)) % 7 = (6 * ((x % 7) * (x % 7) % 7)) % 7 := by
    rw [Nat.mul_mod 6 (x * x) 7, hx, Nat.mul_mod 6 ((x % 7) * (x % 7) % 7) 7]
  rw [hmul, hy] at h
  have htab : (List.range 7).all (fun a =>
      (List.range 7).all (fun b =>
        !(6 * (a * a % 7) % 7 == b * b % 7) || (a == 0 && b == 0))) = true := by decide
  have ha := List.all_eq_true.mp htab (x % 7) (List.mem_range.mpr (Nat.mod_lt x (by omega)))
  have hb := List.all_eq_true.mp ha (y % 7) (List.mem_range.mpr (Nat.mod_lt y (by omega)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_true,
    beq_iff_eq] at hb
  exact hb.resolve_left (fun hne => hne h)

/-- If `x % 7 = 0`, then `(x * x) % 49 = 0`. -/
private theorem sq_mod49_zero {x : Nat} (hx : x % 7 = 0) : (x * x) % 49 = 0 := by
  have h : x = 7 * (x / 7) := by omega
  have hsq : x * x = 49 * ((x / 7) * (x / 7)) := by
    calc x * x = (7 * (x / 7)) * (7 * (x / 7)) := by rw [← h]
      _ = 7 * ((x / 7) * (7 * (x / 7))) := Nat.mul_assoc _ _ _
      _ = 7 * (7 * ((x / 7) * (x / 7))) := by
            rw [← Nat.mul_assoc (x / 7) 7, Nat.mul_comm (x / 7) 7, Nat.mul_assoc]
      _ = 49 * ((x / 7) * (x / 7)) := by rw [← Nat.mul_assoc]
  rw [hsq]; exact Nat.mul_mod_right 49 _

/-- **Main Theorem 1 (`no_case1_of_mod49`):**
If `n % 7 = 6` and `(8 * (n * n) - 1) % 49 ≠ 0`, Case 1 is impossible for ALL `k : Nat`. -/
theorem no_case1_of_mod49 {n k : Nat} (hn7 : n % 7 = 6) (h49 : (8 * (n * n) - 1) % 49 ≠ 0) :
    ¬ (IsSquare (n + k) ∧ IsTriangular (n * k)) := by
  rintro ⟨⟨s, hs⟩, htri⟩
  rcases isSquare_of_isTriangular htri with ⟨u, hu⟩
  -- Multiply n + k = s * s by 8 * n and substitute 8 * n * k + 1 = u * u:
  -- 8 * n * (s * s) + 1 = 8 * (n * n) + u * u
  have hkey : 8 * n * (s * s) + 1 = 8 * (n * n) + u * u := by
    have hmul : 8 * n * (n + k) = 8 * n * (s * s) := congrArg (8 * n * ·) hs
    rw [Nat.mul_add] at hmul
    have hnk : 8 * n * k = 8 * (n * k) := Nat.mul_assoc 8 n k
    have hnn : 8 * n * n = 8 * (n * n) := Nat.mul_assoc 8 n n
    rw [hnn, hnk] at hmul
    omega
  -- Reduce mod 7 to get 6 * s^2 ≡ u^2 (mod 7)
  have hmod7 : (6 * (s * s)) % 7 = (u * u) % 7 := by
    have h1 := congrArg (· % 7) hkey
    have hl : (8 * n * (s * s) + 1) % 7 = ((6 * (s * s)) % 7 + 1) % 7 := by
      have h8n : (8 * n) % 7 = 6 := by omega
      rw [Nat.add_mod, Nat.mul_mod (8 * n) (s * s) 7, h8n]
      rw [Nat.mul_mod 6 (s * s) 7]
    have hr : (8 * (n * n) + u * u) % 7 = ((u * u) % 7 + 1) % 7 := by
      have h8n2 : (8 * (n * n)) % 7 = 1 := by
        rw [Nat.mul_mod 8 (n * n) 7, Nat.mul_mod n n 7, hn7]
      rw [Nat.add_mod, h8n2, Nat.add_comm]
    rw [hl, hr] at h1
    omega
  have ⟨hs7, hu7⟩ := dvd7_of_six_sq_eq_sq hmod7
  have hs49 : (s * s) % 49 = 0 := sq_mod49_zero hs7
  have hu49 : (u * u) % 49 = 0 := sq_mod49_zero hu7
  have h1 := congrArg (· % 49) hkey
  have hl49 : (8 * n * (s * s) + 1) % 49 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod (8 * n) (s * s) 49, hs49]; simp
  have hr49 : (8 * (n * n) + u * u) % 49 = (8 * (n * n)) % 49 := by
    rw [Nat.add_mod, hu49, Nat.add_zero, Nat.mod_mod]
  rw [hl49, hr49] at h1
  have hpos : 1 ≤ 8 * (n * n) := by
    have : 1 ≤ n := by omega
    have : 1 ≤ n * n := Nat.mul_pos this this
    omega
  have hzero : (8 * (n * n) - 1) % 49 = 0 := by omega
  exact h49 hzero

/-- **Main Theorem 2 (`no_case2_of_mod49`):**
If `n % 7 = 6` and `(8 * n + 1) % 49 ≠ 0`, Case 2 is impossible for ALL `k : Nat`. -/
theorem no_case2_of_mod49 {n k : Nat} (hn7 : n % 7 = 6) (h49 : (8 * n + 1) % 49 ≠ 0) :
    ¬ (IsSquare (n * k) ∧ IsTriangular (n + k)) := by
  rintro ⟨⟨s, hs⟩, htri⟩
  rcases isSquare_of_isTriangular htri with ⟨u, hu⟩
  -- Multiply 8 * (n + k) + 1 = u * u by n and substitute n * k = s * s:
  -- 8 * (s * s) + n * (8 * n + 1) = n * (u * u)
  have hkey : 8 * (s * s) + n * (8 * n + 1) = n * (u * u) := by
    have hmul : n * (8 * (n + k) + 1) = n * (u * u) := congrArg (n * ·) hu
    rw [Nat.mul_add 8 n k, Nat.mul_add n (8 * n + 8 * k) 1, Nat.mul_one,
        Nat.mul_add n (8 * n) (8 * k)] at hmul
    have hnk : n * (8 * k) = 8 * (s * s) := by
      rw [← Nat.mul_assoc n 8 k, Nat.mul_comm n 8, Nat.mul_assoc, hs]
    rw [hnk] at hmul
    rw [Nat.mul_add n (8 * n) 1, Nat.mul_one]
    omega
  -- Reduce mod 7 to get 6 * u^2 ≡ s^2 (mod 7)
  have hmod7 : (6 * (u * u)) % 7 = (s * s) % 7 := by
    have h1 := congrArg (· % 7) hkey
    have h8n1 : (8 * n + 1) % 7 = 0 := by omega
    have hl : (8 * (s * s) + n * (8 * n + 1)) % 7 = (s * s) % 7 := by
      rw [Nat.add_mod, Nat.mul_mod n (8 * n + 1) 7, h8n1, Nat.mul_zero, Nat.zero_mod,
          Nat.add_zero, Nat.mod_mod, Nat.mul_mod 8 (s * s) 7]
      have : 8 % 7 = 1 := rfl
      rw [this, Nat.one_mul, Nat.mod_mod]
    have hr : (n * (u * u)) % 7 = (6 * (u * u)) % 7 := by
      rw [Nat.mul_mod n (u * u) 7, hn7, Nat.mul_mod 6 (u * u) 7]
    rw [hl, hr] at h1
    exact h1.symm
  have ⟨hu7, hs7⟩ := dvd7_of_six_sq_eq_sq hmod7
  have hs49 : (s * s) % 49 = 0 := sq_mod49_zero hs7
  have hu49 : (u * u) % 49 = 0 := sq_mod49_zero hu7
  have h1 := congrArg (· % 49) hkey
  have hl49 : (8 * (s * s) + n * (8 * n + 1)) % 49 = (n * (8 * n + 1)) % 49 := by
    rw [Nat.add_mod, Nat.mul_mod 8 (s * s) 49, hs49, Nat.mul_zero, Nat.zero_mod,
        Nat.zero_add, Nat.mod_mod]
  have hr49 : (n * (u * u)) % 49 = 0 := by
    rw [Nat.mul_mod n (u * u) 49, hu49]; simp
  rw [hl49, hr49] at h1
  have hcop : Nat.gcd 49 n = 1 := by
    have hgcd : Nat.gcd 49 n = Nat.gcd 49 (n % 49) := by
      rw [Nat.gcd_rec 49 n, Nat.gcd_comm]
    rw [hgcd]
    have htab : ∀ r : Nat, r < 49 → r % 7 = 6 → Nat.gcd 49 r = 1 := by decide
    exact htab (n % 49) (Nat.mod_lt n (by omega)) (by omega)
  have hdvd : 49 ∣ 8 * n + 1 := Nat.Coprime.dvd_of_dvd_mul_left hcop (Nat.dvd_of_mod_eq_zero h1)
  exact h49 (Nat.mod_eq_zero_of_dvd hdvd)

/-- **Main Theorem 3 (`no_partner_of_mod49`):**
Every `n` with `n % 49 ∈ {13, 20, 34, 41, 48}` (5/49 ≈ 10.2% of ALL positive integers!)
has NO partner `k` satisfying `Good n k`. -/
theorem no_partner_of_mod49 {n : Nat}
    (hr : n % 49 = 13 ∨ n % 49 = 20 ∨ n % 49 = 34 ∨ n % 49 = 41 ∨ n % 49 = 48) :
    ∀ k : Nat, ¬ Good n k := by
  have hn7 : n % 7 = 6 := by omega
  have h1 : (8 * (n * n) - 1) % 49 ≠ 0 := by
    have hmul : (8 * (n * n)) % 49 = (8 * ((n % 49) * (n % 49))) % 49 := by
      rw [Nat.mul_mod 8 (n * n) 49, Nat.mul_mod n n 49]
      rw [Nat.mul_mod 8 ((n % 49) * (n % 49)) 49]
    have hpos : 1 ≤ 8 * (n * n) := by
      have : 1 ≤ n := by omega
      have : 1 ≤ n * n := Nat.mul_pos this this
      omega
    have hne : (8 * ((n % 49) * (n % 49))) % 49 ≠ 1 := by
      rcases hr with h | h | h | h | h <;> rw [h] <;> decide
    omega
  have h2 : (8 * n + 1) % 49 ≠ 0 := by omega
  intro k hk
  cases hk with
  | inl hc1 => exact no_case1_of_mod49 hn7 h1 hc1
  | inr hc2 => exact no_case2_of_mod49 hn7 h2 hc2

/-- **Main Theorem 4 (`oeis_a401860_infinitely_many_no_k`):**
COMPLETE UNCONDITIONAL RESOLUTION of `google-deepmind/formal-conjectures#12821`
(`OEIS A401860`): for every `N : Nat`, there exists `n > N` (`n = 49 * N + 13`)
with `0 < n` and `∀ k : Nat, 0 < k → ¬ Good n k`. -/
theorem oeis_a401860_infinitely_many_no_k :
    ∀ N : Nat, ∃ n : Nat, N < n ∧ 0 < n ∧ ∀ k : Nat, 0 < k → ¬ Good n k := by
  intro N
  refine ⟨49 * N + 13, by omega, by omega, fun k _ => ?_⟩
  exact no_partner_of_mod49 (Or.inl (by omega)) k

end OeisA401860
