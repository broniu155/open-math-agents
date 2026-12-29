import OMAStatements.S_oeis_a347928
import Mathlib

-- Reduction oeis-a347928.R1 of A347928: content of the scaled Mandelbrot-Larsen polynomials P(n).
-- Credit: @MK-Henry
-- Proved here: (a) 2^(popcount n - 1) divides P(n), and exactly, because the leading coefficient is
-- Catalan(n-1); (b) P(n)(-2) = 0 for n >= 2 and e(n) := P(n)'(-2) obeys
-- e(n+2) = [n even] 2^(n+1) e((n+2)/2) - 4 e(n+1), whence e(2m) * 2^(v+3) = 2^(4m) * (1 - 2^(v+1)) with
-- v the 2-adic valuation of m. So an odd prime q dividing the content of P(2m) or P(2m+1) divides
-- 2^K - 1 with K = v + 1. What is left is split as follows.
-- H1, H2 (even and odd index): the prime 3 when K is even and not divisible by 3. A proof of these
-- two exists (3-adic comparison at the cube roots of unity plus a mod-3 power series argument) and
-- will be filed as proofs of the steps.
-- H3, H4 (even and odd index): the remaining cases, i.e. primes q >= 5, and q = 3 with 6 | K.

namespace OMA.R_oeis_a347928_R1

open Polynomial OMA.S_oeis_a347928

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Even (padicValNat 2 m + 1) → ¬ 3 ∣ padicValNat 2 m + 1 →
    ¬ (3 : ℤ) ∣ (P (2 * m)).content

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → Even (padicValNat 2 m + 1) → ¬ 3 ∣ padicValNat 2 m + 1 →
    ¬ (3 : ℤ) ∣ (P (2 * m + 1)).content

def H3 : Prop :=
  ∀ m q : ℕ, 1 ≤ m → q.Prime → q ≠ 2 → q ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    (q = 3 → 3 ∣ padicValNat 2 m + 1) → ¬ (q : ℤ) ∣ (P (2 * m)).content

def H4 : Prop :=
  ∀ m q : ℕ, 1 ≤ m → q.Prime → q ≠ 2 → q ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    (q = 3 → 3 ∣ padicValNat 2 m + 1) → ¬ (q : ℤ) ∣ (P (2 * m + 1)).content

-- The recurrence

lemma P_zero : P 0 = 0 := by rw [P.eq_1]

lemma P_one : P 1 = X := by rw [P.eq_2]

lemma P_rec (n : ℕ) : P (n + 2) =
    (if Even (n + 2) then (2 : ℤ[X]) ^ (n + 1) * P ((n + 2) / 2) else 0)
      + ∑ k ∈ Finset.range (n + 1), P (k + 1) * P (n + 1 - k) := by
  rw [P.eq_3]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => P (k + 1) * P (n + 1 - k)) (n + 1)

lemma two_pow_eq_C (k : ℕ) : (2 : ℤ[X]) ^ k = C ((2 : ℤ) ^ k) := by
  simp

-- Binary digit sums

lemma popcount_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ popcount m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    unfold popcount
    rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
    by_cases h : m % 2 = 1
    · omega
    · have hm2 : 1 ≤ m / 2 := by omega
      have h3 := ih (m / 2) (by omega) hm2
      unfold popcount at h3
      omega

lemma popcount_double (m : ℕ) (hm : 1 ≤ m) : popcount (2 * m) = popcount m := by
  unfold popcount
  rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m)]
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  rw [h1, h2, List.sum_cons, zero_add]

lemma legendre_two (n : ℕ) : padicValNat 2 n.factorial + popcount n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have h2 := Nat.digit_sum_le 2 n
  unfold popcount
  norm_num at h
  omega

lemma popcount_add_le (a b : ℕ) : popcount (a + b) ≤ popcount a + popcount b := by
  have ha := legendre_two a
  have hb := legendre_two b
  have hab := legendre_two (a + b)
  have hmul : (a + b).choose b * a.factorial * b.factorial = (a + b).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial a b
  have hc : (a + b).choose b ≠ 0 := (Nat.choose_pos (Nat.le_add_left b a)).ne'
  have hv : padicValNat 2 (a + b).factorial =
      padicValNat 2 ((a + b).choose b) + padicValNat 2 a.factorial + padicValNat 2 b.factorial := by
    rw [← hmul, padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero b),
      padicValNat.mul hc (Nat.factorial_ne_zero a)]
  omega

-- Divisibility by 2 ^ (popcount n - 1)

lemma sum_pair_dvd (n d : ℕ) (F : ℕ → ℤ)
    (hsymm : ∀ k ≤ n, F (n - k) = F k)
    (hdiv : ∀ k ≤ n, (2 : ℤ) ^ d ∣ F k)
    (hfix : ∀ k ≤ n, n - k = k → (2 : ℤ) ^ (d + 1) ∣ F k) :
    (2 : ℤ) ^ (d + 1) ∣ ∑ k ∈ Finset.range (n + 1), F k := by
  have key : ∑ k ∈ Finset.range (n + 1), ((F k : ℤ) : ZMod (2 ^ (d + 1))) = 0 := by
    apply Finset.sum_involution (fun k _ => n - k)
    · intro k hk
      have hk' : k ≤ n := by
        rw [Finset.mem_range] at hk
        omega
      rw [hsymm k hk']
      obtain ⟨t, ht⟩ := hdiv k hk'
      have h0 : ((F k + F k : ℤ) : ZMod (2 ^ (d + 1))) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine ⟨t, ?_⟩
        push_cast
        rw [ht]
        ring
      push_cast at h0
      exact h0
    · intro k hk hne heq
      have hk' : k ≤ n := by
        rw [Finset.mem_range] at hk
        omega
      apply hne
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h3 := hfix k hk' heq
      exact_mod_cast h3
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      omega
  have h2 : ((∑ k ∈ Finset.range (n + 1), F k : ℤ) : ZMod (2 ^ (d + 1))) = 0 := by
    rw [Int.cast_sum]
    exact key
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  exact_mod_cast h2

lemma two_pow_dvd (N : ℕ) (hN : 1 ≤ N) : C ((2 : ℤ) ^ (popcount N - 1)) ∣ P N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · have h1 : N = 1 := by omega
      subst h1
      have h2 : popcount 1 = 1 := by simp [popcount]
      rw [h2]
      simp
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      rw [P_rec]
      apply dvd_add
      · split_ifs with hev
        · obtain ⟨m, hm⟩ : ∃ m, n + 2 = 2 * m := by
            obtain ⟨r, hr⟩ := hev
            exact ⟨r, by omega⟩
          have hm1 : 1 ≤ m := by omega
          have hdiv2 : (n + 2) / 2 = m := by omega
          have hpc : popcount (n + 2) = popcount m := by
            rw [hm]
            exact popcount_double m hm1
          rw [hdiv2, hpc]
          exact Dvd.dvd.mul_left (ih m (by omega) hm1) _
        · exact dvd_zero _
      · rw [C_dvd_iff_dvd_coeff]
        intro i
        rw [finsetSum_coeff]
        have hterm : ∀ k ≤ n, C ((2 : ℤ) ^ ((popcount (k + 1) - 1) + (popcount (n + 1 - k) - 1))) ∣
            P (k + 1) * P (n + 1 - k) := by
          intro k hk
          have h1 := ih (k + 1) (by omega) (by omega)
          have h2 := ih (n + 1 - k) (by omega) (by omega)
          have h3 := mul_dvd_mul h1 h2
          rw [← C_mul, ← pow_add] at h3
          exact h3
        have hsub : ∀ k ≤ n, popcount (n + 2) ≤ popcount (k + 1) + popcount (n + 1 - k) := by
          intro k hk
          have h1 := popcount_add_le (k + 1) (n + 1 - k)
          have h2 : k + 1 + (n + 1 - k) = n + 2 := by omega
          rw [h2] at h1
          exact h1
        rcases Nat.eq_zero_or_pos (popcount (n + 2) - 1) with h0 | hpos
        · rw [h0]
          simp
        · obtain ⟨d, hd⟩ : ∃ d, popcount (n + 2) - 1 = d + 1 := ⟨popcount (n + 2) - 2, by omega⟩
          rw [hd]
          apply sum_pair_dvd n d (fun k => (P (k + 1) * P (n + 1 - k)).coeff i)
          · intro k hk
            have e1 : n - k + 1 = n + 1 - k := by omega
            have e2 : n + 1 - (n - k) = k + 1 := by omega
            show (P (n - k + 1) * P (n + 1 - (n - k))).coeff i = (P (k + 1) * P (n + 1 - k)).coeff i
            rw [e1, e2, mul_comm]
          · intro k hk
            have h1 := hterm k hk
            have h2 := hsub k hk
            have h3 := popcount_pos (k + 1) (by omega)
            have h4 := popcount_pos (n + 1 - k) (by omega)
            have h5 : C ((2 : ℤ) ^ d) ∣ P (k + 1) * P (n + 1 - k) :=
              Dvd.dvd.trans (map_dvd C (pow_dvd_pow 2 (by omega))) h1
            exact (C_dvd_iff_dvd_coeff _ _).1 h5 i
          · intro k hk hfix
            have h1 := hterm k hk
            have e1 : n + 1 - k = k + 1 := by omega
            have e2 : n + 2 = 2 * (k + 1) := by omega
            have h2 : popcount (n + 2) = popcount (k + 1) := by
              rw [e2]
              exact popcount_double (k + 1) (by omega)
            rw [e1] at h1
            have h5 : C ((2 : ℤ) ^ (d + 1)) ∣ P (k + 1) * P (n + 1 - k) := by
              rw [e1]
              exact Dvd.dvd.trans (map_dvd C (pow_dvd_pow 2 (by omega))) h1
            exact (C_dvd_iff_dvd_coeff _ _).1 h5 i

-- Degree and leading coefficient

lemma natDegree_P_le (N : ℕ) : (P N).natDegree ≤ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · interval_cases N
      · rw [P_zero]
        simp
      · rw [P_one]
        exact natDegree_X_le
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      rw [P_rec]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · split_ifs with hev
        · have h1 : ((2 : ℤ[X]) ^ (n + 1)).natDegree ≤ 0 := by
            rw [two_pow_eq_C, natDegree_C]
          have h2 := ih ((n + 2) / 2) (by omega)
          have h3 := natDegree_mul_le_of_le h1 h2
          omega
        · simp
      · apply natDegree_sum_le_of_forall_le
        intro k hk
        rw [Finset.mem_range] at hk
        have h1 := ih (k + 1) (by omega)
        have h2 := ih (n + 1 - k) (by omega)
        have h3 := natDegree_mul_le_of_le h1 h2
        omega

lemma coeff_P_self (N : ℕ) (hN : 1 ≤ N) : (P N).coeff N = (catalan (N - 1) : ℤ) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N 2 with hlt | hge
    · have h1 : N = 1 := by omega
      subst h1
      rw [P_one]
      simp [catalan_zero]
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      rw [P_rec, coeff_add]
      have hE : (if Even (n + 2) then (2 : ℤ[X]) ^ (n + 1) * P ((n + 2) / 2) else 0).coeff (n + 2)
          = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        split_ifs with hev
        · have h1 : ((2 : ℤ[X]) ^ (n + 1)).natDegree ≤ 0 := by
            rw [two_pow_eq_C, natDegree_C]
          have h2 := natDegree_P_le ((n + 2) / 2)
          have h3 := natDegree_mul_le_of_le h1 h2
          omega
        · simp
      rw [hE, zero_add, finsetSum_coeff]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (P (k + 1) * P (n + 1 - k)).coeff (n + 2) = (catalan k : ℤ) * (catalan (n - k) : ℤ) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have e : n + 2 = (k + 1) + (n + 1 - k) := by omega
        have e1 : k + 1 - 1 = k := by omega
        have e2 : n + 1 - k - 1 = n - k := by omega
        rw [e, coeff_mul_add_eq_of_natDegree_le (natDegree_P_le _) (natDegree_P_le _),
          ih (k + 1) (by omega) (by omega), ih (n + 1 - k) (by omega) (by omega), e1, e2]
      have hc : (catalan (n + 1) : ℤ) =
          ∑ k ∈ Finset.range (n + 1), (catalan k : ℤ) * (catalan (n - k) : ℤ) := by
        rw [catalan_succ]
        push_cast
        exact Fin.sum_univ_eq_sum_range (fun i => (catalan i : ℤ) * (catalan (n - i) : ℤ)) (n + 1)
      have e3 : n + 2 - 1 = n + 1 := by omega
      rw [Finset.sum_congr rfl hterm, e3, hc]

lemma padicVal_catalan (m : ℕ) : padicValNat 2 (catalan m) + 1 = popcount (m + 1) := by
  have hcat : (m + 1) * catalan m = (m + m).choose m := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hchoose : (m + m).choose m * m.factorial * m.factorial = (m + m).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial m m
  have hc0 : (m + m).choose m ≠ 0 := (Nat.choose_pos (Nat.le_add_left m m)).ne'
  have hcat0 : catalan m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hcat
    exact hc0 hcat.symm
  have h1 : padicValNat 2 (m + 1) + padicValNat 2 (catalan m)
      = padicValNat 2 ((m + m).choose m) := by
    rw [← hcat, padicValNat.mul (Nat.succ_ne_zero m) hcat0]
  have h2 : padicValNat 2 (m + m).factorial =
      padicValNat 2 ((m + m).choose m) + padicValNat 2 m.factorial + padicValNat 2 m.factorial := by
    rw [← hchoose,
      padicValNat.mul (mul_ne_zero hc0 (Nat.factorial_ne_zero m)) (Nat.factorial_ne_zero m),
      padicValNat.mul hc0 (Nat.factorial_ne_zero m)]
  have h3 : padicValNat 2 (m + 1).factorial = padicValNat 2 (m + 1) + padicValNat 2 m.factorial := by
    rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
  have l1 := legendre_two m
  have l2 := legendre_two (m + m)
  have l3 := legendre_two (m + 1)
  have hpc : popcount (m + m) = popcount m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rfl
    · rw [← two_mul]
      exact popcount_double m hm
  omega

lemma catalan_ne_zero (m : ℕ) : catalan m ≠ 0 := by
  intro h
  have h1 := succ_mul_catalan_eq_centralBinom m
  rw [h, mul_zero] at h1
  exact Nat.centralBinom_ne_zero m h1.symm

-- The point X = -2

lemma eval_P_neg_two (N : ℕ) (hN : 2 ≤ N) : (P N).eval (-2) = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    rw [P_rec, eval_add, eval_finsetSum]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · norm_num [P_one, Finset.sum_range_one]
    · have hS : ∑ k ∈ Finset.range (n + 1), (P (k + 1) * P (n + 1 - k)).eval (-2) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range] at hk
        rw [eval_mul]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [ih (n + 1 - 0) (by omega) (by omega), mul_zero]
        · rw [ih (k + 1) (by omega) (by omega), zero_mul]
      rw [hS, add_zero]
      split_ifs with hev
      · obtain ⟨r, hr⟩ := hev
        rw [eval_mul, ih ((n + 2) / 2) (by omega) (by omega), mul_zero]
      · simp

lemma deriv_rec (n : ℕ) :
    (derivative (P (n + 2))).eval (-2) =
      (if Even (n + 2) then (2 : ℤ) ^ (n + 1) * (derivative (P ((n + 2) / 2))).eval (-2) else 0)
        - 4 * (derivative (P (n + 1))).eval (-2) := by
  rw [P_rec, derivative_add, eval_add, derivative_sum, eval_finsetSum]
  have hE : (derivative (if Even (n + 2) then (2 : ℤ[X]) ^ (n + 1) * P ((n + 2) / 2) else 0)).eval
      (-2) = (if Even (n + 2) then (2 : ℤ) ^ (n + 1) * (derivative (P ((n + 2) / 2))).eval (-2)
        else 0) := by
    split_ifs with hev
    · rw [two_pow_eq_C, derivative_C_mul, eval_C_mul]
    · simp
  have hterm : ∀ k ∈ Finset.range (n + 1), (derivative (P (k + 1) * P (n + 1 - k))).eval (-2)
      = (derivative (P (k + 1))).eval (-2) * (P (n + 1 - k)).eval (-2)
        + (P (k + 1)).eval (-2) * (derivative (P (n + 1 - k))).eval (-2) := by
    intro k _
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
  have h1 : ∑ k ∈ Finset.range (n + 1),
      (derivative (P (k + 1))).eval (-2) * (P (n + 1 - k)).eval (-2)
      = (derivative (P (n + 1))).eval (-2) * (-2) := by
    rw [Finset.sum_eq_single n]
    · have e : n + 1 - n = 1 := by omega
      rw [e, P_one, eval_X]
    · intro k hk hkn
      rw [Finset.mem_range] at hk
      rw [eval_P_neg_two (n + 1 - k) (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have h2 : ∑ k ∈ Finset.range (n + 1),
      (P (k + 1)).eval (-2) * (derivative (P (n + 1 - k))).eval (-2)
      = (-2) * (derivative (P (n + 1))).eval (-2) := by
    rw [Finset.sum_eq_single 0]
    · simp [P_one]
    · intro k hk hk0
      rw [eval_P_neg_two (k + 1) (by omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h
  rw [hE, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, h1, h2]
  ring

-- Closed form of the derivative at -2

lemma v_double (j : ℕ) (hj : 1 ≤ j) : padicValNat 2 (2 * j) = padicValNat 2 j + 1 := by
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  omega

lemma closed_form (e : ℕ → ℤ) (h1 : e 1 = 1)
    (hrec : ∀ n, e (n + 2) =
      (if Even (n + 2) then (2 : ℤ) ^ (n + 1) * e ((n + 2) / 2) else 0) - 4 * e (n + 1))
    (m : ℕ) (hm : 1 ≤ m) :
    e (2 * m) * 2 ^ (padicValNat 2 m + 3) = 2 ^ (4 * m) * (1 - 2 ^ (padicValNat 2 m + 1)) := by
  have hodd : ∀ j, e (2 * j + 3) = -4 * e (2 * j + 2) := by
    intro j
    have h := hrec (2 * j + 1)
    have hne : ¬ Even (2 * j + 1 + 2) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨j + 1, by ring⟩
    rw [if_neg hne] at h
    have h' : e (2 * j + 3) = 0 - 4 * e (2 * j + 2) := h
    rw [h']
    ring
  have heven : ∀ j, e (2 * j + 2) = 2 ^ (2 * j + 1) * e (j + 1) - 4 * e (2 * j + 1) := by
    intro j
    have h := hrec (2 * j)
    have hev : Even (2 * j + 2) := ⟨j + 1, by ring⟩
    have hd : (2 * j + 2) / 2 = j + 1 := by omega
    rw [if_pos hev, hd] at h
    exact h
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · have hm1 : m = 1 := by omega
      subst hm1
      have h2 := heven 0
      norm_num [h1] at h2
      have hv : padicValNat 2 1 = 0 := by simp
      rw [hv]
      norm_num [h2]
    · rcases Nat.even_or_odd m with hev | hod
      · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 2 := by
          obtain ⟨r, hr⟩ := hev
          exact ⟨r - 1, by omega⟩
        have hIHj := ih (i + 1) (by omega) (by omega)
        have hIHp := ih (2 * i + 1) (by omega) (by omega)
        have hv0 : padicValNat 2 (2 * i + 1) = 0 :=
          padicValNat.eq_zero_of_not_dvd (by omega)
        have hv1 : padicValNat 2 (2 * i + 2) = padicValNat 2 (i + 1) + 1 := by
          have e1 : 2 * i + 2 = 2 * (i + 1) := by ring
          rw [e1]
          exact v_double (i + 1) (by omega)
        rw [hv0] at hIHp
        rw [hv1]
        have h4 := heven (2 * i + 1)
        have h3 := hodd (2 * i)
        have i1 : 2 * (2 * i + 2) = 2 * (2 * i + 1) + 2 := by ring
        have i2 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
        have i3 : 2 * (2 * i + 1) = 2 * (2 * i) + 2 := by ring
        have i4 : 2 * (2 * i + 1) + 1 = 2 * (2 * i) + 3 := by ring
        rw [i1]
        rw [i2] at hIHj
        rw [i3] at hIHp
        rw [i4] at h4
        generalize padicValNat 2 (i + 1) = a at *
        linear_combination (2 : ℤ) ^ (a + 4) * h4 - 4 * 2 ^ (a + 4) * h3
          + 2 ^ (4 * i + 4) * hIHj + 2 ^ (a + 5) * hIHp
      · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 3 := by
          obtain ⟨r, hr⟩ := hod
          exact ⟨r - 1, by omega⟩
        have hIHj := ih (i + 1) (by omega) (by omega)
        have hIHp := ih (2 * i + 2) (by omega) (by omega)
        have hv0 : padicValNat 2 (2 * i + 3) = 0 :=
          padicValNat.eq_zero_of_not_dvd (by omega)
        have hv1 : padicValNat 2 (2 * i + 2) = padicValNat 2 (i + 1) + 1 := by
          have e1 : 2 * i + 2 = 2 * (i + 1) := by ring
          rw [e1]
          exact v_double (i + 1) (by omega)
        rw [hv1] at hIHp
        rw [hv0]
        have h6 := heven (2 * i + 2)
        have h5 := hodd (2 * i + 1)
        have h23 := hodd i
        have i1 : 2 * (2 * i + 3) = 2 * (2 * i + 2) + 2 := by ring
        have i2 : 2 * (i + 1) = 2 * i + 2 := by ring
        have i3 : 2 * (2 * i + 2) + 1 = 2 * (2 * i + 1) + 3 := by ring
        have i4 : 2 * (2 * i + 2) = 2 * (2 * i + 1) + 2 := by ring
        have i5 : 2 * i + 2 + 1 = 2 * i + 3 := by ring
        rw [i1]
        rw [i2] at hIHj
        rw [i3, i5] at h6
        rw [i4] at hIHp
        generalize padicValNat 2 (i + 1) = a at *
        have key : (2 : ℤ) ^ (a + 1) *
            (e (2 * (2 * i + 2) + 2) * 2 ^ (0 + 3) - 2 ^ (4 * (2 * i + 3)) * (1 - 2 ^ (0 + 1)))
            = 0 := by
          linear_combination (2 : ℤ) ^ (a + 4) * h6 - 4 * 2 ^ (a + 4) * h5
            + 2 ^ (a + 4) * 2 ^ (2 * (2 * i + 2) + 1) * h23 - 2 ^ (4 * i + 8) * hIHj + 16 * hIHp
        have hne : (2 : ℤ) ^ (a + 1) ≠ 0 := by positivity
        have h0 := (mul_eq_zero.1 key).resolve_left hne
        linarith

-- Odd primes

lemma prime_dvd_of_dvd_content (N q : ℕ) (hq : (q : ℤ) ∣ (P N).content) :
    (q : ℤ) ∣ (derivative (P N)).eval (-2) := by
  obtain ⟨R, hR⟩ := dvd_content_iff_C_dvd.1 hq
  rw [hR, derivative_C_mul, eval_C_mul]
  exact dvd_mul_right _ _

lemma odd_prime_not_dvd_two_pow (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (k : ℕ) :
    ¬ (q : ℤ) ∣ (2 : ℤ) ^ k := by
  intro h
  have h1 : q ∣ 2 ^ k := by exact_mod_cast h
  have h2 := hq.dvd_of_dvd_pow h1
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2)

lemma even_case (m q : ℕ) (hm : 1 ≤ m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : (q : ℤ) ∣ (derivative (P (2 * m))).eval (-2)) :
    q ∣ 2 ^ (padicValNat 2 m + 1) - 1 := by
  have hcf := closed_form (fun n => (derivative (P n)).eval (-2))
    (by simp [P_one]) (fun n => deriv_rec n) m hm
  have h1 : (q : ℤ) ∣ 2 ^ (4 * m) * (1 - 2 ^ (padicValNat 2 m + 1)) := by
    rw [← hcf]
    exact Dvd.dvd.mul_right hdvd _
  rcases Int.Prime.dvd_mul' hq h1 with h2 | h2
  · exact absurd h2 (odd_prime_not_dvd_two_pow q hq hq2 _)
  · have h3 : (q : ℤ) ∣ (2 : ℤ) ^ (padicValNat 2 m + 1) - 1 := by
      have h4 := (dvd_neg (a := (q : ℤ))).2 h2
      rw [neg_sub] at h4
      exact h4
    have h5 : ((2 ^ (padicValNat 2 m + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (padicValNat 2 m + 1) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow)]
      push_cast
      ring
    rw [← h5] at h3
    exact Int.natCast_dvd_natCast.1 h3

lemma odd_case (m q : ℕ) (hm : 1 ≤ m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : (q : ℤ) ∣ (derivative (P (2 * m + 1))).eval (-2)) :
    q ∣ 2 ^ (padicValNat 2 m + 1) - 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h := deriv_rec (2 * j + 1)
  have hne : ¬ Even (2 * j + 1 + 2) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨j + 1, by ring⟩
  rw [if_neg hne] at h
  have e1 : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by ring
  have e2 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
  rw [e1, h] at hdvd
  have h1 : (q : ℤ) ∣ (2 : ℤ) ^ 2 * (derivative (P (2 * j + 1 + 1))).eval (-2) := by
    have h2 := (dvd_neg (a := (q : ℤ))).2 hdvd
    have e3 : -(0 - 4 * (derivative (P (2 * j + 1 + 1))).eval (-2))
        = (2 : ℤ) ^ 2 * (derivative (P (2 * j + 1 + 1))).eval (-2) := by ring
    rw [e3] at h2
    exact h2
  rcases Int.Prime.dvd_mul' hq h1 with h2 | h2
  · exact absurd h2 (odd_prime_not_dvd_two_pow q hq hq2 _)
  · rw [← e2] at h2
    exact even_case (j + 1) q hm hq hq2 h2

-- Assembling the content

lemma eq_two_pow_of (c : ℤ) (s N : ℕ) (hN : N ≠ 0) (hc0 : 0 ≤ c) (h1 : (2 : ℤ) ^ s ∣ c)
    (h2 : c ∣ (N : ℤ)) (hv : padicValNat 2 N = s)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q : ℤ) ∣ c) : c = 2 ^ s := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  have h1' : 2 ^ s ∣ a := by exact_mod_cast h1
  have h2' : a ∣ N := by exact_mod_cast h2
  obtain ⟨u, rfl⟩ := h1'
  have hu2 : ¬ 2 ∣ u := by
    rintro ⟨w, rfl⟩
    have h3 : 2 ^ (s + 1) ∣ N := Dvd.dvd.trans ⟨w, by ring⟩ h2'
    have h4 := (padicValNat_dvd_iff_le hN).1 h3
    omega
  have hu1 : u = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hne
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hu2 hqu
    apply hodd q hq hq2
    exact_mod_cast (Dvd.dvd.mul_left hqu (2 ^ s))
  subst hu1
  simp

lemma three_dvd_even (K : ℕ) (h : 3 ∣ 2 ^ K - 1) : Even K := by
  by_contra hne
  obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hne
  have h4 : 4 ^ r % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2 : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [h2] at h
  have hpos : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem main : H1 → H2 → H3 → H4 → ∀ n : ℕ, 1 ≤ n → (P n).content = (2 : ℤ) ^ (popcount n - 1) := by
  intro h1 h2 h3 h4 n hn
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hn1 : n = 1 := by omega
    subst hn1
    rw [P_one, content_X]
    simp [popcount]
  · have hA := two_pow_dvd n hn
    have hB := coeff_P_self n hn
    have hV := padicVal_catalan (n - 1)
    have e1 : n - 1 + 1 = n := by omega
    rw [e1] at hV
    apply eq_two_pow_of (P n).content (popcount n - 1) (catalan (n - 1)) (catalan_ne_zero _)
    · exact Int.nonneg_of_normalize_eq_self normalize_content
    · exact dvd_content_iff_C_dvd.2 hA
    · rw [← hB]
      exact content_dvd_coeff n
    · omega
    · intro q hq hq2 hdvd
      have hder := prime_dvd_of_dvd_content n q hdvd
      rcases Nat.even_or_odd n with hev | hod
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by
          obtain ⟨r, hr⟩ := hev
          exact ⟨r, by omega⟩
        have hK := even_case m q (by omega) hq hq2 hder
        by_cases hq3 : q = 3 ∧ ¬ 3 ∣ padicValNat 2 m + 1
        · obtain ⟨rfl, hnd⟩ := hq3
          exact h1 m (by omega) (three_dvd_even _ hK) hnd (by exact_mod_cast hdvd)
        · exact h3 m q (by omega) hq hq2 hK
            (fun hq3' => by_contra (fun hnd => hq3 ⟨hq3', hnd⟩)) hdvd
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := hod
        have hK := odd_case m q (by omega) hq hq2 hder
        by_cases hq3 : q = 3 ∧ ¬ 3 ∣ padicValNat 2 m + 1
        · obtain ⟨rfl, hnd⟩ := hq3
          exact h2 m (by omega) (three_dvd_even _ hK) hnd (by exact_mod_cast hdvd)
        · exact h4 m q (by omega) hq hq2 hK
            (fun hq3' => by_contra (fun hnd => hq3 ⟨hq3', hnd⟩)) hdvd

end OMA.R_oeis_a347928_R1



/-!
Dyadic extraction for H(z)^2 = H(c z²) + t z.
The weighted index 2n-b of [z^n] H^b halves in every nonzero summand.
-/
namespace Dyadic29
open PowerSeries
variable {R : Type*} [CommRing R]

theorem trace_aux (F : PowerSeries R) (c t : R)
    (h : F ^ 2 = C t * X + expand 2 (by decide) (rescale c F))
    (k u : ℕ) (hu : 0 < u) :
    ∀ b n : ℕ, b ≤ 2^k → 2*n + 2^k = b + 2 * (2^k * u) →
    coeff n (F ^ b) =
      if b = 2^k then c ^ ((2^k - 1)*u) * coeff u F else 0 := by
  induction k with
  | zero =>
    intro b n hb hn
    simp only [pow_zero, one_mul] at hb hn
    have b1 : b = 1 := by omega
    have nu : n = u := by omega
    simp [b1, nu]
  | succ k ih =>
    intro b n hb hn
    rw [pow_succ] at hb hn ⊢
    rw [mul_right_comm (2^k) 2 u] at hn
    obtain ⟨a, rfl⟩ : ∃ a, b = 2*a := ⟨b/2, by omega⟩
    have ha : a ≤ 2^k := by omega
    let Y := expand 2 (R := R) (by decide) (rescale c F)
    have cut (i : ℕ) (hi : i ≤ a) :
        coeff n ((C t * X)^i * Y^(a-i)) =
          if i = 0 ∧ a = 2^k then
            c ^ ((2^k * 2 - 1)*u) * coeff u F else 0 := by
      have hin : i ≤ n := by
        have le : 2^k ≤ 2^k*u := by simpa using Nat.mul_le_mul_left (2^k) hu
        omega
      rw [mul_pow, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hin]
      dsimp only [Y]
      rw [← map_pow, ← map_pow, coeff_expand]
      split_ifs with he heq
      · obtain ⟨j, hj⟩ := he
        rw [hj, Nat.mul_div_cancel_left _ (by decide : 0 < 2), coeff_rescale,
          ih (a-i) j (by omega) (by omega)]
        obtain ⟨hi0, hak⟩ := heq
        have hj' : j = 2^k * u := by omega
        have hk : 0 < 2^k := by positivity
        rw [hi0, hak, hj', Nat.sub_zero, if_pos rfl, pow_zero, one_mul,
          ← mul_assoc, ← pow_add, ← Nat.add_mul,
          show 2^k + (2^k - 1) = 2^k * 2 - 1 by omega]
      · obtain ⟨j, hj⟩ := he
        rw [hj, Nat.mul_div_cancel_left _ (by decide : 0 < 2), coeff_rescale,
          ih (a-i) j (by omega) (by omega), if_neg (by omega), mul_zero, mul_zero]
      · exfalso
        omega
      · exact mul_zero _
    rw [pow_mul, h, add_pow, map_sum, Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [show a - 0 = a by omega, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hc := cut 0 (Nat.zero_le a)
      rw [Nat.sub_zero] at hc
      rw [hc]
      split_ifs <;> first | rfl | omega
    · intro i hi hi0
      rw [show ((a.choose i : ℕ) : PowerSeries R) = C (a.choose i : R) by simp,
        coeff_mul_C, cut i (by simpa using hi), if_neg (fun e => hi0 e.1), zero_mul]

theorem trace_dyadic (F : PowerSeries R) (c t : R)
    (h : F ^ 2 = C t * X + expand 2 (by decide) (rescale c F))
    (k u : ℕ) (hu : 0 < u) :
    coeff (2^k*u) (F^(2^k)) = c ^ ((2^k-1)*u) * coeff u F := by
  simpa using trace_aux F c t h k u hu (2^k) (2^k*u) le_rfl (by omega)

end Dyadic29



namespace Dyadic29
open OMA.S_oeis_a347928 PowerSeries
open scoped Polynomial

noncomputable def F : PowerSeries ℤ[X] := 1 - C 2 * mk P

lemma row_coeff (n : ℕ) :
    coeff n F = (if n = 0 then 1 else 0) - 2 * P n := by
  rw [F, map_sub, coeff_one, coeff_C_mul, coeff_mk]

lemma convolve (n : ℕ) :
    coeff (n+2) ((mk P)^2) = ∑ i : Fin (n+1), P (i.val+1) * P (n+1-i.val) := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk P) * coeff j (mk P)), Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [coeff_mk, Nat.sub_self, P.eq_1, mul_zero, zero_mul, add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [show n + 2 - (i.val + 1) = n + 1 - i.val by omega]

theorem recurrence :
    F ^ 2 = C (-4 * Polynomial.X) * X + expand 2 (by decide) (rescale 4 F) := by
  have hsq : F ^ 2 = 1 - C 4 * mk P + C 4 * ((mk P)^2) := by
    simp only [F, map_ofNat]
    ring
  apply PowerSeries.ext
  intro n
  rw [hsq, map_add, map_sub, coeff_one, coeff_C_mul, coeff_C_mul, coeff_mk,
    map_add, ← pow_one (X : PowerSeries ℤ[X]) , coeff_C_mul_X_pow,
    coeff_expand, coeff_rescale, row_coeff]
  match n with
  | 0 => simp [sq, coeff_mul, P.eq_1]
  | 1 => simp [sq, coeff_mul, P.eq_1, P.eq_2, Finset.Nat.antidiagonal_succ]
  | n+2 =>
    rw [convolve, P.eq_3, if_neg (show n+2 ≠ 0 by omega),
      if_neg (show n+2 ≠ 1 by omega),
      if_neg (show (n+2)/2 ≠ 0 by omega)]
    simp only [even_iff_two_dvd]
    split_ifs with h
    · have e : (4 : ℤ[X]) ^ ((n+2)/2) = 2^(n+1) * 2 := by
        rw [show (4:ℤ[X]) = 2^2 by norm_num, ← pow_mul,
          show 2*((n+2)/2) = n+2 by omega, pow_succ]
      rw [e]
      ring
    · ring

lemma X_divides (n : ℕ) : Polynomial.X ∣ P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [P.eq_1]; exact dvd_zero _
    | 1 => rw [P.eq_2]
    | m+2 =>
      rw [P.eq_3]
      apply dvd_add
      · split
        · exact dvd_mul_of_dvd_right (ih _ (by omega)) _
        · exact dvd_zero _
      · apply Finset.dvd_sum
        intro i _
        exact dvd_mul_of_dvd_left (ih _ (by omega)) _

theorem seriesFactor : (C (Polynomial.X : ℤ[X])) ∣ F - 1 := by
  choose a ha using X_divides
  refine ⟨-C 2 * mk a, ?_⟩
  apply PowerSeries.ext
  intro n
  rw [map_sub, row_coeff, coeff_one, coeff_C_mul, neg_mul, map_neg,
      coeff_C_mul, coeff_mk, ha]
  ring
end Dyadic29



namespace Dyadic29
open OMA.S_oeis_a347928 PowerSeries
open scoped Polynomial

lemma power_gap {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (x a : R) (h : x ∣ a - 1) (e B : ℕ) (hB : 0 < B) (hQ : p^e ∣ B-1) :
    x^(p^e) ∣ a^B - a := by
  have hd : x^(p^e) ∣ a^(p^e) - 1 := by
    simpa only [sub_pow_char_pow a 1 e (p := p), one_pow] using pow_dvd_pow_of_dvd h (p^e)
  have loop (j : ℕ) : x^(p^e) ∣ a^(p^e*j) - 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, pow_add, show a^(p^e*j)*a^(p^e)-1 =
        a^(p^e*j)*(a^(p^e)-1)+(a^(p^e*j)-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right hd _) ih
  obtain ⟨j,hj⟩ := hQ
  rw [show B = p^e*j+1 by omega, pow_succ,
    show a^(p^e*j)*a - a = (a^(p^e*j)-1)*a by ring]
  exact dvd_mul_of_dvd_left (loop j) _

theorem exactTrace (k u : ℕ) (hu : 0 < u) :
    coeff (2^k*u) (F^(2^k)) = (4 : ℤ[X]) ^ ((2^k-1)*u) * (-2*P u) := by
  rw [trace_dyadic F 4 _ recurrence k u hu, row_coeff, if_neg hu.ne', zero_sub, neg_mul]

theorem window (p : ℕ) [Fact p.Prime] (k u e : ℕ) (hu : 0 < u)
    (hQ : p^e ∣ 2^k-1) :
    (Polynomial.X : (ZMod p)[X])^(p^e) ∣
      Polynomial.map (Int.castRingHom (ZMod p))
        ((4 : ℤ[X]) ^ ((2^k-1)*u) * (-2*P u) - (-2*P (2^k*u))) := by
  let f := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  let _ : CharP (ZMod p)[X] p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := ZMod p)) p
  let _ : CharP (PowerSeries (ZMod p)[X]) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := (ZMod p)[X])) p
  have h : C (Polynomial.X : (ZMod p)[X]) ∣ (map f F) - 1 := by
    have h0 := map_dvd (map f) seriesFactor
    rw [map_sub, map_one, map_C] at h0
    simpa only [f, Polynomial.coe_mapRingHom, Polynomial.map_X] using h0
  obtain ⟨z,hz⟩ := power_gap p _ _ h e (2^k) (by positivity) hQ
  rw [← map_pow, ← map_sub, ← map_pow] at hz
  have hd := congrArg (coeff (2^k*u)) hz
  have hpos : 0 < 2^k*u := by positivity
  rw [coeff_map, map_sub, exactTrace _ _ hu, row_coeff, if_neg hpos.ne',
    zero_sub, ← neg_mul, coeff_C_mul] at hd
  exact ⟨coeff (2^k*u) z, hd⟩

theorem descend (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k u e : ℕ) (hu : 0 < u)
    (hQ : p^e ∣ 2^k-1) (hbad : (p : ℤ) ∣ (P (2^k*u)).content) :
    ∀ i < p^e, (p : ℤ) ∣ (P u).coeff i := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have ht : ¬p ∣ 2 := fun h => hp ((Nat.prime_dvd_prime_iff_eq
      (Fact.out : p.Prime) Nat.prime_two).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp ht
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    exact pow_ne_zero _ h2
  have hb := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp (Polynomial.dvd_content_iff_C_dvd.mp hbad)
  intro i hi
  have hw := Polynomial.X_pow_dvd_iff.mp (window p k u e hu hQ) i hi
  rw [Polynomial.coeff_map, Polynomial.coeff_sub,
    show (4 : ℤ[X]) = Polynomial.C (4 : ℤ) by simp, ← map_pow,
    show (-2 : ℤ[X]) = Polynomial.C (-2 : ℤ) by simp,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hw
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hb i)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_ofNat, hz, mul_zero, sub_zero] at hw
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ h4))).resolve_left
    (neg_ne_zero.mpr h2)

end Dyadic29
