import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1

open Nat Finset

private theorem pred_coprime (p : ℕ) (hp : 1 ≤ p) : (p - 1).Coprime p := by
  conv_rhs => rw [← Nat.sub_add_cancel hp]
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem korselt_cofactor {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : 0 < n)
    (hk : (p - 1) ∣ (n - 1)) : (p - 1) ∣ (n / p - 1) := by
  have hdiv : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
  have hid : n - 1 = p * (n / p - 1) + (p - 1) := by
    rw [Nat.mul_sub, mul_one, Nat.mul_div_cancel' hd]
    have hle := Nat.le_of_dvd hn hd
    have := hp.one_le
    omega
  rw [hid] at hk
  exact (pred_coprime p hp.one_le).dvd_of_dvd_mul_left
    ((Nat.dvd_add_left (dvd_refl (p - 1))).mp hk)

private theorem two_prime_factors {n : ℕ} (hn : n.Composite) (hf : Squarefree n) :
    2 ≤ n.primeFactors.card := by
  have hprod := Nat.prod_primeFactors_of_squarefree hf
  by_contra! h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show n.primeFactors.card ≤ 1 by omega) with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    exact hn.1.not_gt (by omega)
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hmem : p ∈ n.primeFactors := by rw [hp]; simp
    have hp' := Nat.prime_of_mem_primeFactors hmem
    rw [hp, Finset.prod_singleton] at hprod
    exact hn.2 (hprod ▸ hp')

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H1 := by
  intro hrestricted n hn_comp hn_sq hkorselt hgiuga
  have hn_pos : 0 < n := lt_trans one_pos hn_comp.1
  apply hrestricted n
  · -- Prove Odd n:
    -- Any odd prime factor p has (p-1) even and (p-1)|(n-1), so 2|(n-1), so n is odd.
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    have h2 : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨by decide, heven.two_dvd, hn_pos.ne'⟩
    have hcard := two_prime_factors hn_comp hn_sq
    obtain ⟨p, hp, hpne2⟩ : ∃ p ∈ n.primeFactors, p ≠ 2 := by
      by_contra hall
      push_neg at hall
      have hsub : n.primeFactors ⊆ {2} := by intro q hq; simp [hall q hq]
      have hle : n.primeFactors.card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      linarith
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hpne2
    have hpd : (p - 1 : ℕ) ∣ (n - 1 : ℕ) := hkorselt p hp
    have hpe : Even (p - 1) := Nat.Odd.sub_odd hp_odd odd_one
    have h2nd : 2 ∣ n - 1 := hpe.two_dvd.trans hpd
    have hodd_n1 : Odd (n - 1) := by
      rw [Nat.odd_iff]
      have hmod := Nat.even_iff.mp heven
      omega
    have h1 := Nat.odd_iff.mp hodd_n1
    have h2v := Nat.dvd_iff_mod_eq_zero.mp h2nd
    omega
  · exact hn_sq
  · -- Prove 3 ≤ n.primeFactors.card:
    -- Semiprime p*q impossible: Giuga gives p|(q-1) and q|(p-1), contradicting p<q and q<p.
    by_contra hlt
    push_neg at hlt
    have hcard := two_prime_factors hn_comp hn_sq
    have heq2 : n.primeFactors.card = 2 := by omega
    obtain ⟨p, q, hpq, hpqeq⟩ := Finset.card_eq_two.mp heq2
    have hp_mem : p ∈ n.primeFactors := hpqeq ▸ Finset.mem_insert_self p {q}
    have hq_mem : q ∈ n.primeFactors :=
      hpqeq ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    -- n = p * q
    have hnpq : n = p * q := by
      have hpf := Nat.prod_primeFactors_of_squarefree hn_sq
      rw [hpqeq, Finset.prod_pair hpq] at hpf
      exact hpf.symm
    -- n / p = q and n / q = p
    have hnp : n / p = q := by rw [hnpq, Nat.mul_div_cancel_left _ hp_prime.pos]
    have hnq : n / q = p := by rw [hnpq, Nat.mul_div_cancel _ hq_prime.pos]
    -- Giuga for p: p | q - 1
    have hgp : p ∣ q - 1 := hnp ▸ hgiuga p hp_mem
    -- Giuga for q: q | p - 1
    have hgq : q ∣ p - 1 := hnq ▸ hgiuga q hq_mem
    -- p | q - 1 → p ≤ q - 1 → p < q
    have hplt : p < q := by
      have hq2 := hq_prime.two_le
      have hq1 : 0 < q - 1 := by omega
      have hple := Nat.le_of_dvd hq1 hgp
      omega
    -- q | p - 1 → q ≤ p - 1 → q < p
    have hqlt : q < p := by
      have hp2 := hp_prime.two_le
      have hp1 : 0 < p - 1 := by omega
      have hqle := Nat.le_of_dvd hp1 hgq
      omega
    omega
  · -- Prove ∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1:
    -- Korselt gives (p-1)|(n-1), hence (p-1)|(n/p-1); Giuga gives p|(n/p-1); gcd(p,p-1)=1.
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hk2 : (p - 1 : ℕ) ∣ (n / p - 1 : ℕ) :=
      korselt_cofactor hp_prime hp_dvd hn_pos (hkorselt p hp)
    exact (pred_coprime p hp_prime.one_le).symm.mul_dvd_of_dvd_of_dvd (hgiuga p hp) hk2
