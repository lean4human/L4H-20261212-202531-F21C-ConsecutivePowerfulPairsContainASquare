import Target

private theorem powerful_product (a b : ℕ) :
    ∀ p : ℕ, p.Prime → p ∣ a ^ 2 * b ^ 3 → p ^ 2 ∣ a ^ 2 * b ^ 3 := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with ha | hb
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow ha) 2) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd_of_le (hp.dvd_of_dvd_pow hb)
      (by decide : 2 ≤ 3)) _

private theorem between_squares (m : ℕ) (hlo : 110 ^ 2 < m) (hhi : m < 111 ^ 2) :
    ¬ IsSquare m := by
  rintro ⟨r, hr⟩
  by_cases h : r ≤ 110
  · have hbound : r ^ 2 ≤ 110 ^ 2 := Nat.pow_le_pow_left h 2
    rw [← pow_two] at hr
    omega
  · have hbound : 111 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← pow_two] at hr
    omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h₁ : ∀ p : ℕ, p.Prime → p ∣ 12167 → p ^ 2 ∣ 12167 :=
    powerful_product 1 23
  have h₂ : ∀ p : ℕ, p.Prime → p ∣ 12168 → p ^ 2 ∣ 12168 :=
    powerful_product 39 2
  rcases h 12167 (by decide) h₁ h₂ with hs | hs
  · exact between_squares 12167 (by decide) (by decide) hs
  · exact between_squares 12168 (by decide) (by decide) hs
