import Erdos1108Core

/-!
Lightweight Core axiom audit (`Erdos1108Core` only — does NOT import the heavyweight
closure modules `SquareClosure15Full`, `PowerfulClosure10`, or `PowerfulClosure12`).
Suitable for fast CI execution on standard GitHub Actions runners.
-/

#check Erdos1108.not_powerful_of_min_eq_two_mul_prime_sub_one
#print axioms Erdos1108.not_powerful_of_min_eq_two_mul_prime_sub_one
#check Erdos1108.not_pow_of_min_eq_two_mul_prime_sub_one
#print axioms Erdos1108.not_pow_of_min_eq_two_mul_prime_sub_one
#check Erdos1108.locked_range_iff_family
#print axioms Erdos1108.locked_range_iff_family
#check Erdos1108.not_sq_of_min_eq_even_mul_prime_sub_one
#print axioms Erdos1108.not_sq_of_min_eq_even_mul_prime_sub_one
#check Erdos1108.powerful_iff_mem_powerfulSets8Full
#print axioms Erdos1108.powerful_iff_mem_powerfulSets8Full
#check Erdos1108.isPowerful_iff_sq_or_cube_of_lt_pow_five
#print axioms Erdos1108.isPowerful_iff_sq_or_cube_of_lt_pow_five
#check Erdos1108.isPerfectPower_iff_exists_pos_base
#print axioms Erdos1108.isPerfectPower_iff_exists_pos_base
#check Erdos1108.not_pow_of_not_dvd_val_min
#print axioms Erdos1108.not_pow_of_not_dvd_val_min
#check Erdos1108.not_perfectPower_of_gcd_val_eq_one
#print axioms Erdos1108.not_perfectPower_of_gcd_val_eq_one
#check Erdos1108.not_pow_of_family_Fk
#print axioms Erdos1108.not_pow_of_family_Fk
#check Erdos1108.not_sq_of_inTwoAdicExclusion
#print axioms Erdos1108.not_sq_of_inTwoAdicExclusion
#check Erdos1108.card_twoAdicExclusion_four_mul
#print axioms Erdos1108.card_twoAdicExclusion_four_mul
#check Erdos1108.card_twoAdicExclusion_bounds
#print axioms Erdos1108.card_twoAdicExclusion_bounds
#check Erdos1108.two_term_upper_bound_of_prime
#print axioms Erdos1108.two_term_upper_bound_of_prime
#check Erdos1108.two_term_prime_dvd_cofactor
#print axioms Erdos1108.two_term_prime_dvd_cofactor
#check Erdos1108.three_term_n2_upper_bound
#print axioms Erdos1108.three_term_n2_upper_bound
#check Erdos1108.three_term_n3_upper_bound
#print axioms Erdos1108.three_term_n3_upper_bound
#check Erdos1108.three_term_prime_dvd_cofactor
#print axioms Erdos1108.three_term_prime_dvd_cofactor
#check Erdos1108.prefix_6_9_n3_bound
#print axioms Erdos1108.prefix_6_9_n3_bound
#check Erdos1108.prefix_10_12_n3_bound
#print axioms Erdos1108.prefix_10_12_n3_bound

#check Erdos1108.prime_power_GVal_eq_one_iff
#print axioms Erdos1108.prime_power_GVal_eq_one_iff
#check Erdos1108.two_mul_prime_GVal_eq_one
#print axioms Erdos1108.two_mul_prime_GVal_eq_one
#check Erdos1108.pow2_mul_prime_GVal_reduction
#print axioms Erdos1108.pow2_mul_prime_GVal_reduction

#check Erdos1108.GVal_eq_zero_iff_succ_prime
#print axioms Erdos1108.GVal_eq_zero_iff_succ_prime
#check Erdos1108.GVal_dvd_digit_sum_sub
#print axioms Erdos1108.GVal_dvd_digit_sum_sub
#check Erdos1108.padicValNat_factorial_mod_pred
#print axioms Erdos1108.padicValNat_factorial_mod_pred
