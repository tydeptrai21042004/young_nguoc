import ReverseYoung.Statements.Hartley

namespace ReverseYoung
open Statement

-- Exact rational-power certificates. No floating-point evaluation is used.
theorem rational_power_lower (a b : ℕ) (x l : ℝ) (hb : b ≠ 0) (hx : 0 ≤ x) (hl : 0 ≤ l)
    (h : l^b ≤ x^a) : l ≤ Real.rpow x ((a:ℝ)/(b:ℝ)) := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hbpos : 0 < (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  have he : Real.rpow (Real.rpow x ((a:ℝ)/(b:ℝ))) (b:ℝ) = x^a := by
    rw [← Real.rpow_mul hx,div_mul_cancel₀ _ hb']
    first | exact Real.rpow_natCast x a | exact Real.rpow_nat_cast x a
  apply (Real.rpow_le_rpow_iff hl (Real.rpow_nonneg hx _) hbpos).1
  rw [he]
  first | rwa [Real.rpow_natCast] | rwa [Real.rpow_nat_cast]

theorem rational_power_upper (a b : ℕ) (x u : ℝ) (hb : b ≠ 0) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : x^a ≤ u^b) : Real.rpow x ((a:ℝ)/(b:ℝ)) ≤ u := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hbpos : 0 < (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  have he : Real.rpow (Real.rpow x ((a:ℝ)/(b:ℝ))) (b:ℝ) = x^a := by
    rw [← Real.rpow_mul hx,div_mul_cancel₀ _ hb']
    first | exact Real.rpow_natCast x a | exact Real.rpow_nat_cast x a
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hu hbpos).1
  rw [he]
  first | rwa [Real.rpow_natCast] | rwa [Real.rpow_nat_cast]

theorem numerical_four_candidate : fourQ (3/5) (57/98) (1/2) < 1 := by
  let x1 : ℝ := (1:ℝ)
  have L1 : (1:ℝ) ≤ x1 := by norm_num [x1]
  have U1 : x1 ≤ (1:ℝ) := by norm_num [x1]
  let x2 : ℝ := (2:ℝ)
  have L2 : (2:ℝ) ≤ x2 := by norm_num [x2]
  have U2 : x2 ≤ (2:ℝ) := by norm_num [x2]
  let x3 : ℝ := (1/2:ℝ)
  have L3 : (1/2:ℝ) ≤ x3 := by norm_num [x3]
  have U3 : x3 ≤ (1/2:ℝ) := by norm_num [x3]
  let x4 : ℝ := (1/2:ℝ)
  have L4 : (1/2:ℝ) ≤ x4 := by norm_num [x4]
  have U4 : x4 ≤ (1/2:ℝ) := by norm_num [x4]
  let x5 : ℝ := Real.rpow x3 (57/98:ℝ)
  have L5 : (3341/5000:ℝ) ≤ x5 := by
    calc _ ≤ Real.rpow (1/2:ℝ) (57/98:ℝ) := by
           apply rational_power_lower 57 98 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L3 (by norm_num)
  have U5 : x5 ≤ (6683/10000:ℝ) := by
    calc _ ≤ Real.rpow (1/2:ℝ) (57/98:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L3) U3 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 57 98 <;> norm_num
  let x6 : ℝ := x1+x3
  have L6 : (3/2:ℝ) ≤ x6 := by dsimp only [x6]; linarith only [L1,L3]
  have U6 : x6 ≤ (3/2:ℝ) := by dsimp only [x6]; linarith only [U1,U3]
  let x7 : ℝ := Real.rpow x6 (57/98:ℝ)
  have L7 : (12659/10000:ℝ) ≤ x7 := by
    calc _ ≤ Real.rpow (3/2:ℝ) (57/98:ℝ) := by
           apply rational_power_lower 57 98 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L6 (by norm_num)
  have U7 : x7 ≤ (633/500:ℝ) := by
    calc _ ≤ Real.rpow (3/2:ℝ) (57/98:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L6) U6 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 57 98 <;> norm_num
  let x8 : ℝ := x5+x7
  have L8 : (19341/10000:ℝ) ≤ x8 := by dsimp only [x8]; linarith only [L5,L7]
  have U8 : x8 ≤ (19343/10000:ℝ) := by dsimp only [x8]; linarith only [U5,U7]
  let x9 : ℝ := x2*x3
  have L9 : (1:ℝ) ≤ x9 := by
    calc _ ≤ (2:ℝ)*(1/2:ℝ) := by norm_num
         _ ≤ x9 := mul_le_mul L2 L3 (by norm_num) (le_trans (by norm_num) L2)
  have U9 : x9 ≤ (1:ℝ) := by
    calc _ ≤ (2:ℝ)*(1/2:ℝ) := mul_le_mul U2 U3 (le_trans (by norm_num) L3) (by norm_num)
         _ ≤ _ := by norm_num
  let x10 : ℝ := x1+x9
  have L10 : (2:ℝ) ≤ x10 := by dsimp only [x10]; linarith only [L1,L9]
  have U10 : x10 ≤ (2:ℝ) := by dsimp only [x10]; linarith only [U1,U9]
  let x11 : ℝ := Real.rpow x10 (57/98:ℝ)
  have L11 : (2993/2000:ℝ) ≤ x11 := by
    calc _ ≤ Real.rpow (2:ℝ) (57/98:ℝ) := by
           apply rational_power_lower 57 98 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L10 (by norm_num)
  have U11 : x11 ≤ (7483/5000:ℝ) := by
    calc _ ≤ Real.rpow (2:ℝ) (57/98:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L10) U10 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 57 98 <;> norm_num
  let x12 : ℝ := x8+x11
  have L12 : (17153/5000:ℝ) ≤ x12 := by dsimp only [x12]; linarith only [L8,L11]
  have U12 : x12 ≤ (34309/10000:ℝ) := by dsimp only [x12]; linarith only [U8,U11]
  let x13 : ℝ := Real.rpow x3 (3/5:ℝ)
  have L13 : (6597/10000:ℝ) ≤ x13 := by
    calc _ ≤ Real.rpow (1/2:ℝ) (3/5:ℝ) := by
           apply rational_power_lower 3 5 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L3 (by norm_num)
  have U13 : x13 ≤ (3299/5000:ℝ) := by
    calc _ ≤ Real.rpow (1/2:ℝ) (3/5:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L3) U3 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 3 5 <;> norm_num
  let x14 : ℝ := x2*x13
  have L14 : (6597/5000:ℝ) ≤ x14 := by
    calc _ ≤ (2:ℝ)*(6597/10000:ℝ) := by norm_num
         _ ≤ x14 := mul_le_mul L2 L13 (by norm_num) (le_trans (by norm_num) L2)
  have U14 : x14 ≤ (3299/2500:ℝ) := by
    calc _ ≤ (2:ℝ)*(3299/5000:ℝ) := mul_le_mul U2 U13 (le_trans (by norm_num) L13) (by norm_num)
         _ ≤ _ := by norm_num
  let x15 : ℝ := x14+x1
  have L15 : (11597/5000:ℝ) ≤ x15 := by dsimp only [x15]; linarith only [L14,L1]
  have U15 : x15 ≤ (5799/2500:ℝ) := by dsimp only [x15]; linarith only [U14,U1]
  let x16 : ℝ := x2*x3
  have L16 : (1:ℝ) ≤ x16 := by
    calc _ ≤ (2:ℝ)*(1/2:ℝ) := by norm_num
         _ ≤ x16 := mul_le_mul L2 L3 (by norm_num) (le_trans (by norm_num) L2)
  have U16 : x16 ≤ (1:ℝ) := by
    calc _ ≤ (2:ℝ)*(1/2:ℝ) := mul_le_mul U2 U3 (le_trans (by norm_num) L3) (by norm_num)
         _ ≤ _ := by norm_num
  let x17 : ℝ := x1+x16
  have L17 : (2:ℝ) ≤ x17 := by dsimp only [x17]; linarith only [L1,L16]
  have U17 : x17 ≤ (2:ℝ) := by dsimp only [x17]; linarith only [U1,U16]
  let x18 : ℝ := Real.rpow x17 (3/5:ℝ)
  have L18 : (15157/10000:ℝ) ≤ x18 := by
    calc _ ≤ Real.rpow (2:ℝ) (3/5:ℝ) := by
           apply rational_power_lower 3 5 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L17 (by norm_num)
  have U18 : x18 ≤ (7579/5000:ℝ) := by
    calc _ ≤ Real.rpow (2:ℝ) (3/5:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L17) U17 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 3 5 <;> norm_num
  let x19 : ℝ := x15+x18
  have L19 : (38351/10000:ℝ) ≤ x19 := by dsimp only [x19]; linarith only [L15,L18]
  have U19 : x19 ≤ (19177/5000:ℝ) := by dsimp only [x19]; linarith only [U15,U18]
  let x20 : ℝ := Real.rpow x12 (98/57:ℝ)
  have L20 : (5204/625:ℝ) ≤ x20 := by
    calc _ ≤ Real.rpow (17153/5000:ℝ) (98/57:ℝ) := by
           apply rational_power_lower 98 57 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L12 (by norm_num)
  have U20 : x20 ≤ (41639/5000:ℝ) := by
    calc _ ≤ Real.rpow (34309/10000:ℝ) (98/57:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L12) U12 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 98 57 <;> norm_num
  let x21 : ℝ := Real.rpow x19 (5/3:ℝ)
  have L21 : (93963/10000:ℝ) ≤ x21 := by
    calc _ ≤ Real.rpow (38351/10000:ℝ) (5/3:ℝ) := by
           apply rational_power_lower 5 3 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L19 (by norm_num)
  have U21 : x21 ≤ (93977/10000:ℝ) := by
    calc _ ≤ Real.rpow (19177/5000:ℝ) (5/3:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L19) U19 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 5 3 <;> norm_num
  let x22 : ℝ := x20/x21
  have P22 : 0 < x21 := lt_of_lt_of_le (by norm_num : 0 < (93963/10000:ℝ)) L21
  have L22 : (443/500:ℝ) ≤ x22 := by
    dsimp only [x22]; apply (le_div_iff₀ P22).2
    have hh := mul_le_mul_of_nonneg_left U21 (by norm_num : 0 ≤ (443/500:ℝ))
    linarith only [hh,L20]
  have U22 : x22 ≤ (8863/10000:ℝ) := by
    dsimp only [x22]; apply (div_le_iff₀ P22).2
    have hh := mul_le_mul_of_nonneg_left L21 (by norm_num : 0 ≤ (8863/10000:ℝ))
    linarith only [hh,U20]
  have hfinal : x22 < 1 := lt_of_le_of_lt U22 (by norm_num)
  dsimp only [x22,x21,x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1] at hfinal
  first | exact hfinal | norm_num [fourQ,geoQ,bcQ] at hfinal ⊢ <;> exact hfinal | convert hfinal using 1 <;> norm_num [fourQ,geoQ,bcQ]

theorem numerical_geo_candidate : geoQ (3/5) (57/98) (1/2) < 1 := by
  let x1 : ℝ := (1:ℝ)
  have L1 : (1:ℝ) ≤ x1 := by norm_num [x1]
  have U1 : x1 ≤ (1:ℝ) := by norm_num [x1]
  let x2 : ℝ := (2:ℝ)
  have L2 : (2:ℝ) ≤ x2 := by norm_num [x2]
  have U2 : x2 ≤ (2:ℝ) := by norm_num [x2]
  let x3 : ℝ := (1/2:ℝ)
  have L3 : (1/2:ℝ) ≤ x3 := by norm_num [x3]
  have U3 : x3 ≤ (1/2:ℝ) := by norm_num [x3]
  let x4 : ℝ := (1/2:ℝ)
  have L4 : (1/2:ℝ) ≤ x4 := by norm_num [x4]
  have U4 : x4 ≤ (1/2:ℝ) := by norm_num [x4]
  let x5 : ℝ := x1+x3
  have L5 : (3/2:ℝ) ≤ x5 := by dsimp only [x5]; linarith only [L1,L3]
  have U5 : x5 ≤ (3/2:ℝ) := by dsimp only [x5]; linarith only [U1,U3]
  let x6 : ℝ := Real.rpow x5 (57/98:ℝ)
  have L6 : (12659/10000:ℝ) ≤ x6 := by
    calc _ ≤ Real.rpow (3/2:ℝ) (57/98:ℝ) := by
           apply rational_power_lower 57 98 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L5 (by norm_num)
  have U6 : x6 ≤ (633/500:ℝ) := by
    calc _ ≤ Real.rpow (3/2:ℝ) (57/98:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L5) U5 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 57 98 <;> norm_num
  let x7 : ℝ := x3*x3
  have L7 : (1/4:ℝ) ≤ x7 := by
    calc _ ≤ (1/2:ℝ)*(1/2:ℝ) := by norm_num
         _ ≤ x7 := mul_le_mul L3 L3 (by norm_num) (le_trans (by norm_num) L3)
  have U7 : x7 ≤ (1/4:ℝ) := by
    calc _ ≤ (1/2:ℝ)*(1/2:ℝ) := mul_le_mul U3 U3 (le_trans (by norm_num) L3) (by norm_num)
         _ ≤ _ := by norm_num
  let x8 : ℝ := x1+x7
  have L8 : (5/4:ℝ) ≤ x8 := by dsimp only [x8]; linarith only [L1,L7]
  have U8 : x8 ≤ (5/4:ℝ) := by dsimp only [x8]; linarith only [U1,U7]
  let x9 : ℝ := Real.rpow x8 (57/98:ℝ)
  have L9 : (2277/2000:ℝ) ≤ x9 := by
    calc _ ≤ Real.rpow (5/4:ℝ) (57/98:ℝ) := by
           apply rational_power_lower 57 98 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L8 (by norm_num)
  have U9 : x9 ≤ (5693/5000:ℝ) := by
    calc _ ≤ Real.rpow (5/4:ℝ) (57/98:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L8) U8 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 57 98 <;> norm_num
  let x10 : ℝ := Real.rpow x3 (57/98:ℝ)
  have L10 : (3341/5000:ℝ) ≤ x10 := by
    calc _ ≤ Real.rpow (1/2:ℝ) (57/98:ℝ) := by
           apply rational_power_lower 57 98 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L3 (by norm_num)
  have U10 : x10 ≤ (6683/10000:ℝ) := by
    calc _ ≤ Real.rpow (1/2:ℝ) (57/98:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L3) U3 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 57 98 <;> norm_num
  let x11 : ℝ := x1-x10
  have L11 : (3317/10000:ℝ) ≤ x11 := by dsimp only [x11]; linarith only [L1,U10]
  have U11 : x11 ≤ (1659/5000:ℝ) := by dsimp only [x11]; linarith only [U1,L10]
  let x12 : ℝ := x9/x11
  have P12 : 0 < x11 := lt_of_lt_of_le (by norm_num : 0 < (3317/10000:ℝ)) L11
  have L12 : (4289/1250:ℝ) ≤ x12 := by
    dsimp only [x12]; apply (le_div_iff₀ P12).2
    have hh := mul_le_mul_of_nonneg_left U11 (by norm_num : 0 ≤ (4289/1250:ℝ))
    linarith only [hh,L9]
  have U12 : x12 ≤ (34327/10000:ℝ) := by
    dsimp only [x12]; apply (div_le_iff₀ P12).2
    have hh := mul_le_mul_of_nonneg_left L11 (by norm_num : 0 ≤ (34327/10000:ℝ))
    linarith only [hh,U9]
  let x13 : ℝ := x6+x12
  have L13 : (46971/10000:ℝ) ≤ x13 := by dsimp only [x13]; linarith only [L6,L12]
  have U13 : x13 ≤ (46987/10000:ℝ) := by dsimp only [x13]; linarith only [U6,U12]
  let x14 : ℝ := x1-x3
  have L14 : (1/2:ℝ) ≤ x14 := by dsimp only [x14]; linarith only [L1,U3]
  have U14 : x14 ≤ (1/2:ℝ) := by dsimp only [x14]; linarith only [U1,L3]
  let x15 : ℝ := Real.rpow x14 (3/5:ℝ)
  have L15 : (6597/10000:ℝ) ≤ x15 := by
    calc _ ≤ Real.rpow (1/2:ℝ) (3/5:ℝ) := by
           apply rational_power_lower 3 5 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L14 (by norm_num)
  have U15 : x15 ≤ (3299/5000:ℝ) := by
    calc _ ≤ Real.rpow (1/2:ℝ) (3/5:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L14) U14 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 3 5 <;> norm_num
  let x16 : ℝ := x1+x3
  have L16 : (3/2:ℝ) ≤ x16 := by dsimp only [x16]; linarith only [L1,L3]
  have U16 : x16 ≤ (3/2:ℝ) := by dsimp only [x16]; linarith only [U1,U3]
  let x17 : ℝ := Real.rpow x16 (3/5:ℝ)
  have L17 : (6377/5000:ℝ) ≤ x17 := by
    calc _ ≤ Real.rpow (3/2:ℝ) (3/5:ℝ) := by
           apply rational_power_lower 3 5 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L16 (by norm_num)
  have U17 : x17 ≤ (2551/2000:ℝ) := by
    calc _ ≤ Real.rpow (3/2:ℝ) (3/5:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L16) U16 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 3 5 <;> norm_num
  let x18 : ℝ := x15+x17
  have L18 : (19351/10000:ℝ) ≤ x18 := by dsimp only [x18]; linarith only [L15,L17]
  have U18 : x18 ≤ (19353/10000:ℝ) := by dsimp only [x18]; linarith only [U15,U17]
  let x19 : ℝ := Real.rpow x3 (3/5:ℝ)
  have L19 : (6597/10000:ℝ) ≤ x19 := by
    calc _ ≤ Real.rpow (1/2:ℝ) (3/5:ℝ) := by
           apply rational_power_lower 3 5 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L3 (by norm_num)
  have U19 : x19 ≤ (3299/5000:ℝ) := by
    calc _ ≤ Real.rpow (1/2:ℝ) (3/5:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L3) U3 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 3 5 <;> norm_num
  let x20 : ℝ := x1-x19
  have L20 : (1701/5000:ℝ) ≤ x20 := by dsimp only [x20]; linarith only [L1,U19]
  have U20 : x20 ≤ (3403/10000:ℝ) := by dsimp only [x20]; linarith only [U1,L19]
  let x21 : ℝ := x18/x20
  have P21 : 0 < x20 := lt_of_lt_of_le (by norm_num : 0 < (1701/5000:ℝ)) L20
  have L21 : (3554/625:ℝ) ≤ x21 := by
    dsimp only [x21]; apply (le_div_iff₀ P21).2
    have hh := mul_le_mul_of_nonneg_left U20 (by norm_num : 0 ≤ (3554/625:ℝ))
    linarith only [hh,L18]
  have U21 : x21 ≤ (7111/1250:ℝ) := by
    dsimp only [x21]; apply (div_le_iff₀ P21).2
    have hh := mul_le_mul_of_nonneg_left L20 (by norm_num : 0 ≤ (7111/1250:ℝ))
    linarith only [hh,U18]
  let x22 : ℝ := Real.rpow x13 (98/57:ℝ)
  have L22 : (71457/5000:ℝ) ≤ x22 := by
    calc _ ≤ Real.rpow (46971/10000:ℝ) (98/57:ℝ) := by
           apply rational_power_lower 98 57 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L13 (by norm_num)
  have U22 : x22 ≤ (142999/10000:ℝ) := by
    calc _ ≤ Real.rpow (46987/10000:ℝ) (98/57:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L13) U13 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 98 57 <;> norm_num
  let x23 : ℝ := Real.rpow x21 (5/3:ℝ)
  have L23 : (4529/250:ℝ) ≤ x23 := by
    calc _ ≤ Real.rpow (3554/625:ℝ) (5/3:ℝ) := by
           apply rational_power_lower 5 3 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L21 (by norm_num)
  have U23 : x23 ≤ (22661/1250:ℝ) := by
    calc _ ≤ Real.rpow (7111/1250:ℝ) (5/3:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L21) U21 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 5 3 <;> norm_num
  let x24 : ℝ := x22/x23
  have P24 : 0 < x23 := lt_of_lt_of_le (by norm_num : 0 < (4529/250:ℝ)) L23
  have L24 : (7883/10000:ℝ) ≤ x24 := by
    dsimp only [x24]; apply (le_div_iff₀ P24).2
    have hh := mul_le_mul_of_nonneg_left U23 (by norm_num : 0 ≤ (7883/10000:ℝ))
    linarith only [hh,L22]
  have U24 : x24 ≤ (3947/5000:ℝ) := by
    dsimp only [x24]; apply (div_le_iff₀ P24).2
    have hh := mul_le_mul_of_nonneg_left L23 (by norm_num : 0 ≤ (3947/5000:ℝ))
    linarith only [hh,U22]
  have hfinal : x24 < 1 := lt_of_le_of_lt U24 (by norm_num)
  dsimp only [x24,x23,x22,x21,x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1] at hfinal
  first | exact hfinal | norm_num [fourQ,geoQ,bcQ] at hfinal ⊢ <;> exact hfinal | convert hfinal using 1 <;> norm_num [fourQ,geoQ,bcQ]

theorem numerical_bc_candidate : bcQ (7/10) (63/97) (2/5) (3/10) < 1 := by
  let x1 : ℝ := (1:ℝ)
  have L1 : (1:ℝ) ≤ x1 := by norm_num [x1]
  have U1 : x1 ≤ (1:ℝ) := by norm_num [x1]
  let x2 : ℝ := (2:ℝ)
  have L2 : (2:ℝ) ≤ x2 := by norm_num [x2]
  have U2 : x2 ≤ (2:ℝ) := by norm_num [x2]
  let x3 : ℝ := (3/10:ℝ)
  have L3 : (3/10:ℝ) ≤ x3 := by norm_num [x3]
  have U3 : x3 ≤ (3/10:ℝ) := by norm_num [x3]
  let x4 : ℝ := (2/5:ℝ)
  have L4 : (2/5:ℝ) ≤ x4 := by norm_num [x4]
  have U4 : x4 ≤ (2/5:ℝ) := by norm_num [x4]
  let x5 : ℝ := x1+x4
  have L5 : (7/5:ℝ) ≤ x5 := by dsimp only [x5]; linarith only [L1,L4]
  have U5 : x5 ≤ (7/5:ℝ) := by dsimp only [x5]; linarith only [U1,U4]
  let x6 : ℝ := Real.rpow x5 (63/97:ℝ)
  have L6 : (6221/5000:ℝ) ≤ x6 := by
    calc _ ≤ Real.rpow (7/5:ℝ) (63/97:ℝ) := by
           apply rational_power_lower 63 97 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L5 (by norm_num)
  have U6 : x6 ≤ (12443/10000:ℝ) := by
    calc _ ≤ Real.rpow (7/5:ℝ) (63/97:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L5) U5 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 63 97 <;> norm_num
  let x7 : ℝ := x4*x3
  have L7 : (3/25:ℝ) ≤ x7 := by
    calc _ ≤ (2/5:ℝ)*(3/10:ℝ) := by norm_num
         _ ≤ x7 := mul_le_mul L4 L3 (by norm_num) (le_trans (by norm_num) L4)
  have U7 : x7 ≤ (3/25:ℝ) := by
    calc _ ≤ (2/5:ℝ)*(3/10:ℝ) := mul_le_mul U4 U3 (le_trans (by norm_num) L3) (by norm_num)
         _ ≤ _ := by norm_num
  let x8 : ℝ := x1+x7
  have L8 : (28/25:ℝ) ≤ x8 := by dsimp only [x8]; linarith only [L1,L7]
  have U8 : x8 ≤ (28/25:ℝ) := by dsimp only [x8]; linarith only [U1,U7]
  let x9 : ℝ := Real.rpow x8 (63/97:ℝ)
  have L9 : (10763/10000:ℝ) ≤ x9 := by
    calc _ ≤ Real.rpow (28/25:ℝ) (63/97:ℝ) := by
           apply rational_power_lower 63 97 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L8 (by norm_num)
  have U9 : x9 ≤ (2691/2500:ℝ) := by
    calc _ ≤ Real.rpow (28/25:ℝ) (63/97:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L8) U8 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 63 97 <;> norm_num
  let x10 : ℝ := x6+x9
  have L10 : (4641/2000:ℝ) ≤ x10 := by dsimp only [x10]; linarith only [L6,L9]
  have U10 : x10 ≤ (23207/10000:ℝ) := by dsimp only [x10]; linarith only [U6,U9]
  let x11 : ℝ := Real.rpow x4 (63/97:ℝ)
  have L11 : (2757/5000:ℝ) ≤ x11 := by
    calc _ ≤ Real.rpow (2/5:ℝ) (63/97:ℝ) := by
           apply rational_power_lower 63 97 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L4 (by norm_num)
  have U11 : x11 ≤ (1103/2000:ℝ) := by
    calc _ ≤ Real.rpow (2/5:ℝ) (63/97:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L4) U4 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 63 97 <;> norm_num
  let x12 : ℝ := x3*x3
  have L12 : (9/100:ℝ) ≤ x12 := by
    calc _ ≤ (3/10:ℝ)*(3/10:ℝ) := by norm_num
         _ ≤ x12 := mul_le_mul L3 L3 (by norm_num) (le_trans (by norm_num) L3)
  have U12 : x12 ≤ (9/100:ℝ) := by
    calc _ ≤ (3/10:ℝ)*(3/10:ℝ) := mul_le_mul U3 U3 (le_trans (by norm_num) L3) (by norm_num)
         _ ≤ _ := by norm_num
  let x13 : ℝ := x1+x12
  have L13 : (109/100:ℝ) ≤ x13 := by dsimp only [x13]; linarith only [L1,L12]
  have U13 : x13 ≤ (109/100:ℝ) := by dsimp only [x13]; linarith only [U1,U12]
  let x14 : ℝ := Real.rpow x13 (63/97:ℝ)
  have L14 : (423/400:ℝ) ≤ x14 := by
    calc _ ≤ Real.rpow (109/100:ℝ) (63/97:ℝ) := by
           apply rational_power_lower 63 97 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L13 (by norm_num)
  have U14 : x14 ≤ (661/625:ℝ) := by
    calc _ ≤ Real.rpow (109/100:ℝ) (63/97:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L13) U13 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 63 97 <;> norm_num
  let x15 : ℝ := x11*x14
  have L15 : (5831/10000:ℝ) ≤ x15 := by
    calc _ ≤ (2757/5000:ℝ)*(423/400:ℝ) := by norm_num
         _ ≤ x15 := mul_le_mul L11 L14 (by norm_num) (le_trans (by norm_num) L11)
  have U15 : x15 ≤ (5833/10000:ℝ) := by
    calc _ ≤ (1103/2000:ℝ)*(661/625:ℝ) := mul_le_mul U11 U14 (le_trans (by norm_num) L14) (by norm_num)
         _ ≤ _ := by norm_num
  let x16 : ℝ := Real.rpow x3 (63/97:ℝ)
  have L16 : (183/400:ℝ) ≤ x16 := by
    calc _ ≤ Real.rpow (3/10:ℝ) (63/97:ℝ) := by
           apply rational_power_lower 63 97 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L3 (by norm_num)
  have U16 : x16 ≤ (286/625:ℝ) := by
    calc _ ≤ Real.rpow (3/10:ℝ) (63/97:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L3) U3 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 63 97 <;> norm_num
  let x17 : ℝ := x1-x16
  have L17 : (339/625:ℝ) ≤ x17 := by dsimp only [x17]; linarith only [L1,U16]
  have U17 : x17 ≤ (217/400:ℝ) := by dsimp only [x17]; linarith only [U1,L16]
  let x18 : ℝ := x15/x17
  have P18 : 0 < x17 := lt_of_lt_of_le (by norm_num : 0 < (339/625:ℝ)) L17
  have L18 : (2687/2500:ℝ) ≤ x18 := by
    dsimp only [x18]; apply (le_div_iff₀ P18).2
    have hh := mul_le_mul_of_nonneg_left U17 (by norm_num : 0 ≤ (2687/2500:ℝ))
    linarith only [hh,L15]
  have U18 : x18 ≤ (2151/2000:ℝ) := by
    dsimp only [x18]; apply (div_le_iff₀ P18).2
    have hh := mul_le_mul_of_nonneg_left L17 (by norm_num : 0 ≤ (2151/2000:ℝ))
    linarith only [hh,U15]
  let x19 : ℝ := x10+x18
  have L19 : (33953/10000:ℝ) ≤ x19 := by dsimp only [x19]; linarith only [L10,L18]
  have U19 : x19 ≤ (16981/5000:ℝ) := by dsimp only [x19]; linarith only [U10,U18]
  let x20 : ℝ := x1-x4
  have L20 : (3/5:ℝ) ≤ x20 := by dsimp only [x20]; linarith only [L1,U4]
  have U20 : x20 ≤ (3/5:ℝ) := by dsimp only [x20]; linarith only [U1,L4]
  let x21 : ℝ := Real.rpow x20 (7/10:ℝ)
  have L21 : (6993/10000:ℝ) ≤ x21 := by
    calc _ ≤ Real.rpow (3/5:ℝ) (7/10:ℝ) := by
           apply rational_power_lower 7 10 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L20 (by norm_num)
  have U21 : x21 ≤ (3497/5000:ℝ) := by
    calc _ ≤ Real.rpow (3/5:ℝ) (7/10:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L20) U20 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 7 10 <;> norm_num
  let x22 : ℝ := x1+x4
  have L22 : (7/5:ℝ) ≤ x22 := by dsimp only [x22]; linarith only [L1,L4]
  have U22 : x22 ≤ (7/5:ℝ) := by dsimp only [x22]; linarith only [U1,U4]
  let x23 : ℝ := Real.rpow x22 (7/10:ℝ)
  have L23 : (2531/2000:ℝ) ≤ x23 := by
    calc _ ≤ Real.rpow (7/5:ℝ) (7/10:ℝ) := by
           apply rational_power_lower 7 10 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L22 (by norm_num)
  have U23 : x23 ≤ (791/625:ℝ) := by
    calc _ ≤ Real.rpow (7/5:ℝ) (7/10:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L22) U22 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 7 10 <;> norm_num
  let x24 : ℝ := x21+x23
  have L24 : (1228/625:ℝ) ≤ x24 := by dsimp only [x24]; linarith only [L21,L23]
  have U24 : x24 ≤ (393/200:ℝ) := by dsimp only [x24]; linarith only [U21,U23]
  let x25 : ℝ := Real.rpow x4 (7/10:ℝ)
  have L25 : (1053/2000:ℝ) ≤ x25 := by
    calc _ ≤ Real.rpow (2/5:ℝ) (7/10:ℝ) := by
           apply rational_power_lower 7 10 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L4 (by norm_num)
  have U25 : x25 ≤ (2633/5000:ℝ) := by
    calc _ ≤ Real.rpow (2/5:ℝ) (7/10:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L4) U4 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 7 10 <;> norm_num
  let x26 : ℝ := x1-x3
  have L26 : (7/10:ℝ) ≤ x26 := by dsimp only [x26]; linarith only [L1,U3]
  have U26 : x26 ≤ (7/10:ℝ) := by dsimp only [x26]; linarith only [U1,L3]
  let x27 : ℝ := Real.rpow x26 (7/10:ℝ)
  have L27 : (779/1000:ℝ) ≤ x27 := by
    calc _ ≤ Real.rpow (7/10:ℝ) (7/10:ℝ) := by
           apply rational_power_lower 7 10 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L26 (by norm_num)
  have U27 : x27 ≤ (7791/10000:ℝ) := by
    calc _ ≤ Real.rpow (7/10:ℝ) (7/10:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L26) U26 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 7 10 <;> norm_num
  let x28 : ℝ := x1+x3
  have L28 : (13/10:ℝ) ≤ x28 := by dsimp only [x28]; linarith only [L1,L3]
  have U28 : x28 ≤ (13/10:ℝ) := by dsimp only [x28]; linarith only [U1,U3]
  let x29 : ℝ := Real.rpow x28 (7/10:ℝ)
  have L29 : (751/625:ℝ) ≤ x29 := by
    calc _ ≤ Real.rpow (13/10:ℝ) (7/10:ℝ) := by
           apply rational_power_lower 7 10 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L28 (by norm_num)
  have U29 : x29 ≤ (12017/10000:ℝ) := by
    calc _ ≤ Real.rpow (13/10:ℝ) (7/10:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L28) U28 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 7 10 <;> norm_num
  let x30 : ℝ := x27+x29
  have L30 : (9903/5000:ℝ) ≤ x30 := by dsimp only [x30]; linarith only [L27,L29]
  have U30 : x30 ≤ (1238/625:ℝ) := by dsimp only [x30]; linarith only [U27,U29]
  let x31 : ℝ := x25*x30
  have L31 : (10427/10000:ℝ) ≤ x31 := by
    calc _ ≤ (1053/2000:ℝ)*(9903/5000:ℝ) := by norm_num
         _ ≤ x31 := mul_le_mul L25 L30 (by norm_num) (le_trans (by norm_num) L25)
  have U31 : x31 ≤ (10431/10000:ℝ) := by
    calc _ ≤ (2633/5000:ℝ)*(1238/625:ℝ) := mul_le_mul U25 U30 (le_trans (by norm_num) L30) (by norm_num)
         _ ≤ _ := by norm_num
  let x32 : ℝ := Real.rpow x3 (7/10:ℝ)
  have L32 : (861/2000:ℝ) ≤ x32 := by
    calc _ ≤ Real.rpow (3/10:ℝ) (7/10:ℝ) := by
           apply rational_power_lower 7 10 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L3 (by norm_num)
  have U32 : x32 ≤ (2153/5000:ℝ) := by
    calc _ ≤ Real.rpow (3/10:ℝ) (7/10:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L3) U3 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 7 10 <;> norm_num
  let x33 : ℝ := x1-x32
  have L33 : (2847/5000:ℝ) ≤ x33 := by dsimp only [x33]; linarith only [L1,U32]
  have U33 : x33 ≤ (1139/2000:ℝ) := by dsimp only [x33]; linarith only [U1,L32]
  let x34 : ℝ := x31/x33
  have P34 : 0 < x33 := lt_of_lt_of_le (by norm_num : 0 < (2847/5000:ℝ)) L33
  have L34 : (18309/10000:ℝ) ≤ x34 := by
    dsimp only [x34]; apply (le_div_iff₀ P34).2
    have hh := mul_le_mul_of_nonneg_left U33 (by norm_num : 0 ≤ (18309/10000:ℝ))
    linarith only [hh,L31]
  have U34 : x34 ≤ (229/125:ℝ) := by
    dsimp only [x34]; apply (div_le_iff₀ P34).2
    have hh := mul_le_mul_of_nonneg_left L33 (by norm_num : 0 ≤ (229/125:ℝ))
    linarith only [hh,U31]
  let x35 : ℝ := x24+x34
  have L35 : (37957/10000:ℝ) ≤ x35 := by dsimp only [x35]; linarith only [L24,L34]
  have U35 : x35 ≤ (3797/1000:ℝ) := by dsimp only [x35]; linarith only [U24,U34]
  let x36 : ℝ := Real.rpow x19 (97/63:ℝ)
  have L36 : (8209/1250:ℝ) ≤ x36 := by
    calc _ ≤ Real.rpow (33953/10000:ℝ) (97/63:ℝ) := by
           apply rational_power_lower 97 63 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L19 (by norm_num)
  have U36 : x36 ≤ (657/100:ℝ) := by
    calc _ ≤ Real.rpow (16981/5000:ℝ) (97/63:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L19) U19 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 97 63 <;> norm_num
  let x37 : ℝ := Real.rpow x35 (10/7:ℝ)
  have L37 : (67229/10000:ℝ) ≤ x37 := by
    calc _ ≤ Real.rpow (37957/10000:ℝ) (10/7:ℝ) := by
           apply rational_power_lower 10 7 <;> norm_num
         _ ≤ _ := Real.rpow_le_rpow (by norm_num) L35 (by norm_num)
  have U37 : x37 ≤ (67263/10000:ℝ) := by
    calc _ ≤ Real.rpow (3797/1000:ℝ) (10/7:ℝ) := Real.rpow_le_rpow (le_trans (by norm_num) L35) U35 (by norm_num)
         _ ≤ _ := by apply rational_power_upper 10 7 <;> norm_num
  let x38 : ℝ := x36/x37
  have P38 : 0 < x37 := lt_of_lt_of_le (by norm_num : 0 < (67229/10000:ℝ)) L37
  have L38 : (9763/10000:ℝ) ≤ x38 := by
    dsimp only [x38]; apply (le_div_iff₀ P38).2
    have hh := mul_le_mul_of_nonneg_left U37 (by norm_num : 0 ≤ (9763/10000:ℝ))
    linarith only [hh,L36]
  have U38 : x38 ≤ (9773/10000:ℝ) := by
    dsimp only [x38]; apply (div_le_iff₀ P38).2
    have hh := mul_le_mul_of_nonneg_left L37 (by norm_num : 0 ≤ (9773/10000:ℝ))
    linarith only [hh,U36]
  have hfinal : x38 < 1 := lt_of_le_of_lt U38 (by norm_num)
  dsimp only [x38,x37,x36,x35,x34,x33,x32,x31,x30,x29,x28,x27,x26,x25,x24,x23,x22,x21,x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1] at hfinal
  first | exact hfinal | norm_num [fourQ,geoQ,bcQ] at hfinal ⊢ <;> exact hfinal | convert hfinal using 1 <;> norm_num [fourQ,geoQ,bcQ]

theorem numerical_bounds_candidate : numericalBounds := ⟨numerical_four_candidate,numerical_geo_candidate,numerical_bc_candidate⟩
end ReverseYoung
