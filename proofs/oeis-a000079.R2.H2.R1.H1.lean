import OMAReductions.R_oeis_a000079_R2_H2_R1

-- Step oeis-a000079.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a000079.R2.H2.R1
-- Credit: @MatEE404
-- Each class n = 8192 t + r is followed symbolically: every iterate of the map is affine in t with
-- an even coefficient until the value m drops below n, so the parity at each step is fixed by r;
-- the coefficient of t in m is then a multiple of 3 and its constant term is not.

namespace OMA.FCoeis_a000079_R2_H2_R1

def T (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

lemma sd (A B a b t : ℕ) (h : A % 2 = 0 ∧ B % 2 = 0 ∧ A = 2 * a ∧ B = 2 * b) :
    T (A * t + B) = a * t + b := by
  obtain ⟨_, _, rfl, rfl⟩ := h
  rw [show 2 * a * t + 2 * b = 2 * (a * t + b) by ring]
  generalize a * t + b = x
  unfold T
  rw [if_pos (by omega)]
  omega

lemma sm (A B a b t : ℕ) (h : A % 2 = 0 ∧ B % 2 = 1 ∧ 2 * a = 3 * A ∧ 2 * b = 3 * B + 1) :
    T (A * t + B) = a * t + b := by
  obtain ⟨hA, hB, ha, hb⟩ := h
  obtain ⟨q, rfl⟩ : ∃ q, A = 2 * q := ⟨A / 2, by omega⟩
  obtain rfl : a = 3 * q := by omega
  rw [show 2 * q * t = 2 * (q * t) by ring, show 3 * q * t = 3 * (q * t) by ring]
  generalize q * t = x
  unfold T
  rw [if_neg (by omega)]
  omega

lemma d191 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 191) ∧ T^[k] (8192 * t + 191) < 8192 * t + 191 ∧ T^[k] (8192 * t + 191) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 191 12288 287 t (by decide),
    Function.iterate_succ_apply, sm 12288 287 18432 431 t (by decide),
    Function.iterate_succ_apply, sm 18432 431 27648 647 t (by decide),
    Function.iterate_succ_apply, sm 27648 647 41472 971 t (by decide),
    Function.iterate_succ_apply, sm 41472 971 62208 1457 t (by decide),
    Function.iterate_succ_apply, sm 62208 1457 93312 2186 t (by decide),
    Function.iterate_succ_apply, sd 93312 2186 46656 1093 t (by decide),
    Function.iterate_succ_apply, sm 46656 1093 69984 1640 t (by decide),
    Function.iterate_succ_apply, sd 69984 1640 34992 820 t (by decide),
    Function.iterate_succ_apply, sd 34992 820 17496 410 t (by decide),
    Function.iterate_succ_apply, sd 17496 410 8748 205 t (by decide),
    Function.iterate_succ_apply, sm 8748 205 13122 308 t (by decide),
    Function.iterate_succ_apply, sd 13122 308 6561 154 t (by decide), Function.iterate_zero_apply]
  omega

lemma e191 (n : ℕ) (h : n % 8192 = 191) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d191 (n / 8192)
  rw [show 8192 * (n / 8192) + 191 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d207 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 207) ∧ T^[k] (8192 * t + 207) < 8192 * t + 207 ∧ T^[k] (8192 * t + 207) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 207 12288 311 t (by decide),
    Function.iterate_succ_apply, sm 12288 311 18432 467 t (by decide),
    Function.iterate_succ_apply, sm 18432 467 27648 701 t (by decide),
    Function.iterate_succ_apply, sm 27648 701 41472 1052 t (by decide),
    Function.iterate_succ_apply, sd 41472 1052 20736 526 t (by decide),
    Function.iterate_succ_apply, sd 20736 526 10368 263 t (by decide),
    Function.iterate_succ_apply, sm 10368 263 15552 395 t (by decide),
    Function.iterate_succ_apply, sm 15552 395 23328 593 t (by decide),
    Function.iterate_succ_apply, sm 23328 593 34992 890 t (by decide),
    Function.iterate_succ_apply, sd 34992 890 17496 445 t (by decide),
    Function.iterate_succ_apply, sm 17496 445 26244 668 t (by decide),
    Function.iterate_succ_apply, sd 26244 668 13122 334 t (by decide),
    Function.iterate_succ_apply, sd 13122 334 6561 167 t (by decide), Function.iterate_zero_apply]
  omega

lemma e207 (n : ℕ) (h : n % 8192 = 207) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d207 (n / 8192)
  rw [show 8192 * (n / 8192) + 207 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d231 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 231) ∧ T^[k] (8192 * t + 231) < 8192 * t + 231 ∧ T^[k] (8192 * t + 231) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 231 12288 347 t (by decide),
    Function.iterate_succ_apply, sm 12288 347 18432 521 t (by decide),
    Function.iterate_succ_apply, sm 18432 521 27648 782 t (by decide),
    Function.iterate_succ_apply, sd 27648 782 13824 391 t (by decide),
    Function.iterate_succ_apply, sm 13824 391 20736 587 t (by decide),
    Function.iterate_succ_apply, sm 20736 587 31104 881 t (by decide),
    Function.iterate_succ_apply, sm 31104 881 46656 1322 t (by decide),
    Function.iterate_succ_apply, sd 46656 1322 23328 661 t (by decide),
    Function.iterate_succ_apply, sm 23328 661 34992 992 t (by decide),
    Function.iterate_succ_apply, sd 34992 992 17496 496 t (by decide),
    Function.iterate_succ_apply, sd 17496 496 8748 248 t (by decide),
    Function.iterate_succ_apply, sd 8748 248 4374 124 t (by decide), Function.iterate_zero_apply]
  omega

lemma e231 (n : ℕ) (h : n % 8192 = 231) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d231 (n / 8192)
  rw [show 8192 * (n / 8192) + 231 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d255 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 255) ∧ T^[k] (8192 * t + 255) < 8192 * t + 255 ∧ T^[k] (8192 * t + 255) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 255 12288 383 t (by decide),
    Function.iterate_succ_apply, sm 12288 383 18432 575 t (by decide),
    Function.iterate_succ_apply, sm 18432 575 27648 863 t (by decide),
    Function.iterate_succ_apply, sm 27648 863 41472 1295 t (by decide),
    Function.iterate_succ_apply, sm 41472 1295 62208 1943 t (by decide),
    Function.iterate_succ_apply, sm 62208 1943 93312 2915 t (by decide),
    Function.iterate_succ_apply, sm 93312 2915 139968 4373 t (by decide),
    Function.iterate_succ_apply, sm 139968 4373 209952 6560 t (by decide),
    Function.iterate_succ_apply, sd 209952 6560 104976 3280 t (by decide),
    Function.iterate_succ_apply, sd 104976 3280 52488 1640 t (by decide),
    Function.iterate_succ_apply, sd 52488 1640 26244 820 t (by decide),
    Function.iterate_succ_apply, sd 26244 820 13122 410 t (by decide),
    Function.iterate_succ_apply, sd 13122 410 6561 205 t (by decide), Function.iterate_zero_apply]
  omega

lemma e255 (n : ℕ) (h : n % 8192 = 255) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d255 (n / 8192)
  rw [show 8192 * (n / 8192) + 255 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d287 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 287) ∧ T^[k] (8192 * t + 287) < 8192 * t + 287 ∧ T^[k] (8192 * t + 287) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 287 12288 431 t (by decide),
    Function.iterate_succ_apply, sm 12288 431 18432 647 t (by decide),
    Function.iterate_succ_apply, sm 18432 647 27648 971 t (by decide),
    Function.iterate_succ_apply, sm 27648 971 41472 1457 t (by decide),
    Function.iterate_succ_apply, sm 41472 1457 62208 2186 t (by decide),
    Function.iterate_succ_apply, sd 62208 2186 31104 1093 t (by decide),
    Function.iterate_succ_apply, sm 31104 1093 46656 1640 t (by decide),
    Function.iterate_succ_apply, sd 46656 1640 23328 820 t (by decide),
    Function.iterate_succ_apply, sd 23328 820 11664 410 t (by decide),
    Function.iterate_succ_apply, sd 11664 410 5832 205 t (by decide), Function.iterate_zero_apply]
  omega

lemma e287 (n : ℕ) (h : n % 8192 = 287) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d287 (n / 8192)
  rw [show 8192 * (n / 8192) + 287 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d303 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 303) ∧ T^[k] (8192 * t + 303) < 8192 * t + 303 ∧ T^[k] (8192 * t + 303) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 303 12288 455 t (by decide),
    Function.iterate_succ_apply, sm 12288 455 18432 683 t (by decide),
    Function.iterate_succ_apply, sm 18432 683 27648 1025 t (by decide),
    Function.iterate_succ_apply, sm 27648 1025 41472 1538 t (by decide),
    Function.iterate_succ_apply, sd 41472 1538 20736 769 t (by decide),
    Function.iterate_succ_apply, sm 20736 769 31104 1154 t (by decide),
    Function.iterate_succ_apply, sd 31104 1154 15552 577 t (by decide),
    Function.iterate_succ_apply, sm 15552 577 23328 866 t (by decide),
    Function.iterate_succ_apply, sd 23328 866 11664 433 t (by decide),
    Function.iterate_succ_apply, sm 11664 433 17496 650 t (by decide),
    Function.iterate_succ_apply, sd 17496 650 8748 325 t (by decide),
    Function.iterate_succ_apply, sm 8748 325 13122 488 t (by decide),
    Function.iterate_succ_apply, sd 13122 488 6561 244 t (by decide), Function.iterate_zero_apply]
  omega

lemma e303 (n : ℕ) (h : n % 8192 = 303) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d303 (n / 8192)
  rw [show 8192 * (n / 8192) + 303 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d347 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 347) ∧ T^[k] (8192 * t + 347) < 8192 * t + 347 ∧ T^[k] (8192 * t + 347) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 347 12288 521 t (by decide),
    Function.iterate_succ_apply, sm 12288 521 18432 782 t (by decide),
    Function.iterate_succ_apply, sd 18432 782 9216 391 t (by decide),
    Function.iterate_succ_apply, sm 9216 391 13824 587 t (by decide),
    Function.iterate_succ_apply, sm 13824 587 20736 881 t (by decide),
    Function.iterate_succ_apply, sm 20736 881 31104 1322 t (by decide),
    Function.iterate_succ_apply, sd 31104 1322 15552 661 t (by decide),
    Function.iterate_succ_apply, sm 15552 661 23328 992 t (by decide),
    Function.iterate_succ_apply, sd 23328 992 11664 496 t (by decide),
    Function.iterate_succ_apply, sd 11664 496 5832 248 t (by decide), Function.iterate_zero_apply]
  omega

lemma e347 (n : ℕ) (h : n % 8192 = 347) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d347 (n / 8192)
  rw [show 8192 * (n / 8192) + 347 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d367 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 367) ∧ T^[k] (8192 * t + 367) < 8192 * t + 367 ∧ T^[k] (8192 * t + 367) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 367 12288 551 t (by decide),
    Function.iterate_succ_apply, sm 12288 551 18432 827 t (by decide),
    Function.iterate_succ_apply, sm 18432 827 27648 1241 t (by decide),
    Function.iterate_succ_apply, sm 27648 1241 41472 1862 t (by decide),
    Function.iterate_succ_apply, sd 41472 1862 20736 931 t (by decide),
    Function.iterate_succ_apply, sm 20736 931 31104 1397 t (by decide),
    Function.iterate_succ_apply, sm 31104 1397 46656 2096 t (by decide),
    Function.iterate_succ_apply, sd 46656 2096 23328 1048 t (by decide),
    Function.iterate_succ_apply, sd 23328 1048 11664 524 t (by decide),
    Function.iterate_succ_apply, sd 11664 524 5832 262 t (by decide), Function.iterate_zero_apply]
  omega

lemma e367 (n : ℕ) (h : n % 8192 = 367) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d367 (n / 8192)
  rw [show 8192 * (n / 8192) + 367 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d383 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 383) ∧ T^[k] (8192 * t + 383) < 8192 * t + 383 ∧ T^[k] (8192 * t + 383) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 383 12288 575 t (by decide),
    Function.iterate_succ_apply, sm 12288 575 18432 863 t (by decide),
    Function.iterate_succ_apply, sm 18432 863 27648 1295 t (by decide),
    Function.iterate_succ_apply, sm 27648 1295 41472 1943 t (by decide),
    Function.iterate_succ_apply, sm 41472 1943 62208 2915 t (by decide),
    Function.iterate_succ_apply, sm 62208 2915 93312 4373 t (by decide),
    Function.iterate_succ_apply, sm 93312 4373 139968 6560 t (by decide),
    Function.iterate_succ_apply, sd 139968 6560 69984 3280 t (by decide),
    Function.iterate_succ_apply, sd 69984 3280 34992 1640 t (by decide),
    Function.iterate_succ_apply, sd 34992 1640 17496 820 t (by decide),
    Function.iterate_succ_apply, sd 17496 820 8748 410 t (by decide),
    Function.iterate_succ_apply, sd 8748 410 4374 205 t (by decide), Function.iterate_zero_apply]
  omega

lemma e383 (n : ℕ) (h : n % 8192 = 383) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d383 (n / 8192)
  rw [show 8192 * (n / 8192) + 383 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d423 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 423) ∧ T^[k] (8192 * t + 423) < 8192 * t + 423 ∧ T^[k] (8192 * t + 423) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 423 12288 635 t (by decide),
    Function.iterate_succ_apply, sm 12288 635 18432 953 t (by decide),
    Function.iterate_succ_apply, sm 18432 953 27648 1430 t (by decide),
    Function.iterate_succ_apply, sd 27648 1430 13824 715 t (by decide),
    Function.iterate_succ_apply, sm 13824 715 20736 1073 t (by decide),
    Function.iterate_succ_apply, sm 20736 1073 31104 1610 t (by decide),
    Function.iterate_succ_apply, sd 31104 1610 15552 805 t (by decide),
    Function.iterate_succ_apply, sm 15552 805 23328 1208 t (by decide),
    Function.iterate_succ_apply, sd 23328 1208 11664 604 t (by decide),
    Function.iterate_succ_apply, sd 11664 604 5832 302 t (by decide), Function.iterate_zero_apply]
  omega

lemma e423 (n : ℕ) (h : n % 8192 = 423) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d423 (n / 8192)
  rw [show 8192 * (n / 8192) + 423 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d463 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 463) ∧ T^[k] (8192 * t + 463) < 8192 * t + 463 ∧ T^[k] (8192 * t + 463) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 463 12288 695 t (by decide),
    Function.iterate_succ_apply, sm 12288 695 18432 1043 t (by decide),
    Function.iterate_succ_apply, sm 18432 1043 27648 1565 t (by decide),
    Function.iterate_succ_apply, sm 27648 1565 41472 2348 t (by decide),
    Function.iterate_succ_apply, sd 41472 2348 20736 1174 t (by decide),
    Function.iterate_succ_apply, sd 20736 1174 10368 587 t (by decide),
    Function.iterate_succ_apply, sm 10368 587 15552 881 t (by decide),
    Function.iterate_succ_apply, sm 15552 881 23328 1322 t (by decide),
    Function.iterate_succ_apply, sd 23328 1322 11664 661 t (by decide),
    Function.iterate_succ_apply, sm 11664 661 17496 992 t (by decide),
    Function.iterate_succ_apply, sd 17496 992 8748 496 t (by decide),
    Function.iterate_succ_apply, sd 8748 496 4374 248 t (by decide), Function.iterate_zero_apply]
  omega

lemma e463 (n : ℕ) (h : n % 8192 = 463) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d463 (n / 8192)
  rw [show 8192 * (n / 8192) + 463 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d507 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 507) ∧ T^[k] (8192 * t + 507) < 8192 * t + 507 ∧ T^[k] (8192 * t + 507) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 507 12288 761 t (by decide),
    Function.iterate_succ_apply, sm 12288 761 18432 1142 t (by decide),
    Function.iterate_succ_apply, sd 18432 1142 9216 571 t (by decide),
    Function.iterate_succ_apply, sm 9216 571 13824 857 t (by decide),
    Function.iterate_succ_apply, sm 13824 857 20736 1286 t (by decide),
    Function.iterate_succ_apply, sd 20736 1286 10368 643 t (by decide),
    Function.iterate_succ_apply, sm 10368 643 15552 965 t (by decide),
    Function.iterate_succ_apply, sm 15552 965 23328 1448 t (by decide),
    Function.iterate_succ_apply, sd 23328 1448 11664 724 t (by decide),
    Function.iterate_succ_apply, sd 11664 724 5832 362 t (by decide), Function.iterate_zero_apply]
  omega

lemma e507 (n : ℕ) (h : n % 8192 = 507) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d507 (n / 8192)
  rw [show 8192 * (n / 8192) + 507 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d539 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 539) ∧ T^[k] (8192 * t + 539) < 8192 * t + 539 ∧ T^[k] (8192 * t + 539) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 539 12288 809 t (by decide),
    Function.iterate_succ_apply, sm 12288 809 18432 1214 t (by decide),
    Function.iterate_succ_apply, sd 18432 1214 9216 607 t (by decide),
    Function.iterate_succ_apply, sm 9216 607 13824 911 t (by decide),
    Function.iterate_succ_apply, sm 13824 911 20736 1367 t (by decide),
    Function.iterate_succ_apply, sm 20736 1367 31104 2051 t (by decide),
    Function.iterate_succ_apply, sm 31104 2051 46656 3077 t (by decide),
    Function.iterate_succ_apply, sm 46656 3077 69984 4616 t (by decide),
    Function.iterate_succ_apply, sd 69984 4616 34992 2308 t (by decide),
    Function.iterate_succ_apply, sd 34992 2308 17496 1154 t (by decide),
    Function.iterate_succ_apply, sd 17496 1154 8748 577 t (by decide),
    Function.iterate_succ_apply, sm 8748 577 13122 866 t (by decide),
    Function.iterate_succ_apply, sd 13122 866 6561 433 t (by decide), Function.iterate_zero_apply]
  omega

lemma e539 (n : ℕ) (h : n % 8192 = 539) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d539 (n / 8192)
  rw [show 8192 * (n / 8192) + 539 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d543 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 543) ∧ T^[k] (8192 * t + 543) < 8192 * t + 543 ∧ T^[k] (8192 * t + 543) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 543 12288 815 t (by decide),
    Function.iterate_succ_apply, sm 12288 815 18432 1223 t (by decide),
    Function.iterate_succ_apply, sm 18432 1223 27648 1835 t (by decide),
    Function.iterate_succ_apply, sm 27648 1835 41472 2753 t (by decide),
    Function.iterate_succ_apply, sm 41472 2753 62208 4130 t (by decide),
    Function.iterate_succ_apply, sd 62208 4130 31104 2065 t (by decide),
    Function.iterate_succ_apply, sm 31104 2065 46656 3098 t (by decide),
    Function.iterate_succ_apply, sd 46656 3098 23328 1549 t (by decide),
    Function.iterate_succ_apply, sm 23328 1549 34992 2324 t (by decide),
    Function.iterate_succ_apply, sd 34992 2324 17496 1162 t (by decide),
    Function.iterate_succ_apply, sd 17496 1162 8748 581 t (by decide),
    Function.iterate_succ_apply, sm 8748 581 13122 872 t (by decide),
    Function.iterate_succ_apply, sd 13122 872 6561 436 t (by decide), Function.iterate_zero_apply]
  omega

lemma e543 (n : ℕ) (h : n % 8192 = 543) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d543 (n / 8192)
  rw [show 8192 * (n / 8192) + 543 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d575 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 575) ∧ T^[k] (8192 * t + 575) < 8192 * t + 575 ∧ T^[k] (8192 * t + 575) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 575 12288 863 t (by decide),
    Function.iterate_succ_apply, sm 12288 863 18432 1295 t (by decide),
    Function.iterate_succ_apply, sm 18432 1295 27648 1943 t (by decide),
    Function.iterate_succ_apply, sm 27648 1943 41472 2915 t (by decide),
    Function.iterate_succ_apply, sm 41472 2915 62208 4373 t (by decide),
    Function.iterate_succ_apply, sm 62208 4373 93312 6560 t (by decide),
    Function.iterate_succ_apply, sd 93312 6560 46656 3280 t (by decide),
    Function.iterate_succ_apply, sd 46656 3280 23328 1640 t (by decide),
    Function.iterate_succ_apply, sd 23328 1640 11664 820 t (by decide),
    Function.iterate_succ_apply, sd 11664 820 5832 410 t (by decide), Function.iterate_zero_apply]
  omega

lemma e575 (n : ℕ) (h : n % 8192 = 575) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d575 (n / 8192)
  rw [show 8192 * (n / 8192) + 575 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d583 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 583) ∧ T^[k] (8192 * t + 583) < 8192 * t + 583 ∧ T^[k] (8192 * t + 583) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 583 12288 875 t (by decide),
    Function.iterate_succ_apply, sm 12288 875 18432 1313 t (by decide),
    Function.iterate_succ_apply, sm 18432 1313 27648 1970 t (by decide),
    Function.iterate_succ_apply, sd 27648 1970 13824 985 t (by decide),
    Function.iterate_succ_apply, sm 13824 985 20736 1478 t (by decide),
    Function.iterate_succ_apply, sd 20736 1478 10368 739 t (by decide),
    Function.iterate_succ_apply, sm 10368 739 15552 1109 t (by decide),
    Function.iterate_succ_apply, sm 15552 1109 23328 1664 t (by decide),
    Function.iterate_succ_apply, sd 23328 1664 11664 832 t (by decide),
    Function.iterate_succ_apply, sd 11664 832 5832 416 t (by decide), Function.iterate_zero_apply]
  omega

lemma e583 (n : ℕ) (h : n % 8192 = 583) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d583 (n / 8192)
  rw [show 8192 * (n / 8192) + 583 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d615 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 615) ∧ T^[k] (8192 * t + 615) < 8192 * t + 615 ∧ T^[k] (8192 * t + 615) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 615 12288 923 t (by decide),
    Function.iterate_succ_apply, sm 12288 923 18432 1385 t (by decide),
    Function.iterate_succ_apply, sm 18432 1385 27648 2078 t (by decide),
    Function.iterate_succ_apply, sd 27648 2078 13824 1039 t (by decide),
    Function.iterate_succ_apply, sm 13824 1039 20736 1559 t (by decide),
    Function.iterate_succ_apply, sm 20736 1559 31104 2339 t (by decide),
    Function.iterate_succ_apply, sm 31104 2339 46656 3509 t (by decide),
    Function.iterate_succ_apply, sm 46656 3509 69984 5264 t (by decide),
    Function.iterate_succ_apply, sd 69984 5264 34992 2632 t (by decide),
    Function.iterate_succ_apply, sd 34992 2632 17496 1316 t (by decide),
    Function.iterate_succ_apply, sd 17496 1316 8748 658 t (by decide),
    Function.iterate_succ_apply, sd 8748 658 4374 329 t (by decide), Function.iterate_zero_apply]
  omega

lemma e615 (n : ℕ) (h : n % 8192 = 615) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d615 (n / 8192)
  rw [show 8192 * (n / 8192) + 615 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d623 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 623) ∧ T^[k] (8192 * t + 623) < 8192 * t + 623 ∧ T^[k] (8192 * t + 623) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 623 12288 935 t (by decide),
    Function.iterate_succ_apply, sm 12288 935 18432 1403 t (by decide),
    Function.iterate_succ_apply, sm 18432 1403 27648 2105 t (by decide),
    Function.iterate_succ_apply, sm 27648 2105 41472 3158 t (by decide),
    Function.iterate_succ_apply, sd 41472 3158 20736 1579 t (by decide),
    Function.iterate_succ_apply, sm 20736 1579 31104 2369 t (by decide),
    Function.iterate_succ_apply, sm 31104 2369 46656 3554 t (by decide),
    Function.iterate_succ_apply, sd 46656 3554 23328 1777 t (by decide),
    Function.iterate_succ_apply, sm 23328 1777 34992 2666 t (by decide),
    Function.iterate_succ_apply, sd 34992 2666 17496 1333 t (by decide),
    Function.iterate_succ_apply, sm 17496 1333 26244 2000 t (by decide),
    Function.iterate_succ_apply, sd 26244 2000 13122 1000 t (by decide),
    Function.iterate_succ_apply, sd 13122 1000 6561 500 t (by decide), Function.iterate_zero_apply]
  omega

lemma e623 (n : ℕ) (h : n % 8192 = 623) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d623 (n / 8192)
  rw [show 8192 * (n / 8192) + 623 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d679 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 679) ∧ T^[k] (8192 * t + 679) < 8192 * t + 679 ∧ T^[k] (8192 * t + 679) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 679 12288 1019 t (by decide),
    Function.iterate_succ_apply, sm 12288 1019 18432 1529 t (by decide),
    Function.iterate_succ_apply, sm 18432 1529 27648 2294 t (by decide),
    Function.iterate_succ_apply, sd 27648 2294 13824 1147 t (by decide),
    Function.iterate_succ_apply, sm 13824 1147 20736 1721 t (by decide),
    Function.iterate_succ_apply, sm 20736 1721 31104 2582 t (by decide),
    Function.iterate_succ_apply, sd 31104 2582 15552 1291 t (by decide),
    Function.iterate_succ_apply, sm 15552 1291 23328 1937 t (by decide),
    Function.iterate_succ_apply, sm 23328 1937 34992 2906 t (by decide),
    Function.iterate_succ_apply, sd 34992 2906 17496 1453 t (by decide),
    Function.iterate_succ_apply, sm 17496 1453 26244 2180 t (by decide),
    Function.iterate_succ_apply, sd 26244 2180 13122 1090 t (by decide),
    Function.iterate_succ_apply, sd 13122 1090 6561 545 t (by decide), Function.iterate_zero_apply]
  omega

lemma e679 (n : ℕ) (h : n % 8192 = 679) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d679 (n / 8192)
  rw [show 8192 * (n / 8192) + 679 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d719 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 719) ∧ T^[k] (8192 * t + 719) < 8192 * t + 719 ∧ T^[k] (8192 * t + 719) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 719 12288 1079 t (by decide),
    Function.iterate_succ_apply, sm 12288 1079 18432 1619 t (by decide),
    Function.iterate_succ_apply, sm 18432 1619 27648 2429 t (by decide),
    Function.iterate_succ_apply, sm 27648 2429 41472 3644 t (by decide),
    Function.iterate_succ_apply, sd 41472 3644 20736 1822 t (by decide),
    Function.iterate_succ_apply, sd 20736 1822 10368 911 t (by decide),
    Function.iterate_succ_apply, sm 10368 911 15552 1367 t (by decide),
    Function.iterate_succ_apply, sm 15552 1367 23328 2051 t (by decide),
    Function.iterate_succ_apply, sm 23328 2051 34992 3077 t (by decide),
    Function.iterate_succ_apply, sm 34992 3077 52488 4616 t (by decide),
    Function.iterate_succ_apply, sd 52488 4616 26244 2308 t (by decide),
    Function.iterate_succ_apply, sd 26244 2308 13122 1154 t (by decide),
    Function.iterate_succ_apply, sd 13122 1154 6561 577 t (by decide), Function.iterate_zero_apply]
  omega

lemma e719 (n : ℕ) (h : n % 8192 = 719) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d719 (n / 8192)
  rw [show 8192 * (n / 8192) + 719 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d735 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 735) ∧ T^[k] (8192 * t + 735) < 8192 * t + 735 ∧ T^[k] (8192 * t + 735) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 735 12288 1103 t (by decide),
    Function.iterate_succ_apply, sm 12288 1103 18432 1655 t (by decide),
    Function.iterate_succ_apply, sm 18432 1655 27648 2483 t (by decide),
    Function.iterate_succ_apply, sm 27648 2483 41472 3725 t (by decide),
    Function.iterate_succ_apply, sm 41472 3725 62208 5588 t (by decide),
    Function.iterate_succ_apply, sd 62208 5588 31104 2794 t (by decide),
    Function.iterate_succ_apply, sd 31104 2794 15552 1397 t (by decide),
    Function.iterate_succ_apply, sm 15552 1397 23328 2096 t (by decide),
    Function.iterate_succ_apply, sd 23328 2096 11664 1048 t (by decide),
    Function.iterate_succ_apply, sd 11664 1048 5832 524 t (by decide), Function.iterate_zero_apply]
  omega

lemma e735 (n : ℕ) (h : n % 8192 = 735) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d735 (n / 8192)
  rw [show 8192 * (n / 8192) + 735 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d799 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 799) ∧ T^[k] (8192 * t + 799) < 8192 * t + 799 ∧ T^[k] (8192 * t + 799) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 799 12288 1199 t (by decide),
    Function.iterate_succ_apply, sm 12288 1199 18432 1799 t (by decide),
    Function.iterate_succ_apply, sm 18432 1799 27648 2699 t (by decide),
    Function.iterate_succ_apply, sm 27648 2699 41472 4049 t (by decide),
    Function.iterate_succ_apply, sm 41472 4049 62208 6074 t (by decide),
    Function.iterate_succ_apply, sd 62208 6074 31104 3037 t (by decide),
    Function.iterate_succ_apply, sm 31104 3037 46656 4556 t (by decide),
    Function.iterate_succ_apply, sd 46656 4556 23328 2278 t (by decide),
    Function.iterate_succ_apply, sd 23328 2278 11664 1139 t (by decide),
    Function.iterate_succ_apply, sm 11664 1139 17496 1709 t (by decide),
    Function.iterate_succ_apply, sm 17496 1709 26244 2564 t (by decide),
    Function.iterate_succ_apply, sd 26244 2564 13122 1282 t (by decide),
    Function.iterate_succ_apply, sd 13122 1282 6561 641 t (by decide), Function.iterate_zero_apply]
  omega

lemma e799 (n : ℕ) (h : n % 8192 = 799) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d799 (n / 8192)
  rw [show 8192 * (n / 8192) + 799 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d815 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 815) ∧ T^[k] (8192 * t + 815) < 8192 * t + 815 ∧ T^[k] (8192 * t + 815) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 815 12288 1223 t (by decide),
    Function.iterate_succ_apply, sm 12288 1223 18432 1835 t (by decide),
    Function.iterate_succ_apply, sm 18432 1835 27648 2753 t (by decide),
    Function.iterate_succ_apply, sm 27648 2753 41472 4130 t (by decide),
    Function.iterate_succ_apply, sd 41472 4130 20736 2065 t (by decide),
    Function.iterate_succ_apply, sm 20736 2065 31104 3098 t (by decide),
    Function.iterate_succ_apply, sd 31104 3098 15552 1549 t (by decide),
    Function.iterate_succ_apply, sm 15552 1549 23328 2324 t (by decide),
    Function.iterate_succ_apply, sd 23328 2324 11664 1162 t (by decide),
    Function.iterate_succ_apply, sd 11664 1162 5832 581 t (by decide), Function.iterate_zero_apply]
  omega

lemma e815 (n : ℕ) (h : n % 8192 = 815) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d815 (n / 8192)
  rw [show 8192 * (n / 8192) + 815 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d879 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 879) ∧ T^[k] (8192 * t + 879) < 8192 * t + 879 ∧ T^[k] (8192 * t + 879) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 879 12288 1319 t (by decide),
    Function.iterate_succ_apply, sm 12288 1319 18432 1979 t (by decide),
    Function.iterate_succ_apply, sm 18432 1979 27648 2969 t (by decide),
    Function.iterate_succ_apply, sm 27648 2969 41472 4454 t (by decide),
    Function.iterate_succ_apply, sd 41472 4454 20736 2227 t (by decide),
    Function.iterate_succ_apply, sm 20736 2227 31104 3341 t (by decide),
    Function.iterate_succ_apply, sm 31104 3341 46656 5012 t (by decide),
    Function.iterate_succ_apply, sd 46656 5012 23328 2506 t (by decide),
    Function.iterate_succ_apply, sd 23328 2506 11664 1253 t (by decide),
    Function.iterate_succ_apply, sm 11664 1253 17496 1880 t (by decide),
    Function.iterate_succ_apply, sd 17496 1880 8748 940 t (by decide),
    Function.iterate_succ_apply, sd 8748 940 4374 470 t (by decide), Function.iterate_zero_apply]
  omega

lemma e879 (n : ℕ) (h : n % 8192 = 879) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d879 (n / 8192)
  rw [show 8192 * (n / 8192) + 879 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d923 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 923) ∧ T^[k] (8192 * t + 923) < 8192 * t + 923 ∧ T^[k] (8192 * t + 923) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 923 12288 1385 t (by decide),
    Function.iterate_succ_apply, sm 12288 1385 18432 2078 t (by decide),
    Function.iterate_succ_apply, sd 18432 2078 9216 1039 t (by decide),
    Function.iterate_succ_apply, sm 9216 1039 13824 1559 t (by decide),
    Function.iterate_succ_apply, sm 13824 1559 20736 2339 t (by decide),
    Function.iterate_succ_apply, sm 20736 2339 31104 3509 t (by decide),
    Function.iterate_succ_apply, sm 31104 3509 46656 5264 t (by decide),
    Function.iterate_succ_apply, sd 46656 5264 23328 2632 t (by decide),
    Function.iterate_succ_apply, sd 23328 2632 11664 1316 t (by decide),
    Function.iterate_succ_apply, sd 11664 1316 5832 658 t (by decide), Function.iterate_zero_apply]
  omega

lemma e923 (n : ℕ) (h : n % 8192 = 923) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d923 (n / 8192)
  rw [show 8192 * (n / 8192) + 923 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d935 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 935) ∧ T^[k] (8192 * t + 935) < 8192 * t + 935 ∧ T^[k] (8192 * t + 935) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 935 12288 1403 t (by decide),
    Function.iterate_succ_apply, sm 12288 1403 18432 2105 t (by decide),
    Function.iterate_succ_apply, sm 18432 2105 27648 3158 t (by decide),
    Function.iterate_succ_apply, sd 27648 3158 13824 1579 t (by decide),
    Function.iterate_succ_apply, sm 13824 1579 20736 2369 t (by decide),
    Function.iterate_succ_apply, sm 20736 2369 31104 3554 t (by decide),
    Function.iterate_succ_apply, sd 31104 3554 15552 1777 t (by decide),
    Function.iterate_succ_apply, sm 15552 1777 23328 2666 t (by decide),
    Function.iterate_succ_apply, sd 23328 2666 11664 1333 t (by decide),
    Function.iterate_succ_apply, sm 11664 1333 17496 2000 t (by decide),
    Function.iterate_succ_apply, sd 17496 2000 8748 1000 t (by decide),
    Function.iterate_succ_apply, sd 8748 1000 4374 500 t (by decide), Function.iterate_zero_apply]
  omega

lemma e935 (n : ℕ) (h : n % 8192 = 935) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d935 (n / 8192)
  rw [show 8192 * (n / 8192) + 935 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d975 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 975) ∧ T^[k] (8192 * t + 975) < 8192 * t + 975 ∧ T^[k] (8192 * t + 975) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 975 12288 1463 t (by decide),
    Function.iterate_succ_apply, sm 12288 1463 18432 2195 t (by decide),
    Function.iterate_succ_apply, sm 18432 2195 27648 3293 t (by decide),
    Function.iterate_succ_apply, sm 27648 3293 41472 4940 t (by decide),
    Function.iterate_succ_apply, sd 41472 4940 20736 2470 t (by decide),
    Function.iterate_succ_apply, sd 20736 2470 10368 1235 t (by decide),
    Function.iterate_succ_apply, sm 10368 1235 15552 1853 t (by decide),
    Function.iterate_succ_apply, sm 15552 1853 23328 2780 t (by decide),
    Function.iterate_succ_apply, sd 23328 2780 11664 1390 t (by decide),
    Function.iterate_succ_apply, sd 11664 1390 5832 695 t (by decide), Function.iterate_zero_apply]
  omega

lemma e975 (n : ℕ) (h : n % 8192 = 975) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d975 (n / 8192)
  rw [show 8192 * (n / 8192) + 975 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d999 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 999) ∧ T^[k] (8192 * t + 999) < 8192 * t + 999 ∧ T^[k] (8192 * t + 999) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 999 12288 1499 t (by decide),
    Function.iterate_succ_apply, sm 12288 1499 18432 2249 t (by decide),
    Function.iterate_succ_apply, sm 18432 2249 27648 3374 t (by decide),
    Function.iterate_succ_apply, sd 27648 3374 13824 1687 t (by decide),
    Function.iterate_succ_apply, sm 13824 1687 20736 2531 t (by decide),
    Function.iterate_succ_apply, sm 20736 2531 31104 3797 t (by decide),
    Function.iterate_succ_apply, sm 31104 3797 46656 5696 t (by decide),
    Function.iterate_succ_apply, sd 46656 5696 23328 2848 t (by decide),
    Function.iterate_succ_apply, sd 23328 2848 11664 1424 t (by decide),
    Function.iterate_succ_apply, sd 11664 1424 5832 712 t (by decide), Function.iterate_zero_apply]
  omega

lemma e999 (n : ℕ) (h : n % 8192 = 999) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d999 (n / 8192)
  rw [show 8192 * (n / 8192) + 999 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1019 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1019) ∧ T^[k] (8192 * t + 1019) < 8192 * t + 1019 ∧ T^[k] (8192 * t + 1019) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1019 12288 1529 t (by decide),
    Function.iterate_succ_apply, sm 12288 1529 18432 2294 t (by decide),
    Function.iterate_succ_apply, sd 18432 2294 9216 1147 t (by decide),
    Function.iterate_succ_apply, sm 9216 1147 13824 1721 t (by decide),
    Function.iterate_succ_apply, sm 13824 1721 20736 2582 t (by decide),
    Function.iterate_succ_apply, sd 20736 2582 10368 1291 t (by decide),
    Function.iterate_succ_apply, sm 10368 1291 15552 1937 t (by decide),
    Function.iterate_succ_apply, sm 15552 1937 23328 2906 t (by decide),
    Function.iterate_succ_apply, sd 23328 2906 11664 1453 t (by decide),
    Function.iterate_succ_apply, sm 11664 1453 17496 2180 t (by decide),
    Function.iterate_succ_apply, sd 17496 2180 8748 1090 t (by decide),
    Function.iterate_succ_apply, sd 8748 1090 4374 545 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1019 (n : ℕ) (h : n % 8192 = 1019) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1019 (n / 8192)
  rw [show 8192 * (n / 8192) + 1019 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1071 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1071) ∧ T^[k] (8192 * t + 1071) < 8192 * t + 1071 ∧ T^[k] (8192 * t + 1071) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1071 12288 1607 t (by decide),
    Function.iterate_succ_apply, sm 12288 1607 18432 2411 t (by decide),
    Function.iterate_succ_apply, sm 18432 2411 27648 3617 t (by decide),
    Function.iterate_succ_apply, sm 27648 3617 41472 5426 t (by decide),
    Function.iterate_succ_apply, sd 41472 5426 20736 2713 t (by decide),
    Function.iterate_succ_apply, sm 20736 2713 31104 4070 t (by decide),
    Function.iterate_succ_apply, sd 31104 4070 15552 2035 t (by decide),
    Function.iterate_succ_apply, sm 15552 2035 23328 3053 t (by decide),
    Function.iterate_succ_apply, sm 23328 3053 34992 4580 t (by decide),
    Function.iterate_succ_apply, sd 34992 4580 17496 2290 t (by decide),
    Function.iterate_succ_apply, sd 17496 2290 8748 1145 t (by decide),
    Function.iterate_succ_apply, sm 8748 1145 13122 1718 t (by decide),
    Function.iterate_succ_apply, sd 13122 1718 6561 859 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1071 (n : ℕ) (h : n % 8192 = 1071) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1071 (n / 8192)
  rw [show 8192 * (n / 8192) + 1071 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1087 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1087) ∧ T^[k] (8192 * t + 1087) < 8192 * t + 1087 ∧ T^[k] (8192 * t + 1087) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1087 12288 1631 t (by decide),
    Function.iterate_succ_apply, sm 12288 1631 18432 2447 t (by decide),
    Function.iterate_succ_apply, sm 18432 2447 27648 3671 t (by decide),
    Function.iterate_succ_apply, sm 27648 3671 41472 5507 t (by decide),
    Function.iterate_succ_apply, sm 41472 5507 62208 8261 t (by decide),
    Function.iterate_succ_apply, sm 62208 8261 93312 12392 t (by decide),
    Function.iterate_succ_apply, sd 93312 12392 46656 6196 t (by decide),
    Function.iterate_succ_apply, sd 46656 6196 23328 3098 t (by decide),
    Function.iterate_succ_apply, sd 23328 3098 11664 1549 t (by decide),
    Function.iterate_succ_apply, sm 11664 1549 17496 2324 t (by decide),
    Function.iterate_succ_apply, sd 17496 2324 8748 1162 t (by decide),
    Function.iterate_succ_apply, sd 8748 1162 4374 581 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1087 (n : ℕ) (h : n % 8192 = 1087) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1087 (n / 8192)
  rw [show 8192 * (n / 8192) + 1087 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1135 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1135) ∧ T^[k] (8192 * t + 1135) < 8192 * t + 1135 ∧ T^[k] (8192 * t + 1135) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1135 12288 1703 t (by decide),
    Function.iterate_succ_apply, sm 12288 1703 18432 2555 t (by decide),
    Function.iterate_succ_apply, sm 18432 2555 27648 3833 t (by decide),
    Function.iterate_succ_apply, sm 27648 3833 41472 5750 t (by decide),
    Function.iterate_succ_apply, sd 41472 5750 20736 2875 t (by decide),
    Function.iterate_succ_apply, sm 20736 2875 31104 4313 t (by decide),
    Function.iterate_succ_apply, sm 31104 4313 46656 6470 t (by decide),
    Function.iterate_succ_apply, sd 46656 6470 23328 3235 t (by decide),
    Function.iterate_succ_apply, sm 23328 3235 34992 4853 t (by decide),
    Function.iterate_succ_apply, sm 34992 4853 52488 7280 t (by decide),
    Function.iterate_succ_apply, sd 52488 7280 26244 3640 t (by decide),
    Function.iterate_succ_apply, sd 26244 3640 13122 1820 t (by decide),
    Function.iterate_succ_apply, sd 13122 1820 6561 910 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1135 (n : ℕ) (h : n % 8192 = 1135) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1135 (n / 8192)
  rw [show 8192 * (n / 8192) + 1135 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1191 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1191) ∧ T^[k] (8192 * t + 1191) < 8192 * t + 1191 ∧ T^[k] (8192 * t + 1191) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1191 12288 1787 t (by decide),
    Function.iterate_succ_apply, sm 12288 1787 18432 2681 t (by decide),
    Function.iterate_succ_apply, sm 18432 2681 27648 4022 t (by decide),
    Function.iterate_succ_apply, sd 27648 4022 13824 2011 t (by decide),
    Function.iterate_succ_apply, sm 13824 2011 20736 3017 t (by decide),
    Function.iterate_succ_apply, sm 20736 3017 31104 4526 t (by decide),
    Function.iterate_succ_apply, sd 31104 4526 15552 2263 t (by decide),
    Function.iterate_succ_apply, sm 15552 2263 23328 3395 t (by decide),
    Function.iterate_succ_apply, sm 23328 3395 34992 5093 t (by decide),
    Function.iterate_succ_apply, sm 34992 5093 52488 7640 t (by decide),
    Function.iterate_succ_apply, sd 52488 7640 26244 3820 t (by decide),
    Function.iterate_succ_apply, sd 26244 3820 13122 1910 t (by decide),
    Function.iterate_succ_apply, sd 13122 1910 6561 955 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1191 (n : ℕ) (h : n % 8192 = 1191) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1191 (n / 8192)
  rw [show 8192 * (n / 8192) + 1191 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1215 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1215) ∧ T^[k] (8192 * t + 1215) < 8192 * t + 1215 ∧ T^[k] (8192 * t + 1215) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1215 12288 1823 t (by decide),
    Function.iterate_succ_apply, sm 12288 1823 18432 2735 t (by decide),
    Function.iterate_succ_apply, sm 18432 2735 27648 4103 t (by decide),
    Function.iterate_succ_apply, sm 27648 4103 41472 6155 t (by decide),
    Function.iterate_succ_apply, sm 41472 6155 62208 9233 t (by decide),
    Function.iterate_succ_apply, sm 62208 9233 93312 13850 t (by decide),
    Function.iterate_succ_apply, sd 93312 13850 46656 6925 t (by decide),
    Function.iterate_succ_apply, sm 46656 6925 69984 10388 t (by decide),
    Function.iterate_succ_apply, sd 69984 10388 34992 5194 t (by decide),
    Function.iterate_succ_apply, sd 34992 5194 17496 2597 t (by decide),
    Function.iterate_succ_apply, sm 17496 2597 26244 3896 t (by decide),
    Function.iterate_succ_apply, sd 26244 3896 13122 1948 t (by decide),
    Function.iterate_succ_apply, sd 13122 1948 6561 974 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1215 (n : ℕ) (h : n % 8192 = 1215) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1215 (n / 8192)
  rw [show 8192 * (n / 8192) + 1215 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1231 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1231) ∧ T^[k] (8192 * t + 1231) < 8192 * t + 1231 ∧ T^[k] (8192 * t + 1231) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1231 12288 1847 t (by decide),
    Function.iterate_succ_apply, sm 12288 1847 18432 2771 t (by decide),
    Function.iterate_succ_apply, sm 18432 2771 27648 4157 t (by decide),
    Function.iterate_succ_apply, sm 27648 4157 41472 6236 t (by decide),
    Function.iterate_succ_apply, sd 41472 6236 20736 3118 t (by decide),
    Function.iterate_succ_apply, sd 20736 3118 10368 1559 t (by decide),
    Function.iterate_succ_apply, sm 10368 1559 15552 2339 t (by decide),
    Function.iterate_succ_apply, sm 15552 2339 23328 3509 t (by decide),
    Function.iterate_succ_apply, sm 23328 3509 34992 5264 t (by decide),
    Function.iterate_succ_apply, sd 34992 5264 17496 2632 t (by decide),
    Function.iterate_succ_apply, sd 17496 2632 8748 1316 t (by decide),
    Function.iterate_succ_apply, sd 8748 1316 4374 658 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1231 (n : ℕ) (h : n % 8192 = 1231) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1231 (n / 8192)
  rw [show 8192 * (n / 8192) + 1231 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1247 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1247) ∧ T^[k] (8192 * t + 1247) < 8192 * t + 1247 ∧ T^[k] (8192 * t + 1247) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1247 12288 1871 t (by decide),
    Function.iterate_succ_apply, sm 12288 1871 18432 2807 t (by decide),
    Function.iterate_succ_apply, sm 18432 2807 27648 4211 t (by decide),
    Function.iterate_succ_apply, sm 27648 4211 41472 6317 t (by decide),
    Function.iterate_succ_apply, sm 41472 6317 62208 9476 t (by decide),
    Function.iterate_succ_apply, sd 62208 9476 31104 4738 t (by decide),
    Function.iterate_succ_apply, sd 31104 4738 15552 2369 t (by decide),
    Function.iterate_succ_apply, sm 15552 2369 23328 3554 t (by decide),
    Function.iterate_succ_apply, sd 23328 3554 11664 1777 t (by decide),
    Function.iterate_succ_apply, sm 11664 1777 17496 2666 t (by decide),
    Function.iterate_succ_apply, sd 17496 2666 8748 1333 t (by decide),
    Function.iterate_succ_apply, sm 8748 1333 13122 2000 t (by decide),
    Function.iterate_succ_apply, sd 13122 2000 6561 1000 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1247 (n : ℕ) (h : n % 8192 = 1247) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1247 (n / 8192)
  rw [show 8192 * (n / 8192) + 1247 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1311 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1311) ∧ T^[k] (8192 * t + 1311) < 8192 * t + 1311 ∧ T^[k] (8192 * t + 1311) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1311 12288 1967 t (by decide),
    Function.iterate_succ_apply, sm 12288 1967 18432 2951 t (by decide),
    Function.iterate_succ_apply, sm 18432 2951 27648 4427 t (by decide),
    Function.iterate_succ_apply, sm 27648 4427 41472 6641 t (by decide),
    Function.iterate_succ_apply, sm 41472 6641 62208 9962 t (by decide),
    Function.iterate_succ_apply, sd 62208 9962 31104 4981 t (by decide),
    Function.iterate_succ_apply, sm 31104 4981 46656 7472 t (by decide),
    Function.iterate_succ_apply, sd 46656 7472 23328 3736 t (by decide),
    Function.iterate_succ_apply, sd 23328 3736 11664 1868 t (by decide),
    Function.iterate_succ_apply, sd 11664 1868 5832 934 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1311 (n : ℕ) (h : n % 8192 = 1311) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1311 (n / 8192)
  rw [show 8192 * (n / 8192) + 1311 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1327 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1327) ∧ T^[k] (8192 * t + 1327) < 8192 * t + 1327 ∧ T^[k] (8192 * t + 1327) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1327 12288 1991 t (by decide),
    Function.iterate_succ_apply, sm 12288 1991 18432 2987 t (by decide),
    Function.iterate_succ_apply, sm 18432 2987 27648 4481 t (by decide),
    Function.iterate_succ_apply, sm 27648 4481 41472 6722 t (by decide),
    Function.iterate_succ_apply, sd 41472 6722 20736 3361 t (by decide),
    Function.iterate_succ_apply, sm 20736 3361 31104 5042 t (by decide),
    Function.iterate_succ_apply, sd 31104 5042 15552 2521 t (by decide),
    Function.iterate_succ_apply, sm 15552 2521 23328 3782 t (by decide),
    Function.iterate_succ_apply, sd 23328 3782 11664 1891 t (by decide),
    Function.iterate_succ_apply, sm 11664 1891 17496 2837 t (by decide),
    Function.iterate_succ_apply, sm 17496 2837 26244 4256 t (by decide),
    Function.iterate_succ_apply, sd 26244 4256 13122 2128 t (by decide),
    Function.iterate_succ_apply, sd 13122 2128 6561 1064 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1327 (n : ℕ) (h : n % 8192 = 1327) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1327 (n / 8192)
  rw [show 8192 * (n / 8192) + 1327 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1371 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1371) ∧ T^[k] (8192 * t + 1371) < 8192 * t + 1371 ∧ T^[k] (8192 * t + 1371) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1371 12288 2057 t (by decide),
    Function.iterate_succ_apply, sm 12288 2057 18432 3086 t (by decide),
    Function.iterate_succ_apply, sd 18432 3086 9216 1543 t (by decide),
    Function.iterate_succ_apply, sm 9216 1543 13824 2315 t (by decide),
    Function.iterate_succ_apply, sm 13824 2315 20736 3473 t (by decide),
    Function.iterate_succ_apply, sm 20736 3473 31104 5210 t (by decide),
    Function.iterate_succ_apply, sd 31104 5210 15552 2605 t (by decide),
    Function.iterate_succ_apply, sm 15552 2605 23328 3908 t (by decide),
    Function.iterate_succ_apply, sd 23328 3908 11664 1954 t (by decide),
    Function.iterate_succ_apply, sd 11664 1954 5832 977 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1371 (n : ℕ) (h : n % 8192 = 1371) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1371 (n / 8192)
  rw [show 8192 * (n / 8192) + 1371 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1391 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1391) ∧ T^[k] (8192 * t + 1391) < 8192 * t + 1391 ∧ T^[k] (8192 * t + 1391) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1391 12288 2087 t (by decide),
    Function.iterate_succ_apply, sm 12288 2087 18432 3131 t (by decide),
    Function.iterate_succ_apply, sm 18432 3131 27648 4697 t (by decide),
    Function.iterate_succ_apply, sm 27648 4697 41472 7046 t (by decide),
    Function.iterate_succ_apply, sd 41472 7046 20736 3523 t (by decide),
    Function.iterate_succ_apply, sm 20736 3523 31104 5285 t (by decide),
    Function.iterate_succ_apply, sm 31104 5285 46656 7928 t (by decide),
    Function.iterate_succ_apply, sd 46656 7928 23328 3964 t (by decide),
    Function.iterate_succ_apply, sd 23328 3964 11664 1982 t (by decide),
    Function.iterate_succ_apply, sd 11664 1982 5832 991 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1391 (n : ℕ) (h : n % 8192 = 1391) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1391 (n / 8192)
  rw [show 8192 * (n / 8192) + 1391 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1435 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1435) ∧ T^[k] (8192 * t + 1435) < 8192 * t + 1435 ∧ T^[k] (8192 * t + 1435) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1435 12288 2153 t (by decide),
    Function.iterate_succ_apply, sm 12288 2153 18432 3230 t (by decide),
    Function.iterate_succ_apply, sd 18432 3230 9216 1615 t (by decide),
    Function.iterate_succ_apply, sm 9216 1615 13824 2423 t (by decide),
    Function.iterate_succ_apply, sm 13824 2423 20736 3635 t (by decide),
    Function.iterate_succ_apply, sm 20736 3635 31104 5453 t (by decide),
    Function.iterate_succ_apply, sm 31104 5453 46656 8180 t (by decide),
    Function.iterate_succ_apply, sd 46656 8180 23328 4090 t (by decide),
    Function.iterate_succ_apply, sd 23328 4090 11664 2045 t (by decide),
    Function.iterate_succ_apply, sm 11664 2045 17496 3068 t (by decide),
    Function.iterate_succ_apply, sd 17496 3068 8748 1534 t (by decide),
    Function.iterate_succ_apply, sd 8748 1534 4374 767 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1435 (n : ℕ) (h : n % 8192 = 1435) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1435 (n / 8192)
  rw [show 8192 * (n / 8192) + 1435 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1447 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1447) ∧ T^[k] (8192 * t + 1447) < 8192 * t + 1447 ∧ T^[k] (8192 * t + 1447) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1447 12288 2171 t (by decide),
    Function.iterate_succ_apply, sm 12288 2171 18432 3257 t (by decide),
    Function.iterate_succ_apply, sm 18432 3257 27648 4886 t (by decide),
    Function.iterate_succ_apply, sd 27648 4886 13824 2443 t (by decide),
    Function.iterate_succ_apply, sm 13824 2443 20736 3665 t (by decide),
    Function.iterate_succ_apply, sm 20736 3665 31104 5498 t (by decide),
    Function.iterate_succ_apply, sd 31104 5498 15552 2749 t (by decide),
    Function.iterate_succ_apply, sm 15552 2749 23328 4124 t (by decide),
    Function.iterate_succ_apply, sd 23328 4124 11664 2062 t (by decide),
    Function.iterate_succ_apply, sd 11664 2062 5832 1031 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1447 (n : ℕ) (h : n % 8192 = 1447) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1447 (n / 8192)
  rw [show 8192 * (n / 8192) + 1447 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1531 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1531) ∧ T^[k] (8192 * t + 1531) < 8192 * t + 1531 ∧ T^[k] (8192 * t + 1531) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1531 12288 2297 t (by decide),
    Function.iterate_succ_apply, sm 12288 2297 18432 3446 t (by decide),
    Function.iterate_succ_apply, sd 18432 3446 9216 1723 t (by decide),
    Function.iterate_succ_apply, sm 9216 1723 13824 2585 t (by decide),
    Function.iterate_succ_apply, sm 13824 2585 20736 3878 t (by decide),
    Function.iterate_succ_apply, sd 20736 3878 10368 1939 t (by decide),
    Function.iterate_succ_apply, sm 10368 1939 15552 2909 t (by decide),
    Function.iterate_succ_apply, sm 15552 2909 23328 4364 t (by decide),
    Function.iterate_succ_apply, sd 23328 4364 11664 2182 t (by decide),
    Function.iterate_succ_apply, sd 11664 2182 5832 1091 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1531 (n : ℕ) (h : n % 8192 = 1531) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1531 (n / 8192)
  rw [show 8192 * (n / 8192) + 1531 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1563 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1563) ∧ T^[k] (8192 * t + 1563) < 8192 * t + 1563 ∧ T^[k] (8192 * t + 1563) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1563 12288 2345 t (by decide),
    Function.iterate_succ_apply, sm 12288 2345 18432 3518 t (by decide),
    Function.iterate_succ_apply, sd 18432 3518 9216 1759 t (by decide),
    Function.iterate_succ_apply, sm 9216 1759 13824 2639 t (by decide),
    Function.iterate_succ_apply, sm 13824 2639 20736 3959 t (by decide),
    Function.iterate_succ_apply, sm 20736 3959 31104 5939 t (by decide),
    Function.iterate_succ_apply, sm 31104 5939 46656 8909 t (by decide),
    Function.iterate_succ_apply, sm 46656 8909 69984 13364 t (by decide),
    Function.iterate_succ_apply, sd 69984 13364 34992 6682 t (by decide),
    Function.iterate_succ_apply, sd 34992 6682 17496 3341 t (by decide),
    Function.iterate_succ_apply, sm 17496 3341 26244 5012 t (by decide),
    Function.iterate_succ_apply, sd 26244 5012 13122 2506 t (by decide),
    Function.iterate_succ_apply, sd 13122 2506 6561 1253 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1563 (n : ℕ) (h : n % 8192 = 1563) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1563 (n / 8192)
  rw [show 8192 * (n / 8192) + 1563 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1567 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1567) ∧ T^[k] (8192 * t + 1567) < 8192 * t + 1567 ∧ T^[k] (8192 * t + 1567) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1567 12288 2351 t (by decide),
    Function.iterate_succ_apply, sm 12288 2351 18432 3527 t (by decide),
    Function.iterate_succ_apply, sm 18432 3527 27648 5291 t (by decide),
    Function.iterate_succ_apply, sm 27648 5291 41472 7937 t (by decide),
    Function.iterate_succ_apply, sm 41472 7937 62208 11906 t (by decide),
    Function.iterate_succ_apply, sd 62208 11906 31104 5953 t (by decide),
    Function.iterate_succ_apply, sm 31104 5953 46656 8930 t (by decide),
    Function.iterate_succ_apply, sd 46656 8930 23328 4465 t (by decide),
    Function.iterate_succ_apply, sm 23328 4465 34992 6698 t (by decide),
    Function.iterate_succ_apply, sd 34992 6698 17496 3349 t (by decide),
    Function.iterate_succ_apply, sm 17496 3349 26244 5024 t (by decide),
    Function.iterate_succ_apply, sd 26244 5024 13122 2512 t (by decide),
    Function.iterate_succ_apply, sd 13122 2512 6561 1256 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1567 (n : ℕ) (h : n % 8192 = 1567) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1567 (n / 8192)
  rw [show 8192 * (n / 8192) + 1567 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1599 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1599) ∧ T^[k] (8192 * t + 1599) < 8192 * t + 1599 ∧ T^[k] (8192 * t + 1599) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1599 12288 2399 t (by decide),
    Function.iterate_succ_apply, sm 12288 2399 18432 3599 t (by decide),
    Function.iterate_succ_apply, sm 18432 3599 27648 5399 t (by decide),
    Function.iterate_succ_apply, sm 27648 5399 41472 8099 t (by decide),
    Function.iterate_succ_apply, sm 41472 8099 62208 12149 t (by decide),
    Function.iterate_succ_apply, sm 62208 12149 93312 18224 t (by decide),
    Function.iterate_succ_apply, sd 93312 18224 46656 9112 t (by decide),
    Function.iterate_succ_apply, sd 46656 9112 23328 4556 t (by decide),
    Function.iterate_succ_apply, sd 23328 4556 11664 2278 t (by decide),
    Function.iterate_succ_apply, sd 11664 2278 5832 1139 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1599 (n : ℕ) (h : n % 8192 = 1599) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1599 (n / 8192)
  rw [show 8192 * (n / 8192) + 1599 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1607 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1607) ∧ T^[k] (8192 * t + 1607) < 8192 * t + 1607 ∧ T^[k] (8192 * t + 1607) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1607 12288 2411 t (by decide),
    Function.iterate_succ_apply, sm 12288 2411 18432 3617 t (by decide),
    Function.iterate_succ_apply, sm 18432 3617 27648 5426 t (by decide),
    Function.iterate_succ_apply, sd 27648 5426 13824 2713 t (by decide),
    Function.iterate_succ_apply, sm 13824 2713 20736 4070 t (by decide),
    Function.iterate_succ_apply, sd 20736 4070 10368 2035 t (by decide),
    Function.iterate_succ_apply, sm 10368 2035 15552 3053 t (by decide),
    Function.iterate_succ_apply, sm 15552 3053 23328 4580 t (by decide),
    Function.iterate_succ_apply, sd 23328 4580 11664 2290 t (by decide),
    Function.iterate_succ_apply, sd 11664 2290 5832 1145 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1607 (n : ℕ) (h : n % 8192 = 1607) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1607 (n / 8192)
  rw [show 8192 * (n / 8192) + 1607 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1647 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1647) ∧ T^[k] (8192 * t + 1647) < 8192 * t + 1647 ∧ T^[k] (8192 * t + 1647) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1647 12288 2471 t (by decide),
    Function.iterate_succ_apply, sm 12288 2471 18432 3707 t (by decide),
    Function.iterate_succ_apply, sm 18432 3707 27648 5561 t (by decide),
    Function.iterate_succ_apply, sm 27648 5561 41472 8342 t (by decide),
    Function.iterate_succ_apply, sd 41472 8342 20736 4171 t (by decide),
    Function.iterate_succ_apply, sm 20736 4171 31104 6257 t (by decide),
    Function.iterate_succ_apply, sm 31104 6257 46656 9386 t (by decide),
    Function.iterate_succ_apply, sd 46656 9386 23328 4693 t (by decide),
    Function.iterate_succ_apply, sm 23328 4693 34992 7040 t (by decide),
    Function.iterate_succ_apply, sd 34992 7040 17496 3520 t (by decide),
    Function.iterate_succ_apply, sd 17496 3520 8748 1760 t (by decide),
    Function.iterate_succ_apply, sd 8748 1760 4374 880 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1647 (n : ℕ) (h : n % 8192 = 1647) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1647 (n / 8192)
  rw [show 8192 * (n / 8192) + 1647 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1703 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1703) ∧ T^[k] (8192 * t + 1703) < 8192 * t + 1703 ∧ T^[k] (8192 * t + 1703) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1703 12288 2555 t (by decide),
    Function.iterate_succ_apply, sm 12288 2555 18432 3833 t (by decide),
    Function.iterate_succ_apply, sm 18432 3833 27648 5750 t (by decide),
    Function.iterate_succ_apply, sd 27648 5750 13824 2875 t (by decide),
    Function.iterate_succ_apply, sm 13824 2875 20736 4313 t (by decide),
    Function.iterate_succ_apply, sm 20736 4313 31104 6470 t (by decide),
    Function.iterate_succ_apply, sd 31104 6470 15552 3235 t (by decide),
    Function.iterate_succ_apply, sm 15552 3235 23328 4853 t (by decide),
    Function.iterate_succ_apply, sm 23328 4853 34992 7280 t (by decide),
    Function.iterate_succ_apply, sd 34992 7280 17496 3640 t (by decide),
    Function.iterate_succ_apply, sd 17496 3640 8748 1820 t (by decide),
    Function.iterate_succ_apply, sd 8748 1820 4374 910 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1703 (n : ℕ) (h : n % 8192 = 1703) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1703 (n / 8192)
  rw [show 8192 * (n / 8192) + 1703 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1727 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1727) ∧ T^[k] (8192 * t + 1727) < 8192 * t + 1727 ∧ T^[k] (8192 * t + 1727) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1727 12288 2591 t (by decide),
    Function.iterate_succ_apply, sm 12288 2591 18432 3887 t (by decide),
    Function.iterate_succ_apply, sm 18432 3887 27648 5831 t (by decide),
    Function.iterate_succ_apply, sm 27648 5831 41472 8747 t (by decide),
    Function.iterate_succ_apply, sm 41472 8747 62208 13121 t (by decide),
    Function.iterate_succ_apply, sm 62208 13121 93312 19682 t (by decide),
    Function.iterate_succ_apply, sd 93312 19682 46656 9841 t (by decide),
    Function.iterate_succ_apply, sm 46656 9841 69984 14762 t (by decide),
    Function.iterate_succ_apply, sd 69984 14762 34992 7381 t (by decide),
    Function.iterate_succ_apply, sm 34992 7381 52488 11072 t (by decide),
    Function.iterate_succ_apply, sd 52488 11072 26244 5536 t (by decide),
    Function.iterate_succ_apply, sd 26244 5536 13122 2768 t (by decide),
    Function.iterate_succ_apply, sd 13122 2768 6561 1384 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1727 (n : ℕ) (h : n % 8192 = 1727) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1727 (n / 8192)
  rw [show 8192 * (n / 8192) + 1727 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1759 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1759) ∧ T^[k] (8192 * t + 1759) < 8192 * t + 1759 ∧ T^[k] (8192 * t + 1759) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1759 12288 2639 t (by decide),
    Function.iterate_succ_apply, sm 12288 2639 18432 3959 t (by decide),
    Function.iterate_succ_apply, sm 18432 3959 27648 5939 t (by decide),
    Function.iterate_succ_apply, sm 27648 5939 41472 8909 t (by decide),
    Function.iterate_succ_apply, sm 41472 8909 62208 13364 t (by decide),
    Function.iterate_succ_apply, sd 62208 13364 31104 6682 t (by decide),
    Function.iterate_succ_apply, sd 31104 6682 15552 3341 t (by decide),
    Function.iterate_succ_apply, sm 15552 3341 23328 5012 t (by decide),
    Function.iterate_succ_apply, sd 23328 5012 11664 2506 t (by decide),
    Function.iterate_succ_apply, sd 11664 2506 5832 1253 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1759 (n : ℕ) (h : n % 8192 = 1759) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1759 (n / 8192)
  rw [show 8192 * (n / 8192) + 1759 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1787 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1787) ∧ T^[k] (8192 * t + 1787) < 8192 * t + 1787 ∧ T^[k] (8192 * t + 1787) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1787 12288 2681 t (by decide),
    Function.iterate_succ_apply, sm 12288 2681 18432 4022 t (by decide),
    Function.iterate_succ_apply, sd 18432 4022 9216 2011 t (by decide),
    Function.iterate_succ_apply, sm 9216 2011 13824 3017 t (by decide),
    Function.iterate_succ_apply, sm 13824 3017 20736 4526 t (by decide),
    Function.iterate_succ_apply, sd 20736 4526 10368 2263 t (by decide),
    Function.iterate_succ_apply, sm 10368 2263 15552 3395 t (by decide),
    Function.iterate_succ_apply, sm 15552 3395 23328 5093 t (by decide),
    Function.iterate_succ_apply, sm 23328 5093 34992 7640 t (by decide),
    Function.iterate_succ_apply, sd 34992 7640 17496 3820 t (by decide),
    Function.iterate_succ_apply, sd 17496 3820 8748 1910 t (by decide),
    Function.iterate_succ_apply, sd 8748 1910 4374 955 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1787 (n : ℕ) (h : n % 8192 = 1787) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1787 (n / 8192)
  rw [show 8192 * (n / 8192) + 1787 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1823 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1823) ∧ T^[k] (8192 * t + 1823) < 8192 * t + 1823 ∧ T^[k] (8192 * t + 1823) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1823 12288 2735 t (by decide),
    Function.iterate_succ_apply, sm 12288 2735 18432 4103 t (by decide),
    Function.iterate_succ_apply, sm 18432 4103 27648 6155 t (by decide),
    Function.iterate_succ_apply, sm 27648 6155 41472 9233 t (by decide),
    Function.iterate_succ_apply, sm 41472 9233 62208 13850 t (by decide),
    Function.iterate_succ_apply, sd 62208 13850 31104 6925 t (by decide),
    Function.iterate_succ_apply, sm 31104 6925 46656 10388 t (by decide),
    Function.iterate_succ_apply, sd 46656 10388 23328 5194 t (by decide),
    Function.iterate_succ_apply, sd 23328 5194 11664 2597 t (by decide),
    Function.iterate_succ_apply, sm 11664 2597 17496 3896 t (by decide),
    Function.iterate_succ_apply, sd 17496 3896 8748 1948 t (by decide),
    Function.iterate_succ_apply, sd 8748 1948 4374 974 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1823 (n : ℕ) (h : n % 8192 = 1823) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1823 (n / 8192)
  rw [show 8192 * (n / 8192) + 1823 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1839 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1839) ∧ T^[k] (8192 * t + 1839) < 8192 * t + 1839 ∧ T^[k] (8192 * t + 1839) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1839 12288 2759 t (by decide),
    Function.iterate_succ_apply, sm 12288 2759 18432 4139 t (by decide),
    Function.iterate_succ_apply, sm 18432 4139 27648 6209 t (by decide),
    Function.iterate_succ_apply, sm 27648 6209 41472 9314 t (by decide),
    Function.iterate_succ_apply, sd 41472 9314 20736 4657 t (by decide),
    Function.iterate_succ_apply, sm 20736 4657 31104 6986 t (by decide),
    Function.iterate_succ_apply, sd 31104 6986 15552 3493 t (by decide),
    Function.iterate_succ_apply, sm 15552 3493 23328 5240 t (by decide),
    Function.iterate_succ_apply, sd 23328 5240 11664 2620 t (by decide),
    Function.iterate_succ_apply, sd 11664 2620 5832 1310 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1839 (n : ℕ) (h : n % 8192 = 1839) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1839 (n / 8192)
  rw [show 8192 * (n / 8192) + 1839 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1855 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1855) ∧ T^[k] (8192 * t + 1855) < 8192 * t + 1855 ∧ T^[k] (8192 * t + 1855) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1855 12288 2783 t (by decide),
    Function.iterate_succ_apply, sm 12288 2783 18432 4175 t (by decide),
    Function.iterate_succ_apply, sm 18432 4175 27648 6263 t (by decide),
    Function.iterate_succ_apply, sm 27648 6263 41472 9395 t (by decide),
    Function.iterate_succ_apply, sm 41472 9395 62208 14093 t (by decide),
    Function.iterate_succ_apply, sm 62208 14093 93312 21140 t (by decide),
    Function.iterate_succ_apply, sd 93312 21140 46656 10570 t (by decide),
    Function.iterate_succ_apply, sd 46656 10570 23328 5285 t (by decide),
    Function.iterate_succ_apply, sm 23328 5285 34992 7928 t (by decide),
    Function.iterate_succ_apply, sd 34992 7928 17496 3964 t (by decide),
    Function.iterate_succ_apply, sd 17496 3964 8748 1982 t (by decide),
    Function.iterate_succ_apply, sd 8748 1982 4374 991 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1855 (n : ℕ) (h : n % 8192 = 1855) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1855 (n / 8192)
  rw [show 8192 * (n / 8192) + 1855 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1947 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1947) ∧ T^[k] (8192 * t + 1947) < 8192 * t + 1947 ∧ T^[k] (8192 * t + 1947) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1947 12288 2921 t (by decide),
    Function.iterate_succ_apply, sm 12288 2921 18432 4382 t (by decide),
    Function.iterate_succ_apply, sd 18432 4382 9216 2191 t (by decide),
    Function.iterate_succ_apply, sm 9216 2191 13824 3287 t (by decide),
    Function.iterate_succ_apply, sm 13824 3287 20736 4931 t (by decide),
    Function.iterate_succ_apply, sm 20736 4931 31104 7397 t (by decide),
    Function.iterate_succ_apply, sm 31104 7397 46656 11096 t (by decide),
    Function.iterate_succ_apply, sd 46656 11096 23328 5548 t (by decide),
    Function.iterate_succ_apply, sd 23328 5548 11664 2774 t (by decide),
    Function.iterate_succ_apply, sd 11664 2774 5832 1387 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1947 (n : ℕ) (h : n % 8192 = 1947) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1947 (n / 8192)
  rw [show 8192 * (n / 8192) + 1947 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1983 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1983) ∧ T^[k] (8192 * t + 1983) < 8192 * t + 1983 ∧ T^[k] (8192 * t + 1983) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1983 12288 2975 t (by decide),
    Function.iterate_succ_apply, sm 12288 2975 18432 4463 t (by decide),
    Function.iterate_succ_apply, sm 18432 4463 27648 6695 t (by decide),
    Function.iterate_succ_apply, sm 27648 6695 41472 10043 t (by decide),
    Function.iterate_succ_apply, sm 41472 10043 62208 15065 t (by decide),
    Function.iterate_succ_apply, sm 62208 15065 93312 22598 t (by decide),
    Function.iterate_succ_apply, sd 93312 22598 46656 11299 t (by decide),
    Function.iterate_succ_apply, sm 46656 11299 69984 16949 t (by decide),
    Function.iterate_succ_apply, sm 69984 16949 104976 25424 t (by decide),
    Function.iterate_succ_apply, sd 104976 25424 52488 12712 t (by decide),
    Function.iterate_succ_apply, sd 52488 12712 26244 6356 t (by decide),
    Function.iterate_succ_apply, sd 26244 6356 13122 3178 t (by decide),
    Function.iterate_succ_apply, sd 13122 3178 6561 1589 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1983 (n : ℕ) (h : n % 8192 = 1983) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1983 (n / 8192)
  rw [show 8192 * (n / 8192) + 1983 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d1999 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 1999) ∧ T^[k] (8192 * t + 1999) < 8192 * t + 1999 ∧ T^[k] (8192 * t + 1999) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1999 12288 2999 t (by decide),
    Function.iterate_succ_apply, sm 12288 2999 18432 4499 t (by decide),
    Function.iterate_succ_apply, sm 18432 4499 27648 6749 t (by decide),
    Function.iterate_succ_apply, sm 27648 6749 41472 10124 t (by decide),
    Function.iterate_succ_apply, sd 41472 10124 20736 5062 t (by decide),
    Function.iterate_succ_apply, sd 20736 5062 10368 2531 t (by decide),
    Function.iterate_succ_apply, sm 10368 2531 15552 3797 t (by decide),
    Function.iterate_succ_apply, sm 15552 3797 23328 5696 t (by decide),
    Function.iterate_succ_apply, sd 23328 5696 11664 2848 t (by decide),
    Function.iterate_succ_apply, sd 11664 2848 5832 1424 t (by decide), Function.iterate_zero_apply]
  omega

lemma e1999 (n : ℕ) (h : n % 8192 = 1999) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d1999 (n / 8192)
  rw [show 8192 * (n / 8192) + 1999 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2015 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2015) ∧ T^[k] (8192 * t + 2015) < 8192 * t + 2015 ∧ T^[k] (8192 * t + 2015) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2015 12288 3023 t (by decide),
    Function.iterate_succ_apply, sm 12288 3023 18432 4535 t (by decide),
    Function.iterate_succ_apply, sm 18432 4535 27648 6803 t (by decide),
    Function.iterate_succ_apply, sm 27648 6803 41472 10205 t (by decide),
    Function.iterate_succ_apply, sm 41472 10205 62208 15308 t (by decide),
    Function.iterate_succ_apply, sd 62208 15308 31104 7654 t (by decide),
    Function.iterate_succ_apply, sd 31104 7654 15552 3827 t (by decide),
    Function.iterate_succ_apply, sm 15552 3827 23328 5741 t (by decide),
    Function.iterate_succ_apply, sm 23328 5741 34992 8612 t (by decide),
    Function.iterate_succ_apply, sd 34992 8612 17496 4306 t (by decide),
    Function.iterate_succ_apply, sd 17496 4306 8748 2153 t (by decide),
    Function.iterate_succ_apply, sm 8748 2153 13122 3230 t (by decide),
    Function.iterate_succ_apply, sd 13122 3230 6561 1615 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2015 (n : ℕ) (h : n % 8192 = 2015) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2015 (n / 8192)
  rw [show 8192 * (n / 8192) + 2015 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2023 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2023) ∧ T^[k] (8192 * t + 2023) < 8192 * t + 2023 ∧ T^[k] (8192 * t + 2023) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2023 12288 3035 t (by decide),
    Function.iterate_succ_apply, sm 12288 3035 18432 4553 t (by decide),
    Function.iterate_succ_apply, sm 18432 4553 27648 6830 t (by decide),
    Function.iterate_succ_apply, sd 27648 6830 13824 3415 t (by decide),
    Function.iterate_succ_apply, sm 13824 3415 20736 5123 t (by decide),
    Function.iterate_succ_apply, sm 20736 5123 31104 7685 t (by decide),
    Function.iterate_succ_apply, sm 31104 7685 46656 11528 t (by decide),
    Function.iterate_succ_apply, sd 46656 11528 23328 5764 t (by decide),
    Function.iterate_succ_apply, sd 23328 5764 11664 2882 t (by decide),
    Function.iterate_succ_apply, sd 11664 2882 5832 1441 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2023 (n : ℕ) (h : n % 8192 = 2023) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2023 (n / 8192)
  rw [show 8192 * (n / 8192) + 2023 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2031 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2031) ∧ T^[k] (8192 * t + 2031) < 8192 * t + 2031 ∧ T^[k] (8192 * t + 2031) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2031 12288 3047 t (by decide),
    Function.iterate_succ_apply, sm 12288 3047 18432 4571 t (by decide),
    Function.iterate_succ_apply, sm 18432 4571 27648 6857 t (by decide),
    Function.iterate_succ_apply, sm 27648 6857 41472 10286 t (by decide),
    Function.iterate_succ_apply, sd 41472 10286 20736 5143 t (by decide),
    Function.iterate_succ_apply, sm 20736 5143 31104 7715 t (by decide),
    Function.iterate_succ_apply, sm 31104 7715 46656 11573 t (by decide),
    Function.iterate_succ_apply, sm 46656 11573 69984 17360 t (by decide),
    Function.iterate_succ_apply, sd 69984 17360 34992 8680 t (by decide),
    Function.iterate_succ_apply, sd 34992 8680 17496 4340 t (by decide),
    Function.iterate_succ_apply, sd 17496 4340 8748 2170 t (by decide),
    Function.iterate_succ_apply, sd 8748 2170 4374 1085 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2031 (n : ℕ) (h : n % 8192 = 2031) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2031 (n / 8192)
  rw [show 8192 * (n / 8192) + 2031 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2075 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2075) ∧ T^[k] (8192 * t + 2075) < 8192 * t + 2075 ∧ T^[k] (8192 * t + 2075) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2075 12288 3113 t (by decide),
    Function.iterate_succ_apply, sm 12288 3113 18432 4670 t (by decide),
    Function.iterate_succ_apply, sd 18432 4670 9216 2335 t (by decide),
    Function.iterate_succ_apply, sm 9216 2335 13824 3503 t (by decide),
    Function.iterate_succ_apply, sm 13824 3503 20736 5255 t (by decide),
    Function.iterate_succ_apply, sm 20736 5255 31104 7883 t (by decide),
    Function.iterate_succ_apply, sm 31104 7883 46656 11825 t (by decide),
    Function.iterate_succ_apply, sm 46656 11825 69984 17738 t (by decide),
    Function.iterate_succ_apply, sd 69984 17738 34992 8869 t (by decide),
    Function.iterate_succ_apply, sm 34992 8869 52488 13304 t (by decide),
    Function.iterate_succ_apply, sd 52488 13304 26244 6652 t (by decide),
    Function.iterate_succ_apply, sd 26244 6652 13122 3326 t (by decide),
    Function.iterate_succ_apply, sd 13122 3326 6561 1663 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2075 (n : ℕ) (h : n % 8192 = 2075) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2075 (n / 8192)
  rw [show 8192 * (n / 8192) + 2075 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2079 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2079) ∧ T^[k] (8192 * t + 2079) < 8192 * t + 2079 ∧ T^[k] (8192 * t + 2079) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2079 12288 3119 t (by decide),
    Function.iterate_succ_apply, sm 12288 3119 18432 4679 t (by decide),
    Function.iterate_succ_apply, sm 18432 4679 27648 7019 t (by decide),
    Function.iterate_succ_apply, sm 27648 7019 41472 10529 t (by decide),
    Function.iterate_succ_apply, sm 41472 10529 62208 15794 t (by decide),
    Function.iterate_succ_apply, sd 62208 15794 31104 7897 t (by decide),
    Function.iterate_succ_apply, sm 31104 7897 46656 11846 t (by decide),
    Function.iterate_succ_apply, sd 46656 11846 23328 5923 t (by decide),
    Function.iterate_succ_apply, sm 23328 5923 34992 8885 t (by decide),
    Function.iterate_succ_apply, sm 34992 8885 52488 13328 t (by decide),
    Function.iterate_succ_apply, sd 52488 13328 26244 6664 t (by decide),
    Function.iterate_succ_apply, sd 26244 6664 13122 3332 t (by decide),
    Function.iterate_succ_apply, sd 13122 3332 6561 1666 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2079 (n : ℕ) (h : n % 8192 = 2079) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2079 (n / 8192)
  rw [show 8192 * (n / 8192) + 2079 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2095 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2095) ∧ T^[k] (8192 * t + 2095) < 8192 * t + 2095 ∧ T^[k] (8192 * t + 2095) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2095 12288 3143 t (by decide),
    Function.iterate_succ_apply, sm 12288 3143 18432 4715 t (by decide),
    Function.iterate_succ_apply, sm 18432 4715 27648 7073 t (by decide),
    Function.iterate_succ_apply, sm 27648 7073 41472 10610 t (by decide),
    Function.iterate_succ_apply, sd 41472 10610 20736 5305 t (by decide),
    Function.iterate_succ_apply, sm 20736 5305 31104 7958 t (by decide),
    Function.iterate_succ_apply, sd 31104 7958 15552 3979 t (by decide),
    Function.iterate_succ_apply, sm 15552 3979 23328 5969 t (by decide),
    Function.iterate_succ_apply, sm 23328 5969 34992 8954 t (by decide),
    Function.iterate_succ_apply, sd 34992 8954 17496 4477 t (by decide),
    Function.iterate_succ_apply, sm 17496 4477 26244 6716 t (by decide),
    Function.iterate_succ_apply, sd 26244 6716 13122 3358 t (by decide),
    Function.iterate_succ_apply, sd 13122 3358 6561 1679 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2095 (n : ℕ) (h : n % 8192 = 2095) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2095 (n / 8192)
  rw [show 8192 * (n / 8192) + 2095 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2203 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2203) ∧ T^[k] (8192 * t + 2203) < 8192 * t + 2203 ∧ T^[k] (8192 * t + 2203) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2203 12288 3305 t (by decide),
    Function.iterate_succ_apply, sm 12288 3305 18432 4958 t (by decide),
    Function.iterate_succ_apply, sd 18432 4958 9216 2479 t (by decide),
    Function.iterate_succ_apply, sm 9216 2479 13824 3719 t (by decide),
    Function.iterate_succ_apply, sm 13824 3719 20736 5579 t (by decide),
    Function.iterate_succ_apply, sm 20736 5579 31104 8369 t (by decide),
    Function.iterate_succ_apply, sm 31104 8369 46656 12554 t (by decide),
    Function.iterate_succ_apply, sd 46656 12554 23328 6277 t (by decide),
    Function.iterate_succ_apply, sm 23328 6277 34992 9416 t (by decide),
    Function.iterate_succ_apply, sd 34992 9416 17496 4708 t (by decide),
    Function.iterate_succ_apply, sd 17496 4708 8748 2354 t (by decide),
    Function.iterate_succ_apply, sd 8748 2354 4374 1177 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2203 (n : ℕ) (h : n % 8192 = 2203) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2203 (n / 8192)
  rw [show 8192 * (n / 8192) + 2203 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2239 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2239) ∧ T^[k] (8192 * t + 2239) < 8192 * t + 2239 ∧ T^[k] (8192 * t + 2239) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2239 12288 3359 t (by decide),
    Function.iterate_succ_apply, sm 12288 3359 18432 5039 t (by decide),
    Function.iterate_succ_apply, sm 18432 5039 27648 7559 t (by decide),
    Function.iterate_succ_apply, sm 27648 7559 41472 11339 t (by decide),
    Function.iterate_succ_apply, sm 41472 11339 62208 17009 t (by decide),
    Function.iterate_succ_apply, sm 62208 17009 93312 25514 t (by decide),
    Function.iterate_succ_apply, sd 93312 25514 46656 12757 t (by decide),
    Function.iterate_succ_apply, sm 46656 12757 69984 19136 t (by decide),
    Function.iterate_succ_apply, sd 69984 19136 34992 9568 t (by decide),
    Function.iterate_succ_apply, sd 34992 9568 17496 4784 t (by decide),
    Function.iterate_succ_apply, sd 17496 4784 8748 2392 t (by decide),
    Function.iterate_succ_apply, sd 8748 2392 4374 1196 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2239 (n : ℕ) (h : n % 8192 = 2239) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2239 (n / 8192)
  rw [show 8192 * (n / 8192) + 2239 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2271 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2271) ∧ T^[k] (8192 * t + 2271) < 8192 * t + 2271 ∧ T^[k] (8192 * t + 2271) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2271 12288 3407 t (by decide),
    Function.iterate_succ_apply, sm 12288 3407 18432 5111 t (by decide),
    Function.iterate_succ_apply, sm 18432 5111 27648 7667 t (by decide),
    Function.iterate_succ_apply, sm 27648 7667 41472 11501 t (by decide),
    Function.iterate_succ_apply, sm 41472 11501 62208 17252 t (by decide),
    Function.iterate_succ_apply, sd 62208 17252 31104 8626 t (by decide),
    Function.iterate_succ_apply, sd 31104 8626 15552 4313 t (by decide),
    Function.iterate_succ_apply, sm 15552 4313 23328 6470 t (by decide),
    Function.iterate_succ_apply, sd 23328 6470 11664 3235 t (by decide),
    Function.iterate_succ_apply, sm 11664 3235 17496 4853 t (by decide),
    Function.iterate_succ_apply, sm 17496 4853 26244 7280 t (by decide),
    Function.iterate_succ_apply, sd 26244 7280 13122 3640 t (by decide),
    Function.iterate_succ_apply, sd 13122 3640 6561 1820 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2271 (n : ℕ) (h : n % 8192 = 2271) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2271 (n / 8192)
  rw [show 8192 * (n / 8192) + 2271 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2331 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2331) ∧ T^[k] (8192 * t + 2331) < 8192 * t + 2331 ∧ T^[k] (8192 * t + 2331) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2331 12288 3497 t (by decide),
    Function.iterate_succ_apply, sm 12288 3497 18432 5246 t (by decide),
    Function.iterate_succ_apply, sd 18432 5246 9216 2623 t (by decide),
    Function.iterate_succ_apply, sm 9216 2623 13824 3935 t (by decide),
    Function.iterate_succ_apply, sm 13824 3935 20736 5903 t (by decide),
    Function.iterate_succ_apply, sm 20736 5903 31104 8855 t (by decide),
    Function.iterate_succ_apply, sm 31104 8855 46656 13283 t (by decide),
    Function.iterate_succ_apply, sm 46656 13283 69984 19925 t (by decide),
    Function.iterate_succ_apply, sm 69984 19925 104976 29888 t (by decide),
    Function.iterate_succ_apply, sd 104976 29888 52488 14944 t (by decide),
    Function.iterate_succ_apply, sd 52488 14944 26244 7472 t (by decide),
    Function.iterate_succ_apply, sd 26244 7472 13122 3736 t (by decide),
    Function.iterate_succ_apply, sd 13122 3736 6561 1868 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2331 (n : ℕ) (h : n % 8192 = 2331) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2331 (n / 8192)
  rw [show 8192 * (n / 8192) + 2331 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2335 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2335) ∧ T^[k] (8192 * t + 2335) < 8192 * t + 2335 ∧ T^[k] (8192 * t + 2335) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2335 12288 3503 t (by decide),
    Function.iterate_succ_apply, sm 12288 3503 18432 5255 t (by decide),
    Function.iterate_succ_apply, sm 18432 5255 27648 7883 t (by decide),
    Function.iterate_succ_apply, sm 27648 7883 41472 11825 t (by decide),
    Function.iterate_succ_apply, sm 41472 11825 62208 17738 t (by decide),
    Function.iterate_succ_apply, sd 62208 17738 31104 8869 t (by decide),
    Function.iterate_succ_apply, sm 31104 8869 46656 13304 t (by decide),
    Function.iterate_succ_apply, sd 46656 13304 23328 6652 t (by decide),
    Function.iterate_succ_apply, sd 23328 6652 11664 3326 t (by decide),
    Function.iterate_succ_apply, sd 11664 3326 5832 1663 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2335 (n : ℕ) (h : n % 8192 = 2335) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2335 (n / 8192)
  rw [show 8192 * (n / 8192) + 2335 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2351 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2351) ∧ T^[k] (8192 * t + 2351) < 8192 * t + 2351 ∧ T^[k] (8192 * t + 2351) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2351 12288 3527 t (by decide),
    Function.iterate_succ_apply, sm 12288 3527 18432 5291 t (by decide),
    Function.iterate_succ_apply, sm 18432 5291 27648 7937 t (by decide),
    Function.iterate_succ_apply, sm 27648 7937 41472 11906 t (by decide),
    Function.iterate_succ_apply, sd 41472 11906 20736 5953 t (by decide),
    Function.iterate_succ_apply, sm 20736 5953 31104 8930 t (by decide),
    Function.iterate_succ_apply, sd 31104 8930 15552 4465 t (by decide),
    Function.iterate_succ_apply, sm 15552 4465 23328 6698 t (by decide),
    Function.iterate_succ_apply, sd 23328 6698 11664 3349 t (by decide),
    Function.iterate_succ_apply, sm 11664 3349 17496 5024 t (by decide),
    Function.iterate_succ_apply, sd 17496 5024 8748 2512 t (by decide),
    Function.iterate_succ_apply, sd 8748 2512 4374 1256 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2351 (n : ℕ) (h : n % 8192 = 2351) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2351 (n / 8192)
  rw [show 8192 * (n / 8192) + 2351 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2395 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2395) ∧ T^[k] (8192 * t + 2395) < 8192 * t + 2395 ∧ T^[k] (8192 * t + 2395) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2395 12288 3593 t (by decide),
    Function.iterate_succ_apply, sm 12288 3593 18432 5390 t (by decide),
    Function.iterate_succ_apply, sd 18432 5390 9216 2695 t (by decide),
    Function.iterate_succ_apply, sm 9216 2695 13824 4043 t (by decide),
    Function.iterate_succ_apply, sm 13824 4043 20736 6065 t (by decide),
    Function.iterate_succ_apply, sm 20736 6065 31104 9098 t (by decide),
    Function.iterate_succ_apply, sd 31104 9098 15552 4549 t (by decide),
    Function.iterate_succ_apply, sm 15552 4549 23328 6824 t (by decide),
    Function.iterate_succ_apply, sd 23328 6824 11664 3412 t (by decide),
    Function.iterate_succ_apply, sd 11664 3412 5832 1706 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2395 (n : ℕ) (h : n % 8192 = 2395) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2395 (n / 8192)
  rw [show 8192 * (n / 8192) + 2395 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2415 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2415) ∧ T^[k] (8192 * t + 2415) < 8192 * t + 2415 ∧ T^[k] (8192 * t + 2415) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2415 12288 3623 t (by decide),
    Function.iterate_succ_apply, sm 12288 3623 18432 5435 t (by decide),
    Function.iterate_succ_apply, sm 18432 5435 27648 8153 t (by decide),
    Function.iterate_succ_apply, sm 27648 8153 41472 12230 t (by decide),
    Function.iterate_succ_apply, sd 41472 12230 20736 6115 t (by decide),
    Function.iterate_succ_apply, sm 20736 6115 31104 9173 t (by decide),
    Function.iterate_succ_apply, sm 31104 9173 46656 13760 t (by decide),
    Function.iterate_succ_apply, sd 46656 13760 23328 6880 t (by decide),
    Function.iterate_succ_apply, sd 23328 6880 11664 3440 t (by decide),
    Function.iterate_succ_apply, sd 11664 3440 5832 1720 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2415 (n : ℕ) (h : n % 8192 = 2415) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2415 (n / 8192)
  rw [show 8192 * (n / 8192) + 2415 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2431 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2431) ∧ T^[k] (8192 * t + 2431) < 8192 * t + 2431 ∧ T^[k] (8192 * t + 2431) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2431 12288 3647 t (by decide),
    Function.iterate_succ_apply, sm 12288 3647 18432 5471 t (by decide),
    Function.iterate_succ_apply, sm 18432 5471 27648 8207 t (by decide),
    Function.iterate_succ_apply, sm 27648 8207 41472 12311 t (by decide),
    Function.iterate_succ_apply, sm 41472 12311 62208 18467 t (by decide),
    Function.iterate_succ_apply, sm 62208 18467 93312 27701 t (by decide),
    Function.iterate_succ_apply, sm 93312 27701 139968 41552 t (by decide),
    Function.iterate_succ_apply, sd 139968 41552 69984 20776 t (by decide),
    Function.iterate_succ_apply, sd 69984 20776 34992 10388 t (by decide),
    Function.iterate_succ_apply, sd 34992 10388 17496 5194 t (by decide),
    Function.iterate_succ_apply, sd 17496 5194 8748 2597 t (by decide),
    Function.iterate_succ_apply, sm 8748 2597 13122 3896 t (by decide),
    Function.iterate_succ_apply, sd 13122 3896 6561 1948 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2431 (n : ℕ) (h : n % 8192 = 2431) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2431 (n / 8192)
  rw [show 8192 * (n / 8192) + 2431 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2471 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2471) ∧ T^[k] (8192 * t + 2471) < 8192 * t + 2471 ∧ T^[k] (8192 * t + 2471) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2471 12288 3707 t (by decide),
    Function.iterate_succ_apply, sm 12288 3707 18432 5561 t (by decide),
    Function.iterate_succ_apply, sm 18432 5561 27648 8342 t (by decide),
    Function.iterate_succ_apply, sd 27648 8342 13824 4171 t (by decide),
    Function.iterate_succ_apply, sm 13824 4171 20736 6257 t (by decide),
    Function.iterate_succ_apply, sm 20736 6257 31104 9386 t (by decide),
    Function.iterate_succ_apply, sd 31104 9386 15552 4693 t (by decide),
    Function.iterate_succ_apply, sm 15552 4693 23328 7040 t (by decide),
    Function.iterate_succ_apply, sd 23328 7040 11664 3520 t (by decide),
    Function.iterate_succ_apply, sd 11664 3520 5832 1760 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2471 (n : ℕ) (h : n % 8192 = 2471) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2471 (n / 8192)
  rw [show 8192 * (n / 8192) + 2471 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2555 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2555) ∧ T^[k] (8192 * t + 2555) < 8192 * t + 2555 ∧ T^[k] (8192 * t + 2555) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2555 12288 3833 t (by decide),
    Function.iterate_succ_apply, sm 12288 3833 18432 5750 t (by decide),
    Function.iterate_succ_apply, sd 18432 5750 9216 2875 t (by decide),
    Function.iterate_succ_apply, sm 9216 2875 13824 4313 t (by decide),
    Function.iterate_succ_apply, sm 13824 4313 20736 6470 t (by decide),
    Function.iterate_succ_apply, sd 20736 6470 10368 3235 t (by decide),
    Function.iterate_succ_apply, sm 10368 3235 15552 4853 t (by decide),
    Function.iterate_succ_apply, sm 15552 4853 23328 7280 t (by decide),
    Function.iterate_succ_apply, sd 23328 7280 11664 3640 t (by decide),
    Function.iterate_succ_apply, sd 11664 3640 5832 1820 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2555 (n : ℕ) (h : n % 8192 = 2555) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2555 (n / 8192)
  rw [show 8192 * (n / 8192) + 2555 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2587 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2587) ∧ T^[k] (8192 * t + 2587) < 8192 * t + 2587 ∧ T^[k] (8192 * t + 2587) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2587 12288 3881 t (by decide),
    Function.iterate_succ_apply, sm 12288 3881 18432 5822 t (by decide),
    Function.iterate_succ_apply, sd 18432 5822 9216 2911 t (by decide),
    Function.iterate_succ_apply, sm 9216 2911 13824 4367 t (by decide),
    Function.iterate_succ_apply, sm 13824 4367 20736 6551 t (by decide),
    Function.iterate_succ_apply, sm 20736 6551 31104 9827 t (by decide),
    Function.iterate_succ_apply, sm 31104 9827 46656 14741 t (by decide),
    Function.iterate_succ_apply, sm 46656 14741 69984 22112 t (by decide),
    Function.iterate_succ_apply, sd 69984 22112 34992 11056 t (by decide),
    Function.iterate_succ_apply, sd 34992 11056 17496 5528 t (by decide),
    Function.iterate_succ_apply, sd 17496 5528 8748 2764 t (by decide),
    Function.iterate_succ_apply, sd 8748 2764 4374 1382 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2587 (n : ℕ) (h : n % 8192 = 2587) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2587 (n / 8192)
  rw [show 8192 * (n / 8192) + 2587 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2591 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2591) ∧ T^[k] (8192 * t + 2591) < 8192 * t + 2591 ∧ T^[k] (8192 * t + 2591) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2591 12288 3887 t (by decide),
    Function.iterate_succ_apply, sm 12288 3887 18432 5831 t (by decide),
    Function.iterate_succ_apply, sm 18432 5831 27648 8747 t (by decide),
    Function.iterate_succ_apply, sm 27648 8747 41472 13121 t (by decide),
    Function.iterate_succ_apply, sm 41472 13121 62208 19682 t (by decide),
    Function.iterate_succ_apply, sd 62208 19682 31104 9841 t (by decide),
    Function.iterate_succ_apply, sm 31104 9841 46656 14762 t (by decide),
    Function.iterate_succ_apply, sd 46656 14762 23328 7381 t (by decide),
    Function.iterate_succ_apply, sm 23328 7381 34992 11072 t (by decide),
    Function.iterate_succ_apply, sd 34992 11072 17496 5536 t (by decide),
    Function.iterate_succ_apply, sd 17496 5536 8748 2768 t (by decide),
    Function.iterate_succ_apply, sd 8748 2768 4374 1384 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2591 (n : ℕ) (h : n % 8192 = 2591) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2591 (n / 8192)
  rw [show 8192 * (n / 8192) + 2591 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2607 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2607) ∧ T^[k] (8192 * t + 2607) < 8192 * t + 2607 ∧ T^[k] (8192 * t + 2607) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2607 12288 3911 t (by decide),
    Function.iterate_succ_apply, sm 12288 3911 18432 5867 t (by decide),
    Function.iterate_succ_apply, sm 18432 5867 27648 8801 t (by decide),
    Function.iterate_succ_apply, sm 27648 8801 41472 13202 t (by decide),
    Function.iterate_succ_apply, sd 41472 13202 20736 6601 t (by decide),
    Function.iterate_succ_apply, sm 20736 6601 31104 9902 t (by decide),
    Function.iterate_succ_apply, sd 31104 9902 15552 4951 t (by decide),
    Function.iterate_succ_apply, sm 15552 4951 23328 7427 t (by decide),
    Function.iterate_succ_apply, sm 23328 7427 34992 11141 t (by decide),
    Function.iterate_succ_apply, sm 34992 11141 52488 16712 t (by decide),
    Function.iterate_succ_apply, sd 52488 16712 26244 8356 t (by decide),
    Function.iterate_succ_apply, sd 26244 8356 13122 4178 t (by decide),
    Function.iterate_succ_apply, sd 13122 4178 6561 2089 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2607 (n : ℕ) (h : n % 8192 = 2607) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2607 (n / 8192)
  rw [show 8192 * (n / 8192) + 2607 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2623 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2623) ∧ T^[k] (8192 * t + 2623) < 8192 * t + 2623 ∧ T^[k] (8192 * t + 2623) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2623 12288 3935 t (by decide),
    Function.iterate_succ_apply, sm 12288 3935 18432 5903 t (by decide),
    Function.iterate_succ_apply, sm 18432 5903 27648 8855 t (by decide),
    Function.iterate_succ_apply, sm 27648 8855 41472 13283 t (by decide),
    Function.iterate_succ_apply, sm 41472 13283 62208 19925 t (by decide),
    Function.iterate_succ_apply, sm 62208 19925 93312 29888 t (by decide),
    Function.iterate_succ_apply, sd 93312 29888 46656 14944 t (by decide),
    Function.iterate_succ_apply, sd 46656 14944 23328 7472 t (by decide),
    Function.iterate_succ_apply, sd 23328 7472 11664 3736 t (by decide),
    Function.iterate_succ_apply, sd 11664 3736 5832 1868 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2623 (n : ℕ) (h : n % 8192 = 2623) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2623 (n / 8192)
  rw [show 8192 * (n / 8192) + 2623 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2631 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2631) ∧ T^[k] (8192 * t + 2631) < 8192 * t + 2631 ∧ T^[k] (8192 * t + 2631) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2631 12288 3947 t (by decide),
    Function.iterate_succ_apply, sm 12288 3947 18432 5921 t (by decide),
    Function.iterate_succ_apply, sm 18432 5921 27648 8882 t (by decide),
    Function.iterate_succ_apply, sd 27648 8882 13824 4441 t (by decide),
    Function.iterate_succ_apply, sm 13824 4441 20736 6662 t (by decide),
    Function.iterate_succ_apply, sd 20736 6662 10368 3331 t (by decide),
    Function.iterate_succ_apply, sm 10368 3331 15552 4997 t (by decide),
    Function.iterate_succ_apply, sm 15552 4997 23328 7496 t (by decide),
    Function.iterate_succ_apply, sd 23328 7496 11664 3748 t (by decide),
    Function.iterate_succ_apply, sd 11664 3748 5832 1874 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2631 (n : ℕ) (h : n % 8192 = 2631) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2631 (n / 8192)
  rw [show 8192 * (n / 8192) + 2631 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2663 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2663) ∧ T^[k] (8192 * t + 2663) < 8192 * t + 2663 ∧ T^[k] (8192 * t + 2663) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2663 12288 3995 t (by decide),
    Function.iterate_succ_apply, sm 12288 3995 18432 5993 t (by decide),
    Function.iterate_succ_apply, sm 18432 5993 27648 8990 t (by decide),
    Function.iterate_succ_apply, sd 27648 8990 13824 4495 t (by decide),
    Function.iterate_succ_apply, sm 13824 4495 20736 6743 t (by decide),
    Function.iterate_succ_apply, sm 20736 6743 31104 10115 t (by decide),
    Function.iterate_succ_apply, sm 31104 10115 46656 15173 t (by decide),
    Function.iterate_succ_apply, sm 46656 15173 69984 22760 t (by decide),
    Function.iterate_succ_apply, sd 69984 22760 34992 11380 t (by decide),
    Function.iterate_succ_apply, sd 34992 11380 17496 5690 t (by decide),
    Function.iterate_succ_apply, sd 17496 5690 8748 2845 t (by decide),
    Function.iterate_succ_apply, sm 8748 2845 13122 4268 t (by decide),
    Function.iterate_succ_apply, sd 13122 4268 6561 2134 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2663 (n : ℕ) (h : n % 8192 = 2663) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2663 (n / 8192)
  rw [show 8192 * (n / 8192) + 2663 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2783 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2783) ∧ T^[k] (8192 * t + 2783) < 8192 * t + 2783 ∧ T^[k] (8192 * t + 2783) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2783 12288 4175 t (by decide),
    Function.iterate_succ_apply, sm 12288 4175 18432 6263 t (by decide),
    Function.iterate_succ_apply, sm 18432 6263 27648 9395 t (by decide),
    Function.iterate_succ_apply, sm 27648 9395 41472 14093 t (by decide),
    Function.iterate_succ_apply, sm 41472 14093 62208 21140 t (by decide),
    Function.iterate_succ_apply, sd 62208 21140 31104 10570 t (by decide),
    Function.iterate_succ_apply, sd 31104 10570 15552 5285 t (by decide),
    Function.iterate_succ_apply, sm 15552 5285 23328 7928 t (by decide),
    Function.iterate_succ_apply, sd 23328 7928 11664 3964 t (by decide),
    Function.iterate_succ_apply, sd 11664 3964 5832 1982 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2783 (n : ℕ) (h : n % 8192 = 2783) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2783 (n / 8192)
  rw [show 8192 * (n / 8192) + 2783 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2863 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2863) ∧ T^[k] (8192 * t + 2863) < 8192 * t + 2863 ∧ T^[k] (8192 * t + 2863) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2863 12288 4295 t (by decide),
    Function.iterate_succ_apply, sm 12288 4295 18432 6443 t (by decide),
    Function.iterate_succ_apply, sm 18432 6443 27648 9665 t (by decide),
    Function.iterate_succ_apply, sm 27648 9665 41472 14498 t (by decide),
    Function.iterate_succ_apply, sd 41472 14498 20736 7249 t (by decide),
    Function.iterate_succ_apply, sm 20736 7249 31104 10874 t (by decide),
    Function.iterate_succ_apply, sd 31104 10874 15552 5437 t (by decide),
    Function.iterate_succ_apply, sm 15552 5437 23328 8156 t (by decide),
    Function.iterate_succ_apply, sd 23328 8156 11664 4078 t (by decide),
    Function.iterate_succ_apply, sd 11664 4078 5832 2039 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2863 (n : ℕ) (h : n % 8192 = 2863) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2863 (n / 8192)
  rw [show 8192 * (n / 8192) + 2863 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2907 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2907) ∧ T^[k] (8192 * t + 2907) < 8192 * t + 2907 ∧ T^[k] (8192 * t + 2907) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2907 12288 4361 t (by decide),
    Function.iterate_succ_apply, sm 12288 4361 18432 6542 t (by decide),
    Function.iterate_succ_apply, sd 18432 6542 9216 3271 t (by decide),
    Function.iterate_succ_apply, sm 9216 3271 13824 4907 t (by decide),
    Function.iterate_succ_apply, sm 13824 4907 20736 7361 t (by decide),
    Function.iterate_succ_apply, sm 20736 7361 31104 11042 t (by decide),
    Function.iterate_succ_apply, sd 31104 11042 15552 5521 t (by decide),
    Function.iterate_succ_apply, sm 15552 5521 23328 8282 t (by decide),
    Function.iterate_succ_apply, sd 23328 8282 11664 4141 t (by decide),
    Function.iterate_succ_apply, sm 11664 4141 17496 6212 t (by decide),
    Function.iterate_succ_apply, sd 17496 6212 8748 3106 t (by decide),
    Function.iterate_succ_apply, sd 8748 3106 4374 1553 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2907 (n : ℕ) (h : n % 8192 = 2907) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2907 (n / 8192)
  rw [show 8192 * (n / 8192) + 2907 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2971 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2971) ∧ T^[k] (8192 * t + 2971) < 8192 * t + 2971 ∧ T^[k] (8192 * t + 2971) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2971 12288 4457 t (by decide),
    Function.iterate_succ_apply, sm 12288 4457 18432 6686 t (by decide),
    Function.iterate_succ_apply, sd 18432 6686 9216 3343 t (by decide),
    Function.iterate_succ_apply, sm 9216 3343 13824 5015 t (by decide),
    Function.iterate_succ_apply, sm 13824 5015 20736 7523 t (by decide),
    Function.iterate_succ_apply, sm 20736 7523 31104 11285 t (by decide),
    Function.iterate_succ_apply, sm 31104 11285 46656 16928 t (by decide),
    Function.iterate_succ_apply, sd 46656 16928 23328 8464 t (by decide),
    Function.iterate_succ_apply, sd 23328 8464 11664 4232 t (by decide),
    Function.iterate_succ_apply, sd 11664 4232 5832 2116 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2971 (n : ℕ) (h : n % 8192 = 2971) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2971 (n / 8192)
  rw [show 8192 * (n / 8192) + 2971 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d2975 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 2975) ∧ T^[k] (8192 * t + 2975) < 8192 * t + 2975 ∧ T^[k] (8192 * t + 2975) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2975 12288 4463 t (by decide),
    Function.iterate_succ_apply, sm 12288 4463 18432 6695 t (by decide),
    Function.iterate_succ_apply, sm 18432 6695 27648 10043 t (by decide),
    Function.iterate_succ_apply, sm 27648 10043 41472 15065 t (by decide),
    Function.iterate_succ_apply, sm 41472 15065 62208 22598 t (by decide),
    Function.iterate_succ_apply, sd 62208 22598 31104 11299 t (by decide),
    Function.iterate_succ_apply, sm 31104 11299 46656 16949 t (by decide),
    Function.iterate_succ_apply, sm 46656 16949 69984 25424 t (by decide),
    Function.iterate_succ_apply, sd 69984 25424 34992 12712 t (by decide),
    Function.iterate_succ_apply, sd 34992 12712 17496 6356 t (by decide),
    Function.iterate_succ_apply, sd 17496 6356 8748 3178 t (by decide),
    Function.iterate_succ_apply, sd 8748 3178 4374 1589 t (by decide), Function.iterate_zero_apply]
  omega

lemma e2975 (n : ℕ) (h : n % 8192 = 2975) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d2975 (n / 8192)
  rw [show 8192 * (n / 8192) + 2975 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3023 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3023) ∧ T^[k] (8192 * t + 3023) < 8192 * t + 3023 ∧ T^[k] (8192 * t + 3023) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3023 12288 4535 t (by decide),
    Function.iterate_succ_apply, sm 12288 4535 18432 6803 t (by decide),
    Function.iterate_succ_apply, sm 18432 6803 27648 10205 t (by decide),
    Function.iterate_succ_apply, sm 27648 10205 41472 15308 t (by decide),
    Function.iterate_succ_apply, sd 41472 15308 20736 7654 t (by decide),
    Function.iterate_succ_apply, sd 20736 7654 10368 3827 t (by decide),
    Function.iterate_succ_apply, sm 10368 3827 15552 5741 t (by decide),
    Function.iterate_succ_apply, sm 15552 5741 23328 8612 t (by decide),
    Function.iterate_succ_apply, sd 23328 8612 11664 4306 t (by decide),
    Function.iterate_succ_apply, sd 11664 4306 5832 2153 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3023 (n : ℕ) (h : n % 8192 = 3023) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3023 (n / 8192)
  rw [show 8192 * (n / 8192) + 3023 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3039 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3039) ∧ T^[k] (8192 * t + 3039) < 8192 * t + 3039 ∧ T^[k] (8192 * t + 3039) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3039 12288 4559 t (by decide),
    Function.iterate_succ_apply, sm 12288 4559 18432 6839 t (by decide),
    Function.iterate_succ_apply, sm 18432 6839 27648 10259 t (by decide),
    Function.iterate_succ_apply, sm 27648 10259 41472 15389 t (by decide),
    Function.iterate_succ_apply, sm 41472 15389 62208 23084 t (by decide),
    Function.iterate_succ_apply, sd 62208 23084 31104 11542 t (by decide),
    Function.iterate_succ_apply, sd 31104 11542 15552 5771 t (by decide),
    Function.iterate_succ_apply, sm 15552 5771 23328 8657 t (by decide),
    Function.iterate_succ_apply, sm 23328 8657 34992 12986 t (by decide),
    Function.iterate_succ_apply, sd 34992 12986 17496 6493 t (by decide),
    Function.iterate_succ_apply, sm 17496 6493 26244 9740 t (by decide),
    Function.iterate_succ_apply, sd 26244 9740 13122 4870 t (by decide),
    Function.iterate_succ_apply, sd 13122 4870 6561 2435 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3039 (n : ℕ) (h : n % 8192 = 3039) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3039 (n / 8192)
  rw [show 8192 * (n / 8192) + 3039 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3047 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3047) ∧ T^[k] (8192 * t + 3047) < 8192 * t + 3047 ∧ T^[k] (8192 * t + 3047) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3047 12288 4571 t (by decide),
    Function.iterate_succ_apply, sm 12288 4571 18432 6857 t (by decide),
    Function.iterate_succ_apply, sm 18432 6857 27648 10286 t (by decide),
    Function.iterate_succ_apply, sd 27648 10286 13824 5143 t (by decide),
    Function.iterate_succ_apply, sm 13824 5143 20736 7715 t (by decide),
    Function.iterate_succ_apply, sm 20736 7715 31104 11573 t (by decide),
    Function.iterate_succ_apply, sm 31104 11573 46656 17360 t (by decide),
    Function.iterate_succ_apply, sd 46656 17360 23328 8680 t (by decide),
    Function.iterate_succ_apply, sd 23328 8680 11664 4340 t (by decide),
    Function.iterate_succ_apply, sd 11664 4340 5832 2170 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3047 (n : ℕ) (h : n % 8192 = 3047) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3047 (n / 8192)
  rw [show 8192 * (n / 8192) + 3047 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3067 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3067) ∧ T^[k] (8192 * t + 3067) < 8192 * t + 3067 ∧ T^[k] (8192 * t + 3067) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3067 12288 4601 t (by decide),
    Function.iterate_succ_apply, sm 12288 4601 18432 6902 t (by decide),
    Function.iterate_succ_apply, sd 18432 6902 9216 3451 t (by decide),
    Function.iterate_succ_apply, sm 9216 3451 13824 5177 t (by decide),
    Function.iterate_succ_apply, sm 13824 5177 20736 7766 t (by decide),
    Function.iterate_succ_apply, sd 20736 7766 10368 3883 t (by decide),
    Function.iterate_succ_apply, sm 10368 3883 15552 5825 t (by decide),
    Function.iterate_succ_apply, sm 15552 5825 23328 8738 t (by decide),
    Function.iterate_succ_apply, sd 23328 8738 11664 4369 t (by decide),
    Function.iterate_succ_apply, sm 11664 4369 17496 6554 t (by decide),
    Function.iterate_succ_apply, sd 17496 6554 8748 3277 t (by decide),
    Function.iterate_succ_apply, sm 8748 3277 13122 4916 t (by decide),
    Function.iterate_succ_apply, sd 13122 4916 6561 2458 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3067 (n : ℕ) (h : n % 8192 = 3067) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3067 (n / 8192)
  rw [show 8192 * (n / 8192) + 3067 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3119 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3119) ∧ T^[k] (8192 * t + 3119) < 8192 * t + 3119 ∧ T^[k] (8192 * t + 3119) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3119 12288 4679 t (by decide),
    Function.iterate_succ_apply, sm 12288 4679 18432 7019 t (by decide),
    Function.iterate_succ_apply, sm 18432 7019 27648 10529 t (by decide),
    Function.iterate_succ_apply, sm 27648 10529 41472 15794 t (by decide),
    Function.iterate_succ_apply, sd 41472 15794 20736 7897 t (by decide),
    Function.iterate_succ_apply, sm 20736 7897 31104 11846 t (by decide),
    Function.iterate_succ_apply, sd 31104 11846 15552 5923 t (by decide),
    Function.iterate_succ_apply, sm 15552 5923 23328 8885 t (by decide),
    Function.iterate_succ_apply, sm 23328 8885 34992 13328 t (by decide),
    Function.iterate_succ_apply, sd 34992 13328 17496 6664 t (by decide),
    Function.iterate_succ_apply, sd 17496 6664 8748 3332 t (by decide),
    Function.iterate_succ_apply, sd 8748 3332 4374 1666 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3119 (n : ℕ) (h : n % 8192 = 3119) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3119 (n / 8192)
  rw [show 8192 * (n / 8192) + 3119 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3135 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3135) ∧ T^[k] (8192 * t + 3135) < 8192 * t + 3135 ∧ T^[k] (8192 * t + 3135) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3135 12288 4703 t (by decide),
    Function.iterate_succ_apply, sm 12288 4703 18432 7055 t (by decide),
    Function.iterate_succ_apply, sm 18432 7055 27648 10583 t (by decide),
    Function.iterate_succ_apply, sm 27648 10583 41472 15875 t (by decide),
    Function.iterate_succ_apply, sm 41472 15875 62208 23813 t (by decide),
    Function.iterate_succ_apply, sm 62208 23813 93312 35720 t (by decide),
    Function.iterate_succ_apply, sd 93312 35720 46656 17860 t (by decide),
    Function.iterate_succ_apply, sd 46656 17860 23328 8930 t (by decide),
    Function.iterate_succ_apply, sd 23328 8930 11664 4465 t (by decide),
    Function.iterate_succ_apply, sm 11664 4465 17496 6698 t (by decide),
    Function.iterate_succ_apply, sd 17496 6698 8748 3349 t (by decide),
    Function.iterate_succ_apply, sm 8748 3349 13122 5024 t (by decide),
    Function.iterate_succ_apply, sd 13122 5024 6561 2512 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3135 (n : ℕ) (h : n % 8192 = 3135) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3135 (n / 8192)
  rw [show 8192 * (n / 8192) + 3135 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3143 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3143) ∧ T^[k] (8192 * t + 3143) < 8192 * t + 3143 ∧ T^[k] (8192 * t + 3143) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3143 12288 4715 t (by decide),
    Function.iterate_succ_apply, sm 12288 4715 18432 7073 t (by decide),
    Function.iterate_succ_apply, sm 18432 7073 27648 10610 t (by decide),
    Function.iterate_succ_apply, sd 27648 10610 13824 5305 t (by decide),
    Function.iterate_succ_apply, sm 13824 5305 20736 7958 t (by decide),
    Function.iterate_succ_apply, sd 20736 7958 10368 3979 t (by decide),
    Function.iterate_succ_apply, sm 10368 3979 15552 5969 t (by decide),
    Function.iterate_succ_apply, sm 15552 5969 23328 8954 t (by decide),
    Function.iterate_succ_apply, sd 23328 8954 11664 4477 t (by decide),
    Function.iterate_succ_apply, sm 11664 4477 17496 6716 t (by decide),
    Function.iterate_succ_apply, sd 17496 6716 8748 3358 t (by decide),
    Function.iterate_succ_apply, sd 8748 3358 4374 1679 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3143 (n : ℕ) (h : n % 8192 = 3143) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3143 (n / 8192)
  rw [show 8192 * (n / 8192) + 3143 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3295 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3295) ∧ T^[k] (8192 * t + 3295) < 8192 * t + 3295 ∧ T^[k] (8192 * t + 3295) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3295 12288 4943 t (by decide),
    Function.iterate_succ_apply, sm 12288 4943 18432 7415 t (by decide),
    Function.iterate_succ_apply, sm 18432 7415 27648 11123 t (by decide),
    Function.iterate_succ_apply, sm 27648 11123 41472 16685 t (by decide),
    Function.iterate_succ_apply, sm 41472 16685 62208 25028 t (by decide),
    Function.iterate_succ_apply, sd 62208 25028 31104 12514 t (by decide),
    Function.iterate_succ_apply, sd 31104 12514 15552 6257 t (by decide),
    Function.iterate_succ_apply, sm 15552 6257 23328 9386 t (by decide),
    Function.iterate_succ_apply, sd 23328 9386 11664 4693 t (by decide),
    Function.iterate_succ_apply, sm 11664 4693 17496 7040 t (by decide),
    Function.iterate_succ_apply, sd 17496 7040 8748 3520 t (by decide),
    Function.iterate_succ_apply, sd 8748 3520 4374 1760 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3295 (n : ℕ) (h : n % 8192 = 3295) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3295 (n / 8192)
  rw [show 8192 * (n / 8192) + 3295 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3359 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3359) ∧ T^[k] (8192 * t + 3359) < 8192 * t + 3359 ∧ T^[k] (8192 * t + 3359) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3359 12288 5039 t (by decide),
    Function.iterate_succ_apply, sm 12288 5039 18432 7559 t (by decide),
    Function.iterate_succ_apply, sm 18432 7559 27648 11339 t (by decide),
    Function.iterate_succ_apply, sm 27648 11339 41472 17009 t (by decide),
    Function.iterate_succ_apply, sm 41472 17009 62208 25514 t (by decide),
    Function.iterate_succ_apply, sd 62208 25514 31104 12757 t (by decide),
    Function.iterate_succ_apply, sm 31104 12757 46656 19136 t (by decide),
    Function.iterate_succ_apply, sd 46656 19136 23328 9568 t (by decide),
    Function.iterate_succ_apply, sd 23328 9568 11664 4784 t (by decide),
    Function.iterate_succ_apply, sd 11664 4784 5832 2392 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3359 (n : ℕ) (h : n % 8192 = 3359) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3359 (n / 8192)
  rw [show 8192 * (n / 8192) + 3359 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3419 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3419) ∧ T^[k] (8192 * t + 3419) < 8192 * t + 3419 ∧ T^[k] (8192 * t + 3419) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3419 12288 5129 t (by decide),
    Function.iterate_succ_apply, sm 12288 5129 18432 7694 t (by decide),
    Function.iterate_succ_apply, sd 18432 7694 9216 3847 t (by decide),
    Function.iterate_succ_apply, sm 9216 3847 13824 5771 t (by decide),
    Function.iterate_succ_apply, sm 13824 5771 20736 8657 t (by decide),
    Function.iterate_succ_apply, sm 20736 8657 31104 12986 t (by decide),
    Function.iterate_succ_apply, sd 31104 12986 15552 6493 t (by decide),
    Function.iterate_succ_apply, sm 15552 6493 23328 9740 t (by decide),
    Function.iterate_succ_apply, sd 23328 9740 11664 4870 t (by decide),
    Function.iterate_succ_apply, sd 11664 4870 5832 2435 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3419 (n : ℕ) (h : n % 8192 = 3419) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3419 (n / 8192)
  rw [show 8192 * (n / 8192) + 3419 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3439 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3439) ∧ T^[k] (8192 * t + 3439) < 8192 * t + 3439 ∧ T^[k] (8192 * t + 3439) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3439 12288 5159 t (by decide),
    Function.iterate_succ_apply, sm 12288 5159 18432 7739 t (by decide),
    Function.iterate_succ_apply, sm 18432 7739 27648 11609 t (by decide),
    Function.iterate_succ_apply, sm 27648 11609 41472 17414 t (by decide),
    Function.iterate_succ_apply, sd 41472 17414 20736 8707 t (by decide),
    Function.iterate_succ_apply, sm 20736 8707 31104 13061 t (by decide),
    Function.iterate_succ_apply, sm 31104 13061 46656 19592 t (by decide),
    Function.iterate_succ_apply, sd 46656 19592 23328 9796 t (by decide),
    Function.iterate_succ_apply, sd 23328 9796 11664 4898 t (by decide),
    Function.iterate_succ_apply, sd 11664 4898 5832 2449 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3439 (n : ℕ) (h : n % 8192 = 3439) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3439 (n / 8192)
  rw [show 8192 * (n / 8192) + 3439 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3455 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3455) ∧ T^[k] (8192 * t + 3455) < 8192 * t + 3455 ∧ T^[k] (8192 * t + 3455) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3455 12288 5183 t (by decide),
    Function.iterate_succ_apply, sm 12288 5183 18432 7775 t (by decide),
    Function.iterate_succ_apply, sm 18432 7775 27648 11663 t (by decide),
    Function.iterate_succ_apply, sm 27648 11663 41472 17495 t (by decide),
    Function.iterate_succ_apply, sm 41472 17495 62208 26243 t (by decide),
    Function.iterate_succ_apply, sm 62208 26243 93312 39365 t (by decide),
    Function.iterate_succ_apply, sm 93312 39365 139968 59048 t (by decide),
    Function.iterate_succ_apply, sd 139968 59048 69984 29524 t (by decide),
    Function.iterate_succ_apply, sd 69984 29524 34992 14762 t (by decide),
    Function.iterate_succ_apply, sd 34992 14762 17496 7381 t (by decide),
    Function.iterate_succ_apply, sm 17496 7381 26244 11072 t (by decide),
    Function.iterate_succ_apply, sd 26244 11072 13122 5536 t (by decide),
    Function.iterate_succ_apply, sd 13122 5536 6561 2768 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3455 (n : ℕ) (h : n % 8192 = 3455) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3455 (n / 8192)
  rw [show 8192 * (n / 8192) + 3455 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3483 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3483) ∧ T^[k] (8192 * t + 3483) < 8192 * t + 3483 ∧ T^[k] (8192 * t + 3483) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3483 12288 5225 t (by decide),
    Function.iterate_succ_apply, sm 12288 5225 18432 7838 t (by decide),
    Function.iterate_succ_apply, sd 18432 7838 9216 3919 t (by decide),
    Function.iterate_succ_apply, sm 9216 3919 13824 5879 t (by decide),
    Function.iterate_succ_apply, sm 13824 5879 20736 8819 t (by decide),
    Function.iterate_succ_apply, sm 20736 8819 31104 13229 t (by decide),
    Function.iterate_succ_apply, sm 31104 13229 46656 19844 t (by decide),
    Function.iterate_succ_apply, sd 46656 19844 23328 9922 t (by decide),
    Function.iterate_succ_apply, sd 23328 9922 11664 4961 t (by decide),
    Function.iterate_succ_apply, sm 11664 4961 17496 7442 t (by decide),
    Function.iterate_succ_apply, sd 17496 7442 8748 3721 t (by decide),
    Function.iterate_succ_apply, sm 8748 3721 13122 5582 t (by decide),
    Function.iterate_succ_apply, sd 13122 5582 6561 2791 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3483 (n : ℕ) (h : n % 8192 = 3483) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3483 (n / 8192)
  rw [show 8192 * (n / 8192) + 3483 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3495 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3495) ∧ T^[k] (8192 * t + 3495) < 8192 * t + 3495 ∧ T^[k] (8192 * t + 3495) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3495 12288 5243 t (by decide),
    Function.iterate_succ_apply, sm 12288 5243 18432 7865 t (by decide),
    Function.iterate_succ_apply, sm 18432 7865 27648 11798 t (by decide),
    Function.iterate_succ_apply, sd 27648 11798 13824 5899 t (by decide),
    Function.iterate_succ_apply, sm 13824 5899 20736 8849 t (by decide),
    Function.iterate_succ_apply, sm 20736 8849 31104 13274 t (by decide),
    Function.iterate_succ_apply, sd 31104 13274 15552 6637 t (by decide),
    Function.iterate_succ_apply, sm 15552 6637 23328 9956 t (by decide),
    Function.iterate_succ_apply, sd 23328 9956 11664 4978 t (by decide),
    Function.iterate_succ_apply, sd 11664 4978 5832 2489 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3495 (n : ℕ) (h : n % 8192 = 3495) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3495 (n / 8192)
  rw [show 8192 * (n / 8192) + 3495 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3551 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3551) ∧ T^[k] (8192 * t + 3551) < 8192 * t + 3551 ∧ T^[k] (8192 * t + 3551) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3551 12288 5327 t (by decide),
    Function.iterate_succ_apply, sm 12288 5327 18432 7991 t (by decide),
    Function.iterate_succ_apply, sm 18432 7991 27648 11987 t (by decide),
    Function.iterate_succ_apply, sm 27648 11987 41472 17981 t (by decide),
    Function.iterate_succ_apply, sm 41472 17981 62208 26972 t (by decide),
    Function.iterate_succ_apply, sd 62208 26972 31104 13486 t (by decide),
    Function.iterate_succ_apply, sd 31104 13486 15552 6743 t (by decide),
    Function.iterate_succ_apply, sm 15552 6743 23328 10115 t (by decide),
    Function.iterate_succ_apply, sm 23328 10115 34992 15173 t (by decide),
    Function.iterate_succ_apply, sm 34992 15173 52488 22760 t (by decide),
    Function.iterate_succ_apply, sd 52488 22760 26244 11380 t (by decide),
    Function.iterate_succ_apply, sd 26244 11380 13122 5690 t (by decide),
    Function.iterate_succ_apply, sd 13122 5690 6561 2845 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3551 (n : ℕ) (h : n % 8192 = 3551) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3551 (n / 8192)
  rw [show 8192 * (n / 8192) + 3551 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3559 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3559) ∧ T^[k] (8192 * t + 3559) < 8192 * t + 3559 ∧ T^[k] (8192 * t + 3559) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3559 12288 5339 t (by decide),
    Function.iterate_succ_apply, sm 12288 5339 18432 8009 t (by decide),
    Function.iterate_succ_apply, sm 18432 8009 27648 12014 t (by decide),
    Function.iterate_succ_apply, sd 27648 12014 13824 6007 t (by decide),
    Function.iterate_succ_apply, sm 13824 6007 20736 9011 t (by decide),
    Function.iterate_succ_apply, sm 20736 9011 31104 13517 t (by decide),
    Function.iterate_succ_apply, sm 31104 13517 46656 20276 t (by decide),
    Function.iterate_succ_apply, sd 46656 20276 23328 10138 t (by decide),
    Function.iterate_succ_apply, sd 23328 10138 11664 5069 t (by decide),
    Function.iterate_succ_apply, sm 11664 5069 17496 7604 t (by decide),
    Function.iterate_succ_apply, sd 17496 7604 8748 3802 t (by decide),
    Function.iterate_succ_apply, sd 8748 3802 4374 1901 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3559 (n : ℕ) (h : n % 8192 = 3559) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3559 (n / 8192)
  rw [show 8192 * (n / 8192) + 3559 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3579 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3579) ∧ T^[k] (8192 * t + 3579) < 8192 * t + 3579 ∧ T^[k] (8192 * t + 3579) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3579 12288 5369 t (by decide),
    Function.iterate_succ_apply, sm 12288 5369 18432 8054 t (by decide),
    Function.iterate_succ_apply, sd 18432 8054 9216 4027 t (by decide),
    Function.iterate_succ_apply, sm 9216 4027 13824 6041 t (by decide),
    Function.iterate_succ_apply, sm 13824 6041 20736 9062 t (by decide),
    Function.iterate_succ_apply, sd 20736 9062 10368 4531 t (by decide),
    Function.iterate_succ_apply, sm 10368 4531 15552 6797 t (by decide),
    Function.iterate_succ_apply, sm 15552 6797 23328 10196 t (by decide),
    Function.iterate_succ_apply, sd 23328 10196 11664 5098 t (by decide),
    Function.iterate_succ_apply, sd 11664 5098 5832 2549 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3579 (n : ℕ) (h : n % 8192 = 3579) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3579 (n / 8192)
  rw [show 8192 * (n / 8192) + 3579 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3647 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3647) ∧ T^[k] (8192 * t + 3647) < 8192 * t + 3647 ∧ T^[k] (8192 * t + 3647) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3647 12288 5471 t (by decide),
    Function.iterate_succ_apply, sm 12288 5471 18432 8207 t (by decide),
    Function.iterate_succ_apply, sm 18432 8207 27648 12311 t (by decide),
    Function.iterate_succ_apply, sm 27648 12311 41472 18467 t (by decide),
    Function.iterate_succ_apply, sm 41472 18467 62208 27701 t (by decide),
    Function.iterate_succ_apply, sm 62208 27701 93312 41552 t (by decide),
    Function.iterate_succ_apply, sd 93312 41552 46656 20776 t (by decide),
    Function.iterate_succ_apply, sd 46656 20776 23328 10388 t (by decide),
    Function.iterate_succ_apply, sd 23328 10388 11664 5194 t (by decide),
    Function.iterate_succ_apply, sd 11664 5194 5832 2597 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3647 (n : ℕ) (h : n % 8192 = 3647) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3647 (n / 8192)
  rw [show 8192 * (n / 8192) + 3647 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3655 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3655) ∧ T^[k] (8192 * t + 3655) < 8192 * t + 3655 ∧ T^[k] (8192 * t + 3655) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3655 12288 5483 t (by decide),
    Function.iterate_succ_apply, sm 12288 5483 18432 8225 t (by decide),
    Function.iterate_succ_apply, sm 18432 8225 27648 12338 t (by decide),
    Function.iterate_succ_apply, sd 27648 12338 13824 6169 t (by decide),
    Function.iterate_succ_apply, sm 13824 6169 20736 9254 t (by decide),
    Function.iterate_succ_apply, sd 20736 9254 10368 4627 t (by decide),
    Function.iterate_succ_apply, sm 10368 4627 15552 6941 t (by decide),
    Function.iterate_succ_apply, sm 15552 6941 23328 10412 t (by decide),
    Function.iterate_succ_apply, sd 23328 10412 11664 5206 t (by decide),
    Function.iterate_succ_apply, sd 11664 5206 5832 2603 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3655 (n : ℕ) (h : n % 8192 = 3655) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3655 (n / 8192)
  rw [show 8192 * (n / 8192) + 3655 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3675 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3675) ∧ T^[k] (8192 * t + 3675) < 8192 * t + 3675 ∧ T^[k] (8192 * t + 3675) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3675 12288 5513 t (by decide),
    Function.iterate_succ_apply, sm 12288 5513 18432 8270 t (by decide),
    Function.iterate_succ_apply, sd 18432 8270 9216 4135 t (by decide),
    Function.iterate_succ_apply, sm 9216 4135 13824 6203 t (by decide),
    Function.iterate_succ_apply, sm 13824 6203 20736 9305 t (by decide),
    Function.iterate_succ_apply, sm 20736 9305 31104 13958 t (by decide),
    Function.iterate_succ_apply, sd 31104 13958 15552 6979 t (by decide),
    Function.iterate_succ_apply, sm 15552 6979 23328 10469 t (by decide),
    Function.iterate_succ_apply, sm 23328 10469 34992 15704 t (by decide),
    Function.iterate_succ_apply, sd 34992 15704 17496 7852 t (by decide),
    Function.iterate_succ_apply, sd 17496 7852 8748 3926 t (by decide),
    Function.iterate_succ_apply, sd 8748 3926 4374 1963 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3675 (n : ℕ) (h : n % 8192 = 3675) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3675 (n / 8192)
  rw [show 8192 * (n / 8192) + 3675 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3687 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3687) ∧ T^[k] (8192 * t + 3687) < 8192 * t + 3687 ∧ T^[k] (8192 * t + 3687) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3687 12288 5531 t (by decide),
    Function.iterate_succ_apply, sm 12288 5531 18432 8297 t (by decide),
    Function.iterate_succ_apply, sm 18432 8297 27648 12446 t (by decide),
    Function.iterate_succ_apply, sd 27648 12446 13824 6223 t (by decide),
    Function.iterate_succ_apply, sm 13824 6223 20736 9335 t (by decide),
    Function.iterate_succ_apply, sm 20736 9335 31104 14003 t (by decide),
    Function.iterate_succ_apply, sm 31104 14003 46656 21005 t (by decide),
    Function.iterate_succ_apply, sm 46656 21005 69984 31508 t (by decide),
    Function.iterate_succ_apply, sd 69984 31508 34992 15754 t (by decide),
    Function.iterate_succ_apply, sd 34992 15754 17496 7877 t (by decide),
    Function.iterate_succ_apply, sm 17496 7877 26244 11816 t (by decide),
    Function.iterate_succ_apply, sd 26244 11816 13122 5908 t (by decide),
    Function.iterate_succ_apply, sd 13122 5908 6561 2954 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3687 (n : ℕ) (h : n % 8192 = 3687) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3687 (n / 8192)
  rw [show 8192 * (n / 8192) + 3687 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3807 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3807) ∧ T^[k] (8192 * t + 3807) < 8192 * t + 3807 ∧ T^[k] (8192 * t + 3807) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3807 12288 5711 t (by decide),
    Function.iterate_succ_apply, sm 12288 5711 18432 8567 t (by decide),
    Function.iterate_succ_apply, sm 18432 8567 27648 12851 t (by decide),
    Function.iterate_succ_apply, sm 27648 12851 41472 19277 t (by decide),
    Function.iterate_succ_apply, sm 41472 19277 62208 28916 t (by decide),
    Function.iterate_succ_apply, sd 62208 28916 31104 14458 t (by decide),
    Function.iterate_succ_apply, sd 31104 14458 15552 7229 t (by decide),
    Function.iterate_succ_apply, sm 15552 7229 23328 10844 t (by decide),
    Function.iterate_succ_apply, sd 23328 10844 11664 5422 t (by decide),
    Function.iterate_succ_apply, sd 11664 5422 5832 2711 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3807 (n : ℕ) (h : n % 8192 = 3807) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3807 (n / 8192)
  rw [show 8192 * (n / 8192) + 3807 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3835 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3835) ∧ T^[k] (8192 * t + 3835) < 8192 * t + 3835 ∧ T^[k] (8192 * t + 3835) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3835 12288 5753 t (by decide),
    Function.iterate_succ_apply, sm 12288 5753 18432 8630 t (by decide),
    Function.iterate_succ_apply, sd 18432 8630 9216 4315 t (by decide),
    Function.iterate_succ_apply, sm 9216 4315 13824 6473 t (by decide),
    Function.iterate_succ_apply, sm 13824 6473 20736 9710 t (by decide),
    Function.iterate_succ_apply, sd 20736 9710 10368 4855 t (by decide),
    Function.iterate_succ_apply, sm 10368 4855 15552 7283 t (by decide),
    Function.iterate_succ_apply, sm 15552 7283 23328 10925 t (by decide),
    Function.iterate_succ_apply, sm 23328 10925 34992 16388 t (by decide),
    Function.iterate_succ_apply, sd 34992 16388 17496 8194 t (by decide),
    Function.iterate_succ_apply, sd 17496 8194 8748 4097 t (by decide),
    Function.iterate_succ_apply, sm 8748 4097 13122 6146 t (by decide),
    Function.iterate_succ_apply, sd 13122 6146 6561 3073 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3835 (n : ℕ) (h : n % 8192 = 3835) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3835 (n / 8192)
  rw [show 8192 * (n / 8192) + 3835 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3887 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3887) ∧ T^[k] (8192 * t + 3887) < 8192 * t + 3887 ∧ T^[k] (8192 * t + 3887) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3887 12288 5831 t (by decide),
    Function.iterate_succ_apply, sm 12288 5831 18432 8747 t (by decide),
    Function.iterate_succ_apply, sm 18432 8747 27648 13121 t (by decide),
    Function.iterate_succ_apply, sm 27648 13121 41472 19682 t (by decide),
    Function.iterate_succ_apply, sd 41472 19682 20736 9841 t (by decide),
    Function.iterate_succ_apply, sm 20736 9841 31104 14762 t (by decide),
    Function.iterate_succ_apply, sd 31104 14762 15552 7381 t (by decide),
    Function.iterate_succ_apply, sm 15552 7381 23328 11072 t (by decide),
    Function.iterate_succ_apply, sd 23328 11072 11664 5536 t (by decide),
    Function.iterate_succ_apply, sd 11664 5536 5832 2768 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3887 (n : ℕ) (h : n % 8192 = 3887) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3887 (n / 8192)
  rw [show 8192 * (n / 8192) + 3887 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3903 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3903) ∧ T^[k] (8192 * t + 3903) < 8192 * t + 3903 ∧ T^[k] (8192 * t + 3903) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3903 12288 5855 t (by decide),
    Function.iterate_succ_apply, sm 12288 5855 18432 8783 t (by decide),
    Function.iterate_succ_apply, sm 18432 8783 27648 13175 t (by decide),
    Function.iterate_succ_apply, sm 27648 13175 41472 19763 t (by decide),
    Function.iterate_succ_apply, sm 41472 19763 62208 29645 t (by decide),
    Function.iterate_succ_apply, sm 62208 29645 93312 44468 t (by decide),
    Function.iterate_succ_apply, sd 93312 44468 46656 22234 t (by decide),
    Function.iterate_succ_apply, sd 46656 22234 23328 11117 t (by decide),
    Function.iterate_succ_apply, sm 23328 11117 34992 16676 t (by decide),
    Function.iterate_succ_apply, sd 34992 16676 17496 8338 t (by decide),
    Function.iterate_succ_apply, sd 17496 8338 8748 4169 t (by decide),
    Function.iterate_succ_apply, sm 8748 4169 13122 6254 t (by decide),
    Function.iterate_succ_apply, sd 13122 6254 6561 3127 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3903 (n : ℕ) (h : n % 8192 = 3903) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3903 (n / 8192)
  rw [show 8192 * (n / 8192) + 3903 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3911 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3911) ∧ T^[k] (8192 * t + 3911) < 8192 * t + 3911 ∧ T^[k] (8192 * t + 3911) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3911 12288 5867 t (by decide),
    Function.iterate_succ_apply, sm 12288 5867 18432 8801 t (by decide),
    Function.iterate_succ_apply, sm 18432 8801 27648 13202 t (by decide),
    Function.iterate_succ_apply, sd 27648 13202 13824 6601 t (by decide),
    Function.iterate_succ_apply, sm 13824 6601 20736 9902 t (by decide),
    Function.iterate_succ_apply, sd 20736 9902 10368 4951 t (by decide),
    Function.iterate_succ_apply, sm 10368 4951 15552 7427 t (by decide),
    Function.iterate_succ_apply, sm 15552 7427 23328 11141 t (by decide),
    Function.iterate_succ_apply, sm 23328 11141 34992 16712 t (by decide),
    Function.iterate_succ_apply, sd 34992 16712 17496 8356 t (by decide),
    Function.iterate_succ_apply, sd 17496 8356 8748 4178 t (by decide),
    Function.iterate_succ_apply, sd 8748 4178 4374 2089 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3911 (n : ℕ) (h : n % 8192 = 3911) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3911 (n / 8192)
  rw [show 8192 * (n / 8192) + 3911 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3967 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3967) ∧ T^[k] (8192 * t + 3967) < 8192 * t + 3967 ∧ T^[k] (8192 * t + 3967) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3967 12288 5951 t (by decide),
    Function.iterate_succ_apply, sm 12288 5951 18432 8927 t (by decide),
    Function.iterate_succ_apply, sm 18432 8927 27648 13391 t (by decide),
    Function.iterate_succ_apply, sm 27648 13391 41472 20087 t (by decide),
    Function.iterate_succ_apply, sm 41472 20087 62208 30131 t (by decide),
    Function.iterate_succ_apply, sm 62208 30131 93312 45197 t (by decide),
    Function.iterate_succ_apply, sm 93312 45197 139968 67796 t (by decide),
    Function.iterate_succ_apply, sd 139968 67796 69984 33898 t (by decide),
    Function.iterate_succ_apply, sd 69984 33898 34992 16949 t (by decide),
    Function.iterate_succ_apply, sm 34992 16949 52488 25424 t (by decide),
    Function.iterate_succ_apply, sd 52488 25424 26244 12712 t (by decide),
    Function.iterate_succ_apply, sd 26244 12712 13122 6356 t (by decide),
    Function.iterate_succ_apply, sd 13122 6356 6561 3178 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3967 (n : ℕ) (h : n % 8192 = 3967) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3967 (n / 8192)
  rw [show 8192 * (n / 8192) + 3967 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d3995 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 3995) ∧ T^[k] (8192 * t + 3995) < 8192 * t + 3995 ∧ T^[k] (8192 * t + 3995) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3995 12288 5993 t (by decide),
    Function.iterate_succ_apply, sm 12288 5993 18432 8990 t (by decide),
    Function.iterate_succ_apply, sd 18432 8990 9216 4495 t (by decide),
    Function.iterate_succ_apply, sm 9216 4495 13824 6743 t (by decide),
    Function.iterate_succ_apply, sm 13824 6743 20736 10115 t (by decide),
    Function.iterate_succ_apply, sm 20736 10115 31104 15173 t (by decide),
    Function.iterate_succ_apply, sm 31104 15173 46656 22760 t (by decide),
    Function.iterate_succ_apply, sd 46656 22760 23328 11380 t (by decide),
    Function.iterate_succ_apply, sd 23328 11380 11664 5690 t (by decide),
    Function.iterate_succ_apply, sd 11664 5690 5832 2845 t (by decide), Function.iterate_zero_apply]
  omega

lemma e3995 (n : ℕ) (h : n % 8192 = 3995) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d3995 (n / 8192)
  rw [show 8192 * (n / 8192) + 3995 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4047 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4047) ∧ T^[k] (8192 * t + 4047) < 8192 * t + 4047 ∧ T^[k] (8192 * t + 4047) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4047 12288 6071 t (by decide),
    Function.iterate_succ_apply, sm 12288 6071 18432 9107 t (by decide),
    Function.iterate_succ_apply, sm 18432 9107 27648 13661 t (by decide),
    Function.iterate_succ_apply, sm 27648 13661 41472 20492 t (by decide),
    Function.iterate_succ_apply, sd 41472 20492 20736 10246 t (by decide),
    Function.iterate_succ_apply, sd 20736 10246 10368 5123 t (by decide),
    Function.iterate_succ_apply, sm 10368 5123 15552 7685 t (by decide),
    Function.iterate_succ_apply, sm 15552 7685 23328 11528 t (by decide),
    Function.iterate_succ_apply, sd 23328 11528 11664 5764 t (by decide),
    Function.iterate_succ_apply, sd 11664 5764 5832 2882 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4047 (n : ℕ) (h : n % 8192 = 4047) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4047 (n / 8192)
  rw [show 8192 * (n / 8192) + 4047 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4063 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4063) ∧ T^[k] (8192 * t + 4063) < 8192 * t + 4063 ∧ T^[k] (8192 * t + 4063) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4063 12288 6095 t (by decide),
    Function.iterate_succ_apply, sm 12288 6095 18432 9143 t (by decide),
    Function.iterate_succ_apply, sm 18432 9143 27648 13715 t (by decide),
    Function.iterate_succ_apply, sm 27648 13715 41472 20573 t (by decide),
    Function.iterate_succ_apply, sm 41472 20573 62208 30860 t (by decide),
    Function.iterate_succ_apply, sd 62208 30860 31104 15430 t (by decide),
    Function.iterate_succ_apply, sd 31104 15430 15552 7715 t (by decide),
    Function.iterate_succ_apply, sm 15552 7715 23328 11573 t (by decide),
    Function.iterate_succ_apply, sm 23328 11573 34992 17360 t (by decide),
    Function.iterate_succ_apply, sd 34992 17360 17496 8680 t (by decide),
    Function.iterate_succ_apply, sd 17496 8680 8748 4340 t (by decide),
    Function.iterate_succ_apply, sd 8748 4340 4374 2170 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4063 (n : ℕ) (h : n % 8192 = 4063) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4063 (n / 8192)
  rw [show 8192 * (n / 8192) + 4063 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4071 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4071) ∧ T^[k] (8192 * t + 4071) < 8192 * t + 4071 ∧ T^[k] (8192 * t + 4071) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4071 12288 6107 t (by decide),
    Function.iterate_succ_apply, sm 12288 6107 18432 9161 t (by decide),
    Function.iterate_succ_apply, sm 18432 9161 27648 13742 t (by decide),
    Function.iterate_succ_apply, sd 27648 13742 13824 6871 t (by decide),
    Function.iterate_succ_apply, sm 13824 6871 20736 10307 t (by decide),
    Function.iterate_succ_apply, sm 20736 10307 31104 15461 t (by decide),
    Function.iterate_succ_apply, sm 31104 15461 46656 23192 t (by decide),
    Function.iterate_succ_apply, sd 46656 23192 23328 11596 t (by decide),
    Function.iterate_succ_apply, sd 23328 11596 11664 5798 t (by decide),
    Function.iterate_succ_apply, sd 11664 5798 5832 2899 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4071 (n : ℕ) (h : n % 8192 = 4071) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4071 (n / 8192)
  rw [show 8192 * (n / 8192) + 4071 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4079 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4079) ∧ T^[k] (8192 * t + 4079) < 8192 * t + 4079 ∧ T^[k] (8192 * t + 4079) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4079 12288 6119 t (by decide),
    Function.iterate_succ_apply, sm 12288 6119 18432 9179 t (by decide),
    Function.iterate_succ_apply, sm 18432 9179 27648 13769 t (by decide),
    Function.iterate_succ_apply, sm 27648 13769 41472 20654 t (by decide),
    Function.iterate_succ_apply, sd 41472 20654 20736 10327 t (by decide),
    Function.iterate_succ_apply, sm 20736 10327 31104 15491 t (by decide),
    Function.iterate_succ_apply, sm 31104 15491 46656 23237 t (by decide),
    Function.iterate_succ_apply, sm 46656 23237 69984 34856 t (by decide),
    Function.iterate_succ_apply, sd 69984 34856 34992 17428 t (by decide),
    Function.iterate_succ_apply, sd 34992 17428 17496 8714 t (by decide),
    Function.iterate_succ_apply, sd 17496 8714 8748 4357 t (by decide),
    Function.iterate_succ_apply, sm 8748 4357 13122 6536 t (by decide),
    Function.iterate_succ_apply, sd 13122 6536 6561 3268 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4079 (n : ℕ) (h : n % 8192 = 4079) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4079 (n / 8192)
  rw [show 8192 * (n / 8192) + 4079 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4091 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4091) ∧ T^[k] (8192 * t + 4091) < 8192 * t + 4091 ∧ T^[k] (8192 * t + 4091) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4091 12288 6137 t (by decide),
    Function.iterate_succ_apply, sm 12288 6137 18432 9206 t (by decide),
    Function.iterate_succ_apply, sd 18432 9206 9216 4603 t (by decide),
    Function.iterate_succ_apply, sm 9216 4603 13824 6905 t (by decide),
    Function.iterate_succ_apply, sm 13824 6905 20736 10358 t (by decide),
    Function.iterate_succ_apply, sd 20736 10358 10368 5179 t (by decide),
    Function.iterate_succ_apply, sm 10368 5179 15552 7769 t (by decide),
    Function.iterate_succ_apply, sm 15552 7769 23328 11654 t (by decide),
    Function.iterate_succ_apply, sd 23328 11654 11664 5827 t (by decide),
    Function.iterate_succ_apply, sm 11664 5827 17496 8741 t (by decide),
    Function.iterate_succ_apply, sm 17496 8741 26244 13112 t (by decide),
    Function.iterate_succ_apply, sd 26244 13112 13122 6556 t (by decide),
    Function.iterate_succ_apply, sd 13122 6556 6561 3278 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4091 (n : ℕ) (h : n % 8192 = 4091) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4091 (n / 8192)
  rw [show 8192 * (n / 8192) + 4091 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4159 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4159) ∧ T^[k] (8192 * t + 4159) < 8192 * t + 4159 ∧ T^[k] (8192 * t + 4159) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4159 12288 6239 t (by decide),
    Function.iterate_succ_apply, sm 12288 6239 18432 9359 t (by decide),
    Function.iterate_succ_apply, sm 18432 9359 27648 14039 t (by decide),
    Function.iterate_succ_apply, sm 27648 14039 41472 21059 t (by decide),
    Function.iterate_succ_apply, sm 41472 21059 62208 31589 t (by decide),
    Function.iterate_succ_apply, sm 62208 31589 93312 47384 t (by decide),
    Function.iterate_succ_apply, sd 93312 47384 46656 23692 t (by decide),
    Function.iterate_succ_apply, sd 46656 23692 23328 11846 t (by decide),
    Function.iterate_succ_apply, sd 23328 11846 11664 5923 t (by decide),
    Function.iterate_succ_apply, sm 11664 5923 17496 8885 t (by decide),
    Function.iterate_succ_apply, sm 17496 8885 26244 13328 t (by decide),
    Function.iterate_succ_apply, sd 26244 13328 13122 6664 t (by decide),
    Function.iterate_succ_apply, sd 13122 6664 6561 3332 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4159 (n : ℕ) (h : n % 8192 = 4159) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4159 (n / 8192)
  rw [show 8192 * (n / 8192) + 4159 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4199 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4199) ∧ T^[k] (8192 * t + 4199) < 8192 * t + 4199 ∧ T^[k] (8192 * t + 4199) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4199 12288 6299 t (by decide),
    Function.iterate_succ_apply, sm 12288 6299 18432 9449 t (by decide),
    Function.iterate_succ_apply, sm 18432 9449 27648 14174 t (by decide),
    Function.iterate_succ_apply, sd 27648 14174 13824 7087 t (by decide),
    Function.iterate_succ_apply, sm 13824 7087 20736 10631 t (by decide),
    Function.iterate_succ_apply, sm 20736 10631 31104 15947 t (by decide),
    Function.iterate_succ_apply, sm 31104 15947 46656 23921 t (by decide),
    Function.iterate_succ_apply, sm 46656 23921 69984 35882 t (by decide),
    Function.iterate_succ_apply, sd 69984 35882 34992 17941 t (by decide),
    Function.iterate_succ_apply, sm 34992 17941 52488 26912 t (by decide),
    Function.iterate_succ_apply, sd 52488 26912 26244 13456 t (by decide),
    Function.iterate_succ_apply, sd 26244 13456 13122 6728 t (by decide),
    Function.iterate_succ_apply, sd 13122 6728 6561 3364 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4199 (n : ℕ) (h : n % 8192 = 4199) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4199 (n / 8192)
  rw [show 8192 * (n / 8192) + 4199 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4223 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4223) ∧ T^[k] (8192 * t + 4223) < 8192 * t + 4223 ∧ T^[k] (8192 * t + 4223) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4223 12288 6335 t (by decide),
    Function.iterate_succ_apply, sm 12288 6335 18432 9503 t (by decide),
    Function.iterate_succ_apply, sm 18432 9503 27648 14255 t (by decide),
    Function.iterate_succ_apply, sm 27648 14255 41472 21383 t (by decide),
    Function.iterate_succ_apply, sm 41472 21383 62208 32075 t (by decide),
    Function.iterate_succ_apply, sm 62208 32075 93312 48113 t (by decide),
    Function.iterate_succ_apply, sm 93312 48113 139968 72170 t (by decide),
    Function.iterate_succ_apply, sd 139968 72170 69984 36085 t (by decide),
    Function.iterate_succ_apply, sm 69984 36085 104976 54128 t (by decide),
    Function.iterate_succ_apply, sd 104976 54128 52488 27064 t (by decide),
    Function.iterate_succ_apply, sd 52488 27064 26244 13532 t (by decide),
    Function.iterate_succ_apply, sd 26244 13532 13122 6766 t (by decide),
    Function.iterate_succ_apply, sd 13122 6766 6561 3383 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4223 (n : ℕ) (h : n % 8192 = 4223) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4223 (n / 8192)
  rw [show 8192 * (n / 8192) + 4223 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4251 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4251) ∧ T^[k] (8192 * t + 4251) < 8192 * t + 4251 ∧ T^[k] (8192 * t + 4251) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4251 12288 6377 t (by decide),
    Function.iterate_succ_apply, sm 12288 6377 18432 9566 t (by decide),
    Function.iterate_succ_apply, sd 18432 9566 9216 4783 t (by decide),
    Function.iterate_succ_apply, sm 9216 4783 13824 7175 t (by decide),
    Function.iterate_succ_apply, sm 13824 7175 20736 10763 t (by decide),
    Function.iterate_succ_apply, sm 20736 10763 31104 16145 t (by decide),
    Function.iterate_succ_apply, sm 31104 16145 46656 24218 t (by decide),
    Function.iterate_succ_apply, sd 46656 24218 23328 12109 t (by decide),
    Function.iterate_succ_apply, sm 23328 12109 34992 18164 t (by decide),
    Function.iterate_succ_apply, sd 34992 18164 17496 9082 t (by decide),
    Function.iterate_succ_apply, sd 17496 9082 8748 4541 t (by decide),
    Function.iterate_succ_apply, sm 8748 4541 13122 6812 t (by decide),
    Function.iterate_succ_apply, sd 13122 6812 6561 3406 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4251 (n : ℕ) (h : n % 8192 = 4251) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4251 (n / 8192)
  rw [show 8192 * (n / 8192) + 4251 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4327 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4327) ∧ T^[k] (8192 * t + 4327) < 8192 * t + 4327 ∧ T^[k] (8192 * t + 4327) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4327 12288 6491 t (by decide),
    Function.iterate_succ_apply, sm 12288 6491 18432 9737 t (by decide),
    Function.iterate_succ_apply, sm 18432 9737 27648 14606 t (by decide),
    Function.iterate_succ_apply, sd 27648 14606 13824 7303 t (by decide),
    Function.iterate_succ_apply, sm 13824 7303 20736 10955 t (by decide),
    Function.iterate_succ_apply, sm 20736 10955 31104 16433 t (by decide),
    Function.iterate_succ_apply, sm 31104 16433 46656 24650 t (by decide),
    Function.iterate_succ_apply, sd 46656 24650 23328 12325 t (by decide),
    Function.iterate_succ_apply, sm 23328 12325 34992 18488 t (by decide),
    Function.iterate_succ_apply, sd 34992 18488 17496 9244 t (by decide),
    Function.iterate_succ_apply, sd 17496 9244 8748 4622 t (by decide),
    Function.iterate_succ_apply, sd 8748 4622 4374 2311 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4327 (n : ℕ) (h : n % 8192 = 4327) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4327 (n / 8192)
  rw [show 8192 * (n / 8192) + 4327 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4383 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4383) ∧ T^[k] (8192 * t + 4383) < 8192 * t + 4383 ∧ T^[k] (8192 * t + 4383) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4383 12288 6575 t (by decide),
    Function.iterate_succ_apply, sm 12288 6575 18432 9863 t (by decide),
    Function.iterate_succ_apply, sm 18432 9863 27648 14795 t (by decide),
    Function.iterate_succ_apply, sm 27648 14795 41472 22193 t (by decide),
    Function.iterate_succ_apply, sm 41472 22193 62208 33290 t (by decide),
    Function.iterate_succ_apply, sd 62208 33290 31104 16645 t (by decide),
    Function.iterate_succ_apply, sm 31104 16645 46656 24968 t (by decide),
    Function.iterate_succ_apply, sd 46656 24968 23328 12484 t (by decide),
    Function.iterate_succ_apply, sd 23328 12484 11664 6242 t (by decide),
    Function.iterate_succ_apply, sd 11664 6242 5832 3121 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4383 (n : ℕ) (h : n % 8192 = 4383) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4383 (n / 8192)
  rw [show 8192 * (n / 8192) + 4383 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4443 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4443) ∧ T^[k] (8192 * t + 4443) < 8192 * t + 4443 ∧ T^[k] (8192 * t + 4443) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4443 12288 6665 t (by decide),
    Function.iterate_succ_apply, sm 12288 6665 18432 9998 t (by decide),
    Function.iterate_succ_apply, sd 18432 9998 9216 4999 t (by decide),
    Function.iterate_succ_apply, sm 9216 4999 13824 7499 t (by decide),
    Function.iterate_succ_apply, sm 13824 7499 20736 11249 t (by decide),
    Function.iterate_succ_apply, sm 20736 11249 31104 16874 t (by decide),
    Function.iterate_succ_apply, sd 31104 16874 15552 8437 t (by decide),
    Function.iterate_succ_apply, sm 15552 8437 23328 12656 t (by decide),
    Function.iterate_succ_apply, sd 23328 12656 11664 6328 t (by decide),
    Function.iterate_succ_apply, sd 11664 6328 5832 3164 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4443 (n : ℕ) (h : n % 8192 = 4443) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4443 (n / 8192)
  rw [show 8192 * (n / 8192) + 4443 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4455 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4455) ∧ T^[k] (8192 * t + 4455) < 8192 * t + 4455 ∧ T^[k] (8192 * t + 4455) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4455 12288 6683 t (by decide),
    Function.iterate_succ_apply, sm 12288 6683 18432 10025 t (by decide),
    Function.iterate_succ_apply, sm 18432 10025 27648 15038 t (by decide),
    Function.iterate_succ_apply, sd 27648 15038 13824 7519 t (by decide),
    Function.iterate_succ_apply, sm 13824 7519 20736 11279 t (by decide),
    Function.iterate_succ_apply, sm 20736 11279 31104 16919 t (by decide),
    Function.iterate_succ_apply, sm 31104 16919 46656 25379 t (by decide),
    Function.iterate_succ_apply, sm 46656 25379 69984 38069 t (by decide),
    Function.iterate_succ_apply, sm 69984 38069 104976 57104 t (by decide),
    Function.iterate_succ_apply, sd 104976 57104 52488 28552 t (by decide),
    Function.iterate_succ_apply, sd 52488 28552 26244 14276 t (by decide),
    Function.iterate_succ_apply, sd 26244 14276 13122 7138 t (by decide),
    Function.iterate_succ_apply, sd 13122 7138 6561 3569 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4455 (n : ℕ) (h : n % 8192 = 4455) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4455 (n / 8192)
  rw [show 8192 * (n / 8192) + 4455 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4463 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4463) ∧ T^[k] (8192 * t + 4463) < 8192 * t + 4463 ∧ T^[k] (8192 * t + 4463) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4463 12288 6695 t (by decide),
    Function.iterate_succ_apply, sm 12288 6695 18432 10043 t (by decide),
    Function.iterate_succ_apply, sm 18432 10043 27648 15065 t (by decide),
    Function.iterate_succ_apply, sm 27648 15065 41472 22598 t (by decide),
    Function.iterate_succ_apply, sd 41472 22598 20736 11299 t (by decide),
    Function.iterate_succ_apply, sm 20736 11299 31104 16949 t (by decide),
    Function.iterate_succ_apply, sm 31104 16949 46656 25424 t (by decide),
    Function.iterate_succ_apply, sd 46656 25424 23328 12712 t (by decide),
    Function.iterate_succ_apply, sd 23328 12712 11664 6356 t (by decide),
    Function.iterate_succ_apply, sd 11664 6356 5832 3178 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4463 (n : ℕ) (h : n % 8192 = 4463) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4463 (n / 8192)
  rw [show 8192 * (n / 8192) + 4463 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4479 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4479) ∧ T^[k] (8192 * t + 4479) < 8192 * t + 4479 ∧ T^[k] (8192 * t + 4479) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4479 12288 6719 t (by decide),
    Function.iterate_succ_apply, sm 12288 6719 18432 10079 t (by decide),
    Function.iterate_succ_apply, sm 18432 10079 27648 15119 t (by decide),
    Function.iterate_succ_apply, sm 27648 15119 41472 22679 t (by decide),
    Function.iterate_succ_apply, sm 41472 22679 62208 34019 t (by decide),
    Function.iterate_succ_apply, sm 62208 34019 93312 51029 t (by decide),
    Function.iterate_succ_apply, sm 93312 51029 139968 76544 t (by decide),
    Function.iterate_succ_apply, sd 139968 76544 69984 38272 t (by decide),
    Function.iterate_succ_apply, sd 69984 38272 34992 19136 t (by decide),
    Function.iterate_succ_apply, sd 34992 19136 17496 9568 t (by decide),
    Function.iterate_succ_apply, sd 17496 9568 8748 4784 t (by decide),
    Function.iterate_succ_apply, sd 8748 4784 4374 2392 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4479 (n : ℕ) (h : n % 8192 = 4479) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4479 (n / 8192)
  rw [show 8192 * (n / 8192) + 4479 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4507 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4507) ∧ T^[k] (8192 * t + 4507) < 8192 * t + 4507 ∧ T^[k] (8192 * t + 4507) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4507 12288 6761 t (by decide),
    Function.iterate_succ_apply, sm 12288 6761 18432 10142 t (by decide),
    Function.iterate_succ_apply, sd 18432 10142 9216 5071 t (by decide),
    Function.iterate_succ_apply, sm 9216 5071 13824 7607 t (by decide),
    Function.iterate_succ_apply, sm 13824 7607 20736 11411 t (by decide),
    Function.iterate_succ_apply, sm 20736 11411 31104 17117 t (by decide),
    Function.iterate_succ_apply, sm 31104 17117 46656 25676 t (by decide),
    Function.iterate_succ_apply, sd 46656 25676 23328 12838 t (by decide),
    Function.iterate_succ_apply, sd 23328 12838 11664 6419 t (by decide),
    Function.iterate_succ_apply, sm 11664 6419 17496 9629 t (by decide),
    Function.iterate_succ_apply, sm 17496 9629 26244 14444 t (by decide),
    Function.iterate_succ_apply, sd 26244 14444 13122 7222 t (by decide),
    Function.iterate_succ_apply, sd 13122 7222 6561 3611 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4507 (n : ℕ) (h : n % 8192 = 4507) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4507 (n / 8192)
  rw [show 8192 * (n / 8192) + 4507 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4519 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4519) ∧ T^[k] (8192 * t + 4519) < 8192 * t + 4519 ∧ T^[k] (8192 * t + 4519) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4519 12288 6779 t (by decide),
    Function.iterate_succ_apply, sm 12288 6779 18432 10169 t (by decide),
    Function.iterate_succ_apply, sm 18432 10169 27648 15254 t (by decide),
    Function.iterate_succ_apply, sd 27648 15254 13824 7627 t (by decide),
    Function.iterate_succ_apply, sm 13824 7627 20736 11441 t (by decide),
    Function.iterate_succ_apply, sm 20736 11441 31104 17162 t (by decide),
    Function.iterate_succ_apply, sd 31104 17162 15552 8581 t (by decide),
    Function.iterate_succ_apply, sm 15552 8581 23328 12872 t (by decide),
    Function.iterate_succ_apply, sd 23328 12872 11664 6436 t (by decide),
    Function.iterate_succ_apply, sd 11664 6436 5832 3218 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4519 (n : ℕ) (h : n % 8192 = 4519) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4519 (n / 8192)
  rw [show 8192 * (n / 8192) + 4519 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4559 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4559) ∧ T^[k] (8192 * t + 4559) < 8192 * t + 4559 ∧ T^[k] (8192 * t + 4559) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4559 12288 6839 t (by decide),
    Function.iterate_succ_apply, sm 12288 6839 18432 10259 t (by decide),
    Function.iterate_succ_apply, sm 18432 10259 27648 15389 t (by decide),
    Function.iterate_succ_apply, sm 27648 15389 41472 23084 t (by decide),
    Function.iterate_succ_apply, sd 41472 23084 20736 11542 t (by decide),
    Function.iterate_succ_apply, sd 20736 11542 10368 5771 t (by decide),
    Function.iterate_succ_apply, sm 10368 5771 15552 8657 t (by decide),
    Function.iterate_succ_apply, sm 15552 8657 23328 12986 t (by decide),
    Function.iterate_succ_apply, sd 23328 12986 11664 6493 t (by decide),
    Function.iterate_succ_apply, sm 11664 6493 17496 9740 t (by decide),
    Function.iterate_succ_apply, sd 17496 9740 8748 4870 t (by decide),
    Function.iterate_succ_apply, sd 8748 4870 4374 2435 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4559 (n : ℕ) (h : n % 8192 = 4559) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4559 (n / 8192)
  rw [show 8192 * (n / 8192) + 4559 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4603 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4603) ∧ T^[k] (8192 * t + 4603) < 8192 * t + 4603 ∧ T^[k] (8192 * t + 4603) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4603 12288 6905 t (by decide),
    Function.iterate_succ_apply, sm 12288 6905 18432 10358 t (by decide),
    Function.iterate_succ_apply, sd 18432 10358 9216 5179 t (by decide),
    Function.iterate_succ_apply, sm 9216 5179 13824 7769 t (by decide),
    Function.iterate_succ_apply, sm 13824 7769 20736 11654 t (by decide),
    Function.iterate_succ_apply, sd 20736 11654 10368 5827 t (by decide),
    Function.iterate_succ_apply, sm 10368 5827 15552 8741 t (by decide),
    Function.iterate_succ_apply, sm 15552 8741 23328 13112 t (by decide),
    Function.iterate_succ_apply, sd 23328 13112 11664 6556 t (by decide),
    Function.iterate_succ_apply, sd 11664 6556 5832 3278 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4603 (n : ℕ) (h : n % 8192 = 4603) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4603 (n / 8192)
  rw [show 8192 * (n / 8192) + 4603 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4671 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4671) ∧ T^[k] (8192 * t + 4671) < 8192 * t + 4671 ∧ T^[k] (8192 * t + 4671) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4671 12288 7007 t (by decide),
    Function.iterate_succ_apply, sm 12288 7007 18432 10511 t (by decide),
    Function.iterate_succ_apply, sm 18432 10511 27648 15767 t (by decide),
    Function.iterate_succ_apply, sm 27648 15767 41472 23651 t (by decide),
    Function.iterate_succ_apply, sm 41472 23651 62208 35477 t (by decide),
    Function.iterate_succ_apply, sm 62208 35477 93312 53216 t (by decide),
    Function.iterate_succ_apply, sd 93312 53216 46656 26608 t (by decide),
    Function.iterate_succ_apply, sd 46656 26608 23328 13304 t (by decide),
    Function.iterate_succ_apply, sd 23328 13304 11664 6652 t (by decide),
    Function.iterate_succ_apply, sd 11664 6652 5832 3326 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4671 (n : ℕ) (h : n % 8192 = 4671) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4671 (n / 8192)
  rw [show 8192 * (n / 8192) + 4671 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4679 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4679) ∧ T^[k] (8192 * t + 4679) < 8192 * t + 4679 ∧ T^[k] (8192 * t + 4679) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4679 12288 7019 t (by decide),
    Function.iterate_succ_apply, sm 12288 7019 18432 10529 t (by decide),
    Function.iterate_succ_apply, sm 18432 10529 27648 15794 t (by decide),
    Function.iterate_succ_apply, sd 27648 15794 13824 7897 t (by decide),
    Function.iterate_succ_apply, sm 13824 7897 20736 11846 t (by decide),
    Function.iterate_succ_apply, sd 20736 11846 10368 5923 t (by decide),
    Function.iterate_succ_apply, sm 10368 5923 15552 8885 t (by decide),
    Function.iterate_succ_apply, sm 15552 8885 23328 13328 t (by decide),
    Function.iterate_succ_apply, sd 23328 13328 11664 6664 t (by decide),
    Function.iterate_succ_apply, sd 11664 6664 5832 3332 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4679 (n : ℕ) (h : n % 8192 = 4679) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4679 (n / 8192)
  rw [show 8192 * (n / 8192) + 4679 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4711 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4711) ∧ T^[k] (8192 * t + 4711) < 8192 * t + 4711 ∧ T^[k] (8192 * t + 4711) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4711 12288 7067 t (by decide),
    Function.iterate_succ_apply, sm 12288 7067 18432 10601 t (by decide),
    Function.iterate_succ_apply, sm 18432 10601 27648 15902 t (by decide),
    Function.iterate_succ_apply, sd 27648 15902 13824 7951 t (by decide),
    Function.iterate_succ_apply, sm 13824 7951 20736 11927 t (by decide),
    Function.iterate_succ_apply, sm 20736 11927 31104 17891 t (by decide),
    Function.iterate_succ_apply, sm 31104 17891 46656 26837 t (by decide),
    Function.iterate_succ_apply, sm 46656 26837 69984 40256 t (by decide),
    Function.iterate_succ_apply, sd 69984 40256 34992 20128 t (by decide),
    Function.iterate_succ_apply, sd 34992 20128 17496 10064 t (by decide),
    Function.iterate_succ_apply, sd 17496 10064 8748 5032 t (by decide),
    Function.iterate_succ_apply, sd 8748 5032 4374 2516 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4711 (n : ℕ) (h : n % 8192 = 4711) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4711 (n / 8192)
  rw [show 8192 * (n / 8192) + 4711 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4831 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4831) ∧ T^[k] (8192 * t + 4831) < 8192 * t + 4831 ∧ T^[k] (8192 * t + 4831) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4831 12288 7247 t (by decide),
    Function.iterate_succ_apply, sm 12288 7247 18432 10871 t (by decide),
    Function.iterate_succ_apply, sm 18432 10871 27648 16307 t (by decide),
    Function.iterate_succ_apply, sm 27648 16307 41472 24461 t (by decide),
    Function.iterate_succ_apply, sm 41472 24461 62208 36692 t (by decide),
    Function.iterate_succ_apply, sd 62208 36692 31104 18346 t (by decide),
    Function.iterate_succ_apply, sd 31104 18346 15552 9173 t (by decide),
    Function.iterate_succ_apply, sm 15552 9173 23328 13760 t (by decide),
    Function.iterate_succ_apply, sd 23328 13760 11664 6880 t (by decide),
    Function.iterate_succ_apply, sd 11664 6880 5832 3440 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4831 (n : ℕ) (h : n % 8192 = 4831) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4831 (n / 8192)
  rw [show 8192 * (n / 8192) + 4831 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4859 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4859) ∧ T^[k] (8192 * t + 4859) < 8192 * t + 4859 ∧ T^[k] (8192 * t + 4859) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4859 12288 7289 t (by decide),
    Function.iterate_succ_apply, sm 12288 7289 18432 10934 t (by decide),
    Function.iterate_succ_apply, sd 18432 10934 9216 5467 t (by decide),
    Function.iterate_succ_apply, sm 9216 5467 13824 8201 t (by decide),
    Function.iterate_succ_apply, sm 13824 8201 20736 12302 t (by decide),
    Function.iterate_succ_apply, sd 20736 12302 10368 6151 t (by decide),
    Function.iterate_succ_apply, sm 10368 6151 15552 9227 t (by decide),
    Function.iterate_succ_apply, sm 15552 9227 23328 13841 t (by decide),
    Function.iterate_succ_apply, sm 23328 13841 34992 20762 t (by decide),
    Function.iterate_succ_apply, sd 34992 20762 17496 10381 t (by decide),
    Function.iterate_succ_apply, sm 17496 10381 26244 15572 t (by decide),
    Function.iterate_succ_apply, sd 26244 15572 13122 7786 t (by decide),
    Function.iterate_succ_apply, sd 13122 7786 6561 3893 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4859 (n : ℕ) (h : n % 8192 = 4859) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4859 (n / 8192)
  rw [show 8192 * (n / 8192) + 4859 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4911 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4911) ∧ T^[k] (8192 * t + 4911) < 8192 * t + 4911 ∧ T^[k] (8192 * t + 4911) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4911 12288 7367 t (by decide),
    Function.iterate_succ_apply, sm 12288 7367 18432 11051 t (by decide),
    Function.iterate_succ_apply, sm 18432 11051 27648 16577 t (by decide),
    Function.iterate_succ_apply, sm 27648 16577 41472 24866 t (by decide),
    Function.iterate_succ_apply, sd 41472 24866 20736 12433 t (by decide),
    Function.iterate_succ_apply, sm 20736 12433 31104 18650 t (by decide),
    Function.iterate_succ_apply, sd 31104 18650 15552 9325 t (by decide),
    Function.iterate_succ_apply, sm 15552 9325 23328 13988 t (by decide),
    Function.iterate_succ_apply, sd 23328 13988 11664 6994 t (by decide),
    Function.iterate_succ_apply, sd 11664 6994 5832 3497 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4911 (n : ℕ) (h : n % 8192 = 4911) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4911 (n / 8192)
  rw [show 8192 * (n / 8192) + 4911 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4927 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4927) ∧ T^[k] (8192 * t + 4927) < 8192 * t + 4927 ∧ T^[k] (8192 * t + 4927) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4927 12288 7391 t (by decide),
    Function.iterate_succ_apply, sm 12288 7391 18432 11087 t (by decide),
    Function.iterate_succ_apply, sm 18432 11087 27648 16631 t (by decide),
    Function.iterate_succ_apply, sm 27648 16631 41472 24947 t (by decide),
    Function.iterate_succ_apply, sm 41472 24947 62208 37421 t (by decide),
    Function.iterate_succ_apply, sm 62208 37421 93312 56132 t (by decide),
    Function.iterate_succ_apply, sd 93312 56132 46656 28066 t (by decide),
    Function.iterate_succ_apply, sd 46656 28066 23328 14033 t (by decide),
    Function.iterate_succ_apply, sm 23328 14033 34992 21050 t (by decide),
    Function.iterate_succ_apply, sd 34992 21050 17496 10525 t (by decide),
    Function.iterate_succ_apply, sm 17496 10525 26244 15788 t (by decide),
    Function.iterate_succ_apply, sd 26244 15788 13122 7894 t (by decide),
    Function.iterate_succ_apply, sd 13122 7894 6561 3947 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4927 (n : ℕ) (h : n % 8192 = 4927) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4927 (n / 8192)
  rw [show 8192 * (n / 8192) + 4927 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4955 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4955) ∧ T^[k] (8192 * t + 4955) < 8192 * t + 4955 ∧ T^[k] (8192 * t + 4955) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4955 12288 7433 t (by decide),
    Function.iterate_succ_apply, sm 12288 7433 18432 11150 t (by decide),
    Function.iterate_succ_apply, sd 18432 11150 9216 5575 t (by decide),
    Function.iterate_succ_apply, sm 9216 5575 13824 8363 t (by decide),
    Function.iterate_succ_apply, sm 13824 8363 20736 12545 t (by decide),
    Function.iterate_succ_apply, sm 20736 12545 31104 18818 t (by decide),
    Function.iterate_succ_apply, sd 31104 18818 15552 9409 t (by decide),
    Function.iterate_succ_apply, sm 15552 9409 23328 14114 t (by decide),
    Function.iterate_succ_apply, sd 23328 14114 11664 7057 t (by decide),
    Function.iterate_succ_apply, sm 11664 7057 17496 10586 t (by decide),
    Function.iterate_succ_apply, sd 17496 10586 8748 5293 t (by decide),
    Function.iterate_succ_apply, sm 8748 5293 13122 7940 t (by decide),
    Function.iterate_succ_apply, sd 13122 7940 6561 3970 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4955 (n : ℕ) (h : n % 8192 = 4955) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4955 (n / 8192)
  rw [show 8192 * (n / 8192) + 4955 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d4975 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 4975) ∧ T^[k] (8192 * t + 4975) < 8192 * t + 4975 ∧ T^[k] (8192 * t + 4975) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4975 12288 7463 t (by decide),
    Function.iterate_succ_apply, sm 12288 7463 18432 11195 t (by decide),
    Function.iterate_succ_apply, sm 18432 11195 27648 16793 t (by decide),
    Function.iterate_succ_apply, sm 27648 16793 41472 25190 t (by decide),
    Function.iterate_succ_apply, sd 41472 25190 20736 12595 t (by decide),
    Function.iterate_succ_apply, sm 20736 12595 31104 18893 t (by decide),
    Function.iterate_succ_apply, sm 31104 18893 46656 28340 t (by decide),
    Function.iterate_succ_apply, sd 46656 28340 23328 14170 t (by decide),
    Function.iterate_succ_apply, sd 23328 14170 11664 7085 t (by decide),
    Function.iterate_succ_apply, sm 11664 7085 17496 10628 t (by decide),
    Function.iterate_succ_apply, sd 17496 10628 8748 5314 t (by decide),
    Function.iterate_succ_apply, sd 8748 5314 4374 2657 t (by decide), Function.iterate_zero_apply]
  omega

lemma e4975 (n : ℕ) (h : n % 8192 = 4975) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d4975 (n / 8192)
  rw [show 8192 * (n / 8192) + 4975 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5019 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5019) ∧ T^[k] (8192 * t + 5019) < 8192 * t + 5019 ∧ T^[k] (8192 * t + 5019) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5019 12288 7529 t (by decide),
    Function.iterate_succ_apply, sm 12288 7529 18432 11294 t (by decide),
    Function.iterate_succ_apply, sd 18432 11294 9216 5647 t (by decide),
    Function.iterate_succ_apply, sm 9216 5647 13824 8471 t (by decide),
    Function.iterate_succ_apply, sm 13824 8471 20736 12707 t (by decide),
    Function.iterate_succ_apply, sm 20736 12707 31104 19061 t (by decide),
    Function.iterate_succ_apply, sm 31104 19061 46656 28592 t (by decide),
    Function.iterate_succ_apply, sd 46656 28592 23328 14296 t (by decide),
    Function.iterate_succ_apply, sd 23328 14296 11664 7148 t (by decide),
    Function.iterate_succ_apply, sd 11664 7148 5832 3574 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5019 (n : ℕ) (h : n % 8192 = 5019) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5019 (n / 8192)
  rw [show 8192 * (n / 8192) + 5019 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5023 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5023) ∧ T^[k] (8192 * t + 5023) < 8192 * t + 5023 ∧ T^[k] (8192 * t + 5023) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5023 12288 7535 t (by decide),
    Function.iterate_succ_apply, sm 12288 7535 18432 11303 t (by decide),
    Function.iterate_succ_apply, sm 18432 11303 27648 16955 t (by decide),
    Function.iterate_succ_apply, sm 27648 16955 41472 25433 t (by decide),
    Function.iterate_succ_apply, sm 41472 25433 62208 38150 t (by decide),
    Function.iterate_succ_apply, sd 62208 38150 31104 19075 t (by decide),
    Function.iterate_succ_apply, sm 31104 19075 46656 28613 t (by decide),
    Function.iterate_succ_apply, sm 46656 28613 69984 42920 t (by decide),
    Function.iterate_succ_apply, sd 69984 42920 34992 21460 t (by decide),
    Function.iterate_succ_apply, sd 34992 21460 17496 10730 t (by decide),
    Function.iterate_succ_apply, sd 17496 10730 8748 5365 t (by decide),
    Function.iterate_succ_apply, sm 8748 5365 13122 8048 t (by decide),
    Function.iterate_succ_apply, sd 13122 8048 6561 4024 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5023 (n : ℕ) (h : n % 8192 = 5023) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5023 (n / 8192)
  rw [show 8192 * (n / 8192) + 5023 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5031 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5031) ∧ T^[k] (8192 * t + 5031) < 8192 * t + 5031 ∧ T^[k] (8192 * t + 5031) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5031 12288 7547 t (by decide),
    Function.iterate_succ_apply, sm 12288 7547 18432 11321 t (by decide),
    Function.iterate_succ_apply, sm 18432 11321 27648 16982 t (by decide),
    Function.iterate_succ_apply, sd 27648 16982 13824 8491 t (by decide),
    Function.iterate_succ_apply, sm 13824 8491 20736 12737 t (by decide),
    Function.iterate_succ_apply, sm 20736 12737 31104 19106 t (by decide),
    Function.iterate_succ_apply, sd 31104 19106 15552 9553 t (by decide),
    Function.iterate_succ_apply, sm 15552 9553 23328 14330 t (by decide),
    Function.iterate_succ_apply, sd 23328 14330 11664 7165 t (by decide),
    Function.iterate_succ_apply, sm 11664 7165 17496 10748 t (by decide),
    Function.iterate_succ_apply, sd 17496 10748 8748 5374 t (by decide),
    Function.iterate_succ_apply, sd 8748 5374 4374 2687 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5031 (n : ℕ) (h : n % 8192 = 5031) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5031 (n / 8192)
  rw [show 8192 * (n / 8192) + 5031 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5071 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5071) ∧ T^[k] (8192 * t + 5071) < 8192 * t + 5071 ∧ T^[k] (8192 * t + 5071) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5071 12288 7607 t (by decide),
    Function.iterate_succ_apply, sm 12288 7607 18432 11411 t (by decide),
    Function.iterate_succ_apply, sm 18432 11411 27648 17117 t (by decide),
    Function.iterate_succ_apply, sm 27648 17117 41472 25676 t (by decide),
    Function.iterate_succ_apply, sd 41472 25676 20736 12838 t (by decide),
    Function.iterate_succ_apply, sd 20736 12838 10368 6419 t (by decide),
    Function.iterate_succ_apply, sm 10368 6419 15552 9629 t (by decide),
    Function.iterate_succ_apply, sm 15552 9629 23328 14444 t (by decide),
    Function.iterate_succ_apply, sd 23328 14444 11664 7222 t (by decide),
    Function.iterate_succ_apply, sd 11664 7222 5832 3611 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5071 (n : ℕ) (h : n % 8192 = 5071) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5071 (n / 8192)
  rw [show 8192 * (n / 8192) + 5071 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5095 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5095) ∧ T^[k] (8192 * t + 5095) < 8192 * t + 5095 ∧ T^[k] (8192 * t + 5095) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5095 12288 7643 t (by decide),
    Function.iterate_succ_apply, sm 12288 7643 18432 11465 t (by decide),
    Function.iterate_succ_apply, sm 18432 11465 27648 17198 t (by decide),
    Function.iterate_succ_apply, sd 27648 17198 13824 8599 t (by decide),
    Function.iterate_succ_apply, sm 13824 8599 20736 12899 t (by decide),
    Function.iterate_succ_apply, sm 20736 12899 31104 19349 t (by decide),
    Function.iterate_succ_apply, sm 31104 19349 46656 29024 t (by decide),
    Function.iterate_succ_apply, sd 46656 29024 23328 14512 t (by decide),
    Function.iterate_succ_apply, sd 23328 14512 11664 7256 t (by decide),
    Function.iterate_succ_apply, sd 11664 7256 5832 3628 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5095 (n : ℕ) (h : n % 8192 = 5095) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5095 (n / 8192)
  rw [show 8192 * (n / 8192) + 5095 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5103 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5103) ∧ T^[k] (8192 * t + 5103) < 8192 * t + 5103 ∧ T^[k] (8192 * t + 5103) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5103 12288 7655 t (by decide),
    Function.iterate_succ_apply, sm 12288 7655 18432 11483 t (by decide),
    Function.iterate_succ_apply, sm 18432 11483 27648 17225 t (by decide),
    Function.iterate_succ_apply, sm 27648 17225 41472 25838 t (by decide),
    Function.iterate_succ_apply, sd 41472 25838 20736 12919 t (by decide),
    Function.iterate_succ_apply, sm 20736 12919 31104 19379 t (by decide),
    Function.iterate_succ_apply, sm 31104 19379 46656 29069 t (by decide),
    Function.iterate_succ_apply, sm 46656 29069 69984 43604 t (by decide),
    Function.iterate_succ_apply, sd 69984 43604 34992 21802 t (by decide),
    Function.iterate_succ_apply, sd 34992 21802 17496 10901 t (by decide),
    Function.iterate_succ_apply, sm 17496 10901 26244 16352 t (by decide),
    Function.iterate_succ_apply, sd 26244 16352 13122 8176 t (by decide),
    Function.iterate_succ_apply, sd 13122 8176 6561 4088 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5103 (n : ℕ) (h : n % 8192 = 5103) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5103 (n / 8192)
  rw [show 8192 * (n / 8192) + 5103 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5115 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5115) ∧ T^[k] (8192 * t + 5115) < 8192 * t + 5115 ∧ T^[k] (8192 * t + 5115) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5115 12288 7673 t (by decide),
    Function.iterate_succ_apply, sm 12288 7673 18432 11510 t (by decide),
    Function.iterate_succ_apply, sd 18432 11510 9216 5755 t (by decide),
    Function.iterate_succ_apply, sm 9216 5755 13824 8633 t (by decide),
    Function.iterate_succ_apply, sm 13824 8633 20736 12950 t (by decide),
    Function.iterate_succ_apply, sd 20736 12950 10368 6475 t (by decide),
    Function.iterate_succ_apply, sm 10368 6475 15552 9713 t (by decide),
    Function.iterate_succ_apply, sm 15552 9713 23328 14570 t (by decide),
    Function.iterate_succ_apply, sd 23328 14570 11664 7285 t (by decide),
    Function.iterate_succ_apply, sm 11664 7285 17496 10928 t (by decide),
    Function.iterate_succ_apply, sd 17496 10928 8748 5464 t (by decide),
    Function.iterate_succ_apply, sd 8748 5464 4374 2732 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5115 (n : ℕ) (h : n % 8192 = 5115) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5115 (n / 8192)
  rw [show 8192 * (n / 8192) + 5115 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5183 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5183) ∧ T^[k] (8192 * t + 5183) < 8192 * t + 5183 ∧ T^[k] (8192 * t + 5183) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5183 12288 7775 t (by decide),
    Function.iterate_succ_apply, sm 12288 7775 18432 11663 t (by decide),
    Function.iterate_succ_apply, sm 18432 11663 27648 17495 t (by decide),
    Function.iterate_succ_apply, sm 27648 17495 41472 26243 t (by decide),
    Function.iterate_succ_apply, sm 41472 26243 62208 39365 t (by decide),
    Function.iterate_succ_apply, sm 62208 39365 93312 59048 t (by decide),
    Function.iterate_succ_apply, sd 93312 59048 46656 29524 t (by decide),
    Function.iterate_succ_apply, sd 46656 29524 23328 14762 t (by decide),
    Function.iterate_succ_apply, sd 23328 14762 11664 7381 t (by decide),
    Function.iterate_succ_apply, sm 11664 7381 17496 11072 t (by decide),
    Function.iterate_succ_apply, sd 17496 11072 8748 5536 t (by decide),
    Function.iterate_succ_apply, sd 8748 5536 4374 2768 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5183 (n : ℕ) (h : n % 8192 = 5183) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5183 (n / 8192)
  rw [show 8192 * (n / 8192) + 5183 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5191 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5191) ∧ T^[k] (8192 * t + 5191) < 8192 * t + 5191 ∧ T^[k] (8192 * t + 5191) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5191 12288 7787 t (by decide),
    Function.iterate_succ_apply, sm 12288 7787 18432 11681 t (by decide),
    Function.iterate_succ_apply, sm 18432 11681 27648 17522 t (by decide),
    Function.iterate_succ_apply, sd 27648 17522 13824 8761 t (by decide),
    Function.iterate_succ_apply, sm 13824 8761 20736 13142 t (by decide),
    Function.iterate_succ_apply, sd 20736 13142 10368 6571 t (by decide),
    Function.iterate_succ_apply, sm 10368 6571 15552 9857 t (by decide),
    Function.iterate_succ_apply, sm 15552 9857 23328 14786 t (by decide),
    Function.iterate_succ_apply, sd 23328 14786 11664 7393 t (by decide),
    Function.iterate_succ_apply, sm 11664 7393 17496 11090 t (by decide),
    Function.iterate_succ_apply, sd 17496 11090 8748 5545 t (by decide),
    Function.iterate_succ_apply, sm 8748 5545 13122 8318 t (by decide),
    Function.iterate_succ_apply, sd 13122 8318 6561 4159 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5191 (n : ℕ) (h : n % 8192 = 5191) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5191 (n / 8192)
  rw [show 8192 * (n / 8192) + 5191 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5275 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5275) ∧ T^[k] (8192 * t + 5275) < 8192 * t + 5275 ∧ T^[k] (8192 * t + 5275) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5275 12288 7913 t (by decide),
    Function.iterate_succ_apply, sm 12288 7913 18432 11870 t (by decide),
    Function.iterate_succ_apply, sd 18432 11870 9216 5935 t (by decide),
    Function.iterate_succ_apply, sm 9216 5935 13824 8903 t (by decide),
    Function.iterate_succ_apply, sm 13824 8903 20736 13355 t (by decide),
    Function.iterate_succ_apply, sm 20736 13355 31104 20033 t (by decide),
    Function.iterate_succ_apply, sm 31104 20033 46656 30050 t (by decide),
    Function.iterate_succ_apply, sd 46656 30050 23328 15025 t (by decide),
    Function.iterate_succ_apply, sm 23328 15025 34992 22538 t (by decide),
    Function.iterate_succ_apply, sd 34992 22538 17496 11269 t (by decide),
    Function.iterate_succ_apply, sm 17496 11269 26244 16904 t (by decide),
    Function.iterate_succ_apply, sd 26244 16904 13122 8452 t (by decide),
    Function.iterate_succ_apply, sd 13122 8452 6561 4226 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5275 (n : ℕ) (h : n % 8192 = 5275) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5275 (n / 8192)
  rw [show 8192 * (n / 8192) + 5275 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5327 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5327) ∧ T^[k] (8192 * t + 5327) < 8192 * t + 5327 ∧ T^[k] (8192 * t + 5327) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5327 12288 7991 t (by decide),
    Function.iterate_succ_apply, sm 12288 7991 18432 11987 t (by decide),
    Function.iterate_succ_apply, sm 18432 11987 27648 17981 t (by decide),
    Function.iterate_succ_apply, sm 27648 17981 41472 26972 t (by decide),
    Function.iterate_succ_apply, sd 41472 26972 20736 13486 t (by decide),
    Function.iterate_succ_apply, sd 20736 13486 10368 6743 t (by decide),
    Function.iterate_succ_apply, sm 10368 6743 15552 10115 t (by decide),
    Function.iterate_succ_apply, sm 15552 10115 23328 15173 t (by decide),
    Function.iterate_succ_apply, sm 23328 15173 34992 22760 t (by decide),
    Function.iterate_succ_apply, sd 34992 22760 17496 11380 t (by decide),
    Function.iterate_succ_apply, sd 17496 11380 8748 5690 t (by decide),
    Function.iterate_succ_apply, sd 8748 5690 4374 2845 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5327 (n : ℕ) (h : n % 8192 = 5327) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5327 (n / 8192)
  rw [show 8192 * (n / 8192) + 5327 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5371 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5371) ∧ T^[k] (8192 * t + 5371) < 8192 * t + 5371 ∧ T^[k] (8192 * t + 5371) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5371 12288 8057 t (by decide),
    Function.iterate_succ_apply, sm 12288 8057 18432 12086 t (by decide),
    Function.iterate_succ_apply, sd 18432 12086 9216 6043 t (by decide),
    Function.iterate_succ_apply, sm 9216 6043 13824 9065 t (by decide),
    Function.iterate_succ_apply, sm 13824 9065 20736 13598 t (by decide),
    Function.iterate_succ_apply, sd 20736 13598 10368 6799 t (by decide),
    Function.iterate_succ_apply, sm 10368 6799 15552 10199 t (by decide),
    Function.iterate_succ_apply, sm 15552 10199 23328 15299 t (by decide),
    Function.iterate_succ_apply, sm 23328 15299 34992 22949 t (by decide),
    Function.iterate_succ_apply, sm 34992 22949 52488 34424 t (by decide),
    Function.iterate_succ_apply, sd 52488 34424 26244 17212 t (by decide),
    Function.iterate_succ_apply, sd 26244 17212 13122 8606 t (by decide),
    Function.iterate_succ_apply, sd 13122 8606 6561 4303 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5371 (n : ℕ) (h : n % 8192 = 5371) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5371 (n / 8192)
  rw [show 8192 * (n / 8192) + 5371 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5407 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5407) ∧ T^[k] (8192 * t + 5407) < 8192 * t + 5407 ∧ T^[k] (8192 * t + 5407) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5407 12288 8111 t (by decide),
    Function.iterate_succ_apply, sm 12288 8111 18432 12167 t (by decide),
    Function.iterate_succ_apply, sm 18432 12167 27648 18251 t (by decide),
    Function.iterate_succ_apply, sm 27648 18251 41472 27377 t (by decide),
    Function.iterate_succ_apply, sm 41472 27377 62208 41066 t (by decide),
    Function.iterate_succ_apply, sd 62208 41066 31104 20533 t (by decide),
    Function.iterate_succ_apply, sm 31104 20533 46656 30800 t (by decide),
    Function.iterate_succ_apply, sd 46656 30800 23328 15400 t (by decide),
    Function.iterate_succ_apply, sd 23328 15400 11664 7700 t (by decide),
    Function.iterate_succ_apply, sd 11664 7700 5832 3850 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5407 (n : ℕ) (h : n % 8192 = 5407) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5407 (n / 8192)
  rw [show 8192 * (n / 8192) + 5407 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5439 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5439) ∧ T^[k] (8192 * t + 5439) < 8192 * t + 5439 ∧ T^[k] (8192 * t + 5439) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5439 12288 8159 t (by decide),
    Function.iterate_succ_apply, sm 12288 8159 18432 12239 t (by decide),
    Function.iterate_succ_apply, sm 18432 12239 27648 18359 t (by decide),
    Function.iterate_succ_apply, sm 27648 18359 41472 27539 t (by decide),
    Function.iterate_succ_apply, sm 41472 27539 62208 41309 t (by decide),
    Function.iterate_succ_apply, sm 62208 41309 93312 61964 t (by decide),
    Function.iterate_succ_apply, sd 93312 61964 46656 30982 t (by decide),
    Function.iterate_succ_apply, sd 46656 30982 23328 15491 t (by decide),
    Function.iterate_succ_apply, sm 23328 15491 34992 23237 t (by decide),
    Function.iterate_succ_apply, sm 34992 23237 52488 34856 t (by decide),
    Function.iterate_succ_apply, sd 52488 34856 26244 17428 t (by decide),
    Function.iterate_succ_apply, sd 26244 17428 13122 8714 t (by decide),
    Function.iterate_succ_apply, sd 13122 8714 6561 4357 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5439 (n : ℕ) (h : n % 8192 = 5439) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5439 (n / 8192)
  rw [show 8192 * (n / 8192) + 5439 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5467 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5467) ∧ T^[k] (8192 * t + 5467) < 8192 * t + 5467 ∧ T^[k] (8192 * t + 5467) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5467 12288 8201 t (by decide),
    Function.iterate_succ_apply, sm 12288 8201 18432 12302 t (by decide),
    Function.iterate_succ_apply, sd 18432 12302 9216 6151 t (by decide),
    Function.iterate_succ_apply, sm 9216 6151 13824 9227 t (by decide),
    Function.iterate_succ_apply, sm 13824 9227 20736 13841 t (by decide),
    Function.iterate_succ_apply, sm 20736 13841 31104 20762 t (by decide),
    Function.iterate_succ_apply, sd 31104 20762 15552 10381 t (by decide),
    Function.iterate_succ_apply, sm 15552 10381 23328 15572 t (by decide),
    Function.iterate_succ_apply, sd 23328 15572 11664 7786 t (by decide),
    Function.iterate_succ_apply, sd 11664 7786 5832 3893 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5467 (n : ℕ) (h : n % 8192 = 5467) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5467 (n / 8192)
  rw [show 8192 * (n / 8192) + 5467 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5487 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5487) ∧ T^[k] (8192 * t + 5487) < 8192 * t + 5487 ∧ T^[k] (8192 * t + 5487) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5487 12288 8231 t (by decide),
    Function.iterate_succ_apply, sm 12288 8231 18432 12347 t (by decide),
    Function.iterate_succ_apply, sm 18432 12347 27648 18521 t (by decide),
    Function.iterate_succ_apply, sm 27648 18521 41472 27782 t (by decide),
    Function.iterate_succ_apply, sd 41472 27782 20736 13891 t (by decide),
    Function.iterate_succ_apply, sm 20736 13891 31104 20837 t (by decide),
    Function.iterate_succ_apply, sm 31104 20837 46656 31256 t (by decide),
    Function.iterate_succ_apply, sd 46656 31256 23328 15628 t (by decide),
    Function.iterate_succ_apply, sd 23328 15628 11664 7814 t (by decide),
    Function.iterate_succ_apply, sd 11664 7814 5832 3907 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5487 (n : ℕ) (h : n % 8192 = 5487) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5487 (n / 8192)
  rw [show 8192 * (n / 8192) + 5487 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5531 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5531) ∧ T^[k] (8192 * t + 5531) < 8192 * t + 5531 ∧ T^[k] (8192 * t + 5531) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5531 12288 8297 t (by decide),
    Function.iterate_succ_apply, sm 12288 8297 18432 12446 t (by decide),
    Function.iterate_succ_apply, sd 18432 12446 9216 6223 t (by decide),
    Function.iterate_succ_apply, sm 9216 6223 13824 9335 t (by decide),
    Function.iterate_succ_apply, sm 13824 9335 20736 14003 t (by decide),
    Function.iterate_succ_apply, sm 20736 14003 31104 21005 t (by decide),
    Function.iterate_succ_apply, sm 31104 21005 46656 31508 t (by decide),
    Function.iterate_succ_apply, sd 46656 31508 23328 15754 t (by decide),
    Function.iterate_succ_apply, sd 23328 15754 11664 7877 t (by decide),
    Function.iterate_succ_apply, sm 11664 7877 17496 11816 t (by decide),
    Function.iterate_succ_apply, sd 17496 11816 8748 5908 t (by decide),
    Function.iterate_succ_apply, sd 8748 5908 4374 2954 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5531 (n : ℕ) (h : n % 8192 = 5531) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5531 (n / 8192)
  rw [show 8192 * (n / 8192) + 5531 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5543 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5543) ∧ T^[k] (8192 * t + 5543) < 8192 * t + 5543 ∧ T^[k] (8192 * t + 5543) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5543 12288 8315 t (by decide),
    Function.iterate_succ_apply, sm 12288 8315 18432 12473 t (by decide),
    Function.iterate_succ_apply, sm 18432 12473 27648 18710 t (by decide),
    Function.iterate_succ_apply, sd 27648 18710 13824 9355 t (by decide),
    Function.iterate_succ_apply, sm 13824 9355 20736 14033 t (by decide),
    Function.iterate_succ_apply, sm 20736 14033 31104 21050 t (by decide),
    Function.iterate_succ_apply, sd 31104 21050 15552 10525 t (by decide),
    Function.iterate_succ_apply, sm 15552 10525 23328 15788 t (by decide),
    Function.iterate_succ_apply, sd 23328 15788 11664 7894 t (by decide),
    Function.iterate_succ_apply, sd 11664 7894 5832 3947 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5543 (n : ℕ) (h : n % 8192 = 5543) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5543 (n / 8192)
  rw [show 8192 * (n / 8192) + 5543 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5607 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5607) ∧ T^[k] (8192 * t + 5607) < 8192 * t + 5607 ∧ T^[k] (8192 * t + 5607) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5607 12288 8411 t (by decide),
    Function.iterate_succ_apply, sm 12288 8411 18432 12617 t (by decide),
    Function.iterate_succ_apply, sm 18432 12617 27648 18926 t (by decide),
    Function.iterate_succ_apply, sd 27648 18926 13824 9463 t (by decide),
    Function.iterate_succ_apply, sm 13824 9463 20736 14195 t (by decide),
    Function.iterate_succ_apply, sm 20736 14195 31104 21293 t (by decide),
    Function.iterate_succ_apply, sm 31104 21293 46656 31940 t (by decide),
    Function.iterate_succ_apply, sd 46656 31940 23328 15970 t (by decide),
    Function.iterate_succ_apply, sd 23328 15970 11664 7985 t (by decide),
    Function.iterate_succ_apply, sm 11664 7985 17496 11978 t (by decide),
    Function.iterate_succ_apply, sd 17496 11978 8748 5989 t (by decide),
    Function.iterate_succ_apply, sm 8748 5989 13122 8984 t (by decide),
    Function.iterate_succ_apply, sd 13122 8984 6561 4492 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5607 (n : ℕ) (h : n % 8192 = 5607) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5607 (n / 8192)
  rw [show 8192 * (n / 8192) + 5607 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5615 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5615) ∧ T^[k] (8192 * t + 5615) < 8192 * t + 5615 ∧ T^[k] (8192 * t + 5615) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5615 12288 8423 t (by decide),
    Function.iterate_succ_apply, sm 12288 8423 18432 12635 t (by decide),
    Function.iterate_succ_apply, sm 18432 12635 27648 18953 t (by decide),
    Function.iterate_succ_apply, sm 27648 18953 41472 28430 t (by decide),
    Function.iterate_succ_apply, sd 41472 28430 20736 14215 t (by decide),
    Function.iterate_succ_apply, sm 20736 14215 31104 21323 t (by decide),
    Function.iterate_succ_apply, sm 31104 21323 46656 31985 t (by decide),
    Function.iterate_succ_apply, sm 46656 31985 69984 47978 t (by decide),
    Function.iterate_succ_apply, sd 69984 47978 34992 23989 t (by decide),
    Function.iterate_succ_apply, sm 34992 23989 52488 35984 t (by decide),
    Function.iterate_succ_apply, sd 52488 35984 26244 17992 t (by decide),
    Function.iterate_succ_apply, sd 26244 17992 13122 8996 t (by decide),
    Function.iterate_succ_apply, sd 13122 8996 6561 4498 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5615 (n : ℕ) (h : n % 8192 = 5615) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5615 (n / 8192)
  rw [show 8192 * (n / 8192) + 5615 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5627 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5627) ∧ T^[k] (8192 * t + 5627) < 8192 * t + 5627 ∧ T^[k] (8192 * t + 5627) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5627 12288 8441 t (by decide),
    Function.iterate_succ_apply, sm 12288 8441 18432 12662 t (by decide),
    Function.iterate_succ_apply, sd 18432 12662 9216 6331 t (by decide),
    Function.iterate_succ_apply, sm 9216 6331 13824 9497 t (by decide),
    Function.iterate_succ_apply, sm 13824 9497 20736 14246 t (by decide),
    Function.iterate_succ_apply, sd 20736 14246 10368 7123 t (by decide),
    Function.iterate_succ_apply, sm 10368 7123 15552 10685 t (by decide),
    Function.iterate_succ_apply, sm 15552 10685 23328 16028 t (by decide),
    Function.iterate_succ_apply, sd 23328 16028 11664 8014 t (by decide),
    Function.iterate_succ_apply, sd 11664 8014 5832 4007 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5627 (n : ℕ) (h : n % 8192 = 5627) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5627 (n / 8192)
  rw [show 8192 * (n / 8192) + 5627 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5695 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5695) ∧ T^[k] (8192 * t + 5695) < 8192 * t + 5695 ∧ T^[k] (8192 * t + 5695) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5695 12288 8543 t (by decide),
    Function.iterate_succ_apply, sm 12288 8543 18432 12815 t (by decide),
    Function.iterate_succ_apply, sm 18432 12815 27648 19223 t (by decide),
    Function.iterate_succ_apply, sm 27648 19223 41472 28835 t (by decide),
    Function.iterate_succ_apply, sm 41472 28835 62208 43253 t (by decide),
    Function.iterate_succ_apply, sm 62208 43253 93312 64880 t (by decide),
    Function.iterate_succ_apply, sd 93312 64880 46656 32440 t (by decide),
    Function.iterate_succ_apply, sd 46656 32440 23328 16220 t (by decide),
    Function.iterate_succ_apply, sd 23328 16220 11664 8110 t (by decide),
    Function.iterate_succ_apply, sd 11664 8110 5832 4055 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5695 (n : ℕ) (h : n % 8192 = 5695) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5695 (n / 8192)
  rw [show 8192 * (n / 8192) + 5695 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5703 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5703) ∧ T^[k] (8192 * t + 5703) < 8192 * t + 5703 ∧ T^[k] (8192 * t + 5703) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5703 12288 8555 t (by decide),
    Function.iterate_succ_apply, sm 12288 8555 18432 12833 t (by decide),
    Function.iterate_succ_apply, sm 18432 12833 27648 19250 t (by decide),
    Function.iterate_succ_apply, sd 27648 19250 13824 9625 t (by decide),
    Function.iterate_succ_apply, sm 13824 9625 20736 14438 t (by decide),
    Function.iterate_succ_apply, sd 20736 14438 10368 7219 t (by decide),
    Function.iterate_succ_apply, sm 10368 7219 15552 10829 t (by decide),
    Function.iterate_succ_apply, sm 15552 10829 23328 16244 t (by decide),
    Function.iterate_succ_apply, sd 23328 16244 11664 8122 t (by decide),
    Function.iterate_succ_apply, sd 11664 8122 5832 4061 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5703 (n : ℕ) (h : n % 8192 = 5703) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5703 (n / 8192)
  rw [show 8192 * (n / 8192) + 5703 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5723 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5723) ∧ T^[k] (8192 * t + 5723) < 8192 * t + 5723 ∧ T^[k] (8192 * t + 5723) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5723 12288 8585 t (by decide),
    Function.iterate_succ_apply, sm 12288 8585 18432 12878 t (by decide),
    Function.iterate_succ_apply, sd 18432 12878 9216 6439 t (by decide),
    Function.iterate_succ_apply, sm 9216 6439 13824 9659 t (by decide),
    Function.iterate_succ_apply, sm 13824 9659 20736 14489 t (by decide),
    Function.iterate_succ_apply, sm 20736 14489 31104 21734 t (by decide),
    Function.iterate_succ_apply, sd 31104 21734 15552 10867 t (by decide),
    Function.iterate_succ_apply, sm 15552 10867 23328 16301 t (by decide),
    Function.iterate_succ_apply, sm 23328 16301 34992 24452 t (by decide),
    Function.iterate_succ_apply, sd 34992 24452 17496 12226 t (by decide),
    Function.iterate_succ_apply, sd 17496 12226 8748 6113 t (by decide),
    Function.iterate_succ_apply, sm 8748 6113 13122 9170 t (by decide),
    Function.iterate_succ_apply, sd 13122 9170 6561 4585 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5723 (n : ℕ) (h : n % 8192 = 5723) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5723 (n / 8192)
  rw [show 8192 * (n / 8192) + 5723 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5743 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5743) ∧ T^[k] (8192 * t + 5743) < 8192 * t + 5743 ∧ T^[k] (8192 * t + 5743) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5743 12288 8615 t (by decide),
    Function.iterate_succ_apply, sm 12288 8615 18432 12923 t (by decide),
    Function.iterate_succ_apply, sm 18432 12923 27648 19385 t (by decide),
    Function.iterate_succ_apply, sm 27648 19385 41472 29078 t (by decide),
    Function.iterate_succ_apply, sd 41472 29078 20736 14539 t (by decide),
    Function.iterate_succ_apply, sm 20736 14539 31104 21809 t (by decide),
    Function.iterate_succ_apply, sm 31104 21809 46656 32714 t (by decide),
    Function.iterate_succ_apply, sd 46656 32714 23328 16357 t (by decide),
    Function.iterate_succ_apply, sm 23328 16357 34992 24536 t (by decide),
    Function.iterate_succ_apply, sd 34992 24536 17496 12268 t (by decide),
    Function.iterate_succ_apply, sd 17496 12268 8748 6134 t (by decide),
    Function.iterate_succ_apply, sd 8748 6134 4374 3067 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5743 (n : ℕ) (h : n % 8192 = 5743) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5743 (n / 8192)
  rw [show 8192 * (n / 8192) + 5743 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5787 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5787) ∧ T^[k] (8192 * t + 5787) < 8192 * t + 5787 ∧ T^[k] (8192 * t + 5787) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5787 12288 8681 t (by decide),
    Function.iterate_succ_apply, sm 12288 8681 18432 13022 t (by decide),
    Function.iterate_succ_apply, sd 18432 13022 9216 6511 t (by decide),
    Function.iterate_succ_apply, sm 9216 6511 13824 9767 t (by decide),
    Function.iterate_succ_apply, sm 13824 9767 20736 14651 t (by decide),
    Function.iterate_succ_apply, sm 20736 14651 31104 21977 t (by decide),
    Function.iterate_succ_apply, sm 31104 21977 46656 32966 t (by decide),
    Function.iterate_succ_apply, sd 46656 32966 23328 16483 t (by decide),
    Function.iterate_succ_apply, sm 23328 16483 34992 24725 t (by decide),
    Function.iterate_succ_apply, sm 34992 24725 52488 37088 t (by decide),
    Function.iterate_succ_apply, sd 52488 37088 26244 18544 t (by decide),
    Function.iterate_succ_apply, sd 26244 18544 13122 9272 t (by decide),
    Function.iterate_succ_apply, sd 13122 9272 6561 4636 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5787 (n : ℕ) (h : n % 8192 = 5787) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5787 (n / 8192)
  rw [show 8192 * (n / 8192) + 5787 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5799 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5799) ∧ T^[k] (8192 * t + 5799) < 8192 * t + 5799 ∧ T^[k] (8192 * t + 5799) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5799 12288 8699 t (by decide),
    Function.iterate_succ_apply, sm 12288 8699 18432 13049 t (by decide),
    Function.iterate_succ_apply, sm 18432 13049 27648 19574 t (by decide),
    Function.iterate_succ_apply, sd 27648 19574 13824 9787 t (by decide),
    Function.iterate_succ_apply, sm 13824 9787 20736 14681 t (by decide),
    Function.iterate_succ_apply, sm 20736 14681 31104 22022 t (by decide),
    Function.iterate_succ_apply, sd 31104 22022 15552 11011 t (by decide),
    Function.iterate_succ_apply, sm 15552 11011 23328 16517 t (by decide),
    Function.iterate_succ_apply, sm 23328 16517 34992 24776 t (by decide),
    Function.iterate_succ_apply, sd 34992 24776 17496 12388 t (by decide),
    Function.iterate_succ_apply, sd 17496 12388 8748 6194 t (by decide),
    Function.iterate_succ_apply, sd 8748 6194 4374 3097 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5799 (n : ℕ) (h : n % 8192 = 5799) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5799 (n / 8192)
  rw [show 8192 * (n / 8192) + 5799 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5855 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5855) ∧ T^[k] (8192 * t + 5855) < 8192 * t + 5855 ∧ T^[k] (8192 * t + 5855) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5855 12288 8783 t (by decide),
    Function.iterate_succ_apply, sm 12288 8783 18432 13175 t (by decide),
    Function.iterate_succ_apply, sm 18432 13175 27648 19763 t (by decide),
    Function.iterate_succ_apply, sm 27648 19763 41472 29645 t (by decide),
    Function.iterate_succ_apply, sm 41472 29645 62208 44468 t (by decide),
    Function.iterate_succ_apply, sd 62208 44468 31104 22234 t (by decide),
    Function.iterate_succ_apply, sd 31104 22234 15552 11117 t (by decide),
    Function.iterate_succ_apply, sm 15552 11117 23328 16676 t (by decide),
    Function.iterate_succ_apply, sd 23328 16676 11664 8338 t (by decide),
    Function.iterate_succ_apply, sd 11664 8338 5832 4169 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5855 (n : ℕ) (h : n % 8192 = 5855) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5855 (n / 8192)
  rw [show 8192 * (n / 8192) + 5855 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5871 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5871) ∧ T^[k] (8192 * t + 5871) < 8192 * t + 5871 ∧ T^[k] (8192 * t + 5871) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5871 12288 8807 t (by decide),
    Function.iterate_succ_apply, sm 12288 8807 18432 13211 t (by decide),
    Function.iterate_succ_apply, sm 18432 13211 27648 19817 t (by decide),
    Function.iterate_succ_apply, sm 27648 19817 41472 29726 t (by decide),
    Function.iterate_succ_apply, sd 41472 29726 20736 14863 t (by decide),
    Function.iterate_succ_apply, sm 20736 14863 31104 22295 t (by decide),
    Function.iterate_succ_apply, sm 31104 22295 46656 33443 t (by decide),
    Function.iterate_succ_apply, sm 46656 33443 69984 50165 t (by decide),
    Function.iterate_succ_apply, sm 69984 50165 104976 75248 t (by decide),
    Function.iterate_succ_apply, sd 104976 75248 52488 37624 t (by decide),
    Function.iterate_succ_apply, sd 52488 37624 26244 18812 t (by decide),
    Function.iterate_succ_apply, sd 26244 18812 13122 9406 t (by decide),
    Function.iterate_succ_apply, sd 13122 9406 6561 4703 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5871 (n : ℕ) (h : n % 8192 = 5871) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5871 (n / 8192)
  rw [show 8192 * (n / 8192) + 5871 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5883 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5883) ∧ T^[k] (8192 * t + 5883) < 8192 * t + 5883 ∧ T^[k] (8192 * t + 5883) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5883 12288 8825 t (by decide),
    Function.iterate_succ_apply, sm 12288 8825 18432 13238 t (by decide),
    Function.iterate_succ_apply, sd 18432 13238 9216 6619 t (by decide),
    Function.iterate_succ_apply, sm 9216 6619 13824 9929 t (by decide),
    Function.iterate_succ_apply, sm 13824 9929 20736 14894 t (by decide),
    Function.iterate_succ_apply, sd 20736 14894 10368 7447 t (by decide),
    Function.iterate_succ_apply, sm 10368 7447 15552 11171 t (by decide),
    Function.iterate_succ_apply, sm 15552 11171 23328 16757 t (by decide),
    Function.iterate_succ_apply, sm 23328 16757 34992 25136 t (by decide),
    Function.iterate_succ_apply, sd 34992 25136 17496 12568 t (by decide),
    Function.iterate_succ_apply, sd 17496 12568 8748 6284 t (by decide),
    Function.iterate_succ_apply, sd 8748 6284 4374 3142 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5883 (n : ℕ) (h : n % 8192 = 5883) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5883 (n / 8192)
  rw [show 8192 * (n / 8192) + 5883 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5919 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5919) ∧ T^[k] (8192 * t + 5919) < 8192 * t + 5919 ∧ T^[k] (8192 * t + 5919) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5919 12288 8879 t (by decide),
    Function.iterate_succ_apply, sm 12288 8879 18432 13319 t (by decide),
    Function.iterate_succ_apply, sm 18432 13319 27648 19979 t (by decide),
    Function.iterate_succ_apply, sm 27648 19979 41472 29969 t (by decide),
    Function.iterate_succ_apply, sm 41472 29969 62208 44954 t (by decide),
    Function.iterate_succ_apply, sd 62208 44954 31104 22477 t (by decide),
    Function.iterate_succ_apply, sm 31104 22477 46656 33716 t (by decide),
    Function.iterate_succ_apply, sd 46656 33716 23328 16858 t (by decide),
    Function.iterate_succ_apply, sd 23328 16858 11664 8429 t (by decide),
    Function.iterate_succ_apply, sm 11664 8429 17496 12644 t (by decide),
    Function.iterate_succ_apply, sd 17496 12644 8748 6322 t (by decide),
    Function.iterate_succ_apply, sd 8748 6322 4374 3161 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5919 (n : ℕ) (h : n % 8192 = 5919) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5919 (n / 8192)
  rw [show 8192 * (n / 8192) + 5919 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5935 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5935) ∧ T^[k] (8192 * t + 5935) < 8192 * t + 5935 ∧ T^[k] (8192 * t + 5935) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5935 12288 8903 t (by decide),
    Function.iterate_succ_apply, sm 12288 8903 18432 13355 t (by decide),
    Function.iterate_succ_apply, sm 18432 13355 27648 20033 t (by decide),
    Function.iterate_succ_apply, sm 27648 20033 41472 30050 t (by decide),
    Function.iterate_succ_apply, sd 41472 30050 20736 15025 t (by decide),
    Function.iterate_succ_apply, sm 20736 15025 31104 22538 t (by decide),
    Function.iterate_succ_apply, sd 31104 22538 15552 11269 t (by decide),
    Function.iterate_succ_apply, sm 15552 11269 23328 16904 t (by decide),
    Function.iterate_succ_apply, sd 23328 16904 11664 8452 t (by decide),
    Function.iterate_succ_apply, sd 11664 8452 5832 4226 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5935 (n : ℕ) (h : n % 8192 = 5935) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5935 (n / 8192)
  rw [show 8192 * (n / 8192) + 5935 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5951 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5951) ∧ T^[k] (8192 * t + 5951) < 8192 * t + 5951 ∧ T^[k] (8192 * t + 5951) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5951 12288 8927 t (by decide),
    Function.iterate_succ_apply, sm 12288 8927 18432 13391 t (by decide),
    Function.iterate_succ_apply, sm 18432 13391 27648 20087 t (by decide),
    Function.iterate_succ_apply, sm 27648 20087 41472 30131 t (by decide),
    Function.iterate_succ_apply, sm 41472 30131 62208 45197 t (by decide),
    Function.iterate_succ_apply, sm 62208 45197 93312 67796 t (by decide),
    Function.iterate_succ_apply, sd 93312 67796 46656 33898 t (by decide),
    Function.iterate_succ_apply, sd 46656 33898 23328 16949 t (by decide),
    Function.iterate_succ_apply, sm 23328 16949 34992 25424 t (by decide),
    Function.iterate_succ_apply, sd 34992 25424 17496 12712 t (by decide),
    Function.iterate_succ_apply, sd 17496 12712 8748 6356 t (by decide),
    Function.iterate_succ_apply, sd 8748 6356 4374 3178 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5951 (n : ℕ) (h : n % 8192 = 5951) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5951 (n / 8192)
  rw [show 8192 * (n / 8192) + 5951 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5959 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5959) ∧ T^[k] (8192 * t + 5959) < 8192 * t + 5959 ∧ T^[k] (8192 * t + 5959) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5959 12288 8939 t (by decide),
    Function.iterate_succ_apply, sm 12288 8939 18432 13409 t (by decide),
    Function.iterate_succ_apply, sm 18432 13409 27648 20114 t (by decide),
    Function.iterate_succ_apply, sd 27648 20114 13824 10057 t (by decide),
    Function.iterate_succ_apply, sm 13824 10057 20736 15086 t (by decide),
    Function.iterate_succ_apply, sd 20736 15086 10368 7543 t (by decide),
    Function.iterate_succ_apply, sm 10368 7543 15552 11315 t (by decide),
    Function.iterate_succ_apply, sm 15552 11315 23328 16973 t (by decide),
    Function.iterate_succ_apply, sm 23328 16973 34992 25460 t (by decide),
    Function.iterate_succ_apply, sd 34992 25460 17496 12730 t (by decide),
    Function.iterate_succ_apply, sd 17496 12730 8748 6365 t (by decide),
    Function.iterate_succ_apply, sm 8748 6365 13122 9548 t (by decide),
    Function.iterate_succ_apply, sd 13122 9548 6561 4774 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5959 (n : ℕ) (h : n % 8192 = 5959) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5959 (n / 8192)
  rw [show 8192 * (n / 8192) + 5959 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d5979 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 5979) ∧ T^[k] (8192 * t + 5979) < 8192 * t + 5979 ∧ T^[k] (8192 * t + 5979) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5979 12288 8969 t (by decide),
    Function.iterate_succ_apply, sm 12288 8969 18432 13454 t (by decide),
    Function.iterate_succ_apply, sd 18432 13454 9216 6727 t (by decide),
    Function.iterate_succ_apply, sm 9216 6727 13824 10091 t (by decide),
    Function.iterate_succ_apply, sm 13824 10091 20736 15137 t (by decide),
    Function.iterate_succ_apply, sm 20736 15137 31104 22706 t (by decide),
    Function.iterate_succ_apply, sd 31104 22706 15552 11353 t (by decide),
    Function.iterate_succ_apply, sm 15552 11353 23328 17030 t (by decide),
    Function.iterate_succ_apply, sd 23328 17030 11664 8515 t (by decide),
    Function.iterate_succ_apply, sm 11664 8515 17496 12773 t (by decide),
    Function.iterate_succ_apply, sm 17496 12773 26244 19160 t (by decide),
    Function.iterate_succ_apply, sd 26244 19160 13122 9580 t (by decide),
    Function.iterate_succ_apply, sd 13122 9580 6561 4790 t (by decide), Function.iterate_zero_apply]
  omega

lemma e5979 (n : ℕ) (h : n % 8192 = 5979) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d5979 (n / 8192)
  rw [show 8192 * (n / 8192) + 5979 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6043 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6043) ∧ T^[k] (8192 * t + 6043) < 8192 * t + 6043 ∧ T^[k] (8192 * t + 6043) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6043 12288 9065 t (by decide),
    Function.iterate_succ_apply, sm 12288 9065 18432 13598 t (by decide),
    Function.iterate_succ_apply, sd 18432 13598 9216 6799 t (by decide),
    Function.iterate_succ_apply, sm 9216 6799 13824 10199 t (by decide),
    Function.iterate_succ_apply, sm 13824 10199 20736 15299 t (by decide),
    Function.iterate_succ_apply, sm 20736 15299 31104 22949 t (by decide),
    Function.iterate_succ_apply, sm 31104 22949 46656 34424 t (by decide),
    Function.iterate_succ_apply, sd 46656 34424 23328 17212 t (by decide),
    Function.iterate_succ_apply, sd 23328 17212 11664 8606 t (by decide),
    Function.iterate_succ_apply, sd 11664 8606 5832 4303 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6043 (n : ℕ) (h : n % 8192 = 6043) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6043 (n / 8192)
  rw [show 8192 * (n / 8192) + 6043 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6047 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6047) ∧ T^[k] (8192 * t + 6047) < 8192 * t + 6047 ∧ T^[k] (8192 * t + 6047) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6047 12288 9071 t (by decide),
    Function.iterate_succ_apply, sm 12288 9071 18432 13607 t (by decide),
    Function.iterate_succ_apply, sm 18432 13607 27648 20411 t (by decide),
    Function.iterate_succ_apply, sm 27648 20411 41472 30617 t (by decide),
    Function.iterate_succ_apply, sm 41472 30617 62208 45926 t (by decide),
    Function.iterate_succ_apply, sd 62208 45926 31104 22963 t (by decide),
    Function.iterate_succ_apply, sm 31104 22963 46656 34445 t (by decide),
    Function.iterate_succ_apply, sm 46656 34445 69984 51668 t (by decide),
    Function.iterate_succ_apply, sd 69984 51668 34992 25834 t (by decide),
    Function.iterate_succ_apply, sd 34992 25834 17496 12917 t (by decide),
    Function.iterate_succ_apply, sm 17496 12917 26244 19376 t (by decide),
    Function.iterate_succ_apply, sd 26244 19376 13122 9688 t (by decide),
    Function.iterate_succ_apply, sd 13122 9688 6561 4844 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6047 (n : ℕ) (h : n % 8192 = 6047) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6047 (n / 8192)
  rw [show 8192 * (n / 8192) + 6047 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6095 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6095) ∧ T^[k] (8192 * t + 6095) < 8192 * t + 6095 ∧ T^[k] (8192 * t + 6095) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6095 12288 9143 t (by decide),
    Function.iterate_succ_apply, sm 12288 9143 18432 13715 t (by decide),
    Function.iterate_succ_apply, sm 18432 13715 27648 20573 t (by decide),
    Function.iterate_succ_apply, sm 27648 20573 41472 30860 t (by decide),
    Function.iterate_succ_apply, sd 41472 30860 20736 15430 t (by decide),
    Function.iterate_succ_apply, sd 20736 15430 10368 7715 t (by decide),
    Function.iterate_succ_apply, sm 10368 7715 15552 11573 t (by decide),
    Function.iterate_succ_apply, sm 15552 11573 23328 17360 t (by decide),
    Function.iterate_succ_apply, sd 23328 17360 11664 8680 t (by decide),
    Function.iterate_succ_apply, sd 11664 8680 5832 4340 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6095 (n : ℕ) (h : n % 8192 = 6095) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6095 (n / 8192)
  rw [show 8192 * (n / 8192) + 6095 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6119 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6119) ∧ T^[k] (8192 * t + 6119) < 8192 * t + 6119 ∧ T^[k] (8192 * t + 6119) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6119 12288 9179 t (by decide),
    Function.iterate_succ_apply, sm 12288 9179 18432 13769 t (by decide),
    Function.iterate_succ_apply, sm 18432 13769 27648 20654 t (by decide),
    Function.iterate_succ_apply, sd 27648 20654 13824 10327 t (by decide),
    Function.iterate_succ_apply, sm 13824 10327 20736 15491 t (by decide),
    Function.iterate_succ_apply, sm 20736 15491 31104 23237 t (by decide),
    Function.iterate_succ_apply, sm 31104 23237 46656 34856 t (by decide),
    Function.iterate_succ_apply, sd 46656 34856 23328 17428 t (by decide),
    Function.iterate_succ_apply, sd 23328 17428 11664 8714 t (by decide),
    Function.iterate_succ_apply, sd 11664 8714 5832 4357 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6119 (n : ℕ) (h : n % 8192 = 6119) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6119 (n / 8192)
  rw [show 8192 * (n / 8192) + 6119 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6127 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6127) ∧ T^[k] (8192 * t + 6127) < 8192 * t + 6127 ∧ T^[k] (8192 * t + 6127) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6127 12288 9191 t (by decide),
    Function.iterate_succ_apply, sm 12288 9191 18432 13787 t (by decide),
    Function.iterate_succ_apply, sm 18432 13787 27648 20681 t (by decide),
    Function.iterate_succ_apply, sm 27648 20681 41472 31022 t (by decide),
    Function.iterate_succ_apply, sd 41472 31022 20736 15511 t (by decide),
    Function.iterate_succ_apply, sm 20736 15511 31104 23267 t (by decide),
    Function.iterate_succ_apply, sm 31104 23267 46656 34901 t (by decide),
    Function.iterate_succ_apply, sm 46656 34901 69984 52352 t (by decide),
    Function.iterate_succ_apply, sd 69984 52352 34992 26176 t (by decide),
    Function.iterate_succ_apply, sd 34992 26176 17496 13088 t (by decide),
    Function.iterate_succ_apply, sd 17496 13088 8748 6544 t (by decide),
    Function.iterate_succ_apply, sd 8748 6544 4374 3272 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6127 (n : ℕ) (h : n % 8192 = 6127) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6127 (n / 8192)
  rw [show 8192 * (n / 8192) + 6127 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6215 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6215) ∧ T^[k] (8192 * t + 6215) < 8192 * t + 6215 ∧ T^[k] (8192 * t + 6215) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6215 12288 9323 t (by decide),
    Function.iterate_succ_apply, sm 12288 9323 18432 13985 t (by decide),
    Function.iterate_succ_apply, sm 18432 13985 27648 20978 t (by decide),
    Function.iterate_succ_apply, sd 27648 20978 13824 10489 t (by decide),
    Function.iterate_succ_apply, sm 13824 10489 20736 15734 t (by decide),
    Function.iterate_succ_apply, sd 20736 15734 10368 7867 t (by decide),
    Function.iterate_succ_apply, sm 10368 7867 15552 11801 t (by decide),
    Function.iterate_succ_apply, sm 15552 11801 23328 17702 t (by decide),
    Function.iterate_succ_apply, sd 23328 17702 11664 8851 t (by decide),
    Function.iterate_succ_apply, sm 11664 8851 17496 13277 t (by decide),
    Function.iterate_succ_apply, sm 17496 13277 26244 19916 t (by decide),
    Function.iterate_succ_apply, sd 26244 19916 13122 9958 t (by decide),
    Function.iterate_succ_apply, sd 13122 9958 6561 4979 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6215 (n : ℕ) (h : n % 8192 = 6215) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6215 (n / 8192)
  rw [show 8192 * (n / 8192) + 6215 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6299 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6299) ∧ T^[k] (8192 * t + 6299) < 8192 * t + 6299 ∧ T^[k] (8192 * t + 6299) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6299 12288 9449 t (by decide),
    Function.iterate_succ_apply, sm 12288 9449 18432 14174 t (by decide),
    Function.iterate_succ_apply, sd 18432 14174 9216 7087 t (by decide),
    Function.iterate_succ_apply, sm 9216 7087 13824 10631 t (by decide),
    Function.iterate_succ_apply, sm 13824 10631 20736 15947 t (by decide),
    Function.iterate_succ_apply, sm 20736 15947 31104 23921 t (by decide),
    Function.iterate_succ_apply, sm 31104 23921 46656 35882 t (by decide),
    Function.iterate_succ_apply, sd 46656 35882 23328 17941 t (by decide),
    Function.iterate_succ_apply, sm 23328 17941 34992 26912 t (by decide),
    Function.iterate_succ_apply, sd 34992 26912 17496 13456 t (by decide),
    Function.iterate_succ_apply, sd 17496 13456 8748 6728 t (by decide),
    Function.iterate_succ_apply, sd 8748 6728 4374 3364 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6299 (n : ℕ) (h : n % 8192 = 6299) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6299 (n / 8192)
  rw [show 8192 * (n / 8192) + 6299 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6335 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6335) ∧ T^[k] (8192 * t + 6335) < 8192 * t + 6335 ∧ T^[k] (8192 * t + 6335) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6335 12288 9503 t (by decide),
    Function.iterate_succ_apply, sm 12288 9503 18432 14255 t (by decide),
    Function.iterate_succ_apply, sm 18432 14255 27648 21383 t (by decide),
    Function.iterate_succ_apply, sm 27648 21383 41472 32075 t (by decide),
    Function.iterate_succ_apply, sm 41472 32075 62208 48113 t (by decide),
    Function.iterate_succ_apply, sm 62208 48113 93312 72170 t (by decide),
    Function.iterate_succ_apply, sd 93312 72170 46656 36085 t (by decide),
    Function.iterate_succ_apply, sm 46656 36085 69984 54128 t (by decide),
    Function.iterate_succ_apply, sd 69984 54128 34992 27064 t (by decide),
    Function.iterate_succ_apply, sd 34992 27064 17496 13532 t (by decide),
    Function.iterate_succ_apply, sd 17496 13532 8748 6766 t (by decide),
    Function.iterate_succ_apply, sd 8748 6766 4374 3383 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6335 (n : ℕ) (h : n % 8192 = 6335) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6335 (n / 8192)
  rw [show 8192 * (n / 8192) + 6335 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6375 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6375) ∧ T^[k] (8192 * t + 6375) < 8192 * t + 6375 ∧ T^[k] (8192 * t + 6375) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6375 12288 9563 t (by decide),
    Function.iterate_succ_apply, sm 12288 9563 18432 14345 t (by decide),
    Function.iterate_succ_apply, sm 18432 14345 27648 21518 t (by decide),
    Function.iterate_succ_apply, sd 27648 21518 13824 10759 t (by decide),
    Function.iterate_succ_apply, sm 13824 10759 20736 16139 t (by decide),
    Function.iterate_succ_apply, sm 20736 16139 31104 24209 t (by decide),
    Function.iterate_succ_apply, sm 31104 24209 46656 36314 t (by decide),
    Function.iterate_succ_apply, sd 46656 36314 23328 18157 t (by decide),
    Function.iterate_succ_apply, sm 23328 18157 34992 27236 t (by decide),
    Function.iterate_succ_apply, sd 34992 27236 17496 13618 t (by decide),
    Function.iterate_succ_apply, sd 17496 13618 8748 6809 t (by decide),
    Function.iterate_succ_apply, sm 8748 6809 13122 10214 t (by decide),
    Function.iterate_succ_apply, sd 13122 10214 6561 5107 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6375 (n : ℕ) (h : n % 8192 = 6375) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6375 (n / 8192)
  rw [show 8192 * (n / 8192) + 6375 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6431 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6431) ∧ T^[k] (8192 * t + 6431) < 8192 * t + 6431 ∧ T^[k] (8192 * t + 6431) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6431 12288 9647 t (by decide),
    Function.iterate_succ_apply, sm 12288 9647 18432 14471 t (by decide),
    Function.iterate_succ_apply, sm 18432 14471 27648 21707 t (by decide),
    Function.iterate_succ_apply, sm 27648 21707 41472 32561 t (by decide),
    Function.iterate_succ_apply, sm 41472 32561 62208 48842 t (by decide),
    Function.iterate_succ_apply, sd 62208 48842 31104 24421 t (by decide),
    Function.iterate_succ_apply, sm 31104 24421 46656 36632 t (by decide),
    Function.iterate_succ_apply, sd 46656 36632 23328 18316 t (by decide),
    Function.iterate_succ_apply, sd 23328 18316 11664 9158 t (by decide),
    Function.iterate_succ_apply, sd 11664 9158 5832 4579 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6431 (n : ℕ) (h : n % 8192 = 6431) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6431 (n / 8192)
  rw [show 8192 * (n / 8192) + 6431 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6447 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6447) ∧ T^[k] (8192 * t + 6447) < 8192 * t + 6447 ∧ T^[k] (8192 * t + 6447) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6447 12288 9671 t (by decide),
    Function.iterate_succ_apply, sm 12288 9671 18432 14507 t (by decide),
    Function.iterate_succ_apply, sm 18432 14507 27648 21761 t (by decide),
    Function.iterate_succ_apply, sm 27648 21761 41472 32642 t (by decide),
    Function.iterate_succ_apply, sd 41472 32642 20736 16321 t (by decide),
    Function.iterate_succ_apply, sm 20736 16321 31104 24482 t (by decide),
    Function.iterate_succ_apply, sd 31104 24482 15552 12241 t (by decide),
    Function.iterate_succ_apply, sm 15552 12241 23328 18362 t (by decide),
    Function.iterate_succ_apply, sd 23328 18362 11664 9181 t (by decide),
    Function.iterate_succ_apply, sm 11664 9181 17496 13772 t (by decide),
    Function.iterate_succ_apply, sd 17496 13772 8748 6886 t (by decide),
    Function.iterate_succ_apply, sd 8748 6886 4374 3443 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6447 (n : ℕ) (h : n % 8192 = 6447) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6447 (n / 8192)
  rw [show 8192 * (n / 8192) + 6447 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6491 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6491) ∧ T^[k] (8192 * t + 6491) < 8192 * t + 6491 ∧ T^[k] (8192 * t + 6491) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6491 12288 9737 t (by decide),
    Function.iterate_succ_apply, sm 12288 9737 18432 14606 t (by decide),
    Function.iterate_succ_apply, sd 18432 14606 9216 7303 t (by decide),
    Function.iterate_succ_apply, sm 9216 7303 13824 10955 t (by decide),
    Function.iterate_succ_apply, sm 13824 10955 20736 16433 t (by decide),
    Function.iterate_succ_apply, sm 20736 16433 31104 24650 t (by decide),
    Function.iterate_succ_apply, sd 31104 24650 15552 12325 t (by decide),
    Function.iterate_succ_apply, sm 15552 12325 23328 18488 t (by decide),
    Function.iterate_succ_apply, sd 23328 18488 11664 9244 t (by decide),
    Function.iterate_succ_apply, sd 11664 9244 5832 4622 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6491 (n : ℕ) (h : n % 8192 = 6491) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6491 (n / 8192)
  rw [show 8192 * (n / 8192) + 6491 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6511 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6511) ∧ T^[k] (8192 * t + 6511) < 8192 * t + 6511 ∧ T^[k] (8192 * t + 6511) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6511 12288 9767 t (by decide),
    Function.iterate_succ_apply, sm 12288 9767 18432 14651 t (by decide),
    Function.iterate_succ_apply, sm 18432 14651 27648 21977 t (by decide),
    Function.iterate_succ_apply, sm 27648 21977 41472 32966 t (by decide),
    Function.iterate_succ_apply, sd 41472 32966 20736 16483 t (by decide),
    Function.iterate_succ_apply, sm 20736 16483 31104 24725 t (by decide),
    Function.iterate_succ_apply, sm 31104 24725 46656 37088 t (by decide),
    Function.iterate_succ_apply, sd 46656 37088 23328 18544 t (by decide),
    Function.iterate_succ_apply, sd 23328 18544 11664 9272 t (by decide),
    Function.iterate_succ_apply, sd 11664 9272 5832 4636 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6511 (n : ℕ) (h : n % 8192 = 6511) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6511 (n / 8192)
  rw [show 8192 * (n / 8192) + 6511 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6559 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6559) ∧ T^[k] (8192 * t + 6559) < 8192 * t + 6559 ∧ T^[k] (8192 * t + 6559) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6559 12288 9839 t (by decide),
    Function.iterate_succ_apply, sm 12288 9839 18432 14759 t (by decide),
    Function.iterate_succ_apply, sm 18432 14759 27648 22139 t (by decide),
    Function.iterate_succ_apply, sm 27648 22139 41472 33209 t (by decide),
    Function.iterate_succ_apply, sm 41472 33209 62208 49814 t (by decide),
    Function.iterate_succ_apply, sd 62208 49814 31104 24907 t (by decide),
    Function.iterate_succ_apply, sm 31104 24907 46656 37361 t (by decide),
    Function.iterate_succ_apply, sm 46656 37361 69984 56042 t (by decide),
    Function.iterate_succ_apply, sd 69984 56042 34992 28021 t (by decide),
    Function.iterate_succ_apply, sm 34992 28021 52488 42032 t (by decide),
    Function.iterate_succ_apply, sd 52488 42032 26244 21016 t (by decide),
    Function.iterate_succ_apply, sd 26244 21016 13122 10508 t (by decide),
    Function.iterate_succ_apply, sd 13122 10508 6561 5254 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6559 (n : ℕ) (h : n % 8192 = 6559) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6559 (n / 8192)
  rw [show 8192 * (n / 8192) + 6559 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6567 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6567) ∧ T^[k] (8192 * t + 6567) < 8192 * t + 6567 ∧ T^[k] (8192 * t + 6567) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6567 12288 9851 t (by decide),
    Function.iterate_succ_apply, sm 12288 9851 18432 14777 t (by decide),
    Function.iterate_succ_apply, sm 18432 14777 27648 22166 t (by decide),
    Function.iterate_succ_apply, sd 27648 22166 13824 11083 t (by decide),
    Function.iterate_succ_apply, sm 13824 11083 20736 16625 t (by decide),
    Function.iterate_succ_apply, sm 20736 16625 31104 24938 t (by decide),
    Function.iterate_succ_apply, sd 31104 24938 15552 12469 t (by decide),
    Function.iterate_succ_apply, sm 15552 12469 23328 18704 t (by decide),
    Function.iterate_succ_apply, sd 23328 18704 11664 9352 t (by decide),
    Function.iterate_succ_apply, sd 11664 9352 5832 4676 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6567 (n : ℕ) (h : n % 8192 = 6567) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6567 (n / 8192)
  rw [show 8192 * (n / 8192) + 6567 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6607 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6607) ∧ T^[k] (8192 * t + 6607) < 8192 * t + 6607 ∧ T^[k] (8192 * t + 6607) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6607 12288 9911 t (by decide),
    Function.iterate_succ_apply, sm 12288 9911 18432 14867 t (by decide),
    Function.iterate_succ_apply, sm 18432 14867 27648 22301 t (by decide),
    Function.iterate_succ_apply, sm 27648 22301 41472 33452 t (by decide),
    Function.iterate_succ_apply, sd 41472 33452 20736 16726 t (by decide),
    Function.iterate_succ_apply, sd 20736 16726 10368 8363 t (by decide),
    Function.iterate_succ_apply, sm 10368 8363 15552 12545 t (by decide),
    Function.iterate_succ_apply, sm 15552 12545 23328 18818 t (by decide),
    Function.iterate_succ_apply, sd 23328 18818 11664 9409 t (by decide),
    Function.iterate_succ_apply, sm 11664 9409 17496 14114 t (by decide),
    Function.iterate_succ_apply, sd 17496 14114 8748 7057 t (by decide),
    Function.iterate_succ_apply, sm 8748 7057 13122 10586 t (by decide),
    Function.iterate_succ_apply, sd 13122 10586 6561 5293 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6607 (n : ℕ) (h : n % 8192 = 6607) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6607 (n / 8192)
  rw [show 8192 * (n / 8192) + 6607 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6631 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6631) ∧ T^[k] (8192 * t + 6631) < 8192 * t + 6631 ∧ T^[k] (8192 * t + 6631) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6631 12288 9947 t (by decide),
    Function.iterate_succ_apply, sm 12288 9947 18432 14921 t (by decide),
    Function.iterate_succ_apply, sm 18432 14921 27648 22382 t (by decide),
    Function.iterate_succ_apply, sd 27648 22382 13824 11191 t (by decide),
    Function.iterate_succ_apply, sm 13824 11191 20736 16787 t (by decide),
    Function.iterate_succ_apply, sm 20736 16787 31104 25181 t (by decide),
    Function.iterate_succ_apply, sm 31104 25181 46656 37772 t (by decide),
    Function.iterate_succ_apply, sd 46656 37772 23328 18886 t (by decide),
    Function.iterate_succ_apply, sd 23328 18886 11664 9443 t (by decide),
    Function.iterate_succ_apply, sm 11664 9443 17496 14165 t (by decide),
    Function.iterate_succ_apply, sm 17496 14165 26244 21248 t (by decide),
    Function.iterate_succ_apply, sd 26244 21248 13122 10624 t (by decide),
    Function.iterate_succ_apply, sd 13122 10624 6561 5312 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6631 (n : ℕ) (h : n % 8192 = 6631) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6631 (n / 8192)
  rw [show 8192 * (n / 8192) + 6631 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6651 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6651) ∧ T^[k] (8192 * t + 6651) < 8192 * t + 6651 ∧ T^[k] (8192 * t + 6651) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6651 12288 9977 t (by decide),
    Function.iterate_succ_apply, sm 12288 9977 18432 14966 t (by decide),
    Function.iterate_succ_apply, sd 18432 14966 9216 7483 t (by decide),
    Function.iterate_succ_apply, sm 9216 7483 13824 11225 t (by decide),
    Function.iterate_succ_apply, sm 13824 11225 20736 16838 t (by decide),
    Function.iterate_succ_apply, sd 20736 16838 10368 8419 t (by decide),
    Function.iterate_succ_apply, sm 10368 8419 15552 12629 t (by decide),
    Function.iterate_succ_apply, sm 15552 12629 23328 18944 t (by decide),
    Function.iterate_succ_apply, sd 23328 18944 11664 9472 t (by decide),
    Function.iterate_succ_apply, sd 11664 9472 5832 4736 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6651 (n : ℕ) (h : n % 8192 = 6651) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6651 (n / 8192)
  rw [show 8192 * (n / 8192) + 6651 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6683 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6683) ∧ T^[k] (8192 * t + 6683) < 8192 * t + 6683 ∧ T^[k] (8192 * t + 6683) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6683 12288 10025 t (by decide),
    Function.iterate_succ_apply, sm 12288 10025 18432 15038 t (by decide),
    Function.iterate_succ_apply, sd 18432 15038 9216 7519 t (by decide),
    Function.iterate_succ_apply, sm 9216 7519 13824 11279 t (by decide),
    Function.iterate_succ_apply, sm 13824 11279 20736 16919 t (by decide),
    Function.iterate_succ_apply, sm 20736 16919 31104 25379 t (by decide),
    Function.iterate_succ_apply, sm 31104 25379 46656 38069 t (by decide),
    Function.iterate_succ_apply, sm 46656 38069 69984 57104 t (by decide),
    Function.iterate_succ_apply, sd 69984 57104 34992 28552 t (by decide),
    Function.iterate_succ_apply, sd 34992 28552 17496 14276 t (by decide),
    Function.iterate_succ_apply, sd 17496 14276 8748 7138 t (by decide),
    Function.iterate_succ_apply, sd 8748 7138 4374 3569 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6683 (n : ℕ) (h : n % 8192 = 6683) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6683 (n / 8192)
  rw [show 8192 * (n / 8192) + 6683 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6687 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6687) ∧ T^[k] (8192 * t + 6687) < 8192 * t + 6687 ∧ T^[k] (8192 * t + 6687) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6687 12288 10031 t (by decide),
    Function.iterate_succ_apply, sm 12288 10031 18432 15047 t (by decide),
    Function.iterate_succ_apply, sm 18432 15047 27648 22571 t (by decide),
    Function.iterate_succ_apply, sm 27648 22571 41472 33857 t (by decide),
    Function.iterate_succ_apply, sm 41472 33857 62208 50786 t (by decide),
    Function.iterate_succ_apply, sd 62208 50786 31104 25393 t (by decide),
    Function.iterate_succ_apply, sm 31104 25393 46656 38090 t (by decide),
    Function.iterate_succ_apply, sd 46656 38090 23328 19045 t (by decide),
    Function.iterate_succ_apply, sm 23328 19045 34992 28568 t (by decide),
    Function.iterate_succ_apply, sd 34992 28568 17496 14284 t (by decide),
    Function.iterate_succ_apply, sd 17496 14284 8748 7142 t (by decide),
    Function.iterate_succ_apply, sd 8748 7142 4374 3571 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6687 (n : ℕ) (h : n % 8192 = 6687) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6687 (n / 8192)
  rw [show 8192 * (n / 8192) + 6687 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6719 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6719) ∧ T^[k] (8192 * t + 6719) < 8192 * t + 6719 ∧ T^[k] (8192 * t + 6719) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6719 12288 10079 t (by decide),
    Function.iterate_succ_apply, sm 12288 10079 18432 15119 t (by decide),
    Function.iterate_succ_apply, sm 18432 15119 27648 22679 t (by decide),
    Function.iterate_succ_apply, sm 27648 22679 41472 34019 t (by decide),
    Function.iterate_succ_apply, sm 41472 34019 62208 51029 t (by decide),
    Function.iterate_succ_apply, sm 62208 51029 93312 76544 t (by decide),
    Function.iterate_succ_apply, sd 93312 76544 46656 38272 t (by decide),
    Function.iterate_succ_apply, sd 46656 38272 23328 19136 t (by decide),
    Function.iterate_succ_apply, sd 23328 19136 11664 9568 t (by decide),
    Function.iterate_succ_apply, sd 11664 9568 5832 4784 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6719 (n : ℕ) (h : n % 8192 = 6719) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6719 (n / 8192)
  rw [show 8192 * (n / 8192) + 6719 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6727 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6727) ∧ T^[k] (8192 * t + 6727) < 8192 * t + 6727 ∧ T^[k] (8192 * t + 6727) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6727 12288 10091 t (by decide),
    Function.iterate_succ_apply, sm 12288 10091 18432 15137 t (by decide),
    Function.iterate_succ_apply, sm 18432 15137 27648 22706 t (by decide),
    Function.iterate_succ_apply, sd 27648 22706 13824 11353 t (by decide),
    Function.iterate_succ_apply, sm 13824 11353 20736 17030 t (by decide),
    Function.iterate_succ_apply, sd 20736 17030 10368 8515 t (by decide),
    Function.iterate_succ_apply, sm 10368 8515 15552 12773 t (by decide),
    Function.iterate_succ_apply, sm 15552 12773 23328 19160 t (by decide),
    Function.iterate_succ_apply, sd 23328 19160 11664 9580 t (by decide),
    Function.iterate_succ_apply, sd 11664 9580 5832 4790 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6727 (n : ℕ) (h : n % 8192 = 6727) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6727 (n / 8192)
  rw [show 8192 * (n / 8192) + 6727 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6747 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6747) ∧ T^[k] (8192 * t + 6747) < 8192 * t + 6747 ∧ T^[k] (8192 * t + 6747) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6747 12288 10121 t (by decide),
    Function.iterate_succ_apply, sm 12288 10121 18432 15182 t (by decide),
    Function.iterate_succ_apply, sd 18432 15182 9216 7591 t (by decide),
    Function.iterate_succ_apply, sm 9216 7591 13824 11387 t (by decide),
    Function.iterate_succ_apply, sm 13824 11387 20736 17081 t (by decide),
    Function.iterate_succ_apply, sm 20736 17081 31104 25622 t (by decide),
    Function.iterate_succ_apply, sd 31104 25622 15552 12811 t (by decide),
    Function.iterate_succ_apply, sm 15552 12811 23328 19217 t (by decide),
    Function.iterate_succ_apply, sm 23328 19217 34992 28826 t (by decide),
    Function.iterate_succ_apply, sd 34992 28826 17496 14413 t (by decide),
    Function.iterate_succ_apply, sm 17496 14413 26244 21620 t (by decide),
    Function.iterate_succ_apply, sd 26244 21620 13122 10810 t (by decide),
    Function.iterate_succ_apply, sd 13122 10810 6561 5405 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6747 (n : ℕ) (h : n % 8192 = 6747) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6747 (n / 8192)
  rw [show 8192 * (n / 8192) + 6747 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6815 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6815) ∧ T^[k] (8192 * t + 6815) < 8192 * t + 6815 ∧ T^[k] (8192 * t + 6815) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6815 12288 10223 t (by decide),
    Function.iterate_succ_apply, sm 12288 10223 18432 15335 t (by decide),
    Function.iterate_succ_apply, sm 18432 15335 27648 23003 t (by decide),
    Function.iterate_succ_apply, sm 27648 23003 41472 34505 t (by decide),
    Function.iterate_succ_apply, sm 41472 34505 62208 51758 t (by decide),
    Function.iterate_succ_apply, sd 62208 51758 31104 25879 t (by decide),
    Function.iterate_succ_apply, sm 31104 25879 46656 38819 t (by decide),
    Function.iterate_succ_apply, sm 46656 38819 69984 58229 t (by decide),
    Function.iterate_succ_apply, sm 69984 58229 104976 87344 t (by decide),
    Function.iterate_succ_apply, sd 104976 87344 52488 43672 t (by decide),
    Function.iterate_succ_apply, sd 52488 43672 26244 21836 t (by decide),
    Function.iterate_succ_apply, sd 26244 21836 13122 10918 t (by decide),
    Function.iterate_succ_apply, sd 13122 10918 6561 5459 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6815 (n : ℕ) (h : n % 8192 = 6815) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6815 (n / 8192)
  rw [show 8192 * (n / 8192) + 6815 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6879 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6879) ∧ T^[k] (8192 * t + 6879) < 8192 * t + 6879 ∧ T^[k] (8192 * t + 6879) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6879 12288 10319 t (by decide),
    Function.iterate_succ_apply, sm 12288 10319 18432 15479 t (by decide),
    Function.iterate_succ_apply, sm 18432 15479 27648 23219 t (by decide),
    Function.iterate_succ_apply, sm 27648 23219 41472 34829 t (by decide),
    Function.iterate_succ_apply, sm 41472 34829 62208 52244 t (by decide),
    Function.iterate_succ_apply, sd 62208 52244 31104 26122 t (by decide),
    Function.iterate_succ_apply, sd 31104 26122 15552 13061 t (by decide),
    Function.iterate_succ_apply, sm 15552 13061 23328 19592 t (by decide),
    Function.iterate_succ_apply, sd 23328 19592 11664 9796 t (by decide),
    Function.iterate_succ_apply, sd 11664 9796 5832 4898 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6879 (n : ℕ) (h : n % 8192 = 6879) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6879 (n / 8192)
  rw [show 8192 * (n / 8192) + 6879 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6959 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6959) ∧ T^[k] (8192 * t + 6959) < 8192 * t + 6959 ∧ T^[k] (8192 * t + 6959) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6959 12288 10439 t (by decide),
    Function.iterate_succ_apply, sm 12288 10439 18432 15659 t (by decide),
    Function.iterate_succ_apply, sm 18432 15659 27648 23489 t (by decide),
    Function.iterate_succ_apply, sm 27648 23489 41472 35234 t (by decide),
    Function.iterate_succ_apply, sd 41472 35234 20736 17617 t (by decide),
    Function.iterate_succ_apply, sm 20736 17617 31104 26426 t (by decide),
    Function.iterate_succ_apply, sd 31104 26426 15552 13213 t (by decide),
    Function.iterate_succ_apply, sm 15552 13213 23328 19820 t (by decide),
    Function.iterate_succ_apply, sd 23328 19820 11664 9910 t (by decide),
    Function.iterate_succ_apply, sd 11664 9910 5832 4955 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6959 (n : ℕ) (h : n % 8192 = 6959) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6959 (n / 8192)
  rw [show 8192 * (n / 8192) + 6959 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d6983 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 6983) ∧ T^[k] (8192 * t + 6983) < 8192 * t + 6983 ∧ T^[k] (8192 * t + 6983) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6983 12288 10475 t (by decide),
    Function.iterate_succ_apply, sm 12288 10475 18432 15713 t (by decide),
    Function.iterate_succ_apply, sm 18432 15713 27648 23570 t (by decide),
    Function.iterate_succ_apply, sd 27648 23570 13824 11785 t (by decide),
    Function.iterate_succ_apply, sm 13824 11785 20736 17678 t (by decide),
    Function.iterate_succ_apply, sd 20736 17678 10368 8839 t (by decide),
    Function.iterate_succ_apply, sm 10368 8839 15552 13259 t (by decide),
    Function.iterate_succ_apply, sm 15552 13259 23328 19889 t (by decide),
    Function.iterate_succ_apply, sm 23328 19889 34992 29834 t (by decide),
    Function.iterate_succ_apply, sd 34992 29834 17496 14917 t (by decide),
    Function.iterate_succ_apply, sm 17496 14917 26244 22376 t (by decide),
    Function.iterate_succ_apply, sd 26244 22376 13122 11188 t (by decide),
    Function.iterate_succ_apply, sd 13122 11188 6561 5594 t (by decide), Function.iterate_zero_apply]
  omega

lemma e6983 (n : ℕ) (h : n % 8192 = 6983) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d6983 (n / 8192)
  rw [show 8192 * (n / 8192) + 6983 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7003 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7003) ∧ T^[k] (8192 * t + 7003) < 8192 * t + 7003 ∧ T^[k] (8192 * t + 7003) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7003 12288 10505 t (by decide),
    Function.iterate_succ_apply, sm 12288 10505 18432 15758 t (by decide),
    Function.iterate_succ_apply, sd 18432 15758 9216 7879 t (by decide),
    Function.iterate_succ_apply, sm 9216 7879 13824 11819 t (by decide),
    Function.iterate_succ_apply, sm 13824 11819 20736 17729 t (by decide),
    Function.iterate_succ_apply, sm 20736 17729 31104 26594 t (by decide),
    Function.iterate_succ_apply, sd 31104 26594 15552 13297 t (by decide),
    Function.iterate_succ_apply, sm 15552 13297 23328 19946 t (by decide),
    Function.iterate_succ_apply, sd 23328 19946 11664 9973 t (by decide),
    Function.iterate_succ_apply, sm 11664 9973 17496 14960 t (by decide),
    Function.iterate_succ_apply, sd 17496 14960 8748 7480 t (by decide),
    Function.iterate_succ_apply, sd 8748 7480 4374 3740 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7003 (n : ℕ) (h : n % 8192 = 7003) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7003 (n / 8192)
  rw [show 8192 * (n / 8192) + 7003 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7023 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7023) ∧ T^[k] (8192 * t + 7023) < 8192 * t + 7023 ∧ T^[k] (8192 * t + 7023) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7023 12288 10535 t (by decide),
    Function.iterate_succ_apply, sm 12288 10535 18432 15803 t (by decide),
    Function.iterate_succ_apply, sm 18432 15803 27648 23705 t (by decide),
    Function.iterate_succ_apply, sm 27648 23705 41472 35558 t (by decide),
    Function.iterate_succ_apply, sd 41472 35558 20736 17779 t (by decide),
    Function.iterate_succ_apply, sm 20736 17779 31104 26669 t (by decide),
    Function.iterate_succ_apply, sm 31104 26669 46656 40004 t (by decide),
    Function.iterate_succ_apply, sd 46656 40004 23328 20002 t (by decide),
    Function.iterate_succ_apply, sd 23328 20002 11664 10001 t (by decide),
    Function.iterate_succ_apply, sm 11664 10001 17496 15002 t (by decide),
    Function.iterate_succ_apply, sd 17496 15002 8748 7501 t (by decide),
    Function.iterate_succ_apply, sm 8748 7501 13122 11252 t (by decide),
    Function.iterate_succ_apply, sd 13122 11252 6561 5626 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7023 (n : ℕ) (h : n % 8192 = 7023) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7023 (n / 8192)
  rw [show 8192 * (n / 8192) + 7023 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7067 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7067) ∧ T^[k] (8192 * t + 7067) < 8192 * t + 7067 ∧ T^[k] (8192 * t + 7067) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7067 12288 10601 t (by decide),
    Function.iterate_succ_apply, sm 12288 10601 18432 15902 t (by decide),
    Function.iterate_succ_apply, sd 18432 15902 9216 7951 t (by decide),
    Function.iterate_succ_apply, sm 9216 7951 13824 11927 t (by decide),
    Function.iterate_succ_apply, sm 13824 11927 20736 17891 t (by decide),
    Function.iterate_succ_apply, sm 20736 17891 31104 26837 t (by decide),
    Function.iterate_succ_apply, sm 31104 26837 46656 40256 t (by decide),
    Function.iterate_succ_apply, sd 46656 40256 23328 20128 t (by decide),
    Function.iterate_succ_apply, sd 23328 20128 11664 10064 t (by decide),
    Function.iterate_succ_apply, sd 11664 10064 5832 5032 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7067 (n : ℕ) (h : n % 8192 = 7067) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7067 (n / 8192)
  rw [show 8192 * (n / 8192) + 7067 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7071 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7071) ∧ T^[k] (8192 * t + 7071) < 8192 * t + 7071 ∧ T^[k] (8192 * t + 7071) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7071 12288 10607 t (by decide),
    Function.iterate_succ_apply, sm 12288 10607 18432 15911 t (by decide),
    Function.iterate_succ_apply, sm 18432 15911 27648 23867 t (by decide),
    Function.iterate_succ_apply, sm 27648 23867 41472 35801 t (by decide),
    Function.iterate_succ_apply, sm 41472 35801 62208 53702 t (by decide),
    Function.iterate_succ_apply, sd 62208 53702 31104 26851 t (by decide),
    Function.iterate_succ_apply, sm 31104 26851 46656 40277 t (by decide),
    Function.iterate_succ_apply, sm 46656 40277 69984 60416 t (by decide),
    Function.iterate_succ_apply, sd 69984 60416 34992 30208 t (by decide),
    Function.iterate_succ_apply, sd 34992 30208 17496 15104 t (by decide),
    Function.iterate_succ_apply, sd 17496 15104 8748 7552 t (by decide),
    Function.iterate_succ_apply, sd 8748 7552 4374 3776 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7071 (n : ℕ) (h : n % 8192 = 7071) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7071 (n / 8192)
  rw [show 8192 * (n / 8192) + 7071 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7079 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7079) ∧ T^[k] (8192 * t + 7079) < 8192 * t + 7079 ∧ T^[k] (8192 * t + 7079) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7079 12288 10619 t (by decide),
    Function.iterate_succ_apply, sm 12288 10619 18432 15929 t (by decide),
    Function.iterate_succ_apply, sm 18432 15929 27648 23894 t (by decide),
    Function.iterate_succ_apply, sd 27648 23894 13824 11947 t (by decide),
    Function.iterate_succ_apply, sm 13824 11947 20736 17921 t (by decide),
    Function.iterate_succ_apply, sm 20736 17921 31104 26882 t (by decide),
    Function.iterate_succ_apply, sd 31104 26882 15552 13441 t (by decide),
    Function.iterate_succ_apply, sm 15552 13441 23328 20162 t (by decide),
    Function.iterate_succ_apply, sd 23328 20162 11664 10081 t (by decide),
    Function.iterate_succ_apply, sm 11664 10081 17496 15122 t (by decide),
    Function.iterate_succ_apply, sd 17496 15122 8748 7561 t (by decide),
    Function.iterate_succ_apply, sm 8748 7561 13122 11342 t (by decide),
    Function.iterate_succ_apply, sd 13122 11342 6561 5671 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7079 (n : ℕ) (h : n % 8192 = 7079) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7079 (n / 8192)
  rw [show 8192 * (n / 8192) + 7079 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7119 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7119) ∧ T^[k] (8192 * t + 7119) < 8192 * t + 7119 ∧ T^[k] (8192 * t + 7119) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7119 12288 10679 t (by decide),
    Function.iterate_succ_apply, sm 12288 10679 18432 16019 t (by decide),
    Function.iterate_succ_apply, sm 18432 16019 27648 24029 t (by decide),
    Function.iterate_succ_apply, sm 27648 24029 41472 36044 t (by decide),
    Function.iterate_succ_apply, sd 41472 36044 20736 18022 t (by decide),
    Function.iterate_succ_apply, sd 20736 18022 10368 9011 t (by decide),
    Function.iterate_succ_apply, sm 10368 9011 15552 13517 t (by decide),
    Function.iterate_succ_apply, sm 15552 13517 23328 20276 t (by decide),
    Function.iterate_succ_apply, sd 23328 20276 11664 10138 t (by decide),
    Function.iterate_succ_apply, sd 11664 10138 5832 5069 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7119 (n : ℕ) (h : n % 8192 = 7119) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7119 (n / 8192)
  rw [show 8192 * (n / 8192) + 7119 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7143 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7143) ∧ T^[k] (8192 * t + 7143) < 8192 * t + 7143 ∧ T^[k] (8192 * t + 7143) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7143 12288 10715 t (by decide),
    Function.iterate_succ_apply, sm 12288 10715 18432 16073 t (by decide),
    Function.iterate_succ_apply, sm 18432 16073 27648 24110 t (by decide),
    Function.iterate_succ_apply, sd 27648 24110 13824 12055 t (by decide),
    Function.iterate_succ_apply, sm 13824 12055 20736 18083 t (by decide),
    Function.iterate_succ_apply, sm 20736 18083 31104 27125 t (by decide),
    Function.iterate_succ_apply, sm 31104 27125 46656 40688 t (by decide),
    Function.iterate_succ_apply, sd 46656 40688 23328 20344 t (by decide),
    Function.iterate_succ_apply, sd 23328 20344 11664 10172 t (by decide),
    Function.iterate_succ_apply, sd 11664 10172 5832 5086 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7143 (n : ℕ) (h : n % 8192 = 7143) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7143 (n / 8192)
  rw [show 8192 * (n / 8192) + 7143 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7215 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7215) ∧ T^[k] (8192 * t + 7215) < 8192 * t + 7215 ∧ T^[k] (8192 * t + 7215) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7215 12288 10823 t (by decide),
    Function.iterate_succ_apply, sm 12288 10823 18432 16235 t (by decide),
    Function.iterate_succ_apply, sm 18432 16235 27648 24353 t (by decide),
    Function.iterate_succ_apply, sm 27648 24353 41472 36530 t (by decide),
    Function.iterate_succ_apply, sd 41472 36530 20736 18265 t (by decide),
    Function.iterate_succ_apply, sm 20736 18265 31104 27398 t (by decide),
    Function.iterate_succ_apply, sd 31104 27398 15552 13699 t (by decide),
    Function.iterate_succ_apply, sm 15552 13699 23328 20549 t (by decide),
    Function.iterate_succ_apply, sm 23328 20549 34992 30824 t (by decide),
    Function.iterate_succ_apply, sd 34992 30824 17496 15412 t (by decide),
    Function.iterate_succ_apply, sd 17496 15412 8748 7706 t (by decide),
    Function.iterate_succ_apply, sd 8748 7706 4374 3853 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7215 (n : ℕ) (h : n % 8192 = 7215) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7215 (n / 8192)
  rw [show 8192 * (n / 8192) + 7215 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7239 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7239) ∧ T^[k] (8192 * t + 7239) < 8192 * t + 7239 ∧ T^[k] (8192 * t + 7239) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7239 12288 10859 t (by decide),
    Function.iterate_succ_apply, sm 12288 10859 18432 16289 t (by decide),
    Function.iterate_succ_apply, sm 18432 16289 27648 24434 t (by decide),
    Function.iterate_succ_apply, sd 27648 24434 13824 12217 t (by decide),
    Function.iterate_succ_apply, sm 13824 12217 20736 18326 t (by decide),
    Function.iterate_succ_apply, sd 20736 18326 10368 9163 t (by decide),
    Function.iterate_succ_apply, sm 10368 9163 15552 13745 t (by decide),
    Function.iterate_succ_apply, sm 15552 13745 23328 20618 t (by decide),
    Function.iterate_succ_apply, sd 23328 20618 11664 10309 t (by decide),
    Function.iterate_succ_apply, sm 11664 10309 17496 15464 t (by decide),
    Function.iterate_succ_apply, sd 17496 15464 8748 7732 t (by decide),
    Function.iterate_succ_apply, sd 8748 7732 4374 3866 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7239 (n : ℕ) (h : n % 8192 = 7239) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7239 (n / 8192)
  rw [show 8192 * (n / 8192) + 7239 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7259 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7259) ∧ T^[k] (8192 * t + 7259) < 8192 * t + 7259 ∧ T^[k] (8192 * t + 7259) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7259 12288 10889 t (by decide),
    Function.iterate_succ_apply, sm 12288 10889 18432 16334 t (by decide),
    Function.iterate_succ_apply, sd 18432 16334 9216 8167 t (by decide),
    Function.iterate_succ_apply, sm 9216 8167 13824 12251 t (by decide),
    Function.iterate_succ_apply, sm 13824 12251 20736 18377 t (by decide),
    Function.iterate_succ_apply, sm 20736 18377 31104 27566 t (by decide),
    Function.iterate_succ_apply, sd 31104 27566 15552 13783 t (by decide),
    Function.iterate_succ_apply, sm 15552 13783 23328 20675 t (by decide),
    Function.iterate_succ_apply, sm 23328 20675 34992 31013 t (by decide),
    Function.iterate_succ_apply, sm 34992 31013 52488 46520 t (by decide),
    Function.iterate_succ_apply, sd 52488 46520 26244 23260 t (by decide),
    Function.iterate_succ_apply, sd 26244 23260 13122 11630 t (by decide),
    Function.iterate_succ_apply, sd 13122 11630 6561 5815 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7259 (n : ℕ) (h : n % 8192 = 7259) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7259 (n / 8192)
  rw [show 8192 * (n / 8192) + 7259 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7375 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7375) ∧ T^[k] (8192 * t + 7375) < 8192 * t + 7375 ∧ T^[k] (8192 * t + 7375) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7375 12288 11063 t (by decide),
    Function.iterate_succ_apply, sm 12288 11063 18432 16595 t (by decide),
    Function.iterate_succ_apply, sm 18432 16595 27648 24893 t (by decide),
    Function.iterate_succ_apply, sm 27648 24893 41472 37340 t (by decide),
    Function.iterate_succ_apply, sd 41472 37340 20736 18670 t (by decide),
    Function.iterate_succ_apply, sd 20736 18670 10368 9335 t (by decide),
    Function.iterate_succ_apply, sm 10368 9335 15552 14003 t (by decide),
    Function.iterate_succ_apply, sm 15552 14003 23328 21005 t (by decide),
    Function.iterate_succ_apply, sm 23328 21005 34992 31508 t (by decide),
    Function.iterate_succ_apply, sd 34992 31508 17496 15754 t (by decide),
    Function.iterate_succ_apply, sd 17496 15754 8748 7877 t (by decide),
    Function.iterate_succ_apply, sm 8748 7877 13122 11816 t (by decide),
    Function.iterate_succ_apply, sd 13122 11816 6561 5908 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7375 (n : ℕ) (h : n % 8192 = 7375) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7375 (n / 8192)
  rw [show 8192 * (n / 8192) + 7375 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7391 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7391) ∧ T^[k] (8192 * t + 7391) < 8192 * t + 7391 ∧ T^[k] (8192 * t + 7391) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7391 12288 11087 t (by decide),
    Function.iterate_succ_apply, sm 12288 11087 18432 16631 t (by decide),
    Function.iterate_succ_apply, sm 18432 16631 27648 24947 t (by decide),
    Function.iterate_succ_apply, sm 27648 24947 41472 37421 t (by decide),
    Function.iterate_succ_apply, sm 41472 37421 62208 56132 t (by decide),
    Function.iterate_succ_apply, sd 62208 56132 31104 28066 t (by decide),
    Function.iterate_succ_apply, sd 31104 28066 15552 14033 t (by decide),
    Function.iterate_succ_apply, sm 15552 14033 23328 21050 t (by decide),
    Function.iterate_succ_apply, sd 23328 21050 11664 10525 t (by decide),
    Function.iterate_succ_apply, sm 11664 10525 17496 15788 t (by decide),
    Function.iterate_succ_apply, sd 17496 15788 8748 7894 t (by decide),
    Function.iterate_succ_apply, sd 8748 7894 4374 3947 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7391 (n : ℕ) (h : n % 8192 = 7391) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7391 (n / 8192)
  rw [show 8192 * (n / 8192) + 7391 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7399 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7399) ∧ T^[k] (8192 * t + 7399) < 8192 * t + 7399 ∧ T^[k] (8192 * t + 7399) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7399 12288 11099 t (by decide),
    Function.iterate_succ_apply, sm 12288 11099 18432 16649 t (by decide),
    Function.iterate_succ_apply, sm 18432 16649 27648 24974 t (by decide),
    Function.iterate_succ_apply, sd 27648 24974 13824 12487 t (by decide),
    Function.iterate_succ_apply, sm 13824 12487 20736 18731 t (by decide),
    Function.iterate_succ_apply, sm 20736 18731 31104 28097 t (by decide),
    Function.iterate_succ_apply, sm 31104 28097 46656 42146 t (by decide),
    Function.iterate_succ_apply, sd 46656 42146 23328 21073 t (by decide),
    Function.iterate_succ_apply, sm 23328 21073 34992 31610 t (by decide),
    Function.iterate_succ_apply, sd 34992 31610 17496 15805 t (by decide),
    Function.iterate_succ_apply, sm 17496 15805 26244 23708 t (by decide),
    Function.iterate_succ_apply, sd 26244 23708 13122 11854 t (by decide),
    Function.iterate_succ_apply, sd 13122 11854 6561 5927 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7399 (n : ℕ) (h : n % 8192 = 7399) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7399 (n / 8192)
  rw [show 8192 * (n / 8192) + 7399 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7455 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7455) ∧ T^[k] (8192 * t + 7455) < 8192 * t + 7455 ∧ T^[k] (8192 * t + 7455) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7455 12288 11183 t (by decide),
    Function.iterate_succ_apply, sm 12288 11183 18432 16775 t (by decide),
    Function.iterate_succ_apply, sm 18432 16775 27648 25163 t (by decide),
    Function.iterate_succ_apply, sm 27648 25163 41472 37745 t (by decide),
    Function.iterate_succ_apply, sm 41472 37745 62208 56618 t (by decide),
    Function.iterate_succ_apply, sd 62208 56618 31104 28309 t (by decide),
    Function.iterate_succ_apply, sm 31104 28309 46656 42464 t (by decide),
    Function.iterate_succ_apply, sd 46656 42464 23328 21232 t (by decide),
    Function.iterate_succ_apply, sd 23328 21232 11664 10616 t (by decide),
    Function.iterate_succ_apply, sd 11664 10616 5832 5308 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7455 (n : ℕ) (h : n % 8192 = 7455) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7455 (n / 8192)
  rw [show 8192 * (n / 8192) + 7455 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7495 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7495) ∧ T^[k] (8192 * t + 7495) < 8192 * t + 7495 ∧ T^[k] (8192 * t + 7495) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7495 12288 11243 t (by decide),
    Function.iterate_succ_apply, sm 12288 11243 18432 16865 t (by decide),
    Function.iterate_succ_apply, sm 18432 16865 27648 25298 t (by decide),
    Function.iterate_succ_apply, sd 27648 25298 13824 12649 t (by decide),
    Function.iterate_succ_apply, sm 13824 12649 20736 18974 t (by decide),
    Function.iterate_succ_apply, sd 20736 18974 10368 9487 t (by decide),
    Function.iterate_succ_apply, sm 10368 9487 15552 14231 t (by decide),
    Function.iterate_succ_apply, sm 15552 14231 23328 21347 t (by decide),
    Function.iterate_succ_apply, sm 23328 21347 34992 32021 t (by decide),
    Function.iterate_succ_apply, sm 34992 32021 52488 48032 t (by decide),
    Function.iterate_succ_apply, sd 52488 48032 26244 24016 t (by decide),
    Function.iterate_succ_apply, sd 26244 24016 13122 12008 t (by decide),
    Function.iterate_succ_apply, sd 13122 12008 6561 6004 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7495 (n : ℕ) (h : n % 8192 = 7495) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7495 (n / 8192)
  rw [show 8192 * (n / 8192) + 7495 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7515 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7515) ∧ T^[k] (8192 * t + 7515) < 8192 * t + 7515 ∧ T^[k] (8192 * t + 7515) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7515 12288 11273 t (by decide),
    Function.iterate_succ_apply, sm 12288 11273 18432 16910 t (by decide),
    Function.iterate_succ_apply, sd 18432 16910 9216 8455 t (by decide),
    Function.iterate_succ_apply, sm 9216 8455 13824 12683 t (by decide),
    Function.iterate_succ_apply, sm 13824 12683 20736 19025 t (by decide),
    Function.iterate_succ_apply, sm 20736 19025 31104 28538 t (by decide),
    Function.iterate_succ_apply, sd 31104 28538 15552 14269 t (by decide),
    Function.iterate_succ_apply, sm 15552 14269 23328 21404 t (by decide),
    Function.iterate_succ_apply, sd 23328 21404 11664 10702 t (by decide),
    Function.iterate_succ_apply, sd 11664 10702 5832 5351 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7515 (n : ℕ) (h : n % 8192 = 7515) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7515 (n / 8192)
  rw [show 8192 * (n / 8192) + 7515 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7535 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7535) ∧ T^[k] (8192 * t + 7535) < 8192 * t + 7535 ∧ T^[k] (8192 * t + 7535) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7535 12288 11303 t (by decide),
    Function.iterate_succ_apply, sm 12288 11303 18432 16955 t (by decide),
    Function.iterate_succ_apply, sm 18432 16955 27648 25433 t (by decide),
    Function.iterate_succ_apply, sm 27648 25433 41472 38150 t (by decide),
    Function.iterate_succ_apply, sd 41472 38150 20736 19075 t (by decide),
    Function.iterate_succ_apply, sm 20736 19075 31104 28613 t (by decide),
    Function.iterate_succ_apply, sm 31104 28613 46656 42920 t (by decide),
    Function.iterate_succ_apply, sd 46656 42920 23328 21460 t (by decide),
    Function.iterate_succ_apply, sd 23328 21460 11664 10730 t (by decide),
    Function.iterate_succ_apply, sd 11664 10730 5832 5365 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7535 (n : ℕ) (h : n % 8192 = 7535) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7535 (n / 8192)
  rw [show 8192 * (n / 8192) + 7535 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7591 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7591) ∧ T^[k] (8192 * t + 7591) < 8192 * t + 7591 ∧ T^[k] (8192 * t + 7591) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7591 12288 11387 t (by decide),
    Function.iterate_succ_apply, sm 12288 11387 18432 17081 t (by decide),
    Function.iterate_succ_apply, sm 18432 17081 27648 25622 t (by decide),
    Function.iterate_succ_apply, sd 27648 25622 13824 12811 t (by decide),
    Function.iterate_succ_apply, sm 13824 12811 20736 19217 t (by decide),
    Function.iterate_succ_apply, sm 20736 19217 31104 28826 t (by decide),
    Function.iterate_succ_apply, sd 31104 28826 15552 14413 t (by decide),
    Function.iterate_succ_apply, sm 15552 14413 23328 21620 t (by decide),
    Function.iterate_succ_apply, sd 23328 21620 11664 10810 t (by decide),
    Function.iterate_succ_apply, sd 11664 10810 5832 5405 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7591 (n : ℕ) (h : n % 8192 = 7591) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7591 (n / 8192)
  rw [show 8192 * (n / 8192) + 7591 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7631 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7631) ∧ T^[k] (8192 * t + 7631) < 8192 * t + 7631 ∧ T^[k] (8192 * t + 7631) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7631 12288 11447 t (by decide),
    Function.iterate_succ_apply, sm 12288 11447 18432 17171 t (by decide),
    Function.iterate_succ_apply, sm 18432 17171 27648 25757 t (by decide),
    Function.iterate_succ_apply, sm 27648 25757 41472 38636 t (by decide),
    Function.iterate_succ_apply, sd 41472 38636 20736 19318 t (by decide),
    Function.iterate_succ_apply, sd 20736 19318 10368 9659 t (by decide),
    Function.iterate_succ_apply, sm 10368 9659 15552 14489 t (by decide),
    Function.iterate_succ_apply, sm 15552 14489 23328 21734 t (by decide),
    Function.iterate_succ_apply, sd 23328 21734 11664 10867 t (by decide),
    Function.iterate_succ_apply, sm 11664 10867 17496 16301 t (by decide),
    Function.iterate_succ_apply, sm 17496 16301 26244 24452 t (by decide),
    Function.iterate_succ_apply, sd 26244 24452 13122 12226 t (by decide),
    Function.iterate_succ_apply, sd 13122 12226 6561 6113 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7631 (n : ℕ) (h : n % 8192 = 7631) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7631 (n / 8192)
  rw [show 8192 * (n / 8192) + 7631 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7655 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7655) ∧ T^[k] (8192 * t + 7655) < 8192 * t + 7655 ∧ T^[k] (8192 * t + 7655) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7655 12288 11483 t (by decide),
    Function.iterate_succ_apply, sm 12288 11483 18432 17225 t (by decide),
    Function.iterate_succ_apply, sm 18432 17225 27648 25838 t (by decide),
    Function.iterate_succ_apply, sd 27648 25838 13824 12919 t (by decide),
    Function.iterate_succ_apply, sm 13824 12919 20736 19379 t (by decide),
    Function.iterate_succ_apply, sm 20736 19379 31104 29069 t (by decide),
    Function.iterate_succ_apply, sm 31104 29069 46656 43604 t (by decide),
    Function.iterate_succ_apply, sd 46656 43604 23328 21802 t (by decide),
    Function.iterate_succ_apply, sd 23328 21802 11664 10901 t (by decide),
    Function.iterate_succ_apply, sm 11664 10901 17496 16352 t (by decide),
    Function.iterate_succ_apply, sd 17496 16352 8748 8176 t (by decide),
    Function.iterate_succ_apply, sd 8748 8176 4374 4088 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7655 (n : ℕ) (h : n % 8192 = 7655) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7655 (n / 8192)
  rw [show 8192 * (n / 8192) + 7655 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7675 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7675) ∧ T^[k] (8192 * t + 7675) < 8192 * t + 7675 ∧ T^[k] (8192 * t + 7675) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7675 12288 11513 t (by decide),
    Function.iterate_succ_apply, sm 12288 11513 18432 17270 t (by decide),
    Function.iterate_succ_apply, sd 18432 17270 9216 8635 t (by decide),
    Function.iterate_succ_apply, sm 9216 8635 13824 12953 t (by decide),
    Function.iterate_succ_apply, sm 13824 12953 20736 19430 t (by decide),
    Function.iterate_succ_apply, sd 20736 19430 10368 9715 t (by decide),
    Function.iterate_succ_apply, sm 10368 9715 15552 14573 t (by decide),
    Function.iterate_succ_apply, sm 15552 14573 23328 21860 t (by decide),
    Function.iterate_succ_apply, sd 23328 21860 11664 10930 t (by decide),
    Function.iterate_succ_apply, sd 11664 10930 5832 5465 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7675 (n : ℕ) (h : n % 8192 = 7675) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7675 (n / 8192)
  rw [show 8192 * (n / 8192) + 7675 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7743 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7743) ∧ T^[k] (8192 * t + 7743) < 8192 * t + 7743 ∧ T^[k] (8192 * t + 7743) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7743 12288 11615 t (by decide),
    Function.iterate_succ_apply, sm 12288 11615 18432 17423 t (by decide),
    Function.iterate_succ_apply, sm 18432 17423 27648 26135 t (by decide),
    Function.iterate_succ_apply, sm 27648 26135 41472 39203 t (by decide),
    Function.iterate_succ_apply, sm 41472 39203 62208 58805 t (by decide),
    Function.iterate_succ_apply, sm 62208 58805 93312 88208 t (by decide),
    Function.iterate_succ_apply, sd 93312 88208 46656 44104 t (by decide),
    Function.iterate_succ_apply, sd 46656 44104 23328 22052 t (by decide),
    Function.iterate_succ_apply, sd 23328 22052 11664 11026 t (by decide),
    Function.iterate_succ_apply, sd 11664 11026 5832 5513 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7743 (n : ℕ) (h : n % 8192 = 7743) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7743 (n / 8192)
  rw [show 8192 * (n / 8192) + 7743 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7751 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7751) ∧ T^[k] (8192 * t + 7751) < 8192 * t + 7751 ∧ T^[k] (8192 * t + 7751) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7751 12288 11627 t (by decide),
    Function.iterate_succ_apply, sm 12288 11627 18432 17441 t (by decide),
    Function.iterate_succ_apply, sm 18432 17441 27648 26162 t (by decide),
    Function.iterate_succ_apply, sd 27648 26162 13824 13081 t (by decide),
    Function.iterate_succ_apply, sm 13824 13081 20736 19622 t (by decide),
    Function.iterate_succ_apply, sd 20736 19622 10368 9811 t (by decide),
    Function.iterate_succ_apply, sm 10368 9811 15552 14717 t (by decide),
    Function.iterate_succ_apply, sm 15552 14717 23328 22076 t (by decide),
    Function.iterate_succ_apply, sd 23328 22076 11664 11038 t (by decide),
    Function.iterate_succ_apply, sd 11664 11038 5832 5519 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7751 (n : ℕ) (h : n % 8192 = 7751) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7751 (n / 8192)
  rw [show 8192 * (n / 8192) + 7751 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7771 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7771) ∧ T^[k] (8192 * t + 7771) < 8192 * t + 7771 ∧ T^[k] (8192 * t + 7771) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7771 12288 11657 t (by decide),
    Function.iterate_succ_apply, sm 12288 11657 18432 17486 t (by decide),
    Function.iterate_succ_apply, sd 18432 17486 9216 8743 t (by decide),
    Function.iterate_succ_apply, sm 9216 8743 13824 13115 t (by decide),
    Function.iterate_succ_apply, sm 13824 13115 20736 19673 t (by decide),
    Function.iterate_succ_apply, sm 20736 19673 31104 29510 t (by decide),
    Function.iterate_succ_apply, sd 31104 29510 15552 14755 t (by decide),
    Function.iterate_succ_apply, sm 15552 14755 23328 22133 t (by decide),
    Function.iterate_succ_apply, sm 23328 22133 34992 33200 t (by decide),
    Function.iterate_succ_apply, sd 34992 33200 17496 16600 t (by decide),
    Function.iterate_succ_apply, sd 17496 16600 8748 8300 t (by decide),
    Function.iterate_succ_apply, sd 8748 8300 4374 4150 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7771 (n : ℕ) (h : n % 8192 = 7771) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7771 (n / 8192)
  rw [show 8192 * (n / 8192) + 7771 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7791 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7791) ∧ T^[k] (8192 * t + 7791) < 8192 * t + 7791 ∧ T^[k] (8192 * t + 7791) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7791 12288 11687 t (by decide),
    Function.iterate_succ_apply, sm 12288 11687 18432 17531 t (by decide),
    Function.iterate_succ_apply, sm 18432 17531 27648 26297 t (by decide),
    Function.iterate_succ_apply, sm 27648 26297 41472 39446 t (by decide),
    Function.iterate_succ_apply, sd 41472 39446 20736 19723 t (by decide),
    Function.iterate_succ_apply, sm 20736 19723 31104 29585 t (by decide),
    Function.iterate_succ_apply, sm 31104 29585 46656 44378 t (by decide),
    Function.iterate_succ_apply, sd 46656 44378 23328 22189 t (by decide),
    Function.iterate_succ_apply, sm 23328 22189 34992 33284 t (by decide),
    Function.iterate_succ_apply, sd 34992 33284 17496 16642 t (by decide),
    Function.iterate_succ_apply, sd 17496 16642 8748 8321 t (by decide),
    Function.iterate_succ_apply, sm 8748 8321 13122 12482 t (by decide),
    Function.iterate_succ_apply, sd 13122 12482 6561 6241 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7791 (n : ℕ) (h : n % 8192 = 7791) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7791 (n / 8192)
  rw [show 8192 * (n / 8192) + 7791 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7847 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7847) ∧ T^[k] (8192 * t + 7847) < 8192 * t + 7847 ∧ T^[k] (8192 * t + 7847) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7847 12288 11771 t (by decide),
    Function.iterate_succ_apply, sm 12288 11771 18432 17657 t (by decide),
    Function.iterate_succ_apply, sm 18432 17657 27648 26486 t (by decide),
    Function.iterate_succ_apply, sd 27648 26486 13824 13243 t (by decide),
    Function.iterate_succ_apply, sm 13824 13243 20736 19865 t (by decide),
    Function.iterate_succ_apply, sm 20736 19865 31104 29798 t (by decide),
    Function.iterate_succ_apply, sd 31104 29798 15552 14899 t (by decide),
    Function.iterate_succ_apply, sm 15552 14899 23328 22349 t (by decide),
    Function.iterate_succ_apply, sm 23328 22349 34992 33524 t (by decide),
    Function.iterate_succ_apply, sd 34992 33524 17496 16762 t (by decide),
    Function.iterate_succ_apply, sd 17496 16762 8748 8381 t (by decide),
    Function.iterate_succ_apply, sm 8748 8381 13122 12572 t (by decide),
    Function.iterate_succ_apply, sd 13122 12572 6561 6286 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7847 (n : ℕ) (h : n % 8192 = 7847) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7847 (n / 8192)
  rw [show 8192 * (n / 8192) + 7847 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7903 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7903) ∧ T^[k] (8192 * t + 7903) < 8192 * t + 7903 ∧ T^[k] (8192 * t + 7903) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7903 12288 11855 t (by decide),
    Function.iterate_succ_apply, sm 12288 11855 18432 17783 t (by decide),
    Function.iterate_succ_apply, sm 18432 17783 27648 26675 t (by decide),
    Function.iterate_succ_apply, sm 27648 26675 41472 40013 t (by decide),
    Function.iterate_succ_apply, sm 41472 40013 62208 60020 t (by decide),
    Function.iterate_succ_apply, sd 62208 60020 31104 30010 t (by decide),
    Function.iterate_succ_apply, sd 31104 30010 15552 15005 t (by decide),
    Function.iterate_succ_apply, sm 15552 15005 23328 22508 t (by decide),
    Function.iterate_succ_apply, sd 23328 22508 11664 11254 t (by decide),
    Function.iterate_succ_apply, sd 11664 11254 5832 5627 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7903 (n : ℕ) (h : n % 8192 = 7903) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7903 (n / 8192)
  rw [show 8192 * (n / 8192) + 7903 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7911 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7911) ∧ T^[k] (8192 * t + 7911) < 8192 * t + 7911 ∧ T^[k] (8192 * t + 7911) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7911 12288 11867 t (by decide),
    Function.iterate_succ_apply, sm 12288 11867 18432 17801 t (by decide),
    Function.iterate_succ_apply, sm 18432 17801 27648 26702 t (by decide),
    Function.iterate_succ_apply, sd 27648 26702 13824 13351 t (by decide),
    Function.iterate_succ_apply, sm 13824 13351 20736 20027 t (by decide),
    Function.iterate_succ_apply, sm 20736 20027 31104 30041 t (by decide),
    Function.iterate_succ_apply, sm 31104 30041 46656 45062 t (by decide),
    Function.iterate_succ_apply, sd 46656 45062 23328 22531 t (by decide),
    Function.iterate_succ_apply, sm 23328 22531 34992 33797 t (by decide),
    Function.iterate_succ_apply, sm 34992 33797 52488 50696 t (by decide),
    Function.iterate_succ_apply, sd 52488 50696 26244 25348 t (by decide),
    Function.iterate_succ_apply, sd 26244 25348 13122 12674 t (by decide),
    Function.iterate_succ_apply, sd 13122 12674 6561 6337 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7911 (n : ℕ) (h : n % 8192 = 7911) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7911 (n / 8192)
  rw [show 8192 * (n / 8192) + 7911 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7967 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7967) ∧ T^[k] (8192 * t + 7967) < 8192 * t + 7967 ∧ T^[k] (8192 * t + 7967) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7967 12288 11951 t (by decide),
    Function.iterate_succ_apply, sm 12288 11951 18432 17927 t (by decide),
    Function.iterate_succ_apply, sm 18432 17927 27648 26891 t (by decide),
    Function.iterate_succ_apply, sm 27648 26891 41472 40337 t (by decide),
    Function.iterate_succ_apply, sm 41472 40337 62208 60506 t (by decide),
    Function.iterate_succ_apply, sd 62208 60506 31104 30253 t (by decide),
    Function.iterate_succ_apply, sm 31104 30253 46656 45380 t (by decide),
    Function.iterate_succ_apply, sd 46656 45380 23328 22690 t (by decide),
    Function.iterate_succ_apply, sd 23328 22690 11664 11345 t (by decide),
    Function.iterate_succ_apply, sm 11664 11345 17496 17018 t (by decide),
    Function.iterate_succ_apply, sd 17496 17018 8748 8509 t (by decide),
    Function.iterate_succ_apply, sm 8748 8509 13122 12764 t (by decide),
    Function.iterate_succ_apply, sd 13122 12764 6561 6382 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7967 (n : ℕ) (h : n % 8192 = 7967) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7967 (n / 8192)
  rw [show 8192 * (n / 8192) + 7967 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d7983 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 7983) ∧ T^[k] (8192 * t + 7983) < 8192 * t + 7983 ∧ T^[k] (8192 * t + 7983) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7983 12288 11975 t (by decide),
    Function.iterate_succ_apply, sm 12288 11975 18432 17963 t (by decide),
    Function.iterate_succ_apply, sm 18432 17963 27648 26945 t (by decide),
    Function.iterate_succ_apply, sm 27648 26945 41472 40418 t (by decide),
    Function.iterate_succ_apply, sd 41472 40418 20736 20209 t (by decide),
    Function.iterate_succ_apply, sm 20736 20209 31104 30314 t (by decide),
    Function.iterate_succ_apply, sd 31104 30314 15552 15157 t (by decide),
    Function.iterate_succ_apply, sm 15552 15157 23328 22736 t (by decide),
    Function.iterate_succ_apply, sd 23328 22736 11664 11368 t (by decide),
    Function.iterate_succ_apply, sd 11664 11368 5832 5684 t (by decide), Function.iterate_zero_apply]
  omega

lemma e7983 (n : ℕ) (h : n % 8192 = 7983) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d7983 (n / 8192)
  rw [show 8192 * (n / 8192) + 7983 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d8007 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 8007) ∧ T^[k] (8192 * t + 8007) < 8192 * t + 8007 ∧ T^[k] (8192 * t + 8007) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 8007 12288 12011 t (by decide),
    Function.iterate_succ_apply, sm 12288 12011 18432 18017 t (by decide),
    Function.iterate_succ_apply, sm 18432 18017 27648 27026 t (by decide),
    Function.iterate_succ_apply, sd 27648 27026 13824 13513 t (by decide),
    Function.iterate_succ_apply, sm 13824 13513 20736 20270 t (by decide),
    Function.iterate_succ_apply, sd 20736 20270 10368 10135 t (by decide),
    Function.iterate_succ_apply, sm 10368 10135 15552 15203 t (by decide),
    Function.iterate_succ_apply, sm 15552 15203 23328 22805 t (by decide),
    Function.iterate_succ_apply, sm 23328 22805 34992 34208 t (by decide),
    Function.iterate_succ_apply, sd 34992 34208 17496 17104 t (by decide),
    Function.iterate_succ_apply, sd 17496 17104 8748 8552 t (by decide),
    Function.iterate_succ_apply, sd 8748 8552 4374 4276 t (by decide), Function.iterate_zero_apply]
  omega

lemma e8007 (n : ℕ) (h : n % 8192 = 8007) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d8007 (n / 8192)
  rw [show 8192 * (n / 8192) + 8007 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d8047 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 8047) ∧ T^[k] (8192 * t + 8047) < 8192 * t + 8047 ∧ T^[k] (8192 * t + 8047) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 8047 12288 12071 t (by decide),
    Function.iterate_succ_apply, sm 12288 12071 18432 18107 t (by decide),
    Function.iterate_succ_apply, sm 18432 18107 27648 27161 t (by decide),
    Function.iterate_succ_apply, sm 27648 27161 41472 40742 t (by decide),
    Function.iterate_succ_apply, sd 41472 40742 20736 20371 t (by decide),
    Function.iterate_succ_apply, sm 20736 20371 31104 30557 t (by decide),
    Function.iterate_succ_apply, sm 31104 30557 46656 45836 t (by decide),
    Function.iterate_succ_apply, sd 46656 45836 23328 22918 t (by decide),
    Function.iterate_succ_apply, sd 23328 22918 11664 11459 t (by decide),
    Function.iterate_succ_apply, sm 11664 11459 17496 17189 t (by decide),
    Function.iterate_succ_apply, sm 17496 17189 26244 25784 t (by decide),
    Function.iterate_succ_apply, sd 26244 25784 13122 12892 t (by decide),
    Function.iterate_succ_apply, sd 13122 12892 6561 6446 t (by decide), Function.iterate_zero_apply]
  omega

lemma e8047 (n : ℕ) (h : n % 8192 = 8047) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d8047 (n / 8192)
  rw [show 8192 * (n / 8192) + 8047 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d8091 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 8091) ∧ T^[k] (8192 * t + 8091) < 8192 * t + 8091 ∧ T^[k] (8192 * t + 8091) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 8091 12288 12137 t (by decide),
    Function.iterate_succ_apply, sm 12288 12137 18432 18206 t (by decide),
    Function.iterate_succ_apply, sd 18432 18206 9216 9103 t (by decide),
    Function.iterate_succ_apply, sm 9216 9103 13824 13655 t (by decide),
    Function.iterate_succ_apply, sm 13824 13655 20736 20483 t (by decide),
    Function.iterate_succ_apply, sm 20736 20483 31104 30725 t (by decide),
    Function.iterate_succ_apply, sm 31104 30725 46656 46088 t (by decide),
    Function.iterate_succ_apply, sd 46656 46088 23328 23044 t (by decide),
    Function.iterate_succ_apply, sd 23328 23044 11664 11522 t (by decide),
    Function.iterate_succ_apply, sd 11664 11522 5832 5761 t (by decide), Function.iterate_zero_apply]
  omega

lemma e8091 (n : ℕ) (h : n % 8192 = 8091) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d8091 (n / 8192)
  rw [show 8192 * (n / 8192) + 8091 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d8103 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 8103) ∧ T^[k] (8192 * t + 8103) < 8192 * t + 8103 ∧ T^[k] (8192 * t + 8103) % 3 ≠ 0 := by
  refine ⟨13, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 8103 12288 12155 t (by decide),
    Function.iterate_succ_apply, sm 12288 12155 18432 18233 t (by decide),
    Function.iterate_succ_apply, sm 18432 18233 27648 27350 t (by decide),
    Function.iterate_succ_apply, sd 27648 27350 13824 13675 t (by decide),
    Function.iterate_succ_apply, sm 13824 13675 20736 20513 t (by decide),
    Function.iterate_succ_apply, sm 20736 20513 31104 30770 t (by decide),
    Function.iterate_succ_apply, sd 31104 30770 15552 15385 t (by decide),
    Function.iterate_succ_apply, sm 15552 15385 23328 23078 t (by decide),
    Function.iterate_succ_apply, sd 23328 23078 11664 11539 t (by decide),
    Function.iterate_succ_apply, sm 11664 11539 17496 17309 t (by decide),
    Function.iterate_succ_apply, sm 17496 17309 26244 25964 t (by decide),
    Function.iterate_succ_apply, sd 26244 25964 13122 12982 t (by decide),
    Function.iterate_succ_apply, sd 13122 12982 6561 6491 t (by decide), Function.iterate_zero_apply]
  omega

lemma e8103 (n : ℕ) (h : n % 8192 = 8103) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d8103 (n / 8192)
  rw [show 8192 * (n / 8192) + 8103 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d8143 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 8143) ∧ T^[k] (8192 * t + 8143) < 8192 * t + 8143 ∧ T^[k] (8192 * t + 8143) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 8143 12288 12215 t (by decide),
    Function.iterate_succ_apply, sm 12288 12215 18432 18323 t (by decide),
    Function.iterate_succ_apply, sm 18432 18323 27648 27485 t (by decide),
    Function.iterate_succ_apply, sm 27648 27485 41472 41228 t (by decide),
    Function.iterate_succ_apply, sd 41472 41228 20736 20614 t (by decide),
    Function.iterate_succ_apply, sd 20736 20614 10368 10307 t (by decide),
    Function.iterate_succ_apply, sm 10368 10307 15552 15461 t (by decide),
    Function.iterate_succ_apply, sm 15552 15461 23328 23192 t (by decide),
    Function.iterate_succ_apply, sd 23328 23192 11664 11596 t (by decide),
    Function.iterate_succ_apply, sd 11664 11596 5832 5798 t (by decide), Function.iterate_zero_apply]
  omega

lemma e8143 (n : ℕ) (h : n % 8192 = 8143) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d8143 (n / 8192)
  rw [show 8192 * (n / 8192) + 8143 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d8159 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 8159) ∧ T^[k] (8192 * t + 8159) < 8192 * t + 8159 ∧ T^[k] (8192 * t + 8159) % 3 ≠ 0 := by
  refine ⟨12, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 8159 12288 12239 t (by decide),
    Function.iterate_succ_apply, sm 12288 12239 18432 18359 t (by decide),
    Function.iterate_succ_apply, sm 18432 18359 27648 27539 t (by decide),
    Function.iterate_succ_apply, sm 27648 27539 41472 41309 t (by decide),
    Function.iterate_succ_apply, sm 41472 41309 62208 61964 t (by decide),
    Function.iterate_succ_apply, sd 62208 61964 31104 30982 t (by decide),
    Function.iterate_succ_apply, sd 31104 30982 15552 15491 t (by decide),
    Function.iterate_succ_apply, sm 15552 15491 23328 23237 t (by decide),
    Function.iterate_succ_apply, sm 23328 23237 34992 34856 t (by decide),
    Function.iterate_succ_apply, sd 34992 34856 17496 17428 t (by decide),
    Function.iterate_succ_apply, sd 17496 17428 8748 8714 t (by decide),
    Function.iterate_succ_apply, sd 8748 8714 4374 4357 t (by decide), Function.iterate_zero_apply]
  omega

lemma e8159 (n : ℕ) (h : n % 8192 = 8159) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d8159 (n / 8192)
  rw [show 8192 * (n / 8192) + 8159 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

lemma d8167 (t : ℕ) : ∃ k : ℕ, 0 < T^[k] (8192 * t + 8167) ∧ T^[k] (8192 * t + 8167) < 8192 * t + 8167 ∧ T^[k] (8192 * t + 8167) % 3 ≠ 0 := by
  refine ⟨10, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 8167 12288 12251 t (by decide),
    Function.iterate_succ_apply, sm 12288 12251 18432 18377 t (by decide),
    Function.iterate_succ_apply, sm 18432 18377 27648 27566 t (by decide),
    Function.iterate_succ_apply, sd 27648 27566 13824 13783 t (by decide),
    Function.iterate_succ_apply, sm 13824 13783 20736 20675 t (by decide),
    Function.iterate_succ_apply, sm 20736 20675 31104 31013 t (by decide),
    Function.iterate_succ_apply, sm 31104 31013 46656 46520 t (by decide),
    Function.iterate_succ_apply, sd 46656 46520 23328 23260 t (by decide),
    Function.iterate_succ_apply, sd 23328 23260 11664 11630 t (by decide),
    Function.iterate_succ_apply, sd 11664 11630 5832 5815 t (by decide), Function.iterate_zero_apply]
  omega

lemma e8167 (n : ℕ) (h : n % 8192 = 8167) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ T^[k] n = T^[l] m := by
  obtain ⟨k, h1, h2, h3⟩ := d8167 (n / 8192)
  rw [show 8192 * (n / 8192) + 8167 = n by omega] at h1 h2 h3
  exact ⟨T^[k] n, k, 0, h1, h2, h3, rfl⟩

end OMA.FCoeis_a000079_R2_H2_R1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a000079_R2_H2_R1.H1 := by
  intro n _ _ _ _ _ _ hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e191 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e207 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e231 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e255 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e287 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e303 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e347 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e367 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e383 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e423 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e463 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e507 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e539 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e543 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e575 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e583 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e615 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e623 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e679 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e719 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e735 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e799 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e815 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e879 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e923 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e935 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e975 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e999 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1019 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1071 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1087 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1135 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1191 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1215 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1231 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1247 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1311 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1327 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1371 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1391 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1435 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1447 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1531 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1563 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1567 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1599 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1607 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1647 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1703 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1727 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1759 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1787 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1823 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1839 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1855 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1947 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1983 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e1999 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2015 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2023 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2031 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2075 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2079 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2095 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2203 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2239 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2271 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2331 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2335 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2351 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2395 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2415 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2431 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2471 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2555 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2587 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2591 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2607 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2623 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2631 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2663 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2783 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2863 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2907 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2971 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e2975 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3023 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3039 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3047 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3067 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3119 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3135 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3143 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3295 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3359 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3419 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3439 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3455 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3483 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3495 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3551 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3559 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3579 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3647 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3655 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3675 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3687 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3807 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3835 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3887 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3903 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3911 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3967 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e3995 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4047 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4063 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4071 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4079 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4091 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4159 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4199 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4223 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4251 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4327 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4383 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4443 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4455 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4463 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4479 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4507 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4519 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4559 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4603 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4671 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4679 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4711 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4831 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4859 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4911 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4927 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4955 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e4975 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5019 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5023 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5031 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5071 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5095 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5103 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5115 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5183 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5191 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5275 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5327 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5371 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5407 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5439 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5467 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5487 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5531 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5543 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5607 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5615 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5627 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5695 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5703 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5723 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5743 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5787 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5799 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5855 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5871 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5883 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5919 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5935 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5951 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5959 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e5979 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6043 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6047 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6095 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6119 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6127 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6215 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6299 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6335 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6375 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6431 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6447 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6491 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6511 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6559 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6567 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6607 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6631 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6651 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6683 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6687 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6719 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6727 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6747 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6815 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6879 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6959 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e6983 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7003 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7023 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7067 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7071 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7079 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7119 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7143 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7215 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7239 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7259 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7375 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7391 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7399 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7455 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7495 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7515 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7535 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7591 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7631 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7655 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7675 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7743 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7751 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7771 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7791 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7847 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7903 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7911 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7967 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e7983 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e8007 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e8047 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e8091 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e8103 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e8143 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e8159 n h
  · exact OMA.FCoeis_a000079_R2_H2_R1.e8167 n h
