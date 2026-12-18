/-
  Exact Init-only Lean 4.36.0 formalization of core algebraic, telescoping,
  AM-HM, cyclotomic Q(sqrt(3), i), and rational parameter identities for:
    "Resolution of the MUB Certainty and Uncertainty Conjecture of
     Puchala, Rudnicki, Chabuda, Paraniak, and Zyczkowski"
  Author: Lluis Eriksson
  Standard axioms only (subset of {propext, Quot.sound}); zero sorry/admit/native_decide.
-/

namespace MubCertainty

-- ============================================================================
-- Section 1: Exact Rational Pair Representation & Basic Lemmas
-- ============================================================================

structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

@[reducible] def Q.eqv (x y : Q) : Prop := x.num * y.den = y.num * x.den

def Q.add (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def Q.sub (x y : Q) : Q :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def Q.mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

@[reducible] def Q.lt (x y : Q) : Prop := x.num * y.den < y.num * x.den

-- ============================================================================
-- Section 2: Theorem 1(b) — Exact 3-Variable AM-HM Sum-of-Squares Identity
-- ============================================================================

/-- Exact algebraic sum-of-squares witness for the 3-variable AM-HM inequality:
    (a + b + c)(bc + ac + ab) - 9abc = c(a-b)^2 + b(a-c)^2 + a(b-c)^2. -/
theorem am_hm_three_identity (a b c : Int) :
    (a + b + c) * (b * c + a * c + a * b) - 9 * a * b * c =
      c * (a - b) * (a - b) + b * (a - c) * (a - c) + a * (b - c) * (b - c) := by
  have h1 : (a + b + c) * (b * c + a * c + a * b) =
      a * b * c + a * b * c + a * b * c + a * a * c + a * a * b + b * b * c + a * b * b + b * c * c + a * c * c := by
    simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
    omega
  have h2 : c * (a - b) * (a - b) = a * a * c - (a * b * c + a * b * c) + b * b * c := by
    simp only [Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
    omega
  have h3 : b * (a - c) * (a - c) = a * a * b - (a * b * c + a * b * c) + b * c * c := by
    simp only [Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
    omega
  have h4 : a * (b - c) * (b - c) = a * b * b - (a * b * c + a * b * c) + a * c * c := by
    simp only [Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
    omega
  have h9 : 9 * a * b * c = 9 * (a * b * c) := by
    simp only [Int.mul_assoc]
  omega

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul_neg]
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

/-- For all positive integers a, b, c, (a + b + c)(bc + ac + ab) >= 9abc. -/
theorem am_hm_three_nonneg (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9 * a * b * c ≤ (a + b + c) * (b * c + a * c + a * b) := by
  have hid := am_hm_three_identity a b c
  have h1 : 0 ≤ c * (a - b) * (a - b) := by
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (Int.le_of_lt hc) (sq_nonneg_int (a - b))
  have h2 : 0 ≤ b * (a - c) * (a - c) := by
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (Int.le_of_lt hb) (sq_nonneg_int (a - c))
  have h3 : 0 ≤ a * (b - c) * (b - c) := by
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (Int.le_of_lt ha) (sq_nonneg_int (b - c))
  omega

/-- Equality in AM-HM for positive integers holds iff a = b = c. -/
theorem am_hm_three_eq_iff (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a + b + c) * (b * c + a * c + a * b) = 9 * a * b * c ↔ (a = b ∧ b = c) := by
  constructor
  · intro heq
    have hid := am_hm_three_identity a b c
    have h1 : 0 ≤ c * ((a - b) * (a - b)) := Int.mul_nonneg (Int.le_of_lt hc) (sq_nonneg_int (a - b))
    have h2 : 0 ≤ b * ((a - c) * (a - c)) := Int.mul_nonneg (Int.le_of_lt hb) (sq_nonneg_int (a - c))
    have h3 : 0 ≤ a * ((b - c) * (b - c)) := Int.mul_nonneg (Int.le_of_lt ha) (sq_nonneg_int (b - c))
    have hsum : c * ((a - b) * (a - b)) + b * ((a - c) * (a - c)) + a * ((b - c) * (b - c)) = 0 := by
      have : c * (a - b) * (a - b) = c * ((a - b) * (a - b)) := Int.mul_assoc c (a - b) (a - b)
      have : b * (a - c) * (a - c) = b * ((a - c) * (a - c)) := Int.mul_assoc b (a - c) (a - c)
      have : a * (b - c) * (b - c) = a * ((b - c) * (b - c)) := Int.mul_assoc a (b - c) (b - c)
      omega
    have hz1 : c * ((a - b) * (a - b)) = 0 := by omega
    have hz3 : a * ((b - c) * (b - c)) = 0 := by omega
    have hab0 : (a - b) * (a - b) = 0 := by
      rcases Int.mul_eq_zero.mp hz1 with hc0 | hsq
      · omega
      · exact hsq
    have hbc0 : (b - c) * (b - c) = 0 := by
      rcases Int.mul_eq_zero.mp hz3 with ha0 | hsq
      · omega
      · exact hsq
    have hab : a = b := by
      rcases Int.mul_eq_zero.mp hab0 with h | h <;> omega
    have hbc : b = c := by
      rcases Int.mul_eq_zero.mp hbc0 with h | h <;> omega
    exact ⟨hab, hbc⟩
  · rintro ⟨rfl, rfl⟩
    have hid := am_hm_three_identity a a a
    have h0 : a - a = 0 := by omega
    rw [h0] at hid
    simp only [Int.mul_zero, Int.add_zero] at hid
    omega

-- ============================================================================
-- Section 3: Theorem 1(d) — Exact Legendre Telescoping & N=2 Variance Margin
-- ============================================================================

/-- Cross-multiplied telescoping identity for all integers m:
    (2m+1)(2m+2) - (2m-1)(2m) = 2(4m+1).
    Dividing by (2m-1)(2m)(2m+1)(2m+2) = 4m(m+1)(2m-1)(2m+1) yields
    1/((2m-1)(2m)) - 1/((2m+1)(2m+2)) = (4m+1)/(2m(m+1)(2m-1)(2m+1)). -/
theorem legendre_telescoping_num (m : Int) :
    (2 * m + 1) * (2 * m + 2) - (2 * m - 1) * (2 * m) = 2 * (4 * m + 1) := by
  have h1 : (2 * m + 1) * (2 * m + 2) = 4 * (m * m) + 6 * m + 2 := by
    have : (2 * m) * (2 * m) = 4 * (m * m) := by
      calc (2 * m) * (2 * m) = (2 * 2) * (m * m) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 4 * (m * m) := rfl
    simp only [Int.mul_add, Int.add_mul]
    omega
  have h2 : (2 * m - 1) * (2 * m) = 4 * (m * m) - 2 * m := by
    have : (2 * m) * (2 * m) = 4 * (m * m) := by
      calc (2 * m) * (2 * m) = (2 * 2) * (m * m) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 4 * (m * m) := rfl
    simp only [Int.sub_mul]
    omega
  omega

theorem legendre_telescoping_den (m : Int) :
    (2 * m - 1) * (2 * m) * ((2 * m + 1) * (2 * m + 2)) =
      4 * m * (m + 1) * (2 * m - 1) * (2 * m + 1) := by
  have h : (2 * m) * (2 * m + 2) = 4 * m * (m + 1) := by
    have hm2 : (2 * m) * (2 * m) = 4 * (m * m) := by
      calc (2 * m) * (2 * m) = (2 * 2) * (m * m) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 4 * (m * m) := rfl
    have h4m : 4 * m * (m + 1) = 4 * (m * m) + 4 * m := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    have h4a : 4 * m * m = 4 * (m * m) := Int.mul_assoc 4 m m
    simp only [Int.mul_add]
    omega
  calc (2 * m - 1) * (2 * m) * ((2 * m + 1) * (2 * m + 2))
      = ((2 * m) * (2 * m + 2)) * (2 * m - 1) * (2 * m + 1) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = 4 * m * (m + 1) * (2 * m - 1) * (2 * m + 1) := by rw [h]

theorem n2_variance_stability_constants :
    let w1 : Q := ⟨5, 144, by omega⟩
    let m1_coeff := Q.mul ⟨3, 2, by omega⟩ w1
    let tail_coeff := Q.mul ⟨1, 16, by omega⟩ ⟨1, 6, by omega⟩
    let g_margin := Q.sub m1_coeff tail_coeff
    let var_stab := Q.mul ⟨2, 9, by omega⟩ g_margin
    Q.eqv m1_coeff ⟨5, 96, by omega⟩ ∧
    Q.eqv tail_coeff ⟨1, 96, by omega⟩ ∧
    Q.eqv g_margin ⟨1, 24, by omega⟩ ∧
    Q.eqv var_stab ⟨1, 108, by omega⟩ := by
  decide

-- ============================================================================
-- Section 4: Theorem 2 (N = 3) — Exact Cyclotomic Ring Z[sqrt(3), i]
-- ============================================================================

structure Z3I where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def Z3I.zero : Z3I := ⟨0, 0, 0, 0⟩
def Z3I.ofInt (n : Int) : Z3I := ⟨n, 0, 0, 0⟩
def Z3I.add (x y : Z3I) : Z3I := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def Z3I.sub (x y : Z3I) : Z3I := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def Z3I.conj (x : Z3I) : Z3I := ⟨x.a, x.b, -x.c, -x.d⟩
def Z3I.mul (x y : Z3I) : Z3I :=
  ⟨x.a * y.a + 3 * x.b * y.b - x.c * y.c - 3 * x.d * y.d,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + 3 * x.b * y.d + x.c * y.a + 3 * x.d * y.b,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩
def Z3I.norm2 (x : Z3I) : Z3I := Z3I.mul x (Z3I.conj x)

def s6_one : Z3I := ⟨6, 0, 0, 0⟩
def s6_invS3 : Z3I := ⟨0, 2, 0, 0⟩
def s6_w_invS3 : Z3I := ⟨0, -1, 3, 0⟩
def s6_w2_invS3 : Z3I := ⟨0, -1, -3, 0⟩

abbrev Vec3 := Z3I × Z3I × Z3I
abbrev Vec4 := Z3I × Z3I × Z3I × Z3I

def dot3 (u v : Vec3) : Z3I :=
  Z3I.add (Z3I.add (Z3I.mul u.1 v.1) (Z3I.mul u.2.1 v.2.1)) (Z3I.mul u.2.2 v.2.2)

def herm3 (u v : Vec3) : Z3I :=
  Z3I.add (Z3I.add (Z3I.mul u.1.conj v.1) (Z3I.mul u.2.1.conj v.2.1)) (Z3I.mul u.2.2.conj v.2.2)

def herm4 (u v : Vec4) : Z3I :=
  Z3I.add (Z3I.add (Z3I.mul u.1.conj v.1) (Z3I.mul u.2.1.conj v.2.1))
          (Z3I.add (Z3I.mul u.2.2.1.conj v.2.2.1) (Z3I.mul u.2.2.2.conj v.2.2.2))

def U0_row : Fin 3 → Vec3
  | ⟨0, _⟩ => (s6_one, Z3I.zero, Z3I.zero)
  | ⟨1, _⟩ => (Z3I.zero, s6_one, Z3I.zero)
  | ⟨2, _⟩ => (Z3I.zero, Z3I.zero, s6_one)

def U1_row : Fin 3 → Vec3
  | ⟨0, _⟩ => (s6_invS3, s6_invS3, s6_invS3)
  | ⟨1, _⟩ => (s6_invS3, s6_w_invS3, s6_w2_invS3)
  | ⟨2, _⟩ => (s6_invS3, s6_w2_invS3, s6_w_invS3)

def U2_row : Fin 3 → Vec3
  | ⟨0, _⟩ => (s6_invS3, s6_w2_invS3, s6_w2_invS3)
  | ⟨1, _⟩ => (s6_invS3, s6_invS3, s6_w_invS3)
  | ⟨2, _⟩ => (s6_invS3, s6_w_invS3, s6_invS3)

def U3_row : Fin 3 → Vec3
  | ⟨0, _⟩ => (s6_invS3, s6_w_invS3, s6_w_invS3)
  | ⟨1, _⟩ => (s6_invS3, s6_w2_invS3, s6_invS3)
  | ⟨2, _⟩ => (s6_invS3, s6_invS3, s6_w2_invS3)

theorem mub3_unitary_and_unbiased :
    (∀ i j : Fin 3, (herm3 (U1_row i) (U1_row j)).norm2 = if i = j then Z3I.ofInt 1296 else Z3I.zero) ∧
    (∀ i j : Fin 3, (herm3 (U2_row i) (U2_row j)).norm2 = if i = j then Z3I.ofInt 1296 else Z3I.zero) ∧
    (∀ i j : Fin 3, (herm3 (U3_row i) (U3_row j)).norm2 = if i = j then Z3I.ofInt 1296 else Z3I.zero) ∧
    (∀ i j : Fin 3, (herm3 (U0_row i) (U1_row j)).norm2 = Z3I.ofInt 432) ∧
    (∀ i j : Fin 3, (herm3 (U0_row i) (U2_row j)).norm2 = Z3I.ofInt 432) ∧
    (∀ i j : Fin 3, (herm3 (U0_row i) (U3_row j)).norm2 = Z3I.ofInt 432) ∧
    (∀ i j : Fin 3, (herm3 (U1_row i) (U2_row j)).norm2 = Z3I.ofInt 432) ∧
    (∀ i j : Fin 3, (herm3 (U1_row i) (U3_row j)).norm2 = Z3I.ofInt 432) ∧
    (∀ i j : Fin 3, (herm3 (U2_row i) (U3_row j)).norm2 = Z3I.ofInt 432) := by
  decide

theorem n3_pair01_tight_frame_and_obstruction :
    let v2 : Vec3 := (Z3I.ofInt 1, Z3I.ofInt (-1), Z3I.zero)
    let e1_2 : Vec3 := (Z3I.ofInt 1, Z3I.ofInt 1, Z3I.zero)
    let e2 : Vec3 := (Z3I.zero, Z3I.zero, Z3I.ofInt 1)
    let b0 := U0_row ⟨2, by omega⟩
    let b1 := U1_row ⟨0, by omega⟩
    let b2 := U2_row ⟨1, by omega⟩
    let b3 := U3_row ⟨2, by omega⟩
    dot3 b0 v2 = Z3I.zero ∧
    dot3 b1 v2 = Z3I.zero ∧
    dot3 b2 v2 = Z3I.zero ∧
    dot3 b3 v2 = Z3I.zero ∧
    let col0 : Vec4 := (dot3 b0 e1_2, dot3 b1 e1_2, dot3 b2 e1_2, dot3 b3 e1_2)
    let col1 : Vec4 := (dot3 b0 e2, dot3 b1 e2, dot3 b2 e2, dot3 b3 e2)
    herm4 col0 col0 = Z3I.ofInt 144 ∧
    herm4 col1 col1 = Z3I.ofInt 72 ∧
    herm4 col0 col1 = Z3I.zero ∧
    let hv1 : Vec3 := (Z3I.zero, Z3I.ofInt (-1), Z3I.zero)
    let rhs1 := Z3I.mul ⟨0, 0, -1, 0⟩ (dot3 b1 hv1)
    let rhs : Vec4 := (Z3I.zero, rhs1, Z3I.zero, Z3I.zero)
    let g0 := herm4 col0 rhs
    let g1 := herm4 col1 rhs
    let r0 := Z3I.sub (Z3I.sub (Z3I.mul (Z3I.ofInt 144) rhs.1) (Z3I.mul g0 col0.1)) (Z3I.mul (Z3I.mul (Z3I.ofInt 2) g1) col1.1)
    let r1 := Z3I.sub (Z3I.sub (Z3I.mul (Z3I.ofInt 144) rhs.2.1) (Z3I.mul g0 col0.2.1)) (Z3I.mul (Z3I.mul (Z3I.ofInt 2) g1) col1.2.1)
    let r2 := Z3I.sub (Z3I.sub (Z3I.mul (Z3I.ofInt 144) rhs.2.2.1) (Z3I.mul g0 col0.2.2.1)) (Z3I.mul (Z3I.mul (Z3I.ofInt 2) g1) col1.2.2.1)
    let r3 := Z3I.sub (Z3I.sub (Z3I.mul (Z3I.ofInt 144) rhs.2.2.2) (Z3I.mul g0 col0.2.2.2)) (Z3I.mul (Z3I.mul (Z3I.ofInt 2) g1) col1.2.2.2)
    r0.norm2 = Z3I.ofInt 20736 ∧
    r1.norm2 = Z3I.ofInt 62208 ∧
    r2.norm2 = Z3I.ofInt 20736 ∧
    r3.norm2 = Z3I.ofInt 20736 := by
  decide

theorem n3_pair12_tight_frame_and_obstruction :
    let v2 : Vec3 := (Z3I.zero, Z3I.ofInt 1, Z3I.ofInt (-1))
    let e1_2 : Vec3 := (Z3I.zero, Z3I.ofInt 1, Z3I.ofInt 1)
    let e2 : Vec3 := (Z3I.ofInt 1, Z3I.zero, Z3I.zero)
    let b0 := U0_row ⟨0, by omega⟩
    let b1 := U1_row ⟨0, by omega⟩
    let b2 := U2_row ⟨0, by omega⟩
    let b3 := U3_row ⟨0, by omega⟩
    dot3 b0 v2 = Z3I.zero ∧
    dot3 b1 v2 = Z3I.zero ∧
    dot3 b2 v2 = Z3I.zero ∧
    dot3 b3 v2 = Z3I.zero ∧
    let col0 : Vec4 := (dot3 b0 e1_2, dot3 b1 e1_2, dot3 b2 e1_2, dot3 b3 e1_2)
    let col1 : Vec4 := (dot3 b0 e2, dot3 b1 e2, dot3 b2 e2, dot3 b3 e2)
    herm4 col0 col0 = Z3I.ofInt 144 ∧
    herm4 col1 col1 = Z3I.ofInt 72 ∧
    herm4 col0 col1 = Z3I.zero ∧
    let hv1 : Vec3 := (Z3I.zero, Z3I.ofInt 1, Z3I.ofInt 1)
    let rhs1 := Z3I.mul ⟨0, 0, -1, 0⟩ (dot3 b1 hv1)
    let rhs : Vec4 := (Z3I.zero, rhs1, Z3I.zero, Z3I.zero)
    let g0 := herm4 col0 rhs
    let g1 := herm4 col1 rhs
    let r0 := Z3I.sub (Z3I.sub (Z3I.mul (Z3I.ofInt 144) rhs.1) (Z3I.mul g0 col0.1)) (Z3I.mul (Z3I.mul (Z3I.ofInt 2) g1) col1.1)
    let r1 := Z3I.sub (Z3I.sub (Z3I.mul (Z3I.ofInt 144) rhs.2.1) (Z3I.mul g0 col0.2.1)) (Z3I.mul (Z3I.mul (Z3I.ofInt 2) g1) col1.2.1)
    let r2 := Z3I.sub (Z3I.sub (Z3I.mul (Z3I.ofInt 144) rhs.2.2.1) (Z3I.mul g0 col0.2.2.1)) (Z3I.mul (Z3I.mul (Z3I.ofInt 2) g1) col1.2.2.1)
    let r3 := Z3I.sub (Z3I.sub (Z3I.mul (Z3I.ofInt 144) rhs.2.2.2) (Z3I.mul g0 col0.2.2.2)) (Z3I.mul (Z3I.mul (Z3I.ofInt 2) g1) col1.2.2.2)
    r0.norm2 = Z3I.ofInt 82944 ∧
    r1.norm2 = Z3I.ofInt 248832 ∧
    r2.norm2 = Z3I.ofInt 82944 ∧
    r3.norm2 = Z3I.ofInt 82944 := by
  decide

theorem theorem2_and_theorem4_rational_identities :
    (20736 + 62208 + 20736 + 20736) * 12 = 1492992 ∧
    (82944 + 248832 + 82944 + 82944) * 3 = 1492992 ∧
    (72 * 24) / 4 = 432 ∧
    Q.eqv (Q.sub ⟨1, 48, by omega⟩ ⟨1, 16, by omega⟩) ⟨-4, 96, by omega⟩ ∧
    21 * 79 = 1659 ∧
    1659 * 6 < 10000 ∧
    Q.lt (Q.add ⟨1, 13, by omega⟩ ⟨202 * 20 * 1000, 100 * 388, by omega⟩) ⟨110, 1, by omega⟩ ∧
    Q.lt (Q.add ⟨1, 15, by omega⟩ ⟨202 * 25 * 10000, 100 * 1985, by omega⟩) ⟨260, 1, by omega⟩ := by
  decide

end MubCertainty
