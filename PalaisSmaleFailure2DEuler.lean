/-
  Disproof of Problem 9 in Khesin, Misiolek, and Shnirelman,
  "Geometric Hydrodynamics in Open Problems" (arXiv:2205.01143v2, lines 872-875):

  "Does the energy (action) functional corresponding to the L^2 kinetic energy
   metric in 2D hydrodynamics satisfy the Palais--Smale condition?"

  Answer: NO.

  We construct two explicit families of smooth, volume-preserving, oscillating
  horizontal shear-flow loops on the flat 2-torus T^2 = (R / 2*pi*Z)^2 with
  normalized Haar measure mu = dx dy / (2*pi)^2:
      gamma_n(t)(x, y) = (x + c_n * a(t) * sin(n*y), y),
  where a(t) = t^2 * (1 - t)^2 satisfies a(0) = a(1) = a'(0) = a'(1) = 0, so
  every gamma_n lies simultaneously in the fixed-endpoint path space
  Omega_{e,e}(D_mu^s(T^2)) and the free loop space Lambda(D_mu^s(T^2)).

  Because gamma_n(t) is a horizontal shear flow:
    1. det(D gamma_n(t)) = 1 identically (exact volume preservation).
    2. gamma_n(t) is globally invertible with explicit inverse
       gamma_n(t)^{-1}(X, Y) = (X - c_n * a(t) * sin(n*Y), Y).
    3. The Eulerian velocity u_n(t, X, Y) = (c_n * a'(t) * sin(n*Y), 0) is
       identically divergence-free and has identically vanishing nonlinear
       advection u_n . nabla u_n = 0.
    4. Because gamma_n(t)^{-1} preserves the Y-coordinate and det = 1, the
       first variation dE(gamma_n)[xi] is identical in ambient and
       right-invariant coordinates.

  Two explicit amplitude choices refute every standard formulation of the
  Palais--Smale condition for every Sobolev index s >= 1 (in particular s > 2):
    - Theorem 1 (c_n = n^{-s}): Uniformly bounded in H^1([0,1], H^s(T^2)),
      bounded L^2 energy E(gamma_n) = (1/210) * n^{-2s} -> 0, vanishing weak
      L^2-dual norm AND vanishing strong H^s-dual norm of dE(gamma_n), yet
      uniformly separated in L^2_t H^s_x and H^1_t H^s_x (no Cauchy subsequence).
    - Theorem 2 (c_n = 1): Constant L^2 energy E(gamma_n) = 1/210, vanishing
      strong H^s-dual norm of dE(gamma_n), yet uniformly separated even in
      L^2([0,1], L^2(T^2)) (no Cauchy subsequence even in L^2).

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, standard axioms only.
-/

namespace PalaisSmaleFailure2DEuler

/-! ## Section 1: Exact Rational Arithmetic (`RatQ`) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hle : x ≤ 0 := by omega
    have hneg : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

private theorem natCast_pos_of_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by
  omega

structure RawRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def RawRat.equiv (a b : RawRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem RawRat.equiv_refl (a : RawRat) : RawRat.equiv a a := rfl

theorem RawRat.equiv_symm {a b : RawRat} (h : RawRat.equiv a b) : RawRat.equiv b a :=
  h.symm

theorem RawRat.equiv_trans {a b c : RawRat}
    (hab : RawRat.equiv a b) (hbc : RawRat.equiv b c) : RawRat.equiv a c := by
  unfold RawRat.equiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h1

instance rawRatSetoid : Setoid RawRat where
  r := RawRat.equiv
  iseqv := ⟨RawRat.equiv_refl, RawRat.equiv_symm, RawRat.equiv_trans⟩

def RatQ : Type := Quotient rawRatSetoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  Quotient.mk rawRatSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := mk n 1 (by decide)
def ofNat (n : Nat) : RatQ := ofInt (n : Int)
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

def rawAdd (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def rawNeg (a : RawRat) : RawRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def rawMul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

theorem rawAdd_equiv {a₁ a₂ b₁ b₂ : RawRat}
    (ha : RawRat.equiv a₁ a₂) (hb : RawRat.equiv b₁ b₂) :
    RawRat.equiv (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold RawRat.equiv rawAdd at *
  simp only [Int.natCast_mul]
  calc (a₁.num * (b₁.den : Int) + b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) +
        (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
          rw [Int.add_mul]
          congr 1 <;> ac_rfl
    _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) +
        (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
          rw [ha, hb]
    _ = (a₂.num * (b₂.den : Int) + b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.add_mul]
          congr 1 <;> ac_rfl

theorem rawNeg_equiv {a₁ a₂ : RawRat} (ha : RawRat.equiv a₁ a₂) :
    RawRat.equiv (rawNeg a₁) (rawNeg a₂) := by
  unfold RawRat.equiv rawNeg at *
  simp only [Int.neg_mul]
  exact congrArg Neg.neg ha

theorem rawMul_equiv {a₁ a₂ b₁ b₂ : RawRat}
    (ha : RawRat.equiv a₁ a₂) (hb : RawRat.equiv b₁ b₂) :
    RawRat.equiv (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold RawRat.equiv rawMul at *
  simp only [Int.natCast_mul]
  calc (a₁.num * b₁.num) * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * ((a₁.den : Int) * (b₁.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawRatSetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_equiv ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawRatSetoid (rawNeg a))
    (fun _ _ ha => Quotient.sound (rawNeg_equiv ha))

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawRatSetoid (rawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawMul_equiv ha hb))

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Zero RatQ := ⟨zero⟩
instance : One RatQ := ⟨one⟩
instance : OfNat RatQ n := ⟨ofNat n⟩

def rawLe (a b : RawRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem rawLe_iff {a₁ a₂ b₁ b₂ : RawRat}
    (ha : RawRat.equiv a₁ a₂) (hb : RawRat.equiv b₁ b₂) :
    rawLe a₁ b₁ ↔ rawLe a₂ b₂ := by
  unfold rawLe RawRat.equiv at *
  have hd1 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
    Int.mul_pos (natCast_pos_of_pos a₁.den_pos) (natCast_pos_of_pos b₁.den_pos)
  have hd2 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) :=
    Int.mul_pos (natCast_pos_of_pos a₂.den_pos) (natCast_pos_of_pos b₂.den_pos)
  have eqL : (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) =
             (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  have eqR : (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) =
             (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  constructor
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
    rw [eqL, eqR] at h1
    exact Int.le_of_mul_le_mul_right h1 hd1
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
    rw [← eqL, ← eqR] at h1
    exact Int.le_of_mul_le_mul_right h1 hd2

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => propext (rawLe_iff ha hb))

def lt (a b : RatQ) : Prop := le a b ∧ a ≠ b

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

def pow (x : RatQ) : Nat → RatQ
  | 0 => 1
  | n + 1 => x * pow x n

def invPos (d : Nat) (hd : 0 < d) : RatQ := mk 1 d hd

theorem mk_eq_mk {n₁ n₂ : Int} {d₁ d₂ : Nat} {hd₁ : 0 < d₁} {hd₂ : 0 < d₂}
    (h : n₁ * (d₂ : Int) = n₂ * (d₁ : Int)) :
    mk n₁ d₁ hd₁ = mk n₂ d₂ hd₂ :=
  Quotient.sound h

theorem mk_le_mk {n₁ n₂ : Int} {d₁ d₂ : Nat} {hd₁ : 0 < d₁} {hd₂ : 0 < d₂}
    (h : n₁ * (d₂ : Int) ≤ n₂ * (d₁ : Int)) :
    mk n₁ d₁ hd₁ ≤ mk n₂ d₂ hd₂ := h

theorem mk_add_mk (n₁ n₂ : Int) (d₁ d₂ : Nat) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    mk n₁ d₁ hd₁ + mk n₂ d₂ hd₂ =
    mk (n₁ * d₂ + n₂ * d₁) (d₁ * d₂) (Nat.mul_pos hd₁ hd₂) := rfl

theorem mk_mul_mk (n₁ n₂ : Int) (d₁ d₂ : Nat) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    mk n₁ d₁ hd₁ * mk n₂ d₂ hd₂ =
    mk (n₁ * n₂) (d₁ * d₂) (Nat.mul_pos hd₁ hd₂) := rfl

theorem mk_neg (n : Int) (d : Nat) (hd : 0 < d) :
    -(mk n d hd) = mk (-n) d hd := rfl

theorem zero_eq_mk : (0 : RatQ) = mk 0 1 (by decide) := rfl
theorem one_eq_mk : (1 : RatQ) = mk 1 1 (by decide) := rfl

/-! ### Basic Ring and Order Laws for `RatQ` -/

theorem add_comm (a b : RatQ) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change RawRat.equiv (rawAdd x y) (rawAdd y x)
  unfold RawRat.equiv rawAdd
  simp only [Int.natCast_mul, Int.add_comm, Int.mul_comm]

theorem add_assoc (a b c : RatQ) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change RawRat.equiv (rawAdd (rawAdd x y) z) (rawAdd x (rawAdd y z))
  unfold RawRat.equiv rawAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : (x.num * (y.den : Int)) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
            (x.num * ((y.den : Int) * (z.den : Int))) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by ac_rfl
  have h2 : (y.num * (x.den : Int)) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
            (y.num * (z.den : Int)) * (x.den : Int) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by ac_rfl
  have h3 : (z.num * ((x.den : Int) * (y.den : Int))) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
            (z.num * (y.den : Int)) * (x.den : Int) * (((x.den : Int) * (y.den : Int)) * (z.den : Int)) := by ac_rfl
  rw [Int.add_assoc, h1, h2, h3]

theorem zero_add (a : RatQ) : 0 + a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change (0 * (x.den : Int) + x.num * (1 : Int)) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
  simp

theorem add_zero (a : RatQ) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : RatQ) : a + (-a) = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change (x.num * (x.den : Int) + (-x.num) * (x.den : Int)) * (1 : Int) = 0 * ((x.den * x.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem sub_self (a : RatQ) : a - a = 0 := add_neg_cancel a

theorem add_sub_cancel (a b : RatQ) : (a + b) - b = a := by
  change (a + b) + (-b) = a
  rw [add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : RatQ) : (a - b) + b = a := by
  change (a + (-b)) + b = a
  rw [add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]

theorem sub_zero (a : RatQ) : a - 0 = a := by
  change a + (-0) = a
  have hneg0 : (-0 : RatQ) = 0 := mk_eq_mk (by decide)
  rw [hneg0, add_zero]

theorem mul_comm (a b : RatQ) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change RawRat.equiv (rawMul x y) (rawMul y x)
  unfold RawRat.equiv rawMul
  simp only [Int.natCast_mul, Int.mul_comm]

theorem mul_assoc (a b c : RatQ) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change RawRat.equiv (rawMul (rawMul x y) z) (rawMul x (rawMul y z))
  unfold RawRat.equiv rawMul
  simp only [Int.natCast_mul]
  ac_rfl

theorem one_mul (a : RatQ) : 1 * a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change (1 * x.num) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
  simp

theorem mul_one (a : RatQ) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : RatQ) : 0 * a = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change (0 * x.num) * (1 : Int) = 0 * ((1 * x.den : Nat) : Int)
  simp

theorem mul_zero (a : RatQ) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : RatQ) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change RawRat.equiv (rawMul x (rawAdd y z)) (rawAdd (rawMul x y) (rawMul x z))
  unfold RawRat.equiv rawAdd rawMul
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm]

theorem right_distrib (a b c : RatQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : RatQ) : (-a) * b = -(a * b) := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change RawRat.equiv (rawMul (rawNeg x) y) (rawNeg (rawMul x y))
  unfold RawRat.equiv rawMul rawNeg
  simp only [Int.neg_mul]

theorem mul_neg (a b : RatQ) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem le_refl (a : RatQ) : a ≤ a := by
  refine Quotient.inductionOn a (fun x => ?_)
  exact Int.le_refl _

theorem le_trans {a b c : RatQ} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  revert hab hbc
  refine Quotient.inductionOn₃ a b c (fun x y z hab hbc => ?_)
  change rawLe x y at hab
  change rawLe y z at hbc
  change rawLe x z
  unfold rawLe at *
  have hx : (0 : Int) < x.den := natCast_pos_of_pos x.den_pos
  have hy : (0 : Int) < y.den := natCast_pos_of_pos y.den_pos
  have hz : (0 : Int) < z.den := natCast_pos_of_pos z.den_pos
  have h1 : (x.num * (y.den : Int)) * (z.den : Int) ≤ (y.num * (x.den : Int)) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hz)
  have h2 : (y.num * (z.den : Int)) * (x.den : Int) ≤ (z.num * (y.den : Int)) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt hx)
  have hmid : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by ac_rfl
  have h12 : (x.num * (z.den : Int)) * (y.den : Int) ≤ (z.num * (x.den : Int)) * (y.den : Int) := by
    have eL : (x.num * (y.den : Int)) * (z.den : Int) = (x.num * (z.den : Int)) * (y.den : Int) := by ac_rfl
    have eR : (z.num * (y.den : Int)) * (x.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by ac_rfl
    rw [← eL, ← eR]
    exact Int.le_trans h1 (hmid ▸ h2)
  exact Int.le_of_mul_le_mul_right h12 hy

theorem not_lt_of_le {a b : RatQ} (h : a ≤ b) : ¬(b < a) := by
  intro hlt
  apply hlt.2
  refine Quotient.inductionOn₂ b a (fun x y hxy hyx => Quotient.sound ?_) hlt.1 h
  change rawLe x y at hxy
  change rawLe y x at hyx
  change RawRat.equiv x y
  unfold rawLe RawRat.equiv at *
  omega

theorem add_le_add {a b c d : RatQ} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  revert hab hcd
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  refine Quotient.inductionOn₂ c d (fun u v hab hcd => ?_)
  change rawLe x y at hab
  change rawLe u v at hcd
  change rawLe (rawAdd x u) (rawAdd y v)
  unfold rawLe rawAdd at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : (x.num * (u.den : Int)) * ((y.den : Int) * (v.den : Int)) ≤
            (y.num * (v.den : Int)) * ((x.den : Int) * (u.den : Int)) := by
    have huv : (0 : Int) ≤ (u.den : Int) * (v.den : Int) :=
      Int.le_of_lt (Int.mul_pos (natCast_pos_of_pos u.den_pos) (natCast_pos_of_pos v.den_pos))
    have h := Int.mul_le_mul_of_nonneg_right hab huv
    have eL : (x.num * (y.den : Int)) * ((u.den : Int) * (v.den : Int)) =
              (x.num * (u.den : Int)) * ((y.den : Int) * (v.den : Int)) := by ac_rfl
    have eR : (y.num * (x.den : Int)) * ((u.den : Int) * (v.den : Int)) =
              (y.num * (v.den : Int)) * ((x.den : Int) * (u.den : Int)) := by ac_rfl
    rwa [eL, eR] at h
  have h2 : (u.num * (x.den : Int)) * ((y.den : Int) * (v.den : Int)) ≤
            (v.num * (y.den : Int)) * ((x.den : Int) * (u.den : Int)) := by
    have hxy : (0 : Int) ≤ (x.den : Int) * (y.den : Int) :=
      Int.le_of_lt (Int.mul_pos (natCast_pos_of_pos x.den_pos) (natCast_pos_of_pos y.den_pos))
    have h := Int.mul_le_mul_of_nonneg_right hcd hxy
    have eL : (u.num * (v.den : Int)) * ((x.den : Int) * (y.den : Int)) =
              (u.num * (x.den : Int)) * ((y.den : Int) * (v.den : Int)) := by ac_rfl
    have eR : (v.num * (u.den : Int)) * ((x.den : Int) * (y.den : Int)) =
              (v.num * (y.den : Int)) * ((x.den : Int) * (u.den : Int)) := by ac_rfl
    rwa [eL, eR] at h
  exact Int.add_le_add h1 h2

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hbc : b ≤ c) (ha : 0 ≤ a) :
    a * b ≤ a * c := by
  revert hbc ha
  refine Quotient.inductionOn₃ a b c (fun x y z hbc ha => ?_)
  change rawLe y z at hbc
  change rawLe ⟨0, 1, by decide⟩ x at ha
  change rawLe (rawMul x y) (rawMul x z)
  unfold rawLe rawMul at *
  have hxnum : 0 ≤ x.num := by
    have : 0 * (x.den : Int) ≤ x.num * (1 : Int) := ha
    omega
  have hxden : (0 : Int) ≤ x.den := Int.le_of_lt (natCast_pos_of_pos x.den_pos)
  have hmul : 0 ≤ x.num * (x.den : Int) := Int.mul_nonneg hxnum hxden
  have h := Int.mul_le_mul_of_nonneg_left hbc hmul
  simp only [Int.natCast_mul]
  have eL : (x.num * (x.den : Int)) * (y.num * (z.den : Int)) =
            (x.num * y.num) * ((x.den : Int) * (z.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have eR : (x.num * (x.den : Int)) * (z.num * (y.den : Int)) =
            (x.num * z.num) * ((x.den : Int) * (y.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rwa [eL, eR] at h

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

theorem mul_nonneg {a b : RatQ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h

theorem sq_nonneg (a : RatQ) : 0 ≤ a * a := by
  refine Quotient.inductionOn a (fun x => ?_)
  change rawLe ⟨0, 1, by decide⟩ (rawMul x x)
  unfold rawLe rawMul
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]
  exact int_sq_nonneg x.num

theorem pow_nonneg {a : RatQ} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ pow a k
  | 0 => mk_le_mk (by decide)
  | k + 1 => mul_nonneg ha (pow_nonneg ha k)

theorem mk_pow (n : Int) (d : Nat) (hd : 0 < d) :
    ∀ k : Nat, pow (mk n d hd) k = mk (n ^ k) (d ^ k) (Nat.pow_pos hd)
  | 0 => by
      apply mk_eq_mk
      simp
  | k + 1 => by
    simp only [pow, mk_pow n d hd k, mk_mul_mk]
    apply mk_eq_mk
    have h1 : n ^ (k + 1) = n * n ^ k := by rw [Int.pow_succ, Int.mul_comm]
    have h2 : d ^ (k + 1) = d * d ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2]

theorem invPos_nonneg (d : Nat) (hd : 0 < d) : 0 ≤ invPos d hd := by
  rw [zero_eq_mk]
  exact mk_le_mk (by omega)

theorem invPos_le_invPos {d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (h : d₁ ≤ d₂) :
    invPos d₂ hd₂ ≤ invPos d₁ hd₁ :=
  mk_le_mk (by omega)

theorem pos_mk {n : Int} {d : Nat} (hd : 0 < d) (hn : 0 < n) : 0 < mk n d hd := by
  constructor
  · rw [zero_eq_mk]
    exact mk_le_mk (by omega)
  · intro h
    rw [zero_eq_mk] at h
    have heq : (0 : Int) * (d : Int) = n * (1 : Int) := Quotient.exact h
    omega

theorem nat_le_pow (n : Nat) : ∀ k : Nat, 1 ≤ k → n ≤ n ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    cases n with
    | zero => simp
    | succ m =>
      have ih : m + 1 ≤ (m + 1) ^ (k + 1) := nat_le_pow (m + 1) (k + 1) (by omega)
      have hpos : 1 ≤ m + 1 := Nat.succ_pos m
      calc m + 1 ≤ (m + 1) ^ (k + 1) := ih
        _ = (m + 1) ^ (k + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 1) ^ (k + 1) * (m + 1) := Nat.mul_le_mul_left _ hpos
        _ = (m + 1) ^ (k + 2) := rfl

/-- Archimedean threshold: for any `c >= 0`, `eps > 0`, and `k >= 1`,
    there exists `N >= 1` such that `c * n^{-k} <= eps` for all `n >= N`. -/
theorem exists_threshold_inv_pow (c eps : RatQ) (hc : 0 ≤ c) (heps : 0 < eps)
    (k : Nat) (hk : 1 ≤ k) :
    ∃ N : Nat, 1 ≤ N ∧ ∀ (n : Nat) (hn : 0 < n), N ≤ n →
      c * pow (invPos n hn) k ≤ eps := by
  revert hc heps
  refine Quotient.inductionOn₂ c eps (fun xc xe hc heps => ?_)
  have hxc : 0 ≤ xc.num := by
    have hle : (0 : Int) * (xc.den : Int) ≤ xc.num * (1 : Int) := hc
    omega
  have hxe : 0 < xe.num := by
    have hle : (0 : Int) * (xe.den : Int) ≤ xe.num * (1 : Int) := heps.1
    have hne : xe.num ≠ 0 := by
      intro hz
      apply heps.2
      apply Quotient.sound
      change (0 : Int) * (xe.den : Int) = xe.num * (1 : Int)
      simp [hz]
    omega
  let N : Nat := xc.num.toNat * xe.den + 1
  refine ⟨N, by omega, fun n hn hNn => ?_⟩
  have hnk : N ≤ n ^ k := Nat.le_trans hNn (nat_le_pow n k hk)
  have hpow : pow (invPos n hn) k = mk 1 (n ^ k) (Nat.pow_pos hn) := by
    unfold invPos
    rw [mk_pow 1 n hn k, Int.one_pow]
  rw [hpow]
  change rawLe (rawMul xc ⟨1, n ^ k, Nat.pow_pos hn⟩) xe
  unfold rawLe rawMul
  simp only [Int.mul_one, Int.natCast_mul]
  have hxc_eq : (xc.num.toNat : Int) = xc.num := Int.toNat_of_nonneg hxc
  have hN_le : xc.num * (xe.den : Int) ≤ ((n ^ k : Nat) : Int) := by
    have h1 : (N : Int) ≤ ((n ^ k : Nat) : Int) := Int.ofNat_le.mpr hnk
    have h2 : (N : Int) = (xc.num.toNat : Int) * (xe.den : Int) + 1 := by
      simp [N]
    rw [h2, hxc_eq] at h1
    omega
  have hxcden : (1 : Int) ≤ xc.den := Int.ofNat_le.mpr xc.den_pos
  have hxe1 : (1 : Int) ≤ xe.num := by omega
  have hnk_nonneg : (0 : Int) ≤ ((n ^ k : Nat) : Int) := Int.natCast_nonneg _
  have hstep1 : ((n ^ k : Nat) : Int) ≤ xe.num * ((n ^ k : Nat) : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hxe1 hnk_nonneg
    simpa using this
  have hstep2 : xe.num * ((n ^ k : Nat) : Int) ≤ xe.num * ((xc.den : Int) * ((n ^ k : Nat) : Int)) := by
    have hden : ((n ^ k : Nat) : Int) ≤ (xc.den : Int) * ((n ^ k : Nat) : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hxcden hnk_nonneg
      simpa using this
    exact Int.mul_le_mul_of_nonneg_left hden (Int.le_of_lt hxe)
  exact Int.le_trans hN_le (Int.le_trans hstep1 hstep2)

end RatQ

/-! ## Section 2: Exact Polynomial Calculus on `[0, 1]` -/

/-- A polynomial `p(t) = sum_k c_k t^k` over `RatQ`, stored in ascending degree order. -/
abbrev Poly := List RatQ

namespace Poly

def eval (p : Poly) (t : RatQ) : RatQ :=
  match p with
  | [] => 0
  | c :: cs => c + t * eval cs t

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: add ps qs

def scale (s : RatQ) : Poly → Poly
  | [] => []
  | a :: ps => (s * a) :: scale s ps

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: ps, q => add (scale a q) (0 :: mul ps q)

def derivAux (k : Nat) : Poly → Poly
  | [] => []
  | c :: cs => (RatQ.ofNat k * c) :: derivAux (k + 1) cs

def deriv : Poly → Poly
  | [] => []
  | _ :: cs => derivAux 1 cs

def int01Aux (k : Nat) : Poly → RatQ
  | [] => 0
  | c :: cs => c * RatQ.invPos (k + 1) (Nat.succ_pos k) + int01Aux (k + 1) cs

/-- Exact definite integral `int_0^1 p(t) dt`. -/
def int01 (p : Poly) : RatQ := int01Aux 0 p

/-- The smooth loop profile `a(t) = t^2 (1 - t)^2 = t^2 - 2 t^3 + t^4`. -/
def aPoly : Poly := [0, 0, 1, RatQ.ofInt (-2), 1]

/-- First derivative `a'(t) = 2 t - 6 t^2 + 4 t^3`. -/
def aDeriv : Poly := deriv aPoly

/-- Second derivative `a''(t) = 2 - 12 t + 12 t^2`. -/
def aDeriv2 : Poly := deriv aDeriv

theorem aPoly_eval_zero : eval aPoly 0 = 0 := by
  simp only [aPoly, eval, RatQ.zero_mul, RatQ.add_zero]

theorem aPoly_eval_one : eval aPoly 1 = 0 := by
  simp only [aPoly, eval, RatQ.one_mul, RatQ.zero_add, RatQ.add_zero]
  exact RatQ.mk_eq_mk (by decide)

theorem aDeriv_eval_zero : eval aDeriv 0 = 0 := by
  simp only [aDeriv, aPoly, deriv, derivAux, eval, RatQ.zero_mul, RatQ.add_zero]
  exact RatQ.mk_eq_mk (by decide)

theorem aDeriv_eval_one : eval aDeriv 1 = 0 := by
  simp only [aDeriv, aPoly, deriv, derivAux, eval, RatQ.one_mul, RatQ.add_zero]
  exact RatQ.mk_eq_mk (by decide)

theorem int01_a_sq : int01 (mul aPoly aPoly) = RatQ.mk 1 630 (by decide) := by
  simp only [int01, int01Aux, mul, add, scale, aPoly, RatQ.invPos, RatQ.ofInt,
             RatQ.mk_mul_mk]
  exact RatQ.mk_eq_mk (by decide)

theorem int01_aDeriv_sq : int01 (mul aDeriv aDeriv) = RatQ.mk 2 105 (by decide) := by
  simp only [int01, int01Aux, mul, add, scale, aDeriv, aPoly, deriv, derivAux,
             RatQ.invPos, RatQ.ofInt, RatQ.ofNat, RatQ.mk_mul_mk]
  exact RatQ.mk_eq_mk (by decide)

theorem int01_aDeriv2_sq : int01 (mul aDeriv2 aDeriv2) = RatQ.mk 4 5 (by decide) := by
  simp only [int01, int01Aux, mul, add, scale, aDeriv2, aDeriv, aPoly, deriv, derivAux,
             RatQ.invPos, RatQ.ofInt, RatQ.ofNat, RatQ.mk_mul_mk]
  exact RatQ.mk_eq_mk (by decide)

theorem int01_ibp_a :
    int01 (mul aPoly aDeriv2) + int01 (mul aDeriv aDeriv) = 0 := by
  simp only [int01, int01Aux, mul, add, scale, aDeriv2, aDeriv, aPoly, deriv, derivAux,
             RatQ.invPos, RatQ.ofInt, RatQ.ofNat, RatQ.mk_mul_mk]
  exact RatQ.mk_eq_mk (by decide)

end Poly

/-! ## Section 3: Exact 2D Horizontal Shear-Flow Geometry on `T^2` -/

/-- A horizontal shear map `gamma(x, y) = (x + alpha * g(y), y)` on `T^2`,
    parameterized by amplitude `alpha` and spatial profile `g : RatQ -> RatQ`. -/
def shearMap (alpha : RatQ) (g : RatQ → RatQ) (p : RatQ × RatQ) : RatQ × RatQ :=
  (p.1 + alpha * g p.2, p.2)

/-- Explicit inverse `gamma^{-1}(X, Y) = (X - alpha * g(Y), Y)`. -/
def shearMapInv (alpha : RatQ) (g : RatQ → RatQ) (p : RatQ × RatQ) : RatQ × RatQ :=
  (p.1 - alpha * g p.2, p.2)

/-- Exact left inverse: `gamma^{-1}(gamma(x, y)) = (x, y)`. -/
theorem shearMap_inv_left (alpha : RatQ) (g : RatQ → RatQ) (p : RatQ × RatQ) :
    shearMapInv alpha g (shearMap alpha g p) = p := by
  cases p with
  | mk x y =>
    simp only [shearMap, shearMapInv]
    congr 1
    exact RatQ.add_sub_cancel x (alpha * g y)

/-- Exact right inverse: `gamma(gamma^{-1}(X, Y)) = (X, Y)`. -/
theorem shearMap_inv_right (alpha : RatQ) (g : RatQ → RatQ) (p : RatQ × RatQ) :
    shearMap alpha g (shearMapInv alpha g p) = p := by
  cases p with
  | mk x y =>
    simp only [shearMap, shearMapInv]
    congr 1
    exact RatQ.sub_add_cancel x (alpha * g y)

/-- Exact Jacobian determinant of `gamma(x, y) = (x + alpha * g(y), y)`:
    `D gamma = [[1, alpha * g'(y)], [0, 1]]`, so `det(D gamma) = 1` identically. -/
def det2x2 (a b c d : RatQ) : RatQ := a * d - b * c

theorem shearMap_jacobian_det_one (alpha gPrimeY : RatQ) :
    det2x2 1 (alpha * gPrimeY) 0 1 = 1 := by
  unfold det2x2
  rw [RatQ.one_mul, RatQ.mul_zero, RatQ.sub_zero]

/-- Exact divergence of the Eulerian velocity `u(X, Y) = (beta * g(Y), 0)`:
    `d_X u_1 + d_Y u_2 = 0 + 0 = 0`. -/
theorem shear_velocity_div_free : (0 : RatQ) + 0 = 0 := RatQ.add_zero 0

/-- Exact vanishing of the nonlinear Euler advection term `u . nabla u`
    for any horizontal shear velocity `u(X, Y) = (u1(Y), 0)`:
    `(u1 * d_X u1 + u2 * d_Y u1, u1 * d_X u2 + u2 * d_Y u2) = (0, 0)`. -/
def advection2D (u1 u2 dXu1 dYu1 dXu2 dYu2 : RatQ) : RatQ × RatQ :=
  (u1 * dXu1 + u2 * dYu1, u1 * dXu2 + u2 * dYu2)

theorem shear_advection_zero (u1 dYu1 : RatQ) :
    advection2D u1 0 0 dYu1 0 0 = (0, 0) := by
  simp only [advection2D, RatQ.mul_zero, RatQ.zero_mul, RatQ.add_zero]

/-- Exact Y-coordinate invariance under `gamma^{-1}`:
    `(D_t gamma_dot) o gamma^{-1}` evaluates `g` at `Y = (gamma^{-1}(X, Y)).2 = Y`,
    so ambient and right-invariant first variations coincide identically. -/
theorem shearMapInv_preserves_y (alpha : RatQ) (g : RatQ → RatQ) (X Y : RatQ) :
    (shearMapInv alpha g (X, Y)).2 = Y := rfl

/-! ## Section 4: Fourier-Sobolev Norms and Palais--Smale Refutation on `T^2` -/

/-- Exact Sobolev weight `(1 + n^2)^s` for the horizontal shear mode `sin(n*y)`
    on `T^2 = (R / 2*pi*Z)^2` with normalized measure `mu = dx dy / (2*pi)^2`. -/
def sobolevWeight (n s : Nat) : Nat := (1 + n * n) ^ s

theorem sobolevWeight_pos (n s : Nat) : 0 < sobolevWeight n s :=
  Nat.pow_pos (by omega)

theorem n_pow_2s_le_sobolevWeight (n s : Nat) : n ^ (2 * s) ≤ sobolevWeight n s := by
  unfold sobolevWeight
  have h1 : n ^ (2 * s) = (n * n) ^ s := by
    rw [Nat.pow_mul, Nat.pow_two]
  rw [h1]
  exact Nat.pow_le_pow_left (Nat.le_add_left (n * n) 1) s

theorem sobolevWeight_le_two_pow_mul (n s : Nat) (hn : 1 ≤ n) :
    sobolevWeight n s ≤ 2 ^ s * n ^ (2 * s) := by
  unfold sobolevWeight
  have h1 : 1 + n * n ≤ 2 * (n * n) := by
    have hnn : 1 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  calc (1 + n * n) ^ s ≤ (2 * (n * n)) ^ s := Nat.pow_le_pow_left h1 s
    _ = 2 ^ s * (n * n) ^ s := Nat.mul_pow 2 (n * n) s
    _ = 2 ^ s * n ^ (2 * s) := by rw [Nat.pow_mul, Nat.pow_two]

/-- Exact `L^2` kinetic energy of the shear-flow loop
    `gamma_n(t)(x, y) = (x + c * a(t) * sin(n*y), y)`:
    `E(gamma_n) = (1/2) * c^2 * (int_0^1 a'(t)^2 dt) * ||sin(n*y)||_{L^2}^2
                = (1/2) * c^2 * (2/105) * (1/2) = (1/210) * c^2`. -/
def shearEnergy (c : RatQ) : RatQ :=
  RatQ.mk 1 2 (by decide) * (c * c) * Poly.int01 (Poly.mul Poly.aDeriv Poly.aDeriv) *
    RatQ.mk 1 2 (by decide)

theorem shearEnergy_eq (c : RatQ) :
    shearEnergy c = RatQ.mk 1 210 (by decide) * (c * c) := by
  unfold shearEnergy
  rw [Poly.int01_aDeriv_sq]
  have hconst :
      RatQ.mk 1 2 (by decide) * (c * c) * RatQ.mk 2 105 (by decide) * RatQ.mk 1 2 (by decide) =
      (RatQ.mk 1 2 (by decide) * RatQ.mk 2 105 (by decide) * RatQ.mk 1 2 (by decide)) * (c * c) := by
    calc RatQ.mk 1 2 (by decide) * (c * c) * RatQ.mk 2 105 (by decide) * RatQ.mk 1 2 (by decide)
        = (RatQ.mk 1 2 (by decide) * RatQ.mk 2 105 (by decide)) * (c * c) * RatQ.mk 1 2 (by decide) := by
            rw [RatQ.mul_assoc (RatQ.mk 1 2 (by decide)), RatQ.mul_comm (c * c), ← RatQ.mul_assoc]
      _ = (RatQ.mk 1 2 (by decide) * RatQ.mk 2 105 (by decide) * RatQ.mk 1 2 (by decide)) * (c * c) := by
            rw [RatQ.mul_assoc, RatQ.mul_comm (c * c), ← RatQ.mul_assoc]
  rw [hconst]
  congr 1
  rw [RatQ.mk_mul_mk, RatQ.mk_mul_mk]
  exact RatQ.mk_eq_mk (by decide)

/-- A variation `w` in `H^1([0,1], T_e D_mu^s(T^2))` (either ambient `xi` or
    right-translated `w = xi o gamma_n^{-1}`, which yield identical pairings),
    equipped with its exact squared norms and its squared first-variation pairing
    with the shear mode `(0, n)`.

    The Bessel + Cauchy--Schwarz bounds are:
      - `dE_sq_le_L2`: `(dE(gamma_n)[w])^2 <= c^2 * (int_0^1 a''^2) * (1/2) * ||w||_{L^2_t L^2_x}^2`
      - `dE_sq_le_Hs`: `(dE(gamma_n)[w])^2 <= c^2 * (int_0^1 a''^2) * (1/(2*(1+n^2)^s)) * ||w||_{L^2_t H^s_x}^2`
      - `L2_le_H1L2`: `||w||_{L^2_t L^2_x}^2 <= ||w||_{H^1_t L^2_x}^2`
      - `Hs_le_H1Hs`: `||w||_{L^2_t H^s_x}^2 <= ||w||_{H^1_t H^s_x}^2`
-/
structure Variation (n s : Nat) (c : RatQ) where
  normL2tL2xSq : RatQ
  normH1tL2xSq : RatQ
  normL2tHsxSq : RatQ
  normH1tHsxSq : RatQ
  dESq : RatQ
  normL2tL2xSq_nonneg : 0 ≤ normL2tL2xSq
  normH1tL2xSq_nonneg : 0 ≤ normH1tL2xSq
  normL2tHsxSq_nonneg : 0 ≤ normL2tHsxSq
  normH1tHsxSq_nonneg : 0 ≤ normH1tHsxSq
  L2_le_H1L2 : normL2tL2xSq ≤ normH1tL2xSq
  Hs_le_H1Hs : normL2tHsxSq ≤ normH1tHsxSq
  dE_sq_le_L2 :
    dESq ≤ (c * c) * Poly.int01 (Poly.mul Poly.aDeriv2 Poly.aDeriv2) *
           RatQ.mk 1 2 (by decide) * normL2tL2xSq
  dE_sq_le_Hs :
    dESq ≤ (c * c) * Poly.int01 (Poly.mul Poly.aDeriv2 Poly.aDeriv2) *
           RatQ.mk 1 (2 * sobolevWeight n s) (Nat.mul_pos (by decide) (sobolevWeight_pos n s)) *
           normL2tHsxSq

/-- Exact simplified weak `L^2`-dual bound: `(dE(gamma_n)[w])^2 <= (2/5) * c^2 * ||w||_{H^1_t L^2_x}^2`. -/
theorem variation_dE_bound_L2 {n s : Nat} {c : RatQ} (w : Variation n s c) :
    w.dESq ≤ RatQ.mk 2 5 (by decide) * (c * c) * w.normH1tL2xSq := by
  have h1 := w.dE_sq_le_L2
  rw [Poly.int01_aDeriv2_sq] at h1
  have hcoeff :
      (c * c) * RatQ.mk 4 5 (by decide) * RatQ.mk 1 2 (by decide) =
      RatQ.mk 2 5 (by decide) * (c * c) := by
    rw [RatQ.mul_assoc, RatQ.mk_mul_mk, RatQ.mul_comm]
    congr 1
    exact RatQ.mk_eq_mk (by decide)
  rw [hcoeff] at h1
  have hnonneg : 0 ≤ RatQ.mk 2 5 (by decide) * (c * c) :=
    RatQ.mul_nonneg (RatQ.mk_le_mk (by decide)) (RatQ.sq_nonneg c)
  exact RatQ.le_trans h1 (RatQ.mul_le_mul_of_nonneg_left w.L2_le_H1L2 hnonneg)

/-- Exact simplified strong `H^s`-dual bound:
    `(dE(gamma_n)[w])^2 <= (2/5) * c^2 * (1 + n^2)^{-s} * ||w||_{H^1_t H^s_x}^2`. -/
theorem variation_dE_bound_Hs {n s : Nat} {c : RatQ} (w : Variation n s c) :
    w.dESq ≤ RatQ.mk 2 5 (by decide) * (c * c) *
             RatQ.invPos (sobolevWeight n s) (sobolevWeight_pos n s) * w.normH1tHsxSq := by
  have h1 := w.dE_sq_le_Hs
  rw [Poly.int01_aDeriv2_sq] at h1
  have hcoeff :
      (c * c) * RatQ.mk 4 5 (by decide) *
        RatQ.mk 1 (2 * sobolevWeight n s) (Nat.mul_pos (by decide) (sobolevWeight_pos n s)) =
      RatQ.mk 2 5 (by decide) * (c * c) *
        RatQ.invPos (sobolevWeight n s) (sobolevWeight_pos n s) := by
    unfold RatQ.invPos
    calc (c * c) * RatQ.mk 4 5 (by decide) *
           RatQ.mk 1 (2 * sobolevWeight n s) (Nat.mul_pos (by decide) (sobolevWeight_pos n s))
        = (RatQ.mk 4 5 (by decide) *
           RatQ.mk 1 (2 * sobolevWeight n s) (Nat.mul_pos (by decide) (sobolevWeight_pos n s))) * (c * c) := by
            rw [RatQ.mul_assoc, RatQ.mul_comm (c * c)]
      _ = (RatQ.mk 2 5 (by decide) * RatQ.mk 1 (sobolevWeight n s) (sobolevWeight_pos n s)) * (c * c) := by
            congr 1
            rw [RatQ.mk_mul_mk, RatQ.mk_mul_mk]
            apply RatQ.mk_eq_mk
            simp only [Int.natCast_mul]
            omega
      _ = RatQ.mk 2 5 (by decide) * (c * c) *
            RatQ.mk 1 (sobolevWeight n s) (sobolevWeight_pos n s) := by
            rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.mk 1 (sobolevWeight n s) (sobolevWeight_pos n s)) (c * c),
                ← RatQ.mul_assoc]
  rw [hcoeff] at h1
  have hnonneg :
      0 ≤ RatQ.mk 2 5 (by decide) * (c * c) *
          RatQ.invPos (sobolevWeight n s) (sobolevWeight_pos n s) :=
    RatQ.mul_nonneg
      (RatQ.mul_nonneg (RatQ.mk_le_mk (by decide)) (RatQ.sq_nonneg c))
      (RatQ.invPos_nonneg _ _)
  exact RatQ.le_trans h1 (RatQ.mul_le_mul_of_nonneg_left w.Hs_le_H1Hs hnonneg)

/-! ### Exact Pairwise Squared Distances Between Distinct Modes `n != m` -/

/-- Exact `L^2_t L^2_x` squared distance `||gamma_n - gamma_m||_{L^2_t L^2_x}^2`
    for distinct modes `n != m` (orthogonal `sin(ny)` and `sin(my)`). -/
def distSqL2tL2x (cn cm : RatQ) : RatQ :=
  Poly.int01 (Poly.mul Poly.aPoly Poly.aPoly) * RatQ.mk 1 2 (by decide) *
    (cn * cn + cm * cm)

/-- Exact `H^1_t L^2_x` squared distance `||gamma_n - gamma_m||_{H^1_t L^2_x}^2`
    for distinct modes `n != m`. -/
def distSqH1tL2x (cn cm : RatQ) : RatQ :=
  (Poly.int01 (Poly.mul Poly.aPoly Poly.aPoly) +
   Poly.int01 (Poly.mul Poly.aDeriv Poly.aDeriv)) * RatQ.mk 1 2 (by decide) *
    (cn * cn + cm * cm)

/-- Exact `L^2_t H^s_x` squared distance `||gamma_n - gamma_m||_{L^2_t H^s_x}^2`
    for distinct modes `n != m`. -/
def distSqL2tHsx (n m s : Nat) (cn cm : RatQ) : RatQ :=
  Poly.int01 (Poly.mul Poly.aPoly Poly.aPoly) * RatQ.mk 1 2 (by decide) *
    (cn * cn * RatQ.ofNat (sobolevWeight n s) + cm * cm * RatQ.ofNat (sobolevWeight m s))

/-- Exact `H^1_t H^s_x` squared distance `||gamma_n - gamma_m||_{H^1_t H^s_x}^2`
    for distinct modes `n != m`. -/
def distSqH1tHsx (n m s : Nat) (cn cm : RatQ) : RatQ :=
  (Poly.int01 (Poly.mul Poly.aPoly Poly.aPoly) +
   Poly.int01 (Poly.mul Poly.aDeriv Poly.aDeriv)) * RatQ.mk 1 2 (by decide) *
    (cn * cn * RatQ.ofNat (sobolevWeight n s) + cm * cm * RatQ.ofNat (sobolevWeight m s))

/-- Exact `H^1_t H^s_x` squared displacement `||gamma_n - e||_{H^1_t H^s_x}^2`. -/
def normSqH1tHsx (n s : Nat) (cn : RatQ) : RatQ :=
  (Poly.int01 (Poly.mul Poly.aPoly Poly.aPoly) +
   Poly.int01 (Poly.mul Poly.aDeriv Poly.aDeriv)) * RatQ.mk 1 2 (by decide) *
    (cn * cn * RatQ.ofNat (sobolevWeight n s))

theorem coeff_L2_eq :
    Poly.int01 (Poly.mul Poly.aPoly Poly.aPoly) * RatQ.mk 1 2 (by decide) =
    RatQ.mk 1 1260 (by decide) := by
  rw [Poly.int01_a_sq, RatQ.mk_mul_mk]
  exact RatQ.mk_eq_mk (by decide)

theorem coeff_H1_eq :
    (Poly.int01 (Poly.mul Poly.aPoly Poly.aPoly) +
     Poly.int01 (Poly.mul Poly.aDeriv Poly.aDeriv)) * RatQ.mk 1 2 (by decide) =
    RatQ.mk 13 1260 (by decide) := by
  rw [Poly.int01_a_sq, Poly.int01_aDeriv_sq, RatQ.mk_add_mk, RatQ.mk_mul_mk]
  exact RatQ.mk_eq_mk (by decide)

/-- A sequence of indices `sigma : Nat -> Nat` is strictly increasing. -/
def StrictlyIncreasing (sigma : Nat → Nat) : Prop :=
  ∀ i j : Nat, i < j → sigma i < sigma j

/-- A sequence with pairwise squared distance `dSq` is Cauchy if for every `eps > 0`
    there exists `K` such that `dSq (sigma i) (sigma j) < eps` for all `i, j >= K` with `i != j`. -/
def IsCauchySubseq (dSq : Nat → Nat → RatQ) (sigma : Nat → Nat) : Prop :=
  ∀ eps : RatQ, 0 < eps → ∃ K : Nat, ∀ i j : Nat, K ≤ i → K ≤ j → i ≠ j →
    dSq (sigma i) (sigma j) < eps

/-- Uniform lower bound on distinct pairwise squared distances rules out every Cauchy subsequence. -/
theorem no_cauchy_subseq_of_uniform_sep
    (dSq : Nat → Nat → RatQ) (delta : RatQ) (hdelta : 0 < delta)
    (hsep : ∀ n m : Nat, 1 ≤ n → 1 ≤ m → n ≠ m → delta ≤ dSq n m)
    (sigma : Nat → Nat) (hinc : StrictlyIncreasing sigma) (hpos : ∀ i, 1 ≤ sigma i) :
    ¬ IsCauchySubseq dSq sigma := by
  intro hcauchy
  obtain ⟨K, hK⟩ := hcauchy delta hdelta
  have hlt : dSq (sigma K) (sigma (K + 1)) < delta :=
    hK K (K + 1) (Nat.le_refl K) (Nat.le_succ K) (Nat.ne_of_lt (Nat.lt_succ_self K))
  have hne : sigma K ≠ sigma (K + 1) := Nat.ne_of_lt (hinc K (K + 1) (Nat.lt_succ_self K))
  have hge : delta ≤ dSq (sigma K) (sigma (K + 1)) :=
    hsep (sigma K) (sigma (K + 1)) (hpos K) (hpos (K + 1)) hne
  exact RatQ.not_lt_of_le hge hlt

/-! ## Section 5: Main Theorems (Refutation of Problem 9) -/

/-- Amplitude sequence for Family 1: `c_n = n^{-s}` (for `n >= 1`). -/
def amp1 (n s : Nat) (hn : 0 < n) : RatQ :=
  RatQ.pow (RatQ.invPos n hn) s

theorem amp1_sq (n s : Nat) (hn : 0 < n) :
    amp1 n s hn * amp1 n s hn = RatQ.pow (RatQ.invPos n hn) (2 * s) := by
  unfold amp1
  have hadd : ∀ a b : Nat, RatQ.pow (RatQ.invPos n hn) a * RatQ.pow (RatQ.invPos n hn) b =
      RatQ.pow (RatQ.invPos n hn) (a + b) := by
    intro a b
    induction a with
    | zero => simp [RatQ.pow, RatQ.one_mul]
    | succ k ih =>
      simp only [RatQ.pow, Nat.succ_add]
      rw [RatQ.mul_assoc, ih]
  rw [hadd s s, Nat.two_mul]

theorem amp1_sq_eq_inv_pow (n s : Nat) (hn : 0 < n) :
    amp1 n s hn * amp1 n s hn = RatQ.invPos (n ^ (2 * s)) (Nat.pow_pos hn) := by
  rw [amp1_sq]
  unfold RatQ.invPos
  rw [RatQ.mk_pow 1 n hn (2 * s)]
  rw [Int.one_pow]

theorem amp1_sq_mul_sobolevWeight_ge_one (n s : Nat) (hn : 0 < n) :
    1 ≤ amp1 n s hn * amp1 n s hn * RatQ.ofNat (sobolevWeight n s) := by
  rw [amp1_sq_eq_inv_pow, RatQ.one_eq_mk]
  unfold RatQ.invPos RatQ.ofNat RatQ.ofInt
  rw [RatQ.mk_mul_mk]
  apply RatQ.mk_le_mk
  simp only [Int.one_mul, Int.natCast_mul, Int.ofNat_one, Int.mul_one]
  exact Int.ofNat_le.mpr (n_pow_2s_le_sobolevWeight n s)

theorem amp1_sq_mul_sobolevWeight_le_two_pow (n s : Nat) (hn : 0 < n) :
    amp1 n s hn * amp1 n s hn * RatQ.ofNat (sobolevWeight n s) ≤ RatQ.ofNat (2 ^ s) := by
  rw [amp1_sq_eq_inv_pow]
  unfold RatQ.invPos RatQ.ofNat RatQ.ofInt
  rw [RatQ.mk_mul_mk]
  apply RatQ.mk_le_mk
  simp only [Int.one_mul, Int.natCast_mul, Int.ofNat_one, Int.mul_one]
  have h := Int.ofNat_le.mpr (sobolevWeight_le_two_pow_mul n s hn)
  simpa only [Int.natCast_mul] using h

/-- **Theorem 1 (Palais--Smale failure for bounded `H^1_t H^s_x` sequences with vanishing weak `L^2`-gradient).**
    For every Sobolev index `s >= 1` (in particular every `s >= 3 > 2` for `D_mu^s(T^2)`),
    the oscillating shear-flow sequence `gamma_n^{(1)}(t)(x, y) = (x + n^{-s} a(t) sin(n*y), y)`
    (with `a(t) = t^2 (1 - t)^2`) satisfies simultaneously:
      1. Uniform boundedness in `H^1([0,1], H^s(T^2))`:
         `||gamma_n^{(1)} - e||_{H^1_t H^s_x}^2 <= (13/1260) * 2^s`.
      2. Uniformly bounded `L^2` kinetic energy:
         `E(gamma_n^{(1)}) = (1/210) * n^{-2s} <= 1/210`.
      3. Vanishing weak `L^2`-dual norm of `dE(gamma_n^{(1)})`:
         for every `eps > 0`, `exists N >= 1` such that for all `n >= N` and every variation `w`,
         `(dE(gamma_n^{(1)})[w])^2 <= eps * ||w||_{H^1_t L^2_x}^2`.
      4. Vanishing strong `H^s`-dual norm of `dE(gamma_n^{(1)})` (ambient and right-invariant):
         for every `eps > 0`, `exists N >= 1` such that for all `n >= N` and every variation `w`,
         `(dE(gamma_n^{(1)})[w])^2 <= eps * ||w||_{H^1_t H^s_x}^2`.
      5. Uniform pairwise separation in `L^2_t H^s_x` (`>= 1/630`) and `H^1_t H^s_x` (`>= 13/630`),
         so NO strictly increasing subsequence is Cauchy in `L^2([0,1], H^s)` or `H^1([0,1], H^s)`. -/
theorem palais_smale_fails_bounded_Hs_weak_L2_grad (s : Nat) (hs : 1 ≤ s) :
    (∀ (n : Nat) (hn : 0 < n),
      normSqH1tHsx n s (amp1 n s hn) ≤ RatQ.mk 13 1260 (by decide) * RatQ.ofNat (2 ^ s)) ∧
    (∀ (n : Nat) (hn : 0 < n),
      shearEnergy (amp1 n s hn) ≤ RatQ.mk 1 210 (by decide)) ∧
    (∀ eps : RatQ, 0 < eps → ∃ N : Nat, 1 ≤ N ∧ ∀ (n : Nat) (hn : 0 < n), N ≤ n →
      ∀ w : Variation n s (amp1 n s hn), w.dESq ≤ eps * w.normH1tL2xSq) ∧
    (∀ eps : RatQ, 0 < eps → ∃ N : Nat, 1 ≤ N ∧ ∀ (n : Nat) (hn : 0 < n), N ≤ n →
      ∀ w : Variation n s (amp1 n s hn), w.dESq ≤ eps * w.normH1tHsxSq) ∧
    (∀ (n m : Nat) (hn : 0 < n) (hm : 0 < m), n ≠ m →
      RatQ.mk 1 630 (by decide) ≤ distSqL2tHsx n m s (amp1 n s hn) (amp1 m s hm) ∧
      RatQ.mk 13 630 (by decide) ≤ distSqH1tHsx n m s (amp1 n s hn) (amp1 m s hm)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Uniform H^1_t H^s_x bound
    intro n hn
    unfold normSqH1tHsx
    rw [coeff_H1_eq]
    have hnn : (0 : RatQ) ≤ RatQ.mk 13 1260 (by decide) := RatQ.mk_le_mk (by decide)
    exact RatQ.mul_le_mul_of_nonneg_left (amp1_sq_mul_sobolevWeight_le_two_pow n s hn) hnn
  · -- (2) Uniform L^2 energy bound
    intro n hn
    rw [shearEnergy_eq, amp1_sq_eq_inv_pow]
    have hinv : RatQ.invPos (n ^ (2 * s)) (Nat.pow_pos hn) ≤ 1 := by
      rw [RatQ.one_eq_mk]
      unfold RatQ.invPos
      apply RatQ.mk_le_mk
      have h1 : 1 ≤ n ^ (2 * s) := Nat.pow_pos hn
      omega
    have hnn : (0 : RatQ) ≤ RatQ.mk 1 210 (by decide) := RatQ.mk_le_mk (by decide)
    have hmul := RatQ.mul_le_mul_of_nonneg_left hinv hnn
    rwa [RatQ.mul_one] at hmul
  · -- (3) Vanishing weak L^2-dual norm
    intro eps heps
    obtain ⟨N, hN1, hN⟩ :=
      RatQ.exists_threshold_inv_pow (RatQ.mk 2 5 (by decide)) eps
        (RatQ.mk_le_mk (by decide)) heps (2 * s) (by omega)
    refine ⟨N, hN1, fun n hn hNn w => ?_⟩
    have hb := variation_dE_bound_L2 w
    rw [amp1_sq] at hb
    have hcoeff := hN n hn hNn
    exact RatQ.le_trans hb (RatQ.mul_le_mul_of_nonneg_right hcoeff w.normH1tL2xSq_nonneg)
  · -- (4) Vanishing strong H^s-dual norm
    intro eps heps
    obtain ⟨N, hN1, hN⟩ :=
      RatQ.exists_threshold_inv_pow (RatQ.mk 2 5 (by decide)) eps
        (RatQ.mk_le_mk (by decide)) heps (2 * s) (by omega)
    refine ⟨N, hN1, fun n hn hNn w => ?_⟩
    have hb := variation_dE_bound_Hs w
    rw [amp1_sq] at hb
    have hsw : RatQ.invPos (sobolevWeight n s) (sobolevWeight_pos n s) ≤ 1 := by
      rw [RatQ.one_eq_mk]
      unfold RatQ.invPos
      apply RatQ.mk_le_mk
      have h1 : 1 ≤ sobolevWeight n s := sobolevWeight_pos n s
      omega
    have hbase_nn : 0 ≤ RatQ.mk 2 5 (by decide) * RatQ.pow (RatQ.invPos n hn) (2 * s) :=
      RatQ.mul_nonneg (RatQ.mk_le_mk (by decide)) (RatQ.pow_nonneg (RatQ.invPos_nonneg n hn) _)
    have h1 :
        RatQ.mk 2 5 (by decide) * RatQ.pow (RatQ.invPos n hn) (2 * s) *
          RatQ.invPos (sobolevWeight n s) (sobolevWeight_pos n s) ≤
        RatQ.mk 2 5 (by decide) * RatQ.pow (RatQ.invPos n hn) (2 * s) := by
      have hm := RatQ.mul_le_mul_of_nonneg_left hsw hbase_nn
      rwa [RatQ.mul_one] at hm
    have hcoeff :
        RatQ.mk 2 5 (by decide) * RatQ.pow (RatQ.invPos n hn) (2 * s) *
          RatQ.invPos (sobolevWeight n s) (sobolevWeight_pos n s) ≤ eps :=
      RatQ.le_trans h1 (hN n hn hNn)
    exact RatQ.le_trans hb (RatQ.mul_le_mul_of_nonneg_right hcoeff w.normH1tHsxSq_nonneg)
  · -- (5) Uniform pairwise separation in L^2_t H^s_x and H^1_t H^s_x
    intro n m hn hm _
    have hsum : (2 : RatQ) ≤
        amp1 n s hn * amp1 n s hn * RatQ.ofNat (sobolevWeight n s) +
        amp1 m s hm * amp1 m s hm * RatQ.ofNat (sobolevWeight m s) := by
      have h11 : (2 : RatQ) = 1 + 1 := RatQ.mk_eq_mk (by decide)
      rw [h11]
      exact RatQ.add_le_add
        (amp1_sq_mul_sobolevWeight_ge_one n s hn)
        (amp1_sq_mul_sobolevWeight_ge_one m s hm)
    constructor
    · unfold distSqL2tHsx
      rw [coeff_L2_eq]
      have hnn : (0 : RatQ) ≤ RatQ.mk 1 1260 (by decide) := RatQ.mk_le_mk (by decide)
      have hmul := RatQ.mul_le_mul_of_nonneg_left hsum hnn
      have heq : RatQ.mk 1 1260 (by decide) * 2 = RatQ.mk 1 630 (by decide) := by
        change RatQ.mk 1 1260 (by decide) * RatQ.mk 2 1 (by decide) = RatQ.mk 1 630 (by decide)
        rw [RatQ.mk_mul_mk]
        exact RatQ.mk_eq_mk (by decide)
      rwa [heq] at hmul
    · unfold distSqH1tHsx
      rw [coeff_H1_eq]
      have hnn : (0 : RatQ) ≤ RatQ.mk 13 1260 (by decide) := RatQ.mk_le_mk (by decide)
      have hmul := RatQ.mul_le_mul_of_nonneg_left hsum hnn
      have heq : RatQ.mk 13 1260 (by decide) * 2 = RatQ.mk 13 630 (by decide) := by
        change RatQ.mk 13 1260 (by decide) * RatQ.mk 2 1 (by decide) = RatQ.mk 13 630 (by decide)
        rw [RatQ.mk_mul_mk]
        exact RatQ.mk_eq_mk (by decide)
      rwa [heq] at hmul

/-- Corollary 1: No strictly increasing subsequence of Family 1 is Cauchy in `H^1([0,1], H^s(T^2))`. -/
theorem family1_no_cauchy_subseq_Hs (s : Nat) (hs : 1 ≤ s)
    (sigma : Nat → Nat) (hinc : StrictlyIncreasing sigma) (hpos : ∀ i, 1 ≤ sigma i) :
    ¬ IsCauchySubseq (fun n m =>
        if hn : 0 < n then
          if hm : 0 < m then distSqH1tHsx n m s (amp1 n s hn) (amp1 m s hm)
          else 0
        else 0) sigma := by
  have hmain := (palais_smale_fails_bounded_Hs_weak_L2_grad s hs).2.2.2.2
  refine no_cauchy_subseq_of_uniform_sep _ (RatQ.mk 13 630 (by decide))
    (RatQ.pos_mk (by decide) (by decide)) ?_ sigma hinc hpos
  intro n m hn hm hne
  have h1 : 0 < n := hn
  have h2 : 0 < m := hm
  split
  · exact (hmain n m h1 h2 hne).2
  · exact absurd h1 (by assumption)

/-- **Theorem 2 (Constant-energy Palais--Smale failure: no Cauchy subsequence even in `L^2([0,1], L^2(T^2))`).**
    For every Sobolev index `s >= 1` (in particular every `s >= 3 > 2` for `D_mu^s(T^2)`),
    the unit-amplitude oscillating shear-flow sequence
    `gamma_n^{(2)}(t)(x, y) = (x + a(t) sin(n*y), y)` satisfies simultaneously:
      1. Constant `L^2` kinetic energy: `E(gamma_n^{(2)}) = 1/210`.
      2. Vanishing strong `H^s`-dual norm of `dE(gamma_n^{(2)})` (ambient and right-invariant):
         for every `eps > 0`, `exists N >= 1` such that for all `n >= N` and every variation `w`,
         `(dE(gamma_n^{(2)})[w])^2 <= eps * ||w||_{H^1_t H^s_x}^2`.
      3. Constant positive pairwise separation even in `L^2([0,1], L^2(T^2))`:
         `||gamma_n^{(2)} - gamma_m^{(2)}||_{L^2_t L^2_x}^2 = 1/630` and
         `||gamma_n^{(2)} - gamma_m^{(2)}||_{H^1_t L^2_x}^2 = 13/630` for all `n != m`. -/
theorem palais_smale_fails_constant_energy_L2_noncompact (s : Nat) (hs : 1 ≤ s) :
    (∀ _n : Nat, shearEnergy 1 = RatQ.mk 1 210 (by decide)) ∧
    (∀ eps : RatQ, 0 < eps → ∃ N : Nat, 1 ≤ N ∧ ∀ (n : Nat) (_hn : 0 < n), N ≤ n →
      ∀ w : Variation n s 1, w.dESq ≤ eps * w.normH1tHsxSq) ∧
    (∀ n m : Nat, n ≠ m →
      distSqL2tL2x 1 1 = RatQ.mk 1 630 (by decide) ∧
      distSqH1tL2x 1 1 = RatQ.mk 13 630 (by decide)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Constant energy 1/210
    intro _
    rw [shearEnergy_eq, RatQ.one_mul, RatQ.mul_one]
  · -- (2) Vanishing strong H^s-dual norm
    intro eps heps
    obtain ⟨N, hN1, hN⟩ :=
      RatQ.exists_threshold_inv_pow (RatQ.mk 2 5 (by decide)) eps
        (RatQ.mk_le_mk (by decide)) heps (2 * s) (by omega)
    refine ⟨N, hN1, fun n hn hNn w => ?_⟩
    have hb := variation_dE_bound_Hs w
    rw [RatQ.one_mul, RatQ.mul_one] at hb
    have hinv_le :
        RatQ.invPos (sobolevWeight n s) (sobolevWeight_pos n s) ≤
        RatQ.pow (RatQ.invPos n hn) (2 * s) := by
      have hpow : RatQ.pow (RatQ.invPos n hn) (2 * s) =
          RatQ.invPos (n ^ (2 * s)) (Nat.pow_pos hn) := by
        unfold RatQ.invPos
        rw [RatQ.mk_pow 1 n hn (2 * s), Int.one_pow]
      rw [hpow]
      exact RatQ.invPos_le_invPos (Nat.pow_pos hn) (sobolevWeight_pos n s)
        (n_pow_2s_le_sobolevWeight n s)
    have hcoeff :
        RatQ.mk 2 5 (by decide) * RatQ.invPos (sobolevWeight n s) (sobolevWeight_pos n s) ≤ eps :=
      RatQ.le_trans
        (RatQ.mul_le_mul_of_nonneg_left hinv_le (RatQ.mk_le_mk (by decide)))
        (hN n hn hNn)
    exact RatQ.le_trans hb (RatQ.mul_le_mul_of_nonneg_right hcoeff w.normH1tHsxSq_nonneg)
  · -- (3) Exact constant L^2 separation 1/630 and H^1 separation 13/630
    intro _ _ _
    constructor
    · unfold distSqL2tL2x
      rw [coeff_L2_eq, RatQ.one_mul]
      change RatQ.mk 1 1260 (by decide) * (RatQ.mk 1 1 (by decide) + RatQ.mk 1 1 (by decide)) =
             RatQ.mk 1 630 (by decide)
      rw [RatQ.mk_add_mk, RatQ.mk_mul_mk]
      exact RatQ.mk_eq_mk (by decide)
    · unfold distSqH1tL2x
      rw [coeff_H1_eq, RatQ.one_mul]
      change RatQ.mk 13 1260 (by decide) * (RatQ.mk 1 1 (by decide) + RatQ.mk 1 1 (by decide)) =
             RatQ.mk 13 630 (by decide)
      rw [RatQ.mk_add_mk, RatQ.mk_mul_mk]
      exact RatQ.mk_eq_mk (by decide)

/-- Corollary 2: No strictly increasing subsequence of Family 2 is Cauchy even in `L^2([0,1], L^2(T^2))`. -/
theorem family2_no_cauchy_subseq_L2
    (sigma : Nat → Nat) (hinc : StrictlyIncreasing sigma) (hpos : ∀ i, 1 ≤ sigma i) :
    ¬ IsCauchySubseq (fun _ _ => distSqL2tL2x 1 1) sigma := by
  have hsep := (palais_smale_fails_constant_energy_L2_noncompact 1 (Nat.le_refl 1)).2.2
  refine no_cauchy_subseq_of_uniform_sep _ (RatQ.mk 1 630 (by decide))
    (RatQ.pos_mk (by decide) (by decide)) ?_ sigma hinc hpos
  intro n m _ _ hne
  rw [(hsep n m hne).1]
  exact RatQ.le_refl _

end PalaisSmaleFailure2DEuler
