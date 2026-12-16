module
public import P.SmallPlaneModels.DifferentialsAndResidues.ExistsPresheafStalk
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationIdentityDistinct

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem oneBound_225 (P : valuationSubringInProof k F) : P.1 P.u ≤ 1 := by
  rw [P.withZeroIdentity.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem algebraMapEqA_11 (P : valuationSubringInProof k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.optionEquivLeftEqAeval (by simp)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem oneBound_143 (P : valuationSubringInProof k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.withZeroIdentity
  have hpos := (P.valuationIdentityPos hy0).2 hy
  rw [← P.vAddIffValuation, div_eq_mul_inv, ← zpow_neg_one,
    P.orderIdentity_2 hy0 (zpow_ne_zero _ hu.2.2), P.valuationIdentityIdentity, hu.2.1]
  omega

private theorem algebraMapLeOne_17 (P : valuationSubringInProof k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (algebraMapInProof_26 P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact oneBound_143 P (P.specMapIdentity ih)

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem algebraMapIdentity_239 (P : valuationSubringInProof k F) (g : F) (a b : ℕ) :
    algebraMapInProof_26 P g (a + b) = algebraMapInProof_26 P (algebraMapInProof_26 P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [algebraMapInProof_26, ih]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem algebraMapEqZero_17 (P : valuationSubringInProof k F) (n : ℕ) : algebraMapInProof_26 P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (algebraMapInProof_26 P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, algebraMapEqA_11]
    simp

private theorem algebraMapIdentity_277 (P : valuationSubringInProof k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    algebraMapInProof_26 P (r * P.u) (n + 1) = algebraMapInProof_26 P r n := by
  have hu := P.withZeroIdentity
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : algebraMapInProof_26 P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.valuationIff_7 hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, algebraMapIdentity_239, h1]

private theorem algebraMapIdentity_173 (P : valuationSubringInProof k F) {a b : F} (ha : P.1 a ≤ 1) (hb : P.1 b ≤ 1)
    (n : ℕ) : algebraMapInProof_26 P (a + b) n = algebraMapInProof_26 P a n + algebraMapInProof_26 P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (algebraMapInProof_26 P (a + b) n - _) / P.u =
      (algebraMapInProof_26 P a n - _) / P.u + (algebraMapInProof_26 P b n - _) / P.u
    rw [ih, P.addIdentity_16 (algebraMapLeOne_17 P ha n) (algebraMapLeOne_17 P hb n),
      map_add]
    ring

private theorem algebraMapIdentity_262 (P : valuationSubringInProof k F) (c : k) {a : F} (ha : P.1 a ≤ 1) (n : ℕ) :
    algebraMapInProof_26 P (algebraMap k F c * a) n = algebraMap k F c * algebraMapInProof_26 P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (algebraMapInProof_26 P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((algebraMapInProof_26 P a n - _) / P.u)
    rw [ih, P.searchProcedureMvPolynomial (algebraMapLeOne P c) (algebraMapLeOne_17 P ha n), algebraMapEqA_11,
      map_mul]
    ring

private theorem algebraMapIdentity_242 (P : valuationSubringInProof k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    algebraMapInProof_26 P (g * P.u ^ (N + j + 1)) (N + j) = algebraMapInProof_26 P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (oneBound_225 P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, algebraMapIdentity_277 P hreg, ih]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem valuationIdentityLeOne (P : valuationSubringInProof k F) (g : F) :
    P.1 (g * P.u ^ ((-P.valuationIdentity g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.withZeroIdentity
  rw [← P.vAddIffValuation, P.orderIdentity_2 hg (pow_ne_zero _ hu.2.2), ← zpow_natCast, P.valuationIdentityIdentity,
    hu.2.1]
  omega

private theorem algebraMapIdentity_287 (P : valuationSubringInProof k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    valuationIdentityToNat P g = P.ev (algebraMapInProof_26 P (g * P.u ^ (M + 1)) M) := by
  have h0 := valuationIdentityLeOne P g
  change P.ev (algebraMapInProof_26 P (g * P.u ^ ((-P.valuationIdentity g).toNat + 1)) ((-P.valuationIdentity g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.valuationIdentity g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, algebraMapIdentity_242 P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, algebraMapIdentity_242 P h0 j]

private theorem valueEqZero_470 (P : valuationSubringInProof k F) {g : F} (hg : P.1 g ≤ 1) :
    valuationIdentityToNat P g = 0 := by
  have hu := P.withZeroIdentity
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [algebraMapIdentity_287 P hlt.le]
  exact (P.valuationIff_7 hlt.le).2 hlt

theorem huHcardIdentity {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) (h h' : F) :
    existsPresheafStalk k x P (h + h') = existsPresheafStalk k x P h + existsPresheafStalk k x P h' := by
  set D := derivationRatFunc k P.u x
  set M := max (-P.valuationIdentity (h * D)).toNat (-P.valuationIdentity (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := valuationIdentityLeOne P (h * D)
    rw [show M + 1 = (-P.valuationIdentity (h * D)).toNat + 1 + (M - (-P.valuationIdentity (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (oneBound_225 P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := valuationIdentityLeOne P (h' * D)
    rw [show M + 1 = (-P.valuationIdentity (h' * D)).toNat + 1 + (M - (-P.valuationIdentity (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (oneBound_225 P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change valuationIdentityToNat P ((h + h') * D) = valuationIdentityToNat P (h * D) + valuationIdentityToNat P (h' * D)
  rw [algebraMapIdentity_287 P h1, algebraMapIdentity_287 P h2, algebraMapIdentity_287 P h3, e,
    algebraMapIdentity_173 P h1 h2, P.addIdentity_16 (algebraMapLeOne_17 P h1 M)
      (algebraMapLeOne_17 P h2 M)]


theorem algebraMapEqMul {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) (a : k) (h : F) :
    existsPresheafStalk k x P (algebraMap k F a * h) = a * existsPresheafStalk k x P h := by
  set D := derivationRatFunc k P.u x
  set M := (-P.valuationIdentity (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := valuationIdentityLeOne P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (algebraMapLeOne P a) h1
  change valuationIdentityToNat P (algebraMap k F a * h * D) = a * valuationIdentityToNat P (h * D)
  rw [algebraMapIdentity_287 P h1, algebraMapIdentity_287 P h2, e, algebraMapIdentity_262 P a h1,
    P.searchProcedureMvPolynomial (algebraMapLeOne P a) (algebraMapLeOne_17 P h1 M), algebraMapEqA_11]


theorem valueEqZero_67 {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) {h : F}
    (hh : P.1 (h * derivationRatFunc k P.u x) ≤ 1) : existsPresheafStalk k x P h = 0 := by
  exact valueEqZero_470 P hh


theorem powIdentity_33 (P : valuationSubringInProof k F) (n : ℤ) :
    existsPresheafStalk k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.withZeroIdentity
  change valuationIdentityToNat P (P.u ^ n * derivationRatFunc k P.u P.u) = _
  rw [oneIdentity_3 (transcendentalIsSeparable P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have hNeInProof : n ≠ -1 := by omega
    simp only [hNeInProof, ↓reduceIte]
    apply valueEqZero_470
    rw [← P.vAddIffValuation, P.valuationIdentityIdentity,  hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [algebraMapIdentity_287 (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), algebraMapEqA_11]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have hNeInProof : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [hNeInProof, ↓reduceIte]
  rw [algebraMapIdentity_287 (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    algebraMapIdentity_239]
  have h1 : algebraMapInProof_26 P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), algebraMapEqA_11, sub_self, zero_div]
  rw [h1, algebraMapEqZero_17, ← map_zero (algebraMap k F), algebraMapEqA_11]

end FunctionFieldDifferentials
