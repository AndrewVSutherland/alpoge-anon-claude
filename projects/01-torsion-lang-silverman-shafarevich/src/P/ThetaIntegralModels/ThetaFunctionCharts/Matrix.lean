module
public import P.ThetaIntegralModels.ThetaFunctionCharts.ElimLogMatrix
public import P.ThetaIntegralModels.ThetaFunctionCharts.MulPos

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_4

open Arithmetic.AbelianHeights Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition Matrix Complex

variable {g M : ℕ}

def mvPolynomialInProof_409 (f : Frame g M) (i t : arithmeticAbelianHeights_4 g) : SubalgebraOpensCarrier g :=
  elimLog g * ((matrixInProof_342 f).updateRow i (Pi.single t 1)).det

def derivationInProof_52 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (a₀ : CharZeroDerivationRankGermData g M) :
    Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g) :=
  ∑ t, mvPolynomialInProof_409 f i t • derivationInProof_65 a₀ t

theorem mvPolynomialIdentity_255 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (v : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) :
    elimLogMatrix f i v = ∑ t, mvPolynomialInProof_409 f i t * v t := rfl

theorem derivationIdentity_118 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (a₀ : CharZeroDerivationRankGermData g M) (x : SubalgebraOpensCarrier g) :
    derivationInProof_52 f i a₀ x = elimLogMatrix f i fun t => derivationInProof_65 a₀ t x := by
  rw [show derivationInProof_52 f i a₀ x = Derivation.coeFnAddMonoidHom (derivationInProof_52 f i a₀) x from rfl, derivationInProof_52, map_sum,
    Finset.sum_apply]
  rfl

theorem derivationEqSubalgebraOpens_5 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (a₀ : CharZeroDerivationRankGermData g M) (F : subalgebraOpens g) :
    derivationInProof_52 f i a₀ (subalgebraOpens_7 g F) =
      subalgebraOpens_7 g (subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i F)) := by
  rw [derivationIdentity_118, ← subalgebraOpensIdentity_7]
  simp only [derivationEqSubalgebraOpens_3]

theorem derivationEqSubalgebraOpens_4 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (a₀ e : CharZeroDerivationRankGermData g M) :
    derivationInProof_52 f i a₀ (subalgebraOpens_7 g (expInProof_5 M e)) = elimLogMatrix f i (subalgebraOpens_19 M e) := by
  rw [derivationIdentity_118]
  simp only [derivationEqSubalgebraOpens_3]
  rfl

theorem derivationEqSubalgebraOpens_2 (f : Frame g M) (i j : arithmeticAbelianHeights_4 g) (a₀ : CharZeroDerivationRankGermData g M) :
    derivationInProof_52 f i a₀ (subalgebraOpens_7 g (expInProof_5 M (f j))) =
      if i = j then subalgebraOpens_7 g (subalgebraOpens_3 M f) else 0 := by
  rw [derivationEqSubalgebraOpens_5]
  split_ifs with hij
  · subst hij
    rw [Function.update_eq_self]
    rfl
  · rw [subalgebraOpensEqZero_3 f hij, map_zero]

theorem derivationMemChart {c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : InjectiveInjectiveAlgebraMapMinor g M c B)
    (hW : ∀ f : Frame g M, subalgebraOpens_7 g (subalgebraOpens_3 M f) ∈ (algebraMap B (SubalgebraOpensCarrier g)).range)
    (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (a₀ a : CharZeroDerivationRankGermData g M) :
    derivationInProof_52 f i a₀ (algebraMapSubalgebraOpens M a / algebraMapSubalgebraOpens M a₀) ∈ chartImpl B (algebraMapSubalgebraOpens M) a₀ := by
  have hw := valueNeZero_185 a₀
  have hmem : ∀ r, algebraMapSubalgebraOpens_5 0 M r / algebraMapSubalgebraOpens_5 0 M a₀ ∈ chartImpl B (algebraMapSubalgebraOpens M) a₀ :=
    fun r => chartMembership (algebraMapSubalgebraOpens M) r a₀
  rw [derivationIdentity_118]
  simp only [derivationEqSubalgebraOpens]
  rw [show (fun t => ((algebraMapSubalgebraOpens_5 0 M a₀ ^ 2)⁻¹ • ((subalgebraOpens_22 g)⁻¹ • elimAlgebraMap_6 M a a₀) -
      (algebraMapSubalgebraOpens_5 0 M a / algebraMapSubalgebraOpens_5 0 M a₀ / algebraMapSubalgebraOpens_5 0 M a₀ ^ 2) •
        ((subalgebraOpens_22 g)⁻¹ • elimAlgebraMap_6 M a₀ a₀)) t) = _ from rfl, subIdentity_140]
  refine sub_mem (chartMembership_5 hW f i (fun r q => ?_) (T.subalgebraOpensMemSubmodule hM h2 a a₀))
    (chartMembership_5 hW f i (fun r q => ?_) (T.subalgebraOpensMemSubmodule hM h2 a₀ a₀))
  · rw [show (algebraMapSubalgebraOpens_5 0 M a₀ ^ 2)⁻¹ * algebraMapSubalgebraOpens_5 0 M r * algebraMapSubalgebraOpens_5 0 M q =
        algebraMapSubalgebraOpens_5 0 M r / algebraMapSubalgebraOpens_5 0 M a₀ * (algebraMapSubalgebraOpens_5 0 M q / algebraMapSubalgebraOpens_5 0 M a₀) by
      field_simp]
    exact mul_mem (hmem r) (hmem q)
  · rw [show algebraMapSubalgebraOpens_5 0 M a / algebraMapSubalgebraOpens_5 0 M a₀ / algebraMapSubalgebraOpens_5 0 M a₀ ^ 2 * algebraMapSubalgebraOpens_5 0 M r *
        algebraMapSubalgebraOpens_5 0 M q = algebraMapSubalgebraOpens_5 0 M a / algebraMapSubalgebraOpens_5 0 M a₀ *
          (algebraMapSubalgebraOpens_5 0 M r / algebraMapSubalgebraOpens_5 0 M a₀) * (algebraMapSubalgebraOpens_5 0 M q / algebraMapSubalgebraOpens_5 0 M a₀) by
      field_simp]
    exact mul_mem (mul_mem (hmem a) (hmem r)) (hmem q)

theorem algebraMapMembership_27 {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]
    (hW : ∀ f : Frame g M, subalgebraOpens_7 g (subalgebraOpens_3 M f) ∈ (algebraMap B (SubalgebraOpensCarrier g)).range)
    (f : Frame g M) (i : arithmeticAbelianHeights_4 g) {v : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g} (hvImpl : v ∈ submoduleInProof_326 M B) :
    elimLogMatrix f i v ∈ (algebraMap B (SubalgebraOpensCarrier g)).range := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    rw [subalgebraOpensIdentity_6]
    exact hW _
  | zero =>
    simp [elimLogMatrix]
  | add x y _ _ hx hy =>
    rw [addIdentity_417]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (SubalgebraOpensCarrier g) b x, mulIdentity_464]
    exact mul_mem ⟨b, rfl⟩ hx

def matrixInProof_390 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) : Matrix (Fin g) (Fin g) (SubalgebraOpensCarrier g) :=
  Matrix.of fun j l => algebraMapInProof_28 g * ∑ p : arithmeticAbelianHeights g, mvPolynomialInProof_409 f i (some p) *
    ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0))

private theorem sumEqCard_4 {X : Fin g → Fin g → SubalgebraOpensCarrier g} (a b : Fin g) :
    ∑ j, ∑ l, (if a = l ∧ b = j then (1 : SubalgebraOpensCarrier g) else 0) * X j l = X b a := by
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, eq_comm]

theorem matrixEqAlgebraMap_8 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (X : Fin g → Fin g → SubalgebraOpensCarrier g) :
    ∑ j, ∑ l, matrixInProof_390 f i j l * X j l =
      algebraMapInProof_28 g * ∑ p : arithmeticAbelianHeights g, mvPolynomialInProof_409 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
  have h : ∀ j l, matrixInProof_390 f i j l * X j l = algebraMapInProof_28 g * ∑ p : arithmeticAbelianHeights g, mvPolynomialInProof_409 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) := by
    intro j l
    simp only [matrixInProof_390, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have key : ∀ p : arithmeticAbelianHeights g, ∑ j, ∑ l, mvPolynomialInProof_409 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) =
        mvPolynomialInProof_409 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
    intro p
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sumEqCard_4, sumEqCard_4]
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun p _ => key p]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem matrixEqAlgebraMap_6 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (u w : Fin g → SubalgebraOpensCarrier g) :
    u ⬝ᵥ matrixInProof_390 f i *ᵥ w =
      algebraMapInProof_28 g * ∑ p : arithmeticAbelianHeights g, mvPolynomialInProof_409 f i (some p) * (u p.1.2 * w p.1.1 + u p.1.1 * w p.1.2) := by
  rw [← matrixEqAlgebraMap_8 f i (fun j l => u j * w l)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem subalgebraOpensIdentity_17 (e : CharZeroDerivationRankGermData g M) (j : Fin g) :
    subalgebraOpens_13 M e j = subalgebraOpens_22 g * subalgebraOpens_29 {j} M e :=
  map_mul _ _ _

theorem matrixEqSubalgebraOpens (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (e e' : CharZeroDerivationRankGermData g M) :
    subalgebraOpens_13 M e ⬝ᵥ matrixInProof_390 f i *ᵥ subalgebraOpens_13 M e' =
      elimLogMatrix f i (subalgebraOpens_22 g • elimAlgebraMap_5 M e e') := by
  rw [matrixEqAlgebraMap_6, mvPolynomialIdentity_255, Fintype.sum_option, Finset.mul_sum]
  simp only [Pi.smul_apply, elimAlgebraMap_5, Option.elim_none, Option.elim_some, smul_zero, mul_zero, zero_add,
    smul_eq_mul, subalgebraOpensIdentity_17]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem powIdentity_290 (D : Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g)) (u : SubalgebraOpensCarrier g)
    {w : SubalgebraOpensCarrier g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, powEqMul_20 D u hw]

theorem subIdentity_159 (c c₀ : CharZeroDerivationRankGermData g M) (l : Fin g) :
    derivationInProof_9 l (algebraMapSubalgebraOpens M c / algebraMapSubalgebraOpens M c₀) /
        (algebraMapSubalgebraOpens M c / algebraMapSubalgebraOpens M c₀) =
      derivationInProof_49 c l - derivationInProof_49 c₀ l := by
  have h1 := valueNeZero_47 M c
  have h2 := valueNeZero_47 M c₀
  rw [powIdentity_290 _ _ h2, derivationInProof_49, derivationInProof_49]
  field_simp

theorem derivationIdentity_54 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (c c₀ : CharZeroDerivationRankGermData g M) (z : SubalgebraOpensCarrier g) :
    derivationInProof_52 f i c z = derivationInProof_52 f i c₀ z - ∑ j, ∑ l, matrixInProof_390 f i j l *
      (derivationInProof_9 l (algebraMapSubalgebraOpens M c / algebraMapSubalgebraOpens M c₀) /
        (algebraMapSubalgebraOpens M c / algebraMapSubalgebraOpens M c₀) * derivationInProof_9 j z) := by
  rw [matrixEqAlgebraMap_8, derivationIdentity_118, derivationIdentity_118, mvPolynomialIdentity_255, mvPolynomialIdentity_255,
    Fintype.sum_option, Fintype.sum_option]
  simp only [derivationInProof_65, Option.elim_none, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, subIdentity_159]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_4
