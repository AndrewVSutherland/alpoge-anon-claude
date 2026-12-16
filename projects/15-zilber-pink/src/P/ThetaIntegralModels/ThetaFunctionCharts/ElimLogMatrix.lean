module
public import P.ThetaIntegralModels.ThetaFunctionCharts.Submodule
public import P.ThetaIntegralModels.ThetaFunctionCharts.IdealEqTop

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition

section Lift

variable {M : ℕ}

variable {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)]

def derivationInProof_49 (a₀ : CharZeroDerivationRankGermData g M) (j : Fin g) : SubalgebraOpensCarrier g :=
  derivationInProof_9 j (algebraMapSubalgebraOpens M a₀) / algebraMapSubalgebraOpens M a₀

def derivationInProof_65 (a₀ : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) : Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g) :=
  t.elim (derivationInProof_48 none) fun p => derivationInProof_48 (some p) - algebraMapInProof_28 g •
    (derivationInProof_49 a₀ p.1.1 • derivationInProof_9 p.1.2 + derivationInProof_49 a₀ p.1.2 • derivationInProof_9 p.1.1)

theorem derivationEqSubalgebraOpens_3 (a₀ : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) (F : subalgebraOpens g) :
    derivationInProof_65 a₀ t (subalgebraOpens_7 g F) =
      subalgebraOpens_7 g (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) F) := by
  cases t with
  | none => exact derivationEqSubalgebra none F
  | some p =>
    simp only [derivationInProof_65, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply, Derivation.add_apply,
      valueEqZero_547, smul_zero, add_zero, sub_zero, derivationEqSubalgebra]

private theorem powIdentity_290 (D : Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g)) (u : SubalgebraOpensCarrier g)
    {w : SubalgebraOpensCarrier g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, powEqMul_20 D u hw]

theorem derivationEqSubalgebraOpens (a₀ a : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) :
    derivationInProof_65 a₀ t (algebraMapSubalgebraOpens M a / algebraMapSubalgebraOpens M a₀) =
      ((algebraMapSubalgebraOpens_5 0 M a₀ ^ 2)⁻¹ • ((subalgebraOpens_22 g)⁻¹ • elimAlgebraMap_6 M a a₀) -
        (algebraMapSubalgebraOpens_5 0 M a / algebraMapSubalgebraOpens_5 0 M a₀ / algebraMapSubalgebraOpens_5 0 M a₀ ^ 2) •
          ((subalgebraOpens_22 g)⁻¹ • elimAlgebraMap_6 M a₀ a₀)) t := by
  have hw := valueNeZero_185 a₀
  have hκ := subalgebraOpensNeZero_2 (g := g)
  simp only [arithmeticAbelianHeightsEq_2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [derivationInProof_65, elimAlgebraMap_6, Option.elim_none]
    rw [powIdentity_290 _ _ hw, derivationEqZero_5, derivationEqZero_5]
    field_simp
    ring
  | some p =>
    have h1 : ∀ j (e : CharZeroDerivationRankGermData g M), derivationInProof_9 j (algebraMapSubalgebraOpens_5 0 M e) = algebraMapSubalgebraOpens_5 {j} M e :=
      fun j e => subalgebraOpensDerivationEq j 0 e
    have h2 : ∀ e : CharZeroDerivationRankGermData g M, derivationInProof_48 (some p) (algebraMapSubalgebraOpens_5 0 M e) =
        algebraMapInProof_28 g * algebraMapSubalgebraOpens_5 {p.1.1, p.1.2} M e := fun e => derivationEqAlgebraMap_7 p 0 e
    simp only [derivationInProof_65, elimAlgebraMap_6, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
      Derivation.add_apply, smul_eq_mul, derivationInProof_49, arithmeticAbelianHeightsEq_2]
    rw [powIdentity_290 _ _ hw, powIdentity_290 _ _ hw, powIdentity_290 _ _ hw, h1, h1, h1, h1, h2, h2, arithmeticAbelianHeights_174,
      arithmeticAbelianHeights_174]
    field_simp
    ring

def elimLog (g : ℕ) : SubalgebraOpensCarrier g :=
  subalgebraOpens_7 g (((2 * Real.pi * I) ^ Fintype.card (arithmeticAbelianHeights g))⁻¹ • subalgebraOpens_8 g ^ (2 * g + 3))

def matrixInProof_342 (f : Frame g M) : Matrix (arithmeticAbelianHeights_4 g) (arithmeticAbelianHeights_4 g) (SubalgebraOpensCarrier g) :=
  Matrix.of fun s t => subalgebraOpens_19 M (f s) t

def elimLogMatrix (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (v : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) : SubalgebraOpensCarrier g :=
  ∑ t, elimLog g * ((matrixInProof_342 f).updateRow i (Pi.single t 1)).det * v t

theorem elimLogIdentity (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (v : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) :
    elimLogMatrix f i v = elimLog g * ((matrixInProof_342 f).updateRow i v).det := by
  have h : v = ∑ t, v t • (Pi.single t 1 : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    elimLogMatrix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem addIdentity_417 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (v w : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) :
    elimLogMatrix f i (v + w) = elimLogMatrix f i v + elimLogMatrix f i w := by
  simp only [elimLogMatrix, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem subIdentity_140 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (v w : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) :
    elimLogMatrix f i (v - w) = elimLogMatrix f i v - elimLogMatrix f i w := by
  simp only [elimLogMatrix, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem mulIdentity_464 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (u : SubalgebraOpensCarrier g) (v : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) :
    elimLogMatrix f i (u • v) = u * elimLogMatrix f i v := by
  simp only [elimLogMatrix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem subalgebraOpensIdentity_7 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (F : subalgebraOpens g) :
    elimLogMatrix f i (fun t => subalgebraOpens_7 g (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) F)) =
      subalgebraOpens_7 g (subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i F)) := by
  have hA : (Matrix.of fun s t : arithmeticAbelianHeights_4 g => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1)
      (Function.update (fun s => expInProof_5 M (f s)) i F s)) =
      (Matrix.of fun s t : arithmeticAbelianHeights_4 g => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M (f s))).updateRow
        i fun t => subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) F := by
    ext s t
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [elimLogIdentity, subalgebraOpens_5, subalgebraInProof_12.matrixDependent, hA, ← smul_mul_assoc, map_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_updateRow]
  rfl

theorem subalgebraOpensIdentity_6 (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (e : CharZeroDerivationRankGermData g M) :
    elimLogMatrix f i (subalgebraOpens_19 M e) = subalgebraOpens_7 g (subalgebraOpens_3 M (Function.update f i e)) := by
  have h : Function.update (fun s => expInProof_5 M (f s)) i (expInProof_5 M e) =
      fun s => expInProof_5 M (Function.update f i e s) := by
    funext s
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [subalgebraOpens_3, ← h, ← subalgebraOpensIdentity_7]
  rfl

theorem chartMembership_7 (hW : ∀ f : Frame g M, subalgebraOpens_7 g (subalgebraOpens_3 M f) ∈
      (algebraMap B (SubalgebraOpensCarrier g)).range) (f : Frame g M) (i : arithmeticAbelianHeights_4 g) {a₀ : CharZeroDerivationRankGermData g M}
    {v : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g} (hvImpl : v ∈ submoduleInProof_326 M B) :
    elimLogMatrix f i v ∈ chartImpl B (algebraMapSubalgebraOpens M) a₀ := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hW (Function.update f i e)
    rw [subalgebraOpensIdentity_6, ← hb]
    exact Subalgebra.algebraMap_mem _ b
  | zero =>
    simp [elimLogMatrix]
  | add x y _ _ hx hy =>
    rw [addIdentity_417]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (SubalgebraOpensCarrier g) b x, mulIdentity_464]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

theorem chartMembership_5 (hW : ∀ f : Frame g M, subalgebraOpens_7 g (subalgebraOpens_3 M f) ∈
      (algebraMap B (SubalgebraOpensCarrier g)).range) (f : Frame g M) (i : arithmeticAbelianHeights_4 g) {a₀ : CharZeroDerivationRankGermData g M}
    {u : SubalgebraOpensCarrier g} (hu : ∀ a b, u * algebraMapSubalgebraOpens_5 0 M a * algebraMapSubalgebraOpens_5 0 M b ∈ chartImpl B (algebraMapSubalgebraOpens M) a₀)
    {v : arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g} (hvImpl : v ∈ submoduleInProof_388 M B) :
    elimLogMatrix f i (u • v) ∈ chartImpl B (algebraMapSubalgebraOpens M) a₀ := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, w, hw, rfl⟩ := hx
    rw [smul_smul, mulIdentity_464, ← mul_assoc]
    exact mul_mem (hu a b) (chartMembership_7 hW f i hw)
  | zero =>
    simp [elimLogMatrix]
  | add x y _ _ hx hy =>
    rw [smul_add, addIdentity_417]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [smul_comm, ← algebraMap_smul (SubalgebraOpensCarrier g) b, mulIdentity_464]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

end Lift

theorem InjectiveInjectiveAlgebraMapMinor.subalgebraOpensMemChart {M c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : InjectiveInjectiveAlgebraMapMinor g M c B)
    (hW : ∀ f : Frame g M, subalgebraOpens_7 g (subalgebraOpens_3 M f) ∈ (algebraMap B (SubalgebraOpensCarrier g)).range)
    (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (a₀ : CharZeroDerivationRankGermData g M) :
    ∃ E : Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g),
      (∀ F : subalgebraOpens g, E (subalgebraOpens_7 g F) =
        subalgebraOpens_7 g (subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i F))) ∧
      ∀ a, E (algebraMapSubalgebraOpens M a / algebraMapSubalgebraOpens M a₀) ∈ chartImpl B (algebraMapSubalgebraOpens M) a₀ := by
  let E : Derivation ℂ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g) :=
    ∑ t, (elimLog g * ((matrixInProof_342 f).updateRow i (Pi.single t 1)).det) • derivationInProof_65 a₀ t
  have hE : ∀ x, E x = elimLogMatrix f i fun t => derivationInProof_65 a₀ t x := by
    intro x
    rw [show E x = Derivation.coeFnAddMonoidHom E x from rfl, map_sum, Finset.sum_apply]
    rfl
  refine ⟨E, fun F => ?_, fun a => ?_⟩
  · rw [hE, ← subalgebraOpensIdentity_7]
    simp only [derivationEqSubalgebraOpens_3]
  · have hw := valueNeZero_185 a₀
    have hmem : ∀ r, algebraMapSubalgebraOpens_5 0 M r / algebraMapSubalgebraOpens_5 0 M a₀ ∈ chartImpl B (algebraMapSubalgebraOpens M) a₀ :=
      fun r => chartMembership (algebraMapSubalgebraOpens M) r a₀
    rw [hE]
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

end Arithmetic.AbelianHeights
