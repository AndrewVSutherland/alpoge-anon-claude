import P.SiegelSubdomainBounds.SiegelReductionTheory.FromBlocksAddFromBlocks
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.LieSubmoduleSubmoduleCondition_5
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
open scoped ComplexOrder
variable {g G : ℕ} {E : Matrix (Fin G) (Fin g) ℂ} {T T' X : Pt G}

theorem aIdentity (addLePow_2 : GrpOverDetCondition) {τ s : Pt g} (h : τ ∈ pNeEval g) (hs : s ∈ metricStrictBound τ) {x : Pt g} (e : x = s * (τ - comapIffValuation_2 τ)) :
    ∃ k : Pt g, k.PosDef ∧ ((1 - comapIffValuation_2 x * x) * k).PosDef ∧ ((1 - x * comapIffValuation_2 x) * k).PosDef := by
  have z := ((addLePow_2 g τ h).1 τ h).1.2
  have p := hs.2
  rw [(addLePow_2 g τ h).2.2.1, Matrix.mul_zero, sub_zero] at z
  have a : (τ.map im).map ofReal * (τ.map im)⁻¹.map ofReal = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans (by
    rw [mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]; exact Matrix.map_one _ rfl rfl)
  have b : τ - comapIffValuation_2 τ = (2 * I) • (τ.map im).map ofReal := by ext i j; simp [Complex.sub_conj]; ring
  have c : comapIffValuation_2 ((1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal) = (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal := by ext i j; simp [map_ofNat]
  have d : (1 - comapIffValuation_2 x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal =
      (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal - sᴴ * (τ.map im).map ofReal * s := by
    rw [sub_mul, one_mul, e, map_mul, map_sub, aIdentity_108, ← neg_sub τ, b, show comapIffValuation_2 s = sᴴ from congrArg comapIffValuation_2 hs.1.symm]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, mul_one, smul_neg, smul_smul, ← neg_smul]
    rw [show -(1 / 4 * (2 * (I * (2 * I)))) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]
  rw [← d] at p
  have q : (comapIffValuation_2 ((1 - comapIffValuation_2 x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal)).PosDef := p.conjTranspose.transpose
  rw [map_mul, map_sub, map_mul, map_one, aIdentity_108, c] at q
  exact ⟨_, z, p, q⟩
theorem isUnitDet_18 (addLePow_2 : GrpOverDetCondition) {τ τ' : Pt g} (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g) : IsUnit (τ' - comapIffValuation_2 τ).det := by
  have := ((addLePow_2 g τ h).2.1 _ ((addLePow_2 g τ h).1 τ' h').1).2.2
  rw [co, add_sub_cancel] at this
  exact isUnit_nonsing_inv_det_iff.1 this.isUnit
theorem existsDifferentiableOnMetric {n : ℕ} (A : Pt G) (L : (Fin n → ℂ) →ₗ[ℂ] Pt G) (s : Set (Fin n → ℂ)) :
    AnalyticOnNhdMatrixCondition ℂ (fun w => A + L w) s ∧ ∀ w y, matrixInProof_35 ℂ (fun w => A + L w) w y = L y :=
  ⟨fun i j w _ => analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).analyticAt w),
    fun w y => Matrix.ext fun i j => congrArg (· y)
      ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).hasFDerivAt.const_add (A i j)).fderiv⟩
theorem fderivIdentity_3 {n : ℕ} {Φ : (Fin n → ℂ) → Pt G} {w : Fin n → ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (y : Fin n → ℂ) :
    of (fderiv ℂ (fun w i j => Φ w i j) w y) = matrixInProof_35 ℂ Φ w y :=
  congrArg (fun f => of (f y)) (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).differentiableAt.hasFDerivAt).fderiv

def PrimrecConstCondition (E : Matrix (Fin G) (Fin g) ℂ) : Set (Pt G) := {T | T.IsSymm ∧ Eᵀ * T * E ∈ pNeEval g}
abbrev kkImpl (E : Matrix (Fin G) (Fin g) ℂ) (T' T : Pt G) : Pt G := 1 - E * Eᵀ - (T' - comapIffValuation_2 T) * (E * Eᵀ)
def linearMapFstAdd (E : Matrix (Fin G) (Fin g) ℂ) (y : Pt g) : Pt G →ₗ[ℂ] Pt g :=
  ⟨⟨fun X => Eᵀ * X * E * y⁻¹, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def TwoFamGenSymData (H : matrixSymplecticGroup G ℂ) (W : Submodule ℂ (matrixSymplecticGroup G ℂ)) : Prop :=
  (∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) ∧ (∀ A ∈ W, comapIffValuation_2 A ∈ W) ∧ ∀ A ∈ W, H * A - A * H ∈ W
variable (addLePow_2 : GrpOverDetCondition) (hE : Eᵀ * E = 1) (hc : E.map (starRingEnd ℂ) = E)
section
include hc
theorem mulIdentity_1334 (A : Pt G) : comapIffValuation_2 (Eᵀ * A * E) = Eᵀ * comapIffValuation_2 A * E := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]
theorem mulIdentity_1249 : Eᵀ * (T' - comapIffValuation_2 T) * E = Eᵀ * T' * E - comapIffValuation_2 (Eᵀ * T * E) := by rw [mulIdentity_1334 hc, Matrix.mul_sub, Matrix.sub_mul]
include hE
theorem mulIdentity_290 : Eᵀ * kkImpl E T' T = -((Eᵀ * T' * E - comapIffValuation_2 (Eᵀ * T * E)) * Eᵀ) := by
  simp only [← mulIdentity_1249 hc, Matrix.mul_sub _ (_ - _), Matrix.mul_sub _ 1, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_one,
    sub_self, zero_sub]
theorem addEqMul_70 (rel : (T' - T) * (1 + E * Eᵀ * X) = kkImpl E T T * X) :
    (Eᵀ * T' * E - comapIffValuation_2 (Eᵀ * T * E)) * (1 + Eᵀ * X * E) = Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E) := by
  have := congrArg (Eᵀ * · * E) rel
  simp only [← Matrix.mul_assoc _ (kkImpl E T T), mulIdentity_290 hE hc] at this
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_assoc] at this ⊢
  linear_combination (norm := abel) this
include addLePow_2
theorem isUnitInProof_82 (h : T ∈ PrimrecConstCondition E) (h' : T' ∈ PrimrecConstCondition E) : IsUnit (kkImpl E T' T) := by
  have n : -(E * (Eᵀ * T' * E - comapIffValuation_2 (Eᵀ * T * E))⁻¹ * Eᵀ) * kkImpl E T' T = E * Eᵀ := by
    rw [neg_mul, Matrix.mul_assoc, mulIdentity_290 hE hc, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (isUnitDet_18 addLePow_2 h.2 h'.2)]
  generalize -(E * (Eᵀ * T' * E - comapIffValuation_2 (Eᵀ * T * E))⁻¹ * Eᵀ) = N at n
  exact IsUnit.of_mul_eq_one_right (N + 1 + (T' - comapIffValuation_2 T) * N) (by
    rw [add_mul, add_mul, mul_assoc, n, one_mul, kkImpl]; abel)
theorem isSymmInProof_30 (h : T ∈ PrimrecConstCondition E) (subIsSymm : (kkImpl E T T * X).IsSymm) : (linearMapFstAdd E (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E)) X).IsSymm := by
  have y : (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E))⁻¹.IsSymm := (h.2.1.sub (h.2.1.map (starRingEnd ℂ))).inv
  have : linearMapFstAdd E (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E)) X = -((Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E))⁻¹ * (Eᵀ * (kkImpl E T T * X) * E) *
      (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E))⁻¹) := by
    rw [← Matrix.mul_assoc Eᵀ, mulIdentity_290 hE hc, Matrix.neg_mul, Matrix.neg_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc _ Eᵀ,
      Matrix.mul_assoc _ (Eᵀ * X), nonsing_inv_mul_cancel_left _ _ (isUnitDet_18 addLePow_2 h.2 h.2)]; rfl
  rw [this]
  refine IsSymm.neg ?_
  rw [IsSymm, transpose_mul, transpose_mul, y.eq, transpose_mul, transpose_mul, subIsSymm.eq, transpose_transpose]
  simp only [Matrix.mul_assoc]
theorem valuationIdentity_4 (h : T ∈ PrimrecConstCondition E) (subIsSymm : (kkImpl E T T * X).IsSymm) (hs : linearMapFstAdd E (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E)) X ∈ metricStrictBound (Eᵀ * T * E)) :
    IsUnit (1 + E * Eᵀ * X).det ∧ ∀ T', (T' - T) * (1 + E * Eᵀ * X) = kkImpl E T T * X → T' ∈ PrimrecConstCondition E := by
  have u := isUnitDet_18 addLePow_2 h.2 h.2
  obtain ⟨a, -, b⟩ := (addLePow_2 g _ h.2).2.1 _ hs
  have x : 1 + Eᵀ * X * E = ((Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E))⁻¹ + linearMapFstAdd E _ X) * (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E)) :=
    (congrArg₂ (· + ·) (nonsing_inv_mul _ u).symm (nonsing_inv_mul_cancel_right _ _ u).symm).trans (add_mul _ _ _).symm
  have k : IsUnit (1 + E * Eᵀ * X).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, x, det_mul]; exact b.isUnit.mul u
  refine ⟨k, fun T' rel => ⟨?_, ?_⟩⟩
  · have k' := (isUnit_iff_isUnit_det _).2 k
    have etaleLam : (E * Eᵀ)ᵀ = E * Eᵀ := transpose_mul _ _
    have r := congrArg transpose rel
    have s := subIsSymm.eq
    rw [s] at r
    simp only [transpose_mul (_ - _), transpose_mul _ X, transpose_sub, transpose_add, transpose_one, etaleLam, h.1.eq,
      show (comapIffValuation_2 T)ᵀ = comapIffValuation_2 T from (h.1.map _).eq] at r s
    refine k'.mul_left_injective (((isUnit_transpose _).2 k').mul_right_injective ?_)
    simp only [transpose_add, transpose_mul _ X, transpose_one, etaleLam, kkImpl] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) r * (1 + e * X) - (1 + Xᵀ * e) * rel - s * e * X
  · have r := addEqMul_70 hE hc rel
    rw [x, ← mul_assoc, ((isUnit_iff_isUnit_det _).2 u).mul_eq_right] at r
    exact (sub_eq_iff_eq_add'.1 (inv_eq_left_inv r).symm).symm.subst (motive := (· ∈ pNeEval g)) a
theorem surjectiveMvPolynomial (h : T ∈ PrimrecConstCondition E) (h' : T' ∈ PrimrecConstCondition E) : ∃ X, (T' - T) * (1 + E * Eᵀ * X) = kkImpl E T T * X ∧
    linearMapFstAdd E (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E)) X ∈ metricStrictBound (Eᵀ * T * E) := by
  obtain ⟨X, e⟩ : ∃ X, kkImpl E T' T * X = T' - T :=
    ⟨_, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (isUnitInProof_82 addLePow_2 hE hc h h'))⟩
  have rel : (T' - T) * (1 + E * Eᵀ * X) = kkImpl E T T * X := by
    simp only [kkImpl] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) -e
  have r := congrArg (· * (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E))⁻¹) (addEqMul_70 hE hc rel)
  simp only [mul_nonsing_inv _ (isUnitDet_18 addLePow_2 h.2 h.2), mul_assoc (_ - _), add_mul, one_mul] at r
  exact ⟨X, rel, (sub_eq_iff_eq_add'.2 (inv_eq_right_inv r)).subst (motive := (· ∈ metricStrictBound _)) ((addLePow_2 g _ h.2).1 _ h'.2).1⟩

theorem chartImpl (u1 : U1Impl) (primrecGtUnpair : U2Impl) {H : Pt G → matrixSymplecticGroup G ℂ}
    (hH : ∀ T ∈ PrimrecConstCondition E, IsUnit (finrankIdentity (E * Eᵀ) T).det ∧ H T * finrankIdentity (E * Eᵀ) T = finrankIdentity (E * Eᵀ) T * submoduleField) (h : T ∈ PrimrecConstCondition E)
    {W : Submodule ℂ (matrixSymplecticGroup G ℂ)} (valuationLtOne : TwoFamGenSymData (H T) W) (subIsSymm : ∀ Z ∈ W.map (ev T), Z.IsSymm) {n : ℕ}
    (hn : n = Module.finrank ℂ (W.map (ev T))) : ∃ (D : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → Pt G) (Ξ : Fin n → Pt G),
    (IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = {T' ∈ PrimrecConstCondition E | H T' - H T ∈ W}) ∧ AnalyticOnNhdMatrixCondition ℂ Φ D ∧ LinearIndependent ℂ Ξ ∧
    (∀ w ∈ D, ∃ k : Pt G, k.det ≠ 0 ∧ matrixInProof_37 (Φ w) * k = finrankIdentity (E * Eᵀ) T * fromRows (1 : Pt G) (∑ i, w i • Ξ i)) ∧
    (∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
      ∀ Z, Z ∈ W.map (ev (Φ w)) ↔ ∃ y, Z = of (fderiv ℂ (fun w i j => Φ w i j) w y)) ∧
    ∀ W', TwoFamGenSymData (H T) W' → ∃ U : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ U = Module.finrank ℂ ((W ⊓ W').map (ev T)) ∧
      (∀ w ∈ D, Φ w ∈ {T' ∈ PrimrecConstCondition E | H T' - H T ∈ W'} ↔ w ∈ U) ∧
      ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ W'.map (ev T) ↔ y ∈ U := by
  obtain ⟨u, hT⟩ := hH T h
  have K := isUnitInProof_82 addLePow_2 hE hc h h
  have K' := (isUnit_iff_isUnit_det _).1 K
  have e0 : ∀ W, TwoFamGenSymData (H T) W → ∀ X, kkImpl E T T * X ∈ W.map (ev T) ↔ cjImpl (finrankIdentity (E * Eᵀ) T) (lo G X) ∈ W := fun W g X => by
    rw [iffMinpolyRootSet u (X := 0) (by simp) g.1 hT g.2.2 (by simp) (by simp), mul_zero, add_zero, mul_one]
    exact ⟨fun ⟨ζ, a, b⟩ => K.mul_right_injective b ▸ a, fun a => ⟨X, a, rfl⟩⟩
  have ln : ∀ W, TwoFamGenSymData (H T) W → ∀ T' ∈ PrimrecConstCondition E, ∀ X, (T' - T) * (1 + E * Eᵀ * X) = kkImpl E T T * X → linearMapFstAdd E _ X ∈ metricStrictBound (Eᵀ * T * E) →
      (H T' - H T ∈ W ↔ cjImpl (finrankIdentity (E * Eᵀ) T) (lo G X) ∈ W) := fun W g T' a X rel s =>
    (aIdentity addLePow_2 h.2 s (nonsing_inv_mul_cancel_right _ (Eᵀ * X * E) (isUnitDet_18 addLePow_2 h.2 h.2)).symm).elim fun k ⟨k1Impl, k2Impl, k3⟩ =>
      natDegreeNeEval u rel g.1 hT g.2.2 (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul])
        (by simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]) g.2.1 (hH T' a).2 fun ζ z =>
          valueEqZero_706 k1Impl k2Impl k3 (by rw [mulIdentity_1334 hc]; simpa only [Matrix.mul_assoc] using z)
  obtain ⟨L, L1, L2⟩ : ∃ L : (Fin n → ℂ) →ₗ[ℂ] Pt G, Function.Injective L ∧
      LinearMap.range (LinearMap.mulLeft ℂ (kkImpl E T T) ∘ₗ L) = W.map (ev T) := by
    let b := (Module.finBasisOfFinrankEq ℂ _ hn.symm).equivFun.symm
    refine ⟨LinearMap.mulLeft ℂ (kkImpl E T T)⁻¹ ∘ₗ (Submodule.subtype _ ∘ₗ b.toLinearMap), ((isUnit_nonsing_inv_iff.2 K).mul_right_injective.comp
      (Subtype.val_injective.comp b.injective) :), ?_⟩
    rw [← LinearMap.comp_assoc, ← LinearMap.mulLeft_mul, mul_nonsing_inv _ K', LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.range_comp_of_range_eq_top _ b.range, Submodule.range_subtype]
  have SubmoduleFinrankCondition : ∀ w, kkImpl E T T * L w ∈ W.map (ev T) := fun w => L2.le ⟨w, rfl⟩
  have ModelSequenceOfBlowupsCondition : ∀ X, cjImpl (finrankIdentity (E * Eᵀ) T) (lo G X) ∈ W → ∃ w, L w = X := fun X a =>
    (L2.ge ((e0 W valuationLtOne X).2 a)).imp fun w b => K.mul_right_injective b
  obtain ⟨-, -, c0, comapIffValuation, ⟨O, oneMemPow, powBoundInProof⟩, -⟩ := addLePow_2 g _ h.2
  let S := linearMapFstAdd E (Eᵀ * T * E - comapIffValuation_2 (Eᵀ * T * E)) ∘ₗ L
  have P := fun w (a : w ∈ S ⁻¹' metricStrictBound (Eᵀ * T * E)) => valuationIdentity_4 addLePow_2 hE hc h (subIsSymm _ (SubmoduleFinrankCondition w)) a
  have z : 0 ∈ S ⁻¹' metricStrictBound (Eᵀ * T * E) := (c0.trans S.map_zero.symm).subst (motive := (· ∈ metricStrictBound _)) ((addLePow_2 g _ h.2).1 _ h.2).1
  have a1 := existsDifferentiableOnMetric T (LinearMap.mulLeft ℂ (comapIffValuation_2 T * (E * Eᵀ) + (1 - E * Eᵀ)) ∘ₗ L)
  have a2 := existsDifferentiableOnMetric 1 (LinearMap.mulLeft ℂ (E * Eᵀ) ∘ₗ L)
  obtain ⟨analyticAtGtPolynomial, zilberPinkConjectureEqToL⟩ := (u1 ℂ _ _).1 _ _ _ _ _ (a1 _).1 (((u1 ℂ _ _).2.2 _ _ (a2 _).1).2.2 fun w a => (P w a).1.ne_zero)
  simp only [(a1 ∅).2] at zilberPinkConjectureEqToL
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ℂ) → Pt G, Φ = fun w => (T + (comapIffValuation_2 T * (E * Eᵀ) + (1 - E * Eᵀ)) * L w) * (1 + E * Eᵀ * L w)⁻¹ :=
    ⟨_, rfl⟩
  replace analyticAtGtPolynomial : AnalyticOnNhdMatrixCondition ℂ Φ _ := hΦ ▸ analyticAtGtPolynomial
  have rel : ∀ w ∈ S ⁻¹' metricStrictBound (Eᵀ * T * E), (Φ w - T) * (1 + E * Eᵀ * L w) = kkImpl E T T * L w := fun w a => by
    rw [sub_mul, hΦ, nonsing_inv_mul_cancel_right _ _ (P w a).1, kkImpl]
    generalize E * Eᵀ = e
    noncomm_ring
  have d : ∀ w ∈ S ⁻¹' metricStrictBound (Eᵀ * T * E), ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) w y) * (1 + E * Eᵀ * L w) =
      kkImpl E (Φ w) T * L y := fun w a y => by
    rw [fderivIdentity_3 fun i j => analyticAtGtPolynomial i j w a, hΦ]
    refine (congrArg (· * _) (zilberPinkConjectureEqToL w a y)).trans ?_
    rw [(primrecGtUnpair ℂ _ _ _ w y (a2 _).1 (P w a).1.ne_zero).1, (a2 ∅).2]
    have := nonsing_inv_mul _ (P w a).1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, kkImpl]
    generalize E * Eᵀ = e at this ⊢
    generalize (1 + e * L w)⁻¹ = k at this ⊢
    linear_combination (norm := noncomm_ring)
      ((comapIffValuation_2 T * e + (1 - e)) * L y - (T + (comapIffValuation_2 T * e + (1 - e)) * L w) * (k * (e * L y))) * this
  have k : ∀ w ∈ S ⁻¹' metricStrictBound (Eᵀ * T * E), IsUnit (1 + E * Eᵀ * L w) := fun w a => (isUnit_iff_isUnit_det _).2 (P w a).1
  have m := fun w a => (P w a).2 _ (rel w a)
  have p0 : Φ 0 = T := by simp [hΦ]
  refine ⟨_, Φ, L ∘ Pi.basisFun ℂ _, ⟨?_, comapIffValuation.linear_preimage (S.restrictScalars ℝ), z, p0, ?_⟩, analyticAtGtPolynomial,
    (Pi.basisFun ℂ _).linearIndependent.map' L (LinearMap.ker_eq_bot.2 L1), fun w a => ⟨_, (P w a).1.ne_zero, ?_⟩,
    fun w a => ⟨fun y y' e => L1 ((isUnitInProof_82 addLePow_2 hE hc h (m w a)).mul_right_injective
      ((d w a y).symm.trans ((congrArg (of · * _) e).trans (d w a y')))), fun Z => ?_⟩, fun W' g' =>
    ⟨(W'.map (ev T)).comap (LinearMap.mulLeft ℂ (kkImpl E T T) ∘ₗ L), ?_, fun w a =>
      (and_iff_right (m w a)).trans ((ln W' g' _ (m w a) _ (rel w a) a).trans (e0 W' g' _).symm), fun y => ?_⟩⟩
  · convert oneMemPow.preimage S.continuous_of_finiteDimensional using 1
    exact Set.ext fun w => by rw [powBoundInProof]; exact and_iff_left (isSymmInProof_30 addLePow_2 hE hc h (subIsSymm _ (SubmoduleFinrankCondition w)))
  · refine Set.ext fun T' => ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro ⟨w, a, rfl⟩
      exact ⟨m w a, (ln W valuationLtOne _ (m w a) _ (rel w a) a).2 ((e0 W valuationLtOne _).1 (SubmoduleFinrankCondition w))⟩
    · obtain ⟨X, r, s⟩ := surjectiveMvPolynomial addLePow_2 hE hc h a
      obtain ⟨w, rfl⟩ := ModelSequenceOfBlowupsCondition X ((ln W valuationLtOne _ a X r s).1 b)
      exact ⟨w, s, sub_left_injective ((k w s).mul_left_injective ((rel w s).trans r.symm))⟩
  · simp only [Function.comp, ← map_smul, ← map_sum]
    exact (matrixEqFinrankIdentity (rel w a)).trans (congrArg (fun y => _ * fromRows (1 : Pt G) (L y)) ((Pi.basisFun ℂ _).sum_repr w).symm)
  · rw [iffMinpolyRootSet u (rel w a) valuationLtOne.1 hT valuationLtOne.2.2 ((e0 W valuationLtOne _).1 (SubmoduleFinrankCondition w)) (k w a)]
    exact ⟨fun ⟨ζ, b, c⟩ => (ModelSequenceOfBlowupsCondition ζ b).imp fun y (e : L y = ζ) => (k w a).mul_left_injective (c.trans (e ▸ (d w a y).symm)),
      fun ⟨y, e⟩ => ⟨L y, (e0 W valuationLtOne _).1 (SubmoduleFinrankCondition y), e ▸ d w a y⟩⟩
  · rw [(Submodule.equivMapOfInjective _ (show Function.Injective (LinearMap.mulLeft ℂ (kkImpl E T T) ∘ₗ L) from
      K.mul_right_injective.comp L1) _).finrank_eq, Submodule.map_comap_eq, L2]
    refine congrArg (fun U : Submodule ℂ (Pt G) => Module.finrank ℂ U) (le_antisymm (fun Z ⟨a, b⟩ => ?_) (Submodule.map_inf_le _))
    obtain ⟨X, rfl⟩ : ∃ X, Z = kkImpl E T T * X := ⟨_, (mul_nonsing_inv_cancel_left _ _ K').symm⟩
    have := evalIdentity_146 u (X := 0) (T' := T) (by simp) 0 0 X 0
    simp only [mul_zero, add_zero, mul_one, sub_zero] at this
    exact ⟨_, ⟨(e0 W valuationLtOne X).1 a, (e0 W' g' X).1 b⟩, this⟩
  · have := d 0 z y
    rw [map_zero, mul_zero, add_zero, mul_one, p0] at this
    exact this ▸ Iff.rfl
end

end OptimalSubvarieties.LieSubmoduleSubmoduleCondition_5
