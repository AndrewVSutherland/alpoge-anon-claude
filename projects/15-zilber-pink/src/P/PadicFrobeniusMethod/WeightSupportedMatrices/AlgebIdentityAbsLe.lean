import P.PadicFrobeniusMethod.WeightSupportedMatrices.PowerSeriesMvPowerSeries
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesExpand
import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeJacobsonBotPad
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PowerSeries

namespace idealInProof_3
variable {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A : Type} [CommRing A] {Z : MatrixMvPolynomialCondition n A}
theorem existsElimAlgebraicIndependent (G : TwoFamGenSymData H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.matrixMapNegEq, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.starIdentity • (ad H.L A Z * ad H.L A Z)
theorem isUnitIffIsUnitDetIsUnitDetOfLeft (G : TwoFamGenSymData H μ A) (t : ad H.L A Z ^ 3 = 0) (z : submoduleInProof_32 H Λ Z) : DerivationSubmoduleDiagonalCondition H Λ (ex H Z) := by
  have s : submoduleAddSubmonoid H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (existsElimAlgebraicIndependent G t)), fun x => ?_⟩,
    ((diagonalInProof_2 (H := H) (S := Λ) Λ.zero_mem _).add s).add (submoduleAddSubmonoid.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.mulIdentity_3, zero_mulVec, L.valueEqZero] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.addIdentity_2, L.matrixMapSmulEq, L.mulIdentity_3]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := gIdentity_2 G.powEqDet.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.starIdentity • (a * (b * a) - b * (a * a))
end idealInProof_3

theorem idealInProof_3.existsIsJacobsonRingIffIdeal {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] (G : TwoFamGenSymData H μ A) (τ : A →+* B) (Z : MatrixMvPolynomialCondition n A) :
    (ex H Z).map τ = ex H (τ ∘ Z) := by
  have i : τ (Ring.inverse 2) = Ring.inverse 2 := left_inv_eq_right_inv (a := 2)
    (by rw [← map_ofNat τ 2, ← map_mul, G.starIdentity, map_one]) ((mul_comm _ _).trans (G.map τ).starIdentity)
  rw [ex, ex, algebraMapIdentity_2, ← i]
  ext
  simp [sq, mul_apply, one_apply, apply_ite τ]

theorem idealInProof_3.totalDegreeEqElim {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B) (p : ℕ) :
    ∃ d : KillKillData B, (d : B → B) = δ ∧ d p = 0 := ⟨δ.restrictScalars ℤ, rfl, δ.map_natCast p⟩

theorem idealInProof_3.idealIdentity_44 (s : submoduleInProof_7) {p m : ℕ} {A R : Type} [CommRing A] [IsAddTorsionFree A] [CommRing R] (hp : p.Prime) (p3Impl : 3 < p) (pd : IsRegularIsAdicCompleteCondition p A)
    (g : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TwoFamGenSymData s.H s.μ A) (a : HasDerivAtCondition s.s.N m R) (x : R →+* A)
    (Z : MatrixMvPolynomialCondition s.s.N A) (ok : a.SubringLamCondition p s.H s.μ ⊤) (t : ad s.H.L _ Z ^ 3 = 0) : ∃ ψ : R →+* A⟦X⟧, constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = C (x c)) ∧ SubMatrixRelEqCases s a.t a.A ψ ((p : A) • Z) ∧ ∀ ev : A⟦X⟧ →ₐ[A] A,
      ∃ Y, PrimrecPrimrecRelCondition s.H a (Ideal.span {(p : A)}) x (ev.toRingHom.comp ψ) Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y * ex s.H ((ev X * p) • Z)) := by
  have pd' : IsRegularIsAdicCompleteCondition p (PowerSeries A) := MvPowerSeriesSliceCondition.mvPolynomialIdentity_6 pd
  have P := FrobeniusLifts.spanInProof_2 hp (by omega) pd
  have P' := FrobeniusLifts.spanInProof_2 hp (by omega) pd'
  have G := g _ _ pd.2 (Ideal.mem_span_singleton_self _)
  have G' := g _ _ pd'.2 (Ideal.mem_span_singleton_self _)
  have := pd'.2
  have o := FrobeniusLifts.valuationBound_17 ok
  obtain ⟨ε, hε⟩ := ok.flipCondition
  have t' : ∀ u : PowerSeries A, ad s.H.L _ (u • (C ∘ Z)) ^ 3 = 0 := fun u => by
    rw [L.matrixMapSmulEq, smul_pow, algebraMapIdentity_2, ← RingHom.mapMatrix_apply, ← map_pow, t, map_zero, smul_zero]
  have powBoundInProof_2 := idealInProof_3.existsElimAlgebraicIndependent G' (t' ((p : A⟦X⟧) * X))
  rw [← neg_smul] at powBoundInProof_2
  obtain ⟨Z', ⟨z1Impl, z2Impl⟩, -⟩ := G'.existsIdealQuotient P'.2.1 (IsAdicComplete.le_jacobson_bot _ P'.2.2.2.2.1) (idealInProof_3.isUnitIffIsUnitDetIsUnitDetOfLeft (Λ := ⊤) G' (t' (-((p : A⟦X⟧) * X))) fun _ _ => trivial)
    (FrobeniusLifts.low fun i j => by
      rw [ex, add_assoc, add_sub_cancel_left, L.matrixMapSmulEq, smul_pow, ← mul_neg, sq]
      exact dvd_add ((dvd_mul_right _ _).mul_right _) ((((dvd_mul_right _ _).mul_right _).mul_right _).mul_left _))
  obtain ⟨ψ, ⟨minpolyIdentity, Y, y1Impl, y2⟩, -⟩ := o.existsIdealSpan_2 hp P' G' ε hε (C.comp x) Z' z1Impl
  have hRLeY : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y * ex s.H (((p : A⟦X⟧) * X) • (C ∘ Z))) := aIdentityAddMem z2Impl (by
    rw [det_mul]
    exact ((isUnit_det_of_right_inverse powBoundInProof_2).mul (isUnit_det_of_left_inverse (G'.unfoldExpNegEq (Λ := ⊤)
      (submoduleInProof_32.smul (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : ChevalleyGroups.LtImpl _)}) z1Impl _)))).isRegular) (by
      rwa [mul_assoc, ← mul_assoc (ex _ _), mul_eq_one_comm.1 powBoundInProof_2, one_mul])
  have toAffinePoint : ∀ f : PowerSeries A →+* A, (∀ u, f (C u) = u) → PrimrecPrimrecRelCondition s.H a (Ideal.span {(p : A)}) x (f.comp ψ) (Y.map f) ∧
      AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y.map f * ex s.H ((f X * p) • Z)) := fun f h => by
    have b := FrobeniusLifts.elimMono_2 f (FrobeniusLifts.atomBound f) y1Impl
    have d := kerRange hRLeY f
    rw [show f.comp (C.comp x) = x from RingHom.ext fun r => h _] at b
    rw [Matrix.map_mul, idealInProof_3.existsIsJacobsonRingIffIdeal G', show f ∘ _ = (f X * p) • Z from funext fun i => by simp [h, mul_comm]] at d
    exact ⟨b, d⟩
  have m0 : distLeAdd (Ideal.span {(p : A)}) x x := fun _ => by rw [sub_self]; exact zero_mem _
  obtain ⟨Y₀, t0, u0⟩ := o.existsValuationBoundX hp P m0
  obtain rfl : Y₀ = 1 := (o.subalgebraIdeal hp P m0 t0).1.1.1.mul_left_cancel ((u0 _ (o.xInProof_3 hp P m0 t0 m0 t0)).trans (mul_one _).symm)
  obtain ⟨b1Impl, b2Impl⟩ := toAffinePoint constantCoeff constantCoeff_C
  rw [constantCoeff_X, zero_mul, zero_smul] at b2Impl
  have e0 : constantCoeff.comp ψ = x := (o.existsIdealSpan_2 hp P G ε hε x 0 fun _ h => (h rfl).elim).unique ⟨b1Impl.1, _, b1Impl, by rwa [smul_zero]⟩
    ⟨m0, 1, t0, by rw [smul_zero, one_mul, show ex s.H 0 = 1 by simp [ex, L.valueEqZero]]; exact blockTriangularIff.2 (diagonalInProof_2 (zero_mem _) _)⟩
  rw [e0] at b1Impl
  obtain ⟨d, hd, d0⟩ := idealInProof_3.totalDegreeEqElim (derivative (R := A)) p
  refine ⟨ψ, e0, fun c h => derivative.ext (by
      rw [derivative_C, ← hd, o.differentialEqAevalAeval (x := ψ) (Ideal.mem_span_singleton_self _) d c]; simp [h])
    (DFunLike.congr_fun e0 c), ⟨Y, u0 _ b1Impl, ?_, ?_⟩, fun ev => ⟨_, toAffinePoint ev ev.commutes⟩⟩
  · convert hRLeY using 3
    funext i
    simp [mul_left_comm, mul_assoc]
  · have := o.keyMinpolyIdentity hp P' minpolyIdentity y1Impl (d := d) d0 (FrobeniusLifts.idealMembership_6 d)
    rw [MvPowerSeriesLiftCondition, hd, Finset.sum_eq_zero fun j _ => by rw [RingHom.comp_apply, derivative_C, zero_smul], L.valueEqZero, mul_zero,
      add_zero] at this
    exact this

theorem algebIdentityAbsLe (elimBound : SubringCountableCondition) : PowerSeriesConstantCoeffCondition_3 := fun s => by
  obtain ⟨c, c0, g⟩ := algebIdentity s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨p3Impl, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact idealInProof_3.idealIdentity_44 e.tosubmoduleInProof_7 e.v.hp.1 p3Impl (elimBound.2 p e).2.2.1 g
end PureShimura.PowerSeriesExpansions
