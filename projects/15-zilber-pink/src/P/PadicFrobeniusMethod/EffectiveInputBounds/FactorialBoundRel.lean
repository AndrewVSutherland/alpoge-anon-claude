import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Subgroup
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.NatAbsLeMul
import P.PadicFrobeniusMethod.EffectiveInputBounds.RelativeInequalityAtSubring
import P.PureShimuraBounds.ZariskiClosureBounds.EvalMapAlgebraMap
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.MvPolynomialTopCondition2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix Dt K Polynomial IsLocalRing
open L (MvPolynomialIsHomogeneousCondition)
open Lie (IsUnitCondition)
open SubgroupZModCondition (isAlgebraicIff SingleSubmoduleSpanCoprimeData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open E (canonicalHeights_3)
variable {p n l : ℕ} [Fact p.Prime]
theorem matrixSubring_39 {a : ℂ} (h : IsAlgebraic ℚ a) : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 a) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V :=
  PureShimuraBounds.EffectiveWitnesses.natDegreeNeEval_2 9 (existsPrimeLoc h) fun R => PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries.evalMapAlgebraMap R a
variable {H : SingleSubmoduleSpanCoprimeData n l}
variable {D : Dt}
theorem factorialBoundRel_2 (rel : ChevalleyGroups.MvPolynomialTopCondition_23) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) (matrixEqSubmodule : ChevalleyGroups.MvPolynomialTopCondition_68) (derivationCondition_2 : E.DerivationCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : MvPolynomialTopCondition_124 := fun D C g s => by
  have notBallCountable := (derivationEqTop D _ s g.factorialBound).1
  obtain ⟨σ, u₀, al, e₀, caImpl⟩ := g.derivationEqTop
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, matrixEqSubmodule⟩ := matrixEqSubmodule _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, hIsAlgebraicIdentity⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : FlipCondition D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  have bQ := PureShimuraBounds.EffectiveWitnesses.relativeInequalityAtSubring i₀
  choose c hRelativeInequalityAtIdentity hc using fun x : Fin D.n × Fin D.n => (matrixSubring_39 (al x.1 x.2)).ex
  choose c' hRelativeInequalityAtIdentity hc' using fun x : Fin D.n × Fin D.n => (matrixSubring_39 (hIsAlgebraicIdentity x.1 x.2)).ex
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := withZeroMultiplicative e.toLoc
  have algebraMapIdentity_5 : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.tosubgroupInProof_12.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P colIdentityMemValuationSubring BinaryPolynomialImpl using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ algebraMapIdentity_5 i j)
  obtain ⟨P, colIdentityMemValuationSubring⟩ : ∃ P, ι.mapMatrix P = e.tosubgroupInProof_12.P₀ := ⟨P, Matrix.ext colIdentityMemValuationSubring⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext IsNoetherianRingIsAlgebraicCondition⟩
  rw [← colIdentityMemValuationSubring] at e₀ caImpl i₀ BinaryPolynomialImpl
  have ijImpl : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := ijImpl (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.tosubgroupInProof_12.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => ijImpl (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), algebraMapIdentity_2, algebraMapIdentity_2, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have matrixInProof_178 : ∀ β, ι.mapMatrix (φ β) = idealEqFinrank β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → ChevalleyGroups.SubringLamCondition c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.valuationLePow_2 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (mvPolynomialIsHomogeneous.coprime_iff_not_dvd.2 (mt mvPolynomialIsHomogeneous.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have amInProof : ∀ c, c < p → ChevalleyGroups.SubringLamCondition c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (amInProof c₁ (by omega))
  obtain ⟨-, addBound, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, k1Impl, k2Impl⟩ := ((aut _ (amInProof c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (mulEqOne_3 h)).map φ)).mul (.of_mul_eq_one _ i₁), isUnitOfMulEqOne_2 i₁ e₁ (mapMatrixInProof _ h.2.1.1)⟩).exists
  obtain ⟨k', k3, k4⟩ := (r2 k (r1 ▸ k1Impl)).2.2
  obtain ⟨u, u1, t, t1, k₀, k5, rfl⟩ := (matrixEqSubmodule ⊤ _ _ (ok c₃ (by omega)) k' k3).2
  obtain ⟨k₁, k6, frameInProof_6⟩ := (addBound k₀ k5).2.2
  obtain ⟨b, b1Impl, b2Impl⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← b2Impl, mul_smul, k2Impl, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← frameInProof_6, ← mul_assoc (u * t),
      ← mul_assoc k, k4, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem b1Impl (intCast_mem _ _)) (addBound k₁ k6).2.1
  obtain ⟨v, v1, v2⟩ := mulIdentity_110 i₁ e₁ (subalgebraBound_3 σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := gEqDiagonal t1
  obtain ⟨β, hAevalEqDFunLike, w, dg, hCardEqPolynomialIdentity⟩ := mulEqDiagonal_13 e σ i₀ e₀ caImpl ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero
  have mvPowerSeriesConstantCoeff_5 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := diagonalMemToSubring fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.tosubgroupInProof_12.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (hCardEqPolynomialIdentity i) ((e.valuationLePow_2 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have subIff : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := BinaryPolynomialImpl
  have MatrixIntermediateFieldCondition_4 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := valuationSubringInProof_4
  have m₃ := mul_mem (mul_mem (mul_mem subIff m₁) m₂) MatrixIntermediateFieldCondition_4
  rw [map_mul, map_mul, map_mul, map_mul, vanishingIdealIff (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [matrixInProof_178, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (mvPowerSeriesConstantCoeff_5 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, x2Impl, x1⟩ := canonicalHeightsLeOne derivationCondition_2 notBallCountable h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.valuationLePow_2 _).1 (m₃ i j))
  obtain ⟨⟨j, y1Impl⟩, y2⟩ := mul_mem x2Impl hAevalEqDFunLike
  obtain ⟨d', z1Impl, z2Impl⟩ := existsCoprime_2 (p := p) (mulApplyOfRealAdd h y1Impl) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, z1Impl, z2Impl, addIff y1Impl, eqvInProof_5 three_pos (by rw [← matrixIdentity_45 y1Impl, matrixIdentity_22]; exact (existsSingleMembership h3 y2).2.1),
    by rw [mul_assoc, mulEqOne_3 y1Impl, mul_one]⟩
end PureShimura.PadicFrobenius.B
