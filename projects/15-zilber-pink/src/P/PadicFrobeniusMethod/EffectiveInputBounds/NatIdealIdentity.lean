import P.PadicFrobeniusMethod.WeightSupportedMatrices.AdjFiniteTypeAlgebraMap
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.SelGrp
import P.PadicFrobeniusMethod.EffectiveInputBounds.SubalgebraCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.MvPolynomialTop
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.TopConditionCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.TrdegOverCondition
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.submoduleInProof_18 PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K Filter
open PureShimura.PadicFrobenius.A hiding eNNRealLeMul
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {n p d : ℕ} {α : FlipCondition D.n ℚ}
section
variable [Fact p.Prime] {e : padicAlgCl D C p} {P : Pt e} {b : FlipCondition e.s.N e.K} {γ : FlipCondition D.n (expAevalIdentity p)}
end
variable (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (auImpl : ChevalleyGroups.MvPolynomialTopCondition_3) (elimBound : SubringCountableCondition) (red : PadicFrobenius.MvPolynomialTopCondition_5)
include ty nat idealIdentity fb auImpl elimBound red in
theorem natIdealIdentity_4 (yMemMatrix : PrimeSubgroupZModCondition_4) (withLpEqStar : MvPolynomialTopCondition_21) (rat : MvPolynomialTopCondition_20) (pos : MvPolynomialTopCondition_66) : MvPolynomialTopCondition_122 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvPolynomialTop_2 ty nat idealIdentity fb auImpl elimBound red D C g s
  obtain ⟨c, cp, h2⟩ := withLpEqStar D C g s
  obtain ⟨c3Impl, -, h3⟩ := rat D C g s
  obtain ⟨ofNatCond, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + c3Impl + ofNatCond, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (emptyMembershipSubtype E bs).1).1 _ _ _ _ (emptyMembershipSubtype E bs).2
  rw [inv_one, Matrix.one_mul, matrixMvPolynomial_5] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := yMemMatrix D p mvPolynomialIsHomogeneous P.y f.1 t hd
  have gi := matrixIdentity_103 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (matrixMemSubgroupZMod hk)).2
  replace hk := coprimeOneLeftSucc hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := cardEqAlgebraMap (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := cardEqAlgebraMap (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : algebraicIndependentEqZero θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (zeroLocusGt t)) = _ from
      (L.matrixIdentity_12 _).symm, L.mulVecDotProductEq, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (zeroLocusGt t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.algebraMapIdentity_2 _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.bijectiveKer (L.detNeZero D.mem) e.hH.1.isKillingDistinct f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have s3Impl : S * P.E * idealEqFinrank θ = idealEqFinrank θ * (S * P.E) := commuteGtMul (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (idealEqFinrank θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * idealEqFinrank θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show idealEqFinrank θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : idealEqFinrank θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s3Impl, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : PadicFrobenius.Eq (⟨P.y, P.a, P.E * idealEqFinrank θ * S * P.E⟩ : Pt e) (P.existsDetNatAbs (matrixInProof_10 p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * idealEqFinrank θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← s3Impl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := mulMemExistsSingle_2 u
    polynomialIdentityIffValuation (polynomialIdentityEqIdeal (Q := ⟨P.y, P.a, P.E * idealEqFinrank θ * S * P.E⟩) (coprimeMatrix w) (coprimeMatrix w :) k (intermediateFieldFrame.reflImpl (subringMatrix_2 o))) q)
  have z := E.uniformPoints_7 st.2.2 (relativeInequalityAtIff (relativeInequalityAt_25 u _) q) (submoduleInProof_18.relativeInequalityAtFinrank u j') (.reflImpl E.v (E.K ⊤) (subalgebraSubring u.1) _)
  rw [map_one, mul_one] at z
  have cm : matrixInProof_23 e j * matrixInProof_23 e j' = matrixInProof_23 e j' * matrixInProof_23 e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (commuteGtMul (subringMonomial p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (subgroupZModMembership pp.1.1)).1.2 (isAdicCompleteIdeal_2 p (zeroLocusGt t))
      rwa [fx, show ad D.L (expAevalIdentity p) (isAdicCompleteIdeal_2 p (zeroLocusGt t)) = _ from (B.algebraMapIdentity_2 (subringMonomial p) _).symm] at this))]
  rw [key, key, (hu.map (matrixInProof_23 e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.subgroupEquiv_2 e.W.subtype pp.1.2.1).1.1.1.map (matrixInProof_23 e))).eq_iff.symm
end PureShimura.PowerSeriesExpansions.TrdegOverCondition
