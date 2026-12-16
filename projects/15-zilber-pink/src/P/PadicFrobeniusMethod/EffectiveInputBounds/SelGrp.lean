import P.PadicFrobeniusMethod.WeightSupportedMatrices.ModularFormCard
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialTopCondition3
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.XM
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Dt K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank submoduleAddSubmonoid MvPolynomialIsHomogeneousCondition_4 EtaleCoordinates)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q T : Pt e} {y y' : MatrixMvPolynomialCondition D.n ℝ} {α : FlipCondition D.n ℚ}
  {a a' η : FlipCondition D.n (expAevalIdentity p)} {c c' : EtaleCoordinates e.w C e.s 3} {h h' : FlipCondition e.s.N ℂ}
variable (h3 : 3 < p)
include h3
omit h3
theorem selGrp_12 (grp : MvPolynomialTopCondition_7) (subringEqMul_4 : MvPolynomialTopCondition_83) (elimBound : SubringCountableCondition) (valuationEqMinpoly : CoprimeSubalgebraConditionCondition) (subfieldNat : MvPolynomialTopCondition_12) (fb : MvPolynomialTopCondition_2) (matrixEqSubmodule : ChevalleyGroups.MvPolynomialTopCondition_68) : MvPolynomialTopCondition_5 := fun D C g selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, subringEqMul_4⟩ := subringEqMul_4 D C g selImpl
  obtain ⟨c3Impl, -, subfieldNat⟩ := subfieldNat D C g selImpl
  obtain ⟨ofNatCond, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨ofNatCond_2, -, matrixEqSubmodule⟩ := matrixEqSubmodule _ _ g.H g.hH.1
  refine ⟨c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨submonoidInProof, G2, MvPolynomialIdealCondition, -⟩ := grp p e he (by omega)
  replace subringEqMul_4 := subringEqMul_4 p e he (by omega)
  replace subfieldNat := subfieldNat p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := subringCover MvPolynomialIdealCondition
  refine ⟨fun P o => ?_, fun P Q => ⟨mulIdentityAdjoinIff, fun r => ⟨powBoundCoprimeMatrix h3 r, fun T t => t.elim (powBoundInProof_82 h3 r) fun t => ?_,
    fun η => coprimeMatrix_3 h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => existsRelativeInequalityAt_2 h3 u (subIff_9.1 t),
      fun Q => coprimeMatrix_2 h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := evalEqFderiv (u.integrableGt o.1)
    obtain ⟨F, v⟩ := existsCoprimeOneLeftAdjoinIff (P := (⟨y, a, (1 : FlipCondition e.s.N ℂ) * E⟩ : Pt e)) u
    have t := relativeInequalityAt m v k w
    refine ⟨polynomialIdentityEqIdeal u u k (intermediateFieldFrame.reflImpl (u.integrableGt o.1)), ⟨F, c, x, t⟩, ?_, fun η => oneIdentity_163 h3 n o⟩
    obtain ⟨x', casesZero⟩ := existsValuationBoundElimBound elimBound valuationEqMinpoly e.toLoc c.t ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ c.etaleLam x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := existsRelativeInequalityAt_2 h3 t casesZero ((1 : FlipCondition e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := subfieldNat 3 c m
    obtain ⟨-, finrankEqSubmodule, -, natDegreeEqQ, -⟩ := elimBound.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul _) _ _ _ (ok φ l).1 _ e.toRingHomSubtype x' finrankEqSubmodule natDegreeEqQ
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((derivationSubmodule p e.H e.μ e.W * g).map e.W.subtype)⁻¹, polynomialIdentityEqIdeal (coprimeMatrix s :) (coprimeMatrix s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, derivationSubmodule, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, mulLeftMulIdentity (mulIdentityAdjoinIff t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := mulMemExistsSingle_2 u
    exact existsRelativeInequalityAt_3 h3 n u.1 (mulAssocFinrankIdentity w η) (mulMemSubgroupZMod k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := existsXH h3 u r v
    exact ⟨x'', h'', s, subIff_9.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨y', a', E', w', k', o'⟩ := mulMemExistsSingle_2 v
  obtain ⟨d, cd, α, hk, (rfl : y' = algebraicIndependentEqZero α y), (rfl : a' = matrixInProof_10 p α * (a * η)), f⟩ := mulLeftMulIdentity (mulIdentityAdjoinIff (mulAssocFinrankIdentity w η)) w'
  obtain ⟨j, -, fl, t⟩ := yMembershipSubringMatrix h3 u.1 v.1 cd hk o o'
  have condInrFilterGt : ∀ k ∈ existsSingle D p 3, k ∈ e.subfieldOneMem := fun k u => ⟨1, 1, k, u, botLtIdentity, by rw [matrixIdentity_22, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [singleIdentity_4, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (submonoidInProof e.subfieldOneMem (.inl (.inr rfl))).2
  have s := (I _ (condInrFilterGt a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, withLpEqStar⟩ := (I _ (condInrFilterGt _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, mulEqOne_4 h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := withLpEqStar c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := subringEqMul_4 _ _ (mulApplyOfRealAdd (addIff hk₀) hk) (by rwa [matrixIdentity_17, f₀, ← mul_assoc, matrixEqOne_8 hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.matrixInProof_50.withLpEqStar 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (matrixEqSubmodule ⊤ ℂ e.w.V (subalgebraToSubring e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    gIdentity o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [gIdentity o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← castEqMatrix,
        ← mul_assoc, mulEqOne_3 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)
end PureShimura.PadicFrobenius.A
