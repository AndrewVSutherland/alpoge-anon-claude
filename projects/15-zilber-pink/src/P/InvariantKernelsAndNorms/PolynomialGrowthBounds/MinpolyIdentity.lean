import P.InvariantKernelsAndNorms.InvariantDistanceBounds.IsUnitDetOfRightInversePi
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.InstHAddHAdd
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SpecialisesElim2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe3
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Std
open Matrix Complex Filter Topology PureShimura.InvariantKernel
open W (idealEqLog matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField subgroupInProof_4 idealMvPolynomial_8 SubmoduleIsSaturatedCondition IsStarProjectionCondition PrimeMatrixCondition matrixInProof_7 submoduleAddSubmonoid)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition StarCastGtCondition)
open L (idealIdentity)
open L (mulIdentity_4 matrixEqOne matrixIdentity_14 canonicalHeights idealIdentityIdentity)
open W (TrdegOverCondition_2)
open AutomorphicForms.P (idealIdentity_19 arithmeticActionMembership normLeC connectedComponentInEqCastGtEq)
variable {D₀ D D' : Dt} {γ : memPts D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {l t α : FlipCondition D.n ℚ} {B Z : ℕ}
theorem mvPolynomialMatrix_14 (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (gp : IsHomogeneousAevalCondition) (st : SubmoduleIsSaturatedCondition) (isHomogeneousIdentity : SubmoduleMatrixAlgebraicCondition_2) (toAffinePoint : MvPolynomialTopCondition_25) (kroneckerMapEqTrace : ModelClosedConditionCondition) (sp : PureShimuraBounds.submoduleInProof_47.ComputableTrdegCondition) {η : ℝ} (hValuePos_3 : 0 < η) :
    CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 17)) (Sₜ := PureShimuraBounds.SizeBounds.idealMvPolynomial_2 η) fun c D _ y t => ∃ c₁ ≤ c, matrixInProof_34 c₁ η D y fun i => matrixInProof_6 (t i) := fun D₀ y₀ t₀ C n => .up (.langSilvermanConjectureArithmetic (j := 2) ((derivationEqTop cn tr gp st isHomogeneousIdentity toAffinePoint.toLexIdentity hValuePos_3 D₀ y₀ t₀ C n).imp fun _ ⟨τ, h⟩ => ⟨τ, h⟩) fun R b s =>
  ⟨_, le_rfl, (), trivial, fun D ι X t a l u v => ⟨_, le_rfl, PureShimuraBounds.SizeBounds.hMap_52.derivationEqTop kroneckerMapEqTrace sp toAffinePoint.toLexIdentity hValuePos_3 C b s D ι X t a l u v⟩⟩)
theorem mvPolynomialTop_32 (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : MvPolynomialTopCondition_10) : MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ Z x y, SecNilIsNilpotentSecData D Z y → submoduleResidueField D 1 x y → SecNilIsNilpotentSecData D (2 ^ c * Z) x := fun n =>
  (nm n).instMaxInProof fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (valueNonneg_24 k.1 _)))
      Z.cast_nonneg
    rw [← ((kroneckerMapEqTrace D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show derivLogDeriv D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem minpolyIdentity_7 (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (nm : MvPolynomialTopCondition_10) (isHomogeneousIdentity : SubmoduleMatrixAlgebraicCondition_2) (withLpEqStar : SubsemiringDepCoprimeCondition) (wbImpl : MvPolynomialTopCondition_73) (topEquivFin : MvPolynomialTopCondition_28) (st : SubmoduleIsSaturatedCondition)
    (toAffinePoint : MvPolynomialTopCondition_25) (sp : PureShimuraBounds.submoduleInProof_47.ComputableTrdegCondition) : MvPolynomialTopCondition_144 := fun η hValuePos_3 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, minpolyIdentity⟩ := mvPolynomialMatrix_14 cn tr gp st isHomogeneousIdentity toAffinePoint kroneckerMapEqTrace sp hValuePos_3 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, toAffinePoint⟩ := toAffinePoint D₀ y₀ t₀ C n
  obtain ⟨w, _, -, wbImpl⟩ := wbImpl D₀ y₀ t₀ C n
  obtain ⟨e, topEquivFin⟩ := topEquivFin n
  obtain ⟨a, -, polynomialMvPolynomial⟩ := mvPolynomialTop_32 kroneckerMapEqTrace nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l b1Impl b2Impl Γ Y B v k Z f toSubringInProof p T q => ?_⟩
  obtain ⟨c₁, c1, minpolyIdentity⟩ := minpolyIdentity D ι X t s l b1Impl b2Impl
  obtain ⟨-, ⟨hy, -⟩, -, toAffinePoint⟩ := toAffinePoint D ι X t s l b1Impl b2Impl
  replace wbImpl := wbImpl D ι X t s l b1Impl b2Impl
  replace topEquivFin := topEquivFin D X l s b1Impl.2.2.2.2.1
  replace polynomialMvPolynomial := polynomialMvPolynomial D l
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := isIntegralDistinct (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have primrecGt := (Nat.pow_le_pow_left primrecGtPair e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have mvPolynomialInProof : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize aevalIff_2 ι y₀ = y at *
  have logLeNatAbs := fun γ (m : γ ∈ Γ) => castRingHomMemSubgroup withLpEqStar s (v.1 m)
  obtain ⟨-, g1, g2, -, continuousLinearMapInProof⟩ := gp D
  have natDegreeEqQ : ∀ i l, KInProof D B (t i) l → ∃ α ∈ subgroupInProof_4 D, matrixInProof_6 l * α = α * matrixInProof_6 (t i) ∧ α *ᵥ y ∈ subgroupRingAut D (matrixInProof_6 l) := fun i l ⟨α, m, e⟩ =>
    have e' : matrixInProof_6 l * matrixInProof_6 α = matrixInProof_6 α * matrixInProof_6 (t i) := (mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 e).trans (mulIdentity_4 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show matrixInProof_6 (t i) *ᵥ y = y from (toAffinePoint i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × FlipCondition D.n ℚ // KInProof D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, isAlgebraicIff γ.1 * q.1.2 * isAlgebraicIff γ.1⁻¹), matrixMulIdentity gp (v.1 γ.2) (logLeNatAbs _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show isAlgebraicIff 1 * _ * isAlgebraicIff 1⁻¹ = _ by
        rw [inv_one, show isAlgebraicIff 1 = 1 from L.idealIdentityEqOne, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show idealIdentity ℚ (γ.1 * δ.1) * _ * idealIdentity ℚ (γ.1 * δ.1)⁻¹ =
        idealIdentity ℚ γ.1 * (idealIdentity ℚ δ.1 * _ * idealIdentity ℚ δ.1⁻¹) * idealIdentity ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.idealIdentityIdentity_2, mul_assoc])) }
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := minpolyIdentity k mvPolynomialInProof.2.1 Γ {x | SecNilIsNilpotentSecData D (2 ^ a * Z) x} {q : Fin 2 × FlipCondition D.n ℚ // KInProof D B (t q.1) q.2} (·.1.1)
    (fun q => matrixInProof_6 q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := natDegreeEqQ _ _ q.2
      obtain ⟨z, -, z1Impl, z2Impl⟩ := (continuousLinearMapInProof _ a3.1).2.2.1 x m.1
      have r := (toAffinePoint _).2.2.2.2 B _ q.2
      have r := (matrixEqOne_52 r.1 r.2.1).1
      have cm : Commute (matrixInProof_6 q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [z2Impl _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← z1Impl], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, q1Impl, a3⟩, a4Impl⟩ := wbImpl _ h h1 (mulLeMulOfNonnegRightCastLe_3 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, q1Impl.trans p1, a3⟩, e⟩, rfl, _, a2, (mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 e).trans
        (mulIdentity_4 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (valueNonneg_24 h2.1 _)).trans (a4Impl v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q q1Impl x m d => by
      have r := fun i => (toAffinePoint _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, x2Impl, powBoundInProof_2⟩ := topEquivFin ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (mulLeMulOfNonnegRightCastLe_3 (polynomialMvPolynomial _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨x2Impl.1, powBoundInProof_2 i⟩, ?_, x2Impl.1, x2Impl.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 mvPolynomialInProof.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(q1Impl 0).1, (q1Impl 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (q1Impl i).1.subst (motive := fun z => KInProof D B (t z) _) (q i).2) ⟨⟨mulLeMulOfNonnegRightCastLe_3 x1.1 primrecGt, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans primrecGt, z.2⟩⟩, powBoundInProof_2, h, h1, fun i => (q1Impl i).2⟩,
    fun γ m => ⟨logLeNatAbs γ m, fun _ => arithmeticActionInProof_15 (v.1 m), fun x n e => congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent canonicalHeights dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change matrixInProof_4 (isAlgebraicIff γ.1 * q.1.2 * isAlgebraicIff γ.1⁻¹) * _ = _
      rw [mulIdentity_4, mulIdentity_4, matrixEqIdealIdentity, matrixEqIdealIdentity, mul_assoc, (idealIdentityIdentity γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := natDegreeEqQ _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, normBoundInProof_21 cn u1 primrecGtUnpair, fun x m => (primrecGtUnpair x m).1.trans (Nat.cast_le.2 mvPolynomialInProof.2.2), fun i l m x n z => wittVector ⟨(i, l), m⟩ x n fun _ => polynomialMvPolynomial _ _ _ z⟩
end PureShimura.FixedLocusForms.Std
