import P.PadicFrobeniusMethod.EffectiveSizeLevels.S2S
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubgroupZModModelCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K PureShimura.L Filter Topology PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open SubgroupZModCondition (SubfieldWittVectorCondition dNotMemAdjoin subringInProof isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}
section
variable {s : submoduleInProof_7} {E E' : frameInProof s D} {q : FlipCondition s.s.N ℂ} {Z : MatrixMvPolynomialCondition s.s.N ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
end
theorem posSel (pd : divisorsImageImage) (grImpl : TypCondition) (lp : SubMembershipMemPtsCondition) (natDegreeEqQ : PtsFullCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : MvPolynomialTopCondition_152 := fun ln finrankEqProd mvPolynomialMonomial pos li D C g selImpl => by
  obtain ⟨c₁, h, pos⟩ := pos D C g selImpl
  obtain ⟨c₂, -, li⟩ := li D C g selImpl
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have valuationBound := ((p2 _ _ (((p2 U h l).2 _ (hyperfilterInProof (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have hMem_32 := ((p2 _ _ (((p2 U' h' l').2 _ (hyperfilterInProof (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := subringEqPow_2 (j := 1) s
  obtain ⟨Z', s', z⟩ := subringEqPow_2 (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)) z
  subst e1
  have psImpl := (p2 U h l).1 M k y E a
  have e3Impl : h⁻¹ * E' * idealEqFinrank α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have e4 : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := lieInProof_22 (q := h'⁻¹ * h) (matrixInProof_273 psImpl b e3Impl) (by rw [e4]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := existsAddSubgroup_2 ln psImpl s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : addSubgroupInProof e.tosubmoduleInProof_7 (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => algebraicIndependentEqZero α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (matrixInProof_9 e.tosubmoduleInProof_7 · · (algebraicIndependentEqZero α (w z))) e4 (mulVec_smul _ z Z)).mp (matrixInProof_594 (matrixInProof_411 u b e3Impl) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, pairIdentity, f1⟩ := (finrankEqProd D C p e.v k₀ M wt m.1 m.2.1).2.1 x valuationBound
  obtain ⟨κ', f', hValueEqZero_32, hLogEqLogNatCastNonneg_3⟩ := (finrankEqProd D C p e.v k₀ M wt m.1 m.2.1).2.1 x' hMem_32
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (hLogEqLogNatCastNonneg_3 a)
  obtain ⟨v, hvImpl⟩ := powIdentity_47 mvPolynomialMonomial e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [hvImpl]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [hvImpl]) r'
  refine subMembershipEqArithmeticAction (C := C) pd grImpl lp natDegreeEqQ dimInProof_2 b m.1 m.2.1 valuationBound hMem_32 fun j P j1Impl u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← mvPolynomialIdentity_38 j1Impl]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (algebraicIndependentEqZero α (w z)) * C.θ M (algebraicIndependentEqZero α (w z)) a.2 /
    C.θ 3 (algebraicIndependentEqZero α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact coeffMulSumAntidiagonalEqSumRange (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x valuationBound)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero pairIdentity (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero hValueEqZero_32 (pow_ne_zero _ (s2' a).1.2.1))))
end PureShimura.PowerSeriesExpansions.Q
