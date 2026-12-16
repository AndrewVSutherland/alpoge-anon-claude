import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.AdelicGaloisAction.ValuationPrimesSubmoduleSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.hMulEqZero_9
open Matrix PureShimura.L
variable {D : Dt} {x y z : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {a : MatrixMvPolynomialCondition D.n ℚ}
theorem submoduleEqZero_17 (d : D.aevalEqPolynomial U = U) : ∀ a ∈ submoduleInProof_2 U, ∀ z ∈ submoduleInProof_2 (D.cenImpl U), lamNeZero_2 D a z = 0 := fun a m z c => by
  refine (toBilin'_apply' _ _ _).symm.trans ((submoduleIff (W := LinearMap.ker (toBilin' (isKillingDistinct D.L ℝ) a))).2 (fun w k =>
    (toBilin'_apply' _ _ _).trans ((traceIdentityTraceMulCommEq _ _).trans (valueEqZero_60 (fun x hx => ?_) a m))) c)
  have : D.aevalEqPolynomial U ≤ LinearMap.ker (toBilin' (isKillingDistinct D.L ℚ) w) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, u', -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, cenIff.1 k u hu, zero_dotProduct])
  exact (toBilin'_apply' _ _ _).symm.trans (this (d.ge hx))
theorem subLinearMap_2 (a : MatrixMvPolynomialCondition D.n ℚ) : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun x m x' m' => by
  rw [LinearMap.mem_ker, mulVecLin_apply] at m m' ⊢
  rw [arithmeticEqMvPolynomial, m, m', valueEqZero, zero_mulVec, mulVec_zero, add_zero]
theorem yMemSubmodule_10 (h : HdImpl D y a) : y ∈ submoduleInProof_2 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := toRMemSubmodule.2 fun φ => by
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecDotProductEq, ← matrixIdentityMapNegEq, show ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0 from h, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem aMemCen (h : U ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin) : a ∈ D.cenImpl U := cenIff.2 fun x m => by
  rw [mulVecDotProductEq, show ad D.L ℚ a *ᵥ x = 0 from h m, neg_zero]
theorem zEqZero_4 (h : y ∈ D.X) (e : ad D.L ℝ y *ᵥ z = 0) (p : 0 ≤ lamNeZero_2 D z z) : z = 0 := by_contra fun d => by
  have := addNegInProof h d
  rw [e, mulVec_zero, smul_zero, add_zero] at this
  exact this.not_ge p
theorem aEqZero_17 (h : isAdicCompleteIdeal a = 0) : a = 0 := funext fun i => Rat.cast_eq_zero.1 (congrFun h i)
theorem submoduleInfEqRight (h : y ∈ D.X) : D.SubSubmoduleCondition ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
theorem oneLtLog : MvPolynomialSubgroupCondition := fun D => by
  have addBound_3 := connectedComponentInSubsetReplace lieInProof_3 lieInProof_6 continuousContinuous comapIdentityConnectedComponentIn
  have dimInProof_2 := valuationPrimesSubmoduleSubmodule lieInProof_3 lieInProof_6 addBound_3 (antisymmPowBound lieInProof_3 lieInProof_6 continuousContinuous)
  refine ⟨?_, fun y h => ⟨fun a => ⟨fun k => submoduleIff_4.1 (submoduleMembership k) y (subDep_2 h).2.2, fun k =>
    aMemCen (sInf_le ⟨subLinearMap_2 a, yMemSubmodule_10 k⟩)⟩, fun _ => zEqZero_4 h, fun _ => submoduleEqZero_17⟩⟩
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨U, -, t0, finsuppStrictBound⟩ := (dimInProof_2 D ⊤ D.y₀).1 (submoduleInfEqRight y0Impl)
  have w : ∀ y ∈ D.X, y ∈ D.submoduleSubmodule U D.y₀ := fun y m => finsuppStrictBound ▸ ⟨m, yMemSubmodule⟩
  obtain ⟨tt, logDetGt, -⟩ := (dimInProof_2 D U _).2 t0
  have finrankEqProd : ∀ y V, D.SubSubmoduleCondition V y → (∀ x ∈ D.X, x - y ∈ submoduleInProof_2 V) → D.pp y ≤ submoduleInProof_2 V := fun y V v k b p => by
    obtain ⟨x, -, a, e⟩ := subIff_45 lieInProof_3 lieInProof_6 continuousContinuous v.1 Filter.univ_mem p
    exact (e _ (lieSub_2 v.2.1) (wMembership v.2.2)).1 (k x a)
  have subalgebraUnits : ∀ y ∈ D.X, ∀ v, ad D.L ℝ y *ᵥ v ∈ submoduleInProof_2 U := fun y m v => finrankEqProd y U (tt y (w y m)).1 (fun x a => by
    simpa using sub_mem (w x a).2 (w y m).2) ⟨v, rfl⟩
  have unitGt : ∀ y ∈ D.X, y ∈ submoduleInProof_2 U := fun y m => by
    obtain ⟨a, ha, c⟩ := (addBound_3 D U y (tt y (w y m)).1).2.2.1
    have z : ad D.L ℝ (y - a) * ad D.L ℝ y = 0 := mvPolynomialIdentity_4 fun u v => by
      rw [← mulVec_mulVec, mulVecDotProductEq, submoduleIff_4.1 c _ (subalgebraUnits y m v), neg_zero, zero_mulVec]
    have e := valueEqZero_5 (L := D.L) (y - a)
    rw [subIdentity, sub_mulVec, submoduleIff_4.1 c a ha, sub_zero] at e
    rwa [sub_eq_zero.1 (zEqZero_4 m e (by
      rw [lamNeZero_2, sub_dotProduct, show a ⬝ᵥ _ = 0 from submoduleEqZero_17 logDetGt a ha _ c, traceIdentityTraceMulCommEq, traceIdentity, z, trace_zero, sub_zero]))]
  have cUImpl : ∀ a, a ∈ D.cenImpl U ↔ ∀ x ∈ D.X, HdImpl D x a := fun a => ⟨fun k x m => submoduleIff_4.1 (submoduleMembership k) x (unitGt x m), fun k =>
    aMemCen (t0.2 _ (subLinearMap_2 a) (inf_le_right.trans (finrankEqProd _ _ (submoduleSpanInduction ⟨y0Impl, subLinearMap_2 a, yMemSubmodule_10 (k _ y0Impl)⟩) fun x b =>
      sub_mem (yMemSubmodule_10 (k x b)) (yMemSubmodule_10 (k _ y0Impl)))))⟩
  refine ⟨U, ⟨Submodule.disjoint_def.2 fun a m k => aEqZero_17 (wEqZero_2 t0.1 _ (submoduleMembership m) fun x b =>
    (traceIdentityTraceMulCommEq _ _).trans (submoduleEqZero_17 logDetGt x b _ (submoduleMembership k))), codisjoint_iff_le_sup.2 fun z _ => ?_⟩, cUImpl, fun y m =>
      ⟨tt y (w y m), unitGt y m, fun V v => ((dimInProof_2 D V y).2 v).2.2 U _ t0.1 fun x a => w x a.1⟩⟩
  obtain ⟨b, m, k⟩ := subEqZero_6 (L := D.L) U (fun w a k => aEqZero_17 (wEqZero_2 t0.1 _ (submoduleMembership a) (valueEqZero_60 k))) z
  refine Submodule.mem_sup.2 ⟨b, m, z - b, (cUImpl _).2 fun x a => wEqZero_2 (submoduleInfEqRight a) _ yMemSubmodule fun v _ => ?_, add_sub_cancel _ _⟩
  rw [vecMulTransposeDotProductMulVecEq, valueEqZero_60 k _ (subalgebraUnits x a v), neg_zero]

end PureShimura.AdelicGaloisAction.hMulEqZero_9
