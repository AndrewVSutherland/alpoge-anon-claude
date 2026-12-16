module
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.HGToNNReal
import all P.Framework.PrimePowerFiltrations.GoodRuleTowers.HGToNNReal
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.MatrixConditionEqLab

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SrcSubMembershipConstSrcData
open RadialMetricAction IsCompleteCAT0 ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

open PrimeCharPCondition_3 in
theorem primeLeIcc [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l)
    (T : GoodRuleTower D η l) (n : ℕ) :
    ∃ T' : SubReadSurjReadData D n η l, ∀ j, T'.G j = (T.G j).up n := by
  have hG := T.good
  choose O hG' hq finrankEqProd using fun j => id (T.step j)
  have powIdentity_6 := fun {j} (hj : j ≤ n) => (hG j).matrixGtIndicatorBase h hj
  refine ⟨⟨fun j => (T.G j).up n, fun j => (lowDigitExtension (T.G j)).up n, fun j => (T.q j).up n,
    fun _ => congrFun T.zero _, fun _ hj => (powIdentity_6 hj).1, fun _ hj _ _ => eqvTopEq hj _,
    fun _ hj => (powIdentity_6 hj).2.2.2.1, fun _ _ => T.xLePow_3 h, fun _ hj => (powIdentity_6 hj).2.2.1,
    fun j hj _ hE => ⟨(powIdentity_6 hj).2.2.2.2.1 _ hE, (hG j).powEqFinrank h (polynomialIdentity_4 hj hE)⟩,
    fun _ hj => (powIdentity_6 hj).2.2.2.2.2, fun j hj _ _ hL => by
      simpa only [one_smul] using valueEqExp h (hG j) hj (hG' j) hL,
    fun j hj => eqvTop hj ((hG j).eqvReflInd h),
    fun j hj => oneSmulEqv hj ((hG j).eqvReflInd h).eqv ((hG j).eqvReflEqv h),
    fun j hj _ hE => ((hG j).matrixEqLog h (polynomialIdentity_4 hj hE)).2, fun _ hj _ _ => eqvTopEq hj _,
    fun j hj => xLePow_3 hj ((hG j).eqvReflEqv_2 h), fun j hj _ _ hL => by
      rw [← addIdentity_22 j.le_succ hj (T.G j)]; exact addIdentity_77 hj (fun _ _ => (hG j).addIdentity_44 h) hL,
    fun j hj => xLePow_3 hj ((hG' j).mono h (hG j) ((O j).liftInProof_5 h (hG j)) le_rfl fun μ _ => by
      by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]),
    fun j hj => eqvTop hj (hq j).isCenteredEquivariant, fun _ hj _ _ => eqvTopEq hj _,
    fun j hj β _ => mulIdentity_112 hj (fun β _ => (hq j).mvPolynomialIdentity h (hG j) β) β,
    fun j hj => xLePow_3 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl),
    fun j hj => polynomialIdentityComputableGtGt hj (hq j).isCenteredEquivariant.eqv (hq j).le,
    fun j hj _ hE => lamBound_20 h (hG j) (hq j) hj.le (polynomialIdentity_4 hj hE),
    fun j hj _ _ => valueEqExp h (hG j) hj (hq j),
    fun j hj _ => zModGt_2 h (hG j) hj (hG' j),
    fun j hj _ hα _ hα' _ => matrixEqAdd_6 h (hG j) hj (hG' j) hα hα',
    fun j hj _ hα _ _ => addIdentity_101 h (hG j) hj (hG' j) hα,
    fun j hj _ hα _ _ => spanGtIndicatorIdentity h (hG j) hj (hG' j) (hq j) hα,
    fun j hj _ hx _ _ => labToNNReal h (hG j) hj (hG' j) (hq j) hx,
    fun j hj ρ hρ => toNNRealLePow h (hG j) hj (hq j) hρ (finrankEqProd j ρ hρ),
    fun j hj _ _ hLamBound_3 _ _ => addIdentity_171 h (hG j) hj hLamBound_3,
    fun j hj _ hα C _ _ s => zeroGe h (hG j) hj (hG' j) hα C s,
    fun j hj C _ _ s => labDist h (hG j) hj (hq j) C s⟩, fun _ => rfl⟩

end ArithmeticProofFramework.PrimePowerModules.SrcSubMembershipConstSrcData
