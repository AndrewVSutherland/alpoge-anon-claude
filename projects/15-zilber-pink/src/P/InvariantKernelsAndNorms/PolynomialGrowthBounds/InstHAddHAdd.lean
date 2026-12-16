import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex

set_option autoImplicit false
namespace PureShimuraBounds.SizeBounds.Bd
variable [Sc] {S : EncArrTopEncData} {i n : ℕ} {a : ℝ}
instance instHMulHMul_2 {b : ℕ → ℝ} [Bd S (PullBindCondition b fun X => X * n) i] : Bd S (PullBindCondition b (HMul.hMul n)) i := evalIdentityLeTrans (v := fun X => X * n) fun X => (mul_comm n X).le
instance instHAddHAdd_2 {b : ℕ → ℝ} [Bd S (PullBindCondition b fun X => X + n) i] : Bd S (PullBindCondition b (HAdd.hAdd n)) i := evalIdentityLeTrans (v := fun X => X + n) fun X => (add_comm n X).le
instance instHMulHMul {b : ℝ → ℝ} [Bd S (AddSubmonoidSubmoduleCarrier b fun X => X * a) i] : Bd S (AddSubmonoidSubmoduleCarrier b (HMul.hMul a)) i := evalIdentityAbsNeg (g := fun X => X * a) fun X => mul_comm a X
instance instHAddHAdd {b : ℝ → ℝ} [Bd S (AddSubmonoidSubmoduleCarrier b fun X => X + a) i] : Bd S (AddSubmonoidSubmoduleCarrier b (HAdd.hAdd a)) i := evalIdentityAbsNeg (g := fun X => X + a) fun X => add_comm a X
end PureShimuraBounds.SizeBounds.Bd
