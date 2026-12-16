import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.PureShimuraBounds.ZariskiClosureBounds.AbsApplyDotProductNeg
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.M.CardCondition_7
open PureShimura PureShimura.L Matrix Filter PureShimuraBounds.K

theorem forAllDataIntegralBound {F : ℕ → ℕ} (G : submoduleCompletion F) : ValuationSubringPrimeCondition_6 (casesZero F) := by
  intro D c 𝔱 R r w m h δ ⟨sd, factorialBoundIdentity, al, _⟩ hr rR ⟨tendstoGtAtTop, hm, β, _, _, e, totalDegreeIffEval⟩ t i j
  have b := sd.1
  have := SubringEqvCondition.sAImpl ForAllDataInProof.intermediateFieldSubalgebraGt b
  have : Dd (sAImpl b) D 0 := ⟨sd⟩
  have : CsImpl ℝ (sAImpl b) c 0 := ⟨al⟩
  have : CsImpl ℝ (sAImpl b) (D.summableGtExp c) 12 := ⟨integralBound (sAImpl b) 12⟩
  have : mulIdentity (sAImpl b) r 0 := ⟨rR⟩
  have fx : matrixInProof_4 δ *ᵥ c = c := (submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 δ).mulVecLin .id)).2
    (fun a k => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (t.2.1 a k))) factorialBoundIdentity.1.2.2
  have q := Z.SupMonoMaxSizeTheory.matrixIdentity_720 (L := D.L) (matrixIdentity_14 hm) ((mulIdentity_4 δ β).symm.trans ((congrArg matrixInProof_4 e).trans matrixEqOne)) c (Pi.single j 1)
  rw [fx] at q
  obtain ⟨v, hvImpl⟩ : ∃ v, isKillingDistinct D.L ℝ *ᵥ v = Pi.single i 1 :=
    ⟨(isKillingDistinct D.L ℝ)⁻¹ *ᵥ Pi.single i 1, by rw [mulVec_mulVec, mul_nonsing_inv _ (detNeZero D.mem).isUnit, one_mulVec]⟩
  have k := (ForAllDataInProof.mvPolynomialEqLam _ ((sAImpl b).factorialBoundIdentity 40)).1 (fun s => ∀ u : MatrixMvPolynomialCondition D.n ℝ, u ⬝ᵥ D.summableGtExp c *ᵥ u = D.summableGtExp c j j → |u i| ≤ s) (mvPolynomialValuationSubring (sAImpl b) 40)
    ((eventually_ge_atTop (D.summableGtExp c j j * (v ⬝ᵥ matrixInProof_17 D.L c *ᵥ v) + 1)).mono fun s l u e => by
      have := Z.SupMonoMaxSizeTheory.powLeMatrix_27 (connectedComponentIn_subset _ _ factorialBoundIdentity.1.1) u v
      rw [hvImpl, dotProduct_single_one, show u ⬝ᵥ matrixInProof_17 D.L c *ᵥ u = _ from e, ← sq_abs] at this
      nlinarith [sq_nonneg (|u i| - 1), abs_nonneg (u i)]).frequently _ le_rfl _ (q.trans (by rw [mulVec_single_one, single_one_dotProduct]; rfl))
  rw [mulVec_single_one] at k
  replace k : |((δ i j : ℚ) : ℝ)| ≤ ((sAImpl b).mvPolynomialInProof_3 41 : ℕ) := k.trans_eq (congrArg _ ((sAImpl b).succImpl 40).symm)
  replace k : |δ i j| ≤ ((sAImpl b).mvPolynomialInProof_3 41 : ℕ) := by exact_mod_cast k
  have n := Rat.coe_int_num_of_den_eq_one (totalDegreeIffEval i j).1
  have l : (sAImpl b).mvPolynomialInProof_3 42 ≤ casesZero F R := powBoundInProof_5 G (j := 42) (n := 99) (by decide) R
  refine Z.SupMonoMaxSizeTheory.oneLeAbsPolynomial (u := r) (v := (r * δ i j).num) (Nat.cast_pos.2 tendstoGtAtTop) (Nat.cast_le.2 ((subgroupEquivEval (sAImpl b) r 42).trans l))
    (le_trans ?_ (Nat.cast_le.2 ((subgroupEquivEval (sAImpl b) (r * (sAImpl b).mvPolynomialInProof_3 41) 42).trans l))) (by rw [n, Int.cast_natCast])
  have : |((r * δ i j).num : ℚ)| ≤ r * ((sAImpl b).mvPolynomialInProof_3 41 : ℕ) := by rw [n, abs_mul, Nat.abs_cast]; gcongr
  exact_mod_cast this

end PureShimuraBounds.M.CardCondition_7
