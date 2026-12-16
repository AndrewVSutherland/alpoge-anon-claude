import P.ResidueGeometry.WittLinearExtensions.LamCondition2
import P.ResidueGeometry.WittLinearExtensions.GamIdentity

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace ArithmeticAllDegreesFormCondition_56
variable {p : ℕ} [Fact p.Prime]

theorem matrixFinrank_2 [NeZero p] (y : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this

end ArithmeticAllDegreesFormCondition_56

open ArithmeticAllDegreesFormCondition_56 in
theorem limLevels_2 : ArithmeticAllDegreesFormCondition_56 := by
  intro lim mvPolynomialIffEval levels faceInProof p _ _ W _ D S U lam m hU hI ok o ho ξ finiteIndexInProof ι Za c t hξ hAevalIffEval hred hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine mvPolynomialIffEval p W D S U lam m hU hI ok o ho ξ finiteIndexInProof hξ hAevalIffEval _ _ hunif (matrixFinrank_2 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [matrixFinrank]⟩
    · refine ⟨0, ?_⟩
      simp only [matrixFinrank, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have hcoImpl : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (PrimeFieldClosure p)ˣ := Units.mk0 t ht
  set X := isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)
  set V := submoduleZMod_20 Za X 0 with hV
  set V' : Bool → MixedSampleSpace → ZMod (p ^ (o + 1)) := fun b ω => ResidueGeometry.lowDigits p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with heImpl
  set finsuppStrictBound : Matrix Unit Bool (WittVectorSubfieldCarrier p) := matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c) with hw0
  have hHunifIdentity : IsUniformLocal fun ω b => V' b ω := polynomialIdentityGt hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNu, hNdImpl⟩, N', hN', hMulEqDivMulLeSelf, lamHunif_5⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ finiteIndexInProof ι Za hξ hAevalIffEval hred hunif
  obtain ⟨C, hC⟩ := faceInProof p W D S U lam m hU hI ok o ho ι c u Za N N' hcoImpl hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hint : finiteIndexInProof V' finsuppStrictBound e' = ξ V finsuppStrictBound e :=
    mvPolynomialIffEval p W D S U lam m hU hI ok o ho ξ finiteIndexInProof hξ hAevalIffEval V finsuppStrictBound hunif (matrixFinrank_2 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixFinrank]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixFinrank]⟩
  have hy : finiteIndexInProof V' finsuppStrictBound e' = S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hL1Impl : L false = 1 := rfl
    have mulLeAdd : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : WittVectorSubfieldCarrier p)) = finsuppStrictBound := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixFinrank]
    have hY := RuleZeroHomTheory.zModGt_12 hHunifIdentity L hL1Impl
    rw [← mulLeAdd, RuleZeroHomTheory.matrixEqZMod hAevalIffEval.2 hHunifIdentity L hL1Impl, heImpl, S.finsuppIdentity_3 ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, submoduleZMod_20, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [ResidueGeometry.polynomialIdentityIdentity_2 hle, ResidueGeometry.polynomialIdentityIdentity hle, ResidueGeometry.polynomialIdentityEqZMod hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) = t := rfl
  have hx : AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (adjoinRoot D u)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (adjoinRoot D u)) • ξ V finsuppStrictBound e) (ξ V (matrixInProof_90 true u finsuppStrictBound) e) :=
      hN.2 finsuppStrictBound e u (matrixFinrank_2 _)
    have hscImpl : matrixInProof_90 true u finsuppStrictBound = matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [matrixInProof_90, hw0, matrixFinrank, htu, mul_comm]
    rw [hscImpl, ← hint, hy] at h
    exact h
  have hx' : AtTopCondition_2 p (fun D => subgroupSub (N'.tor p D (adjoinRoot D u⁻¹)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (finiteIndexInProof V' (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : AtTopCondition_2 p (fun D => subgroupSub (N'.tor p D (adjoinRoot D u⁻¹)) • finiteIndexInProof V' finsuppStrictBound e')
        (finiteIndexInProof V' (matrixInProof_90 false u⁻¹ finsuppStrictBound) e') :=
      hN'.2 finsuppStrictBound e' u⁻¹ (matrixFinrank_2 _)
    have hfr : OrthonormalCondition (matrixInProof_90 false u⁻¹ finsuppStrictBound) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [matrixInProof_90, hw0, matrixFinrank, htu, ht] at this
    have hunit : finiteIndexInProof V' (Matrix.of fun α l => WittVector.teichmuller p t * matrixInProof_90 false u⁻¹ finsuppStrictBound α l) e' =
        finiteIndexInProof V' (matrixInProof_90 false u⁻¹ finsuppStrictBound) e' := hAevalIffEval.2.unit V' (matrixInProof_90 false u⁻¹ finsuppStrictBound) e' (fun _ => WittVector.teichmuller p t) hHunifIdentity hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have mulLeAdd : (Matrix.of fun α l => WittVector.teichmuller p t * matrixInProof_90 false u⁻¹ finsuppStrictBound α l) =
        matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [matrixInProof_90, hw0, matrixFinrank, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [matrixInProof_90, hw0, matrixFinrank, mul_comm]
    rw [← hunit, mulLeAdd, hy] at h
    exact h
  exact RuleZeroHomTheory.yIdentity_6 lim hx' hx ⟨C, hC⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
