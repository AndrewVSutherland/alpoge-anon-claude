module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
public import P.PrimeDigitModels.GoodRuleTowers.HGToNNReal
import P.Framework.PrimePowerFiltrations.EquivariantRules.Right

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction DependsOnIndATheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

def OnePointCondition (x y : PrimePowerFiltrationRule W n) : Prop :=
  ∀ L L', IsUniformLocal (pairVariables L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem shiftZMod {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) :
    IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) E₂) :=
  hE.addGt fun e => (s : ZMod (p ^ n)) * e

variable {x y z : PrimePowerFiltrationRule W n}
theorem OnePointCondition.smul (h : OnePointCondition x y) (c : ℝ≥0) : OnePointCondition (PrimePowerFiltrationRule.mul c x) (PrimePowerFiltrationRule.mul c y) :=
  fun L L' hL => by simp only [PrimePowerFiltrationRule.mul]; rw [← boxIdentity, h L L' hL, boxIdentity]

theorem OnePointCondition.stepShiftZModEq (h : OnePointCondition x y) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    {s s' : ℤ} (hs : (p : ℤ) ∣ s - s') : x (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ y E₂ = x (isHomogeneousMemAlgebraMap E₁ E₂ s') ⊞₂ y E₂ := by
  obtain ⟨t, ht⟩ := hs
  obtain rfl : s' = s - p * t := by linarith
  have step : ∀ u : ℤ, x (isHomogeneousMemAlgebraMap E₁ E₂ (u + p)) ⊞₂ y E₂ = x (isHomogeneousMemAlgebraMap E₁ E₂ u) ⊞₂ y E₂ := fun u => by
    have e : isHomogeneousMemAlgebraMap E₁ E₂ (u + p) = fun ω => isHomogeneousMemAlgebraMap E₁ E₂ u ω + p * E₂ ω := by
      funext ω; simp only [isHomogeneousMemAlgebraMap]; push_cast; ring
    rw [e]; exact h _ _ (shiftZMod hE u)
  have key (t : ℤ) : x (isHomogeneousMemAlgebraMap E₁ E₂ (s - p * t)) ⊞₂ y E₂ = x (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ y E₂ := by
    induction t using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; convert (step (s - p * (k + 1))).symm using 4; ring
    | pred k ih => rw [← ih]; convert step (s - p * -k) using 4; ring
  exact (key t).symm

abbrev existsIdealMvPolynomial (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem OnePointCondition.labIdentity_2 (h : OnePointCondition x y) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (s : ℤ) : lab x y E₁ E₂ (existsIdealMvPolynomial p s) = x (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ y E₂ := by
  have e : onePointZMod (p := p) E₁ E₂ (existsIdealMvPolynomial p s) = isHomogeneousMemAlgebraMap E₁ E₂ ((s : ZMod p).val : ℤ) := by
    funext ω; simp [onePointZMod, isHomogeneousMemAlgebraMap]
  simp only [lab, e, onePointZMod_2, existsIdealMvPolynomial]
  exact h.stepShiftZModEq hE (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp)

theorem OnePointCondition.trans [W.IsDense] (h : OnePointCondition x y) (hx : Eqv x) (hy : IsCenteredEquivariant y) (hz : Eqv z)
    (h' : Le y z) : OnePointCondition x z := by
  intro L L' hL
  obtain ⟨D, uD, frameFrame⟩ := isRatLeSqrt (ZMod (p ^ n)) hL.1
  have U : IsUniformLocal (pairVariables D (pairVariables L L')) := indepIff.2 ⟨uD, hL, frameFrame⟩
  let Dv (b : ZMod (p ^ n)) : MixedSampleSpace → ZMod (p ^ n) := fun ω => D ω + b * L' ω
  let AlgebraicNumbersAddMonoidEndData (a c : ZMod (p ^ n)) : MixedSampleSpace → ZMod (p ^ n) := fun ω => L ω + a * D ω + c * L' ω
  have triImpl (a b c) : IsUniformLocal (pairVariables (Dv b) (pairVariables (AlgebraicNumbersAddMonoidEndData a c) L')) :=
    U.comp (uniqueApplySymmApply
      { toFun := fun q => (q.1 + b * q.2.2, q.2.1 + a * q.1 + c * q.2.2, q.2.2)
        invFun := fun q => (q.1 - b * q.2.2, q.2.1 - a * (q.1 - b * q.2.2) - c * q.2.2, q.2.2)
        left_inv := fun q => by ext <;> simp <;> ring
        right_inv := fun q => by ext <;> simp <;> ring })
  let T (a b c) := y (Dv b) ⊞₂ (x (AlgebraicNumbersAddMonoidEndData a c) ⊞₂ z L')
  have grp (a b c) : T a b c = (y (Dv b) ⊞₂ x (AlgebraicNumbersAddMonoidEndData a c)) ⊞₂ z L' ∧
      y (Dv b) ⊞₂ (z L' ⊞₂ x (AlgebraicNumbersAddMonoidEndData a c)) = (y (Dv b) ⊞₂ z L') ⊞₂ x (AlgebraicNumbersAddMonoidEndData a c) := by
    obtain ⟨u, v, i⟩ := indepIff.1 (triImpl a b c)
    have fx := (hx.aevalEqU v.computableGt).mono (Z' := pairVariables (AlgebraicNumbersAddMonoidEndData a c) L') fun _ _ e => congrArg Prod.fst e
    have subringInProof_8 := (hz.aevalEqU v.snd).mono (Z' := pairVariables (AlgebraicNumbersAddMonoidEndData a c) L') fun _ _ e => congrArg Prod.snd e
    exact ⟨(distIdentity_3 i (hy.isCentered _ u) (hy.eqv.aevalEqU u) fx subringInProof_8).2,
      (distIdentity_3 i (hy.isCentered _ u) (hy.eqv.aevalEqU u) subringInProof_8 fx).2⟩
  have hAddIdentity_143 (a b c) : T (a + p) b (c + p * b) = T a b c := by
    obtain ⟨u, v, i⟩ := indepIff.1 (triImpl a b c)
    have e : AlgebraicNumbersAddMonoidEndData (a + p) (c + p * b) = fun ω => AlgebraicNumbersAddMonoidEndData a c ω + p * Dv b ω := by
      funext ω; simp only [AlgebraicNumbersAddMonoidEndData, Dv]; ring
    have i' := (i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e).symm
    rw [(grp _ b _).1, (grp a b c).1, boxMidIdentityEq (y _), boxMidIdentityEq (y _), e,
      h (AlgebraicNumbersAddMonoidEndData a c) (Dv b) (indepIff.2 ⟨v.computableGt, u, i'⟩)]
  have hAddIdentity_111 (a b c) : T a (b + 1) c = T a b c := by
    obtain ⟨u, -, i⟩ := indepIff.1 (triImpl a b c)
    have e : Dv (b + 1) = fun ω => Dv b ω + L' ω := by funext ω; simp only [Dv]; ring
    have i' := i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e
    simp only [T]
    rw [boxMidIdentityEq (x _), (grp a (b + 1) c).2, (grp a b c).2, e,
      h' (Dv b) L' (indepIff.2 ⟨u, hL.snd, i'⟩)]
  have m1 := hAddIdentity_143 0 0 p
  have prodEqMul := hAddIdentity_111 p 0 p
  have maxLeMaxRightMap := hAddIdentity_143 0 1 0
  have modelInProof := hAddIdentity_111 0 0 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at m1 prodEqMul maxLeMaxRightMap modelInProof
  obtain ⟨u, v, i⟩ := indepIff.1 (triImpl 0 0 p)
  have pairIdentity := (hx.aevalEqU (triImpl 0 0 0).snd.computableGt).mono
      fun ω ω' (e : pairVariables (AlgebraicNumbersAddMonoidEndData 0 p) L' ω = pairVariables (AlgebraicNumbersAddMonoidEndData 0 p) L' ω') => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [AlgebraicNumbersAddMonoidEndData] at e1 ⊢
    linear_combination e1 - (p : ZMod (p ^ n)) * e2
  have fpImpl := (hx.aevalEqU v.computableGt).mono (Z' := pairVariables (AlgebraicNumbersAddMonoidEndData 0 p) L') fun _ _ e => congrArg Prod.fst e
  have subringInProof_8 := (hz.aevalEqU v.snd).mono (Z' := pairVariables (AlgebraicNumbersAddMonoidEndData 0 p) L') fun _ _ e => congrArg Prod.snd e
  have d := (distIdentity_3 i (hy.isCentered _ u) (hy.eqv.aevalEqU u) ((submoduleMatrixIsClosed _).1.box _ fpImpl _ subringInProof_8)
    ((submoduleMatrixIsClosed _).1.box _ pairIdentity _ subringInProof_8)).1
  simp only [T] at m1 prodEqMul maxLeMaxRightMap modelInProof
  rw [← m1, ← prodEqMul, maxLeMaxRightMap, modelInProof, dist_self] at d
  have e1 : AlgebraicNumbersAddMonoidEndData 0 p = fun ω => L ω + p * L' ω := by funext ω; simp [AlgebraicNumbersAddMonoidEndData]
  have e0 : AlgebraicNumbersAddMonoidEndData 0 0 = L := by funext ω; simp [AlgebraicNumbersAddMonoidEndData]
  rw [← e1, ← e0]; exact dist_eq_zero.1 d.symm

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def rangeBound (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun i => existsIdealMvPolynomial p (c i)

theorem injectiveGtOnePoint (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => existsIdealMvPolynomial p (c i) :=
  OnePoint.coe_injective.comp hc

theorem onePointIdentity (hc : Function.Injective fun i => (c i : ZMod p)) : (rangeBound p c).card = k := by
  classical
  rw [rangeBound, Finset.card_image_of_injective _ (injectiveGtOnePoint hc), Finset.card_univ,
    Fintype.card_fin]

theorem subfieldOnePoint (s : ℤ) : onePointEmbedding (K := PrimeFieldClosure p) p (existsIdealMvPolynomial p s) = ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (PrimeFieldClosure p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

theorem univIdentity_3 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (existsIdealMvPolynomial p (c i)) = z i) (s : ℤ) : hZImpl p c z s = fibZMod p (rangeBound p c) w (existsIdealMvPolynomial p s) := by
  classical
  have hN : (rangeBound p c).map (onePointEmbedding p) =
      Finset.univ.image fun i => ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [rangeBound, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => subfieldOnePoint (c i)
  rw [hZImpl, fibZMod, hN, subfieldOnePoint]
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvImpl
  have ex : ∃ j, ((c j : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := ⟨i, rfl⟩
  have statement_eq_proof_type : existsIdealMvPolynomial p (c ex.choose) = existsIdealMvPolynomial p (c i) :=
    (onePointEmbedding p).injective (by rw [subfieldOnePoint, subfieldOnePoint, ex.choose_spec])
  have back : Function.invFun (onePointEmbedding p) ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = existsIdealMvPolynomial p (c i) := by
    rw [← subfieldOnePoint]; exact Function.leftInverse_invFun (onePointEmbedding p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w statement_eq_proof_type).trans (h i))

theorem injectiveGtZMod_3 (hp : 7 ≤ p) : Function.Injective fun v => (((toNNRealSubmodule v : ℕ) : ℤ) : ZMod p) := by
  have small : ∀ v, toNNRealSubmodule v < p := fun v => by fin_cases v <;> simp [toNNRealSubmodule] <;> omega
  have inj : Function.Injective toNNRealSubmodule := by decide
  intro i j hij
  simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at hij
  exact inj hij

theorem rangeBoundIdentity : rangeBound p (fun v => (toNNRealSubmodule v : ℤ)) = onePointZMod_5 p := by
  ext v; simp [rangeBound, onePointZMod_5, existsIdealMvPolynomial, toNNRealSubmodule, Fin.exists_fin_succ, eq_comm]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData
