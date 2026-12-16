import P.ResidueGeometry.ModuleRealizations.LamSubmoduleCondition
import P.ResidueGeometry.ModuleRealizations.YIdentity
import P.ResidueGeometry.ModuleRealizations.MatrixFinrank

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

open ArithmeticAllDegreesFormCondition_56 in
theorem limLevels : ArithmeticAllDegreesFormCondition_58 := by
  intro lim mvPolynomialIffEval levels faceInProof p _ _ W _ D S U lam m hU hI ok o ho ξ finiteIndexInProof ι Za c t hξ hAevalIffEval hred
      hoff hunif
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
    levels p W D S U lam m hU hI ok o ho ξ finiteIndexInProof ι Za hξ hAevalIffEval hred hoff hunif
  obtain ⟨C, hC⟩ := faceInProof p W D S U lam m hU hI ok o ho ι c u Za N N' hcoImpl hred hunif hNu hNdImpl
      hMulEqDivMulLeSelf lamHunif_5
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
    rw [← mulLeAdd, RuleZeroHomTheory.matrixEqZMod hAevalIffEval.2 hHunifIdentity L hL1Impl, heImpl, S.finsuppIdentity_3 ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, submoduleZMod_20, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [ResidueGeometry.polynomialIdentityIdentity_2 hle, ResidueGeometry.polynomialIdentityIdentity hle, ResidueGeometry.polynomialIdentityEqZMod hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) = t := rfl
  have hx : AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (adjoinRoot D u)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (adjoinRoot D u)) • ξ V finsuppStrictBound e)
        (ξ V (matrixInProof_90 true u finsuppStrictBound) e) :=
      hN.2 finsuppStrictBound e u (matrixFinrank_2 _)
    have hscImpl : matrixInProof_90 true u finsuppStrictBound = matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [matrixInProof_90, hw0, matrixFinrank, htu, mul_comm]
    rw [hscImpl, ← hint, hy] at h
    exact h
  have hx' : AtTopCondition_2 p (fun D => subgroupSub (N'.tor p D (adjoinRoot D u⁻¹)) • S.G (gam U)
      (o + 1) (o + 1)
      (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (finiteIndexInProof V' (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : AtTopCondition_2 p (fun D => subgroupSub (N'.tor p D (adjoinRoot D u⁻¹)) • finiteIndexInProof V' finsuppStrictBound e')
        (finiteIndexInProof V' (matrixInProof_90 false u⁻¹ finsuppStrictBound) e') :=
      hN'.2 finsuppStrictBound e' u⁻¹ (matrixFinrank_2 _)
    have hfr : OrthonormalCondition (matrixInProof_90 false u⁻¹ finsuppStrictBound) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [matrixInProof_90, hw0, matrixFinrank, htu, ht] at this
    have hunit : finiteIndexInProof V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * matrixInProof_90 false u⁻¹ finsuppStrictBound α l) e' =
        finiteIndexInProof V' (matrixInProof_90 false u⁻¹ finsuppStrictBound) e' := hAevalIffEval.2.unit V' (matrixInProof_90 false u⁻¹ finsuppStrictBound) e'
            (fun _ => WittVector.teichmuller p t) hHunifIdentity hfr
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

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def PrimeNeZeroCondition_66 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
      (ξ : SubmoduleZModCarrier W n) (κ : ℝ)
    (Z X : MixedSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatrixZModCondition W.M), BaseSubmoduleZModBotData ζ ξ κ → BaseSubmoduleZModRuleData ζ ξ →
    IsUniformLocal (fun ω b => submoduleZMod_20 Z X 0 b ω) → (∀ z, MatrixSubfieldCondition ζ ξ (submoduleZMod_20 Z X z) false (L z)) →
    ZModTorCondition ξ (submoduleZMod_20 Z X 0) L

def PrimeNeZeroCondition_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n)
    (V : Bool → MixedSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatrixZModCondition W.M), p ≠ 2 → BaseSubmoduleZModRuleData ζ ξ →
    IsUniformLocal (fun ω b => V b ω) → ZModTorCondition ξ V L → ZModMatrixFinrankCondition ξ V L

def PrimeNeZeroCondition_60 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (m : ℕ) (ζ : BotStepLinesCases W (m + 1))
      (ξ : SubmoduleZModCarrier W (m + 1))
    (V : Bool → MixedSampleSpace → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → MatrixZModCondition W.M), BaseSubmoduleZModRuleData ζ ξ →
    IsUniformLocal (fun ω b => V b ω) → ZModMatrixFinrankCondition ξ V L → ∀ (z y : WittVectorSubfieldCarrier p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittVectorSubfieldCarrier p, (WittVector.frobenius)^[D + m] x = z →
        CondSuccCondition (subgroupSub (ofFnTorUnits L D x) • ξ V (matrixFinrank y) a) (ξ V (matrixFinrank (y + z)) a) (c / (p : ℝ) ^ D)

def LamSubfieldCondition_2 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p))
      (X : SubfieldActSubgroupZModModulesData o Ω (weightInner p (gam U) (gam U)))
    (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), LamGamCondition S U lam o ξ →
    (∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
    IsUniformLocal (fun ω b => submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 b ω) ∧
    ∀ z, MatrixSubfieldCondition (S.gramEqDet (gam U) (o + 1)) ξ
        (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) z) false
      ((X.finsuppEqAdd z).map hφ)

def LamSubfieldCondition_3 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p))
      (X : SubfieldActSubgroupZModModulesData o Ω (weightInner p (gam U) (gam U)))
    (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), LamGamCondition S U lam o ξ →
    (∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) →
    ((X.finsuppEqAdd 0).map hφ).up =
      ξ (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0) (matrixFinrank 0)
          (Pi.single ((), Fin.last o) 1)

def LamGamCondition_5 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ finiteIndexInProof, LamGamCondition S U lam o finiteIndexInProof) → (LamSubmoduleCondition_2 S U lam m fun _ => True) →
      GamLamCondition S U lam →
    ∀ ξ, LamGamCondition S U lam m ξ → SubmoduleZModCondition_8 (S.gramEqDet (gam U) (m + 1)) ξ (weightInner p (gam U) (gam U))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

theorem lamGt_19 (faceInProof : PrimeNeZeroCondition_66) (zMod_57 : PrimeNeZeroCondition_64)
    (product : PrimeNeZeroCondition_60) (levels : LamSubfieldCondition_2) (base : LamSubfieldCondition_3) :
    PrimeNeZeroCondition_3 fun S U lam _ => GamLamCondition S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨valuationIdentity_2, subMembership⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := faceInProof p W (o + 1) _ ξ _ (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o))
      (fun y => (X.finsuppEqAdd y).map hφ)
    hξ.2 hξ.1.1 valuationIdentity_2 subMembership
  have subfieldInProof_2 := zMod_57 p W (o + 1) _ ξ _ _ odd hξ.1.1 valuationIdentity_2 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 valuationIdentity_2 subfieldInProof_2 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem lamFull_3 (faceInProof : PrimeNeZeroCondition_66) (zMod_57 : PrimeNeZeroCondition_64)
    (product : PrimeNeZeroCondition_60) (levels : LamSubfieldCondition_2) (base : LamSubfieldCondition_3)
    (ackGt_2 : LamGamCondition_5) :
    LamGamCondition_2 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact ackGt_2 p W Dg S U lam m hU hI ok full agree
    (lamGt_19 faceInProof zMod_57 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_66

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def matrixInProof_259 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem submoduleZModEqMatrix_2 (Z X : MixedSampleSpace → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    submoduleZMod_20 Z X z = fun α ω => ∑ β, ((matrixInProof_259 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * submoduleZMod_20 Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [submoduleZMod_20, matrixInProof_259]
  ring

omit [Fact p.Prime] in
theorem submoduleZModGt_6 {Z X : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal fun ω b => submoduleZMod_20 Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    IsUniformLocal fun ω b => submoduleZMod_20 Z X z b ω :=
  h.surjectiveHasRightInverse fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, submoduleZMod_20, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem coeffBasisFun {w : Matrix Unit Bool (WittVectorSubfieldCarrier p)} (h : (w () false).coeff 0 ≠ 0) :
    OrthonormalCondition w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem matrixFinrank_2 (y : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank y) :=
  coeffBasisFun (by simp [matrixFinrank])

omit [NeZero p] in
theorem matrixFinrankIdentity_3 (r : ℤ) (s : WittVectorSubfieldCarrier p) :
    matrixFinrank s * (matrixInProof_259 r).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixFinrank ((r : WittVectorSubfieldCarrier p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixFinrank, matrixInProof_259]
  ring

end PrimeNeZeroCondition_66

open PrimeNeZeroCondition_66 in
theorem pullSubmoduleZMod : PrimeNeZeroCondition_66 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have mvPolynomialEval_44 := submoduleZModGt_6 hU z
  have pull : ∀ s, ξ (submoduleZMod_20 Z X z) (matrixFinrank s) a =
      ξ (submoduleZMod_20 Z X 0) (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + s)) a := by
    intro s
    have e := hF.pull (submoduleZMod_20 Z X 0) (matrixInProof_259 (z.val : ℤ)) (matrixFinrank s) a hU
      (by rw [submoduleZModEqMatrix_2 Z X z] at mvPolynomialEval_44; exact mvPolynomialEval_44) (matrixFinrank_2 s)
    rw [← submoduleZModEqMatrix_2, matrixFinrankIdentity_3] at e
    simpa using e
  have hframe : OrthonormalCondition (matrixInProof_90 false t (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p)))) :=
    coeffBasisFun (by simp [matrixInProof_90, matrixFinrank])
  have e1 : ξ (submoduleZMod_20 Z X 0) (matrixFinrank y) a =
      ξ (submoduleZMod_20 Z X z) (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (submoduleZMod_20 Z X 0) (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + WittVector.teichmuller p
      ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) *
      (y - (z.val : WittVectorSubfieldCarrier p)))) a = ξ (submoduleZMod_20 Z X z)
          (matrixInProof_90 false t (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p)))) a := by
    rw [← pull, ← hF.unit (submoduleZMod_20 Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) mvPolynomialEval_44 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [matrixInProof_90, matrixFinrank, ← mul_assoc, ← map_mul]
    · simp [matrixInProof_90, matrixFinrank]
  have h := (hL z).2 _ a t (matrixFinrank_2 (y - (z.val : WittVectorSubfieldCarrier p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry)

namespace PrimeNeZeroCondition_64

theorem hcFilterUpwardsGt {p : ℕ} {L : Type} [CompleteRankLattice L] {e f : ℕ → subgroupInProof_17 L} {x : ℕ → L2Filtration L}
    {y z : L2Filtration L}
    (h : AtTopCondition_2 p (fun D => e D • x D) y) (h' : AtTopCondition_2 p (fun D => f D • y) z) :
    AtTopCondition_2 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem wittVectorIdentity_42 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PrimeFieldClosure p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PrimeFieldClosure p) * WittVector.teichmuller p (-1 : PrimeFieldClosure p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : WittVectorSubfieldCarrier p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : PrimeFieldClosure p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (PrimeFieldClosure p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem adjoinRootIdentity_3 (D : ℕ) : adjoinRoot D (-1 : (PrimeFieldClosure p)ˣ) = -1 :=
  Units.ext (by simp [adjoinRoot])

variable {W : ResidueGaussianGeometry p} {n : ℕ}

theorem torUnitsEqTor (L : ZMod (p ^ n) → MatrixZModCondition W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (PrimeFieldClosure p)ˣ) :
    subgroupSub (torUnits L D w (subfieldInProof_7 D (u : PrimeFieldClosure p))) =
      subgroupSub ((L 0).tor p D (adjoinRoot D u⁻¹)) * subgroupSub ((L (w * 2⁻¹)).tor p D (adjoinRoot D (-1))) *
        subgroupSub ((L 0).tor p D (adjoinRoot D (-1))) * subgroupSub ((L 0).tor p D (adjoinRoot D u)) := by
  have h : subfieldInProof_7 D (u : PrimeFieldClosure p) ≠ 0 := (adjoinRoot D u).ne_zero
  have hu : Units.mk0 (subfieldInProof_7 D (u : PrimeFieldClosure p)) h = adjoinRoot D u := Units.ext rfl
  have hi : adjoinRoot D u⁻¹ = (adjoinRoot D u)⁻¹ := map_inv (Units.map _) u
  unfold torUnits
  simp only [h, ↓reduceDIte]
  rw [hu, torZMod, hi, adjoinRootIdentity_3]
  simp only [map_mul, map_inv, mul_assoc]

end PrimeNeZeroCondition_64

open PrimeNeZeroCondition_64 in
theorem hruleOfForall : PrimeNeZeroCondition_64 := by
  intro p _ _ W n ζ ξ V L hp hrule hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : subfieldInProof_7 D (0 : PrimeFieldClosure p) = 0 := map_zero _
    beta_reduce
    simp only [root, torUnitsEqOne, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        add_zero]
    exact CondSuccCondition.reflImpl _ le_rfl
  · set u := Units.mk0 t ht
    have step := hcFilterUpwardsGt (hcFilterUpwardsGt
        (hcFilterUpwardsGt (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : PrimeFieldClosure p) from rfl, torUnitsEqTor, mul_smul, mul_smul, mul_smul]
    · have hframe : OrthonormalCondition (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittVectorSubfieldCarrier p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixFinrank] at h1
      refine hrule.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixFinrank]
      · simp only [matrixFinrank, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              wittVectorIdentity_42 hp]
        rw [show (u : PrimeFieldClosure p) = t from rfl]
        have hTT : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : WittVectorSubfieldCarrier p) ^ n ∣ (w.val : WittVectorSubfieldCarrier p) - 2 * ((w * 2⁻¹).val : WittVectorSubfieldCarrier p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (WittVectorSubfieldCarrier p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTT

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end
