import P.AbcPolynomialMethod.DerivativeIdealElimination.Factorial
import P.AbcPolynomialMethod.WittCoordinatePolynomials.RatFuncWittVector
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeWittVectorCondition_27 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    Pt.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (finrankIdentityDep p K m θ e) =
      WittVectorDegrees.arithmeticActionImpl (matrixInProof_236 θ)
        ![Pt.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (aevalIdentity p (depInProof 3 (m + 1)) K) 1 ^ e *
            Pt.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (aevalIdentity p (depInProof 3 (m + 1)) K) 2,
          Pt.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (aevalIdentity p (depInProof 3 (m + 1)) K) 0]

def PrimeCharPCondition_93 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : idealMvPowerSeries K (depInProof 2 (m + 1))),
    WittVectorDegrees.elimInProof_2 (fun v => matrixInProof_236 (θ v)) m μ₁ μ₂ T (rename (fun v : elimInr (depInProof 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))),
      a ∈ (ev K _ (finrankIdentityDep p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * XNeZeroWeightTheory.wt p I ≤ a (succPos m)

def PrimeFinsuppCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))),
    asIdealEqP p 1 a = (Finsupp.weight (WittVectorDegrees.depInProof_15 p) (a.mapDomain fun v : elimInr (depInProof 2 (m + 1)) => v.1) :
            ℝ) / (p : ℝ) ^ m

def ArithmeticMonicConditionCondition : Prop := ∀ q c m l : ℕ, PrimeCharPCondition_50 2 q c m l → PrimeInfiniteCondition q (c + 2) m l

end Arithmetic.BinaryForms.MonicCondition

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeWittVectorCondition_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))),
    P ∈ submoduleInProof_78 p K m θ r l T s → 2 * (m + 1) * asIdealEqP p 1 I ≤ T →
        D p K I P ∈ submoduleInProof_78 p K m θ r l T (s + 1)

def PrimeWittVectorCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))), P ∈ submoduleInProof_78 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : idealMvPowerSeries K (depInProof 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ submoduleInProof_78 p K m θ r l T s ∧
        P₁ ∈ submoduleDep_2 p _ K 1 γ

def FactorialCondition : Prop :=
  ∀ q s m l κ : ℕ, PrimeInfiniteCondition q s m l → PrimeCharPCondition_31 m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    PrimeInfiniteCondition_2 q (s + 1) l m κ

end Arithmetic.BinaryForms.MonicCondition

end

end

section

namespace Arithmetic.BinaryForms.MonicCondition

theorem zeroLe (hA : ArithmeticMonicConditionCondition) (hC : FactorialCondition)
    (naturalInProof_51 : ∀ q l : ℕ, PrimeCharPCondition_50 2 q (arithmeticMonicCondition_3 q) (sizeDepthFactorial q l) l)
    (naturalInProof_54 : ∀ m N : ℕ, 2 * m + 3 ≤ N → PrimeCharPCondition_31 m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    IhCasesCondition q (arithmeticMonicCondition q) (sizeDepthFactorial q) (arithmeticMonicCondition_5 q) := fun l =>
  hC q (arithmeticMonicCondition_3 q + 2) (sizeDepthFactorial q l) l (arithmeticMonicCondition_5 q l)
      (hA q (arithmeticMonicCondition_3 q) (sizeDepthFactorial q l) l (naturalInProof_51 q l))
    (naturalInProof_54 _ _ (by nlinarith [Nat.zero_le ((sizeDepthFactorial q l + 1) ^ 2 * (l + arithmeticMonicCondition_3 q))]))

end Arithmetic.BinaryForms.MonicCondition

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_27

theorem wittVectorIdentity_121 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end PrimeWittVectorCondition_27

theorem finCasesArithmeticAction : PrimeWittVectorCondition_27 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [finrankIdentityDep, matrixInProof_236, WittVectorDegrees.arithmeticActionImpl, WittVectorDegrees.coeffEqSupport, Matrix.mulVec, dotProduct, Pt.map,
        Fin.sum_univ_two]
  · simp [finrankIdentityDep, matrixInProof_236, WittVectorDegrees.arithmeticActionImpl, WittVectorDegrees.coeffEqSupport, Matrix.mulVec, dotProduct, Pt.map,
        Fin.sum_univ_two,
      PrimeWittVectorCondition_27.wittVectorIdentity_121]
    ring

end Arithmetic.BinaryForms.MonicCondition

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeCharPCondition_93

theorem mulEqOne_70 {A : Type} [CommRing A] (θ : A) :
    matrixInProof_236 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_236]

end PrimeCharPCondition_93

theorem infiniteOfInjective (hF : PrimeWittVectorCondition_27) : PrimeCharPCondition_93 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (XNeZeroWeightTheory.IdealIndRenameBindData K m) :=
    Infinite.of_injective _ (algebraMap K (XNeZeroWeightTheory.IdealIndRenameBindData K m)).injective
  refine XNeZeroWeightTheory.mLeSuccPos ?_ ha
  have hNeInProof : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : elimInr (depInProof 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : elimInr (depInProof 3 (m + 1)) => w.1.1) h)
  rw [subfieldIdentity, hF p K m _ (XNeZeroWeightTheory.polynomialMapAlgHom K m) (θ v) e]
  refine XNeZeroWeightTheory.polynomialDvdArithmeticAction hP v (PrimeCharPCondition_93.mulEqOne_70 (θ v)) he ?_ ?_ ?_ I
  · rw [XNeZeroWeightTheory.aevalIdentityEqSuccPos_3]; exact XNeZeroWeightTheory.succPosEqPolynomial
  · rw [XNeZeroWeightTheory.aevalIdentityEqSuccPos_3]; exact XNeZeroWeightTheory.evalNeZero_16 (hNeInProof 2 (by decide))
  · rw [XNeZeroWeightTheory.aevalIdentityEqSuccPos_3]; exact XNeZeroWeightTheory.evalNeZero_16 (hNeInProof 0 (by decide))

end Arithmetic.BinaryForms.MonicCondition

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem castNeZeroOut : PrimeFinsuppCondition := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WittVectorDegrees.depInProof_15, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp

end Arithmetic.BinaryForms.MonicCondition

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem mulLeMulRightSupp (hL : PrimeCharPCondition_93) (hD : PrimeFinsuppCondition) : ArithmeticMonicConditionCondition := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => matrixInProof_236 (θ v))
  obtain ⟨Q, rfl⟩ := XNeZeroWeightTheory.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Impl : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [submoduleInProof_78, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨depIffSupport.2 fun a ha => ?_, fun v e he torsionPoints_2 => ?_⟩
  · have hinj : Function.Injective fun v : elimInr (depInProof 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [submoduleInProof_85, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Impl (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWeightTheory.sumIdentity_14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic.BinaryForms.MonicCondition

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_15

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem addMembership_28 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (h : P ∈ submoduleInProof_85 p K m θ e g) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    D p K I P ∈ submoduleInProof_85 p K m θ e (g - (e + m + 1) * asIdealEqP p 1 I) := by
  simp only [submoduleInProof_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, mulEqDepIdentity, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdegImpl : asIdealEqP p 1 L = asIdealEqP p 1 J + asIdealEqP p 1 I := by
    have htwImpl : mapDomainEqDegree p L = mapDomainEqDegree p J + mapDomainEqDegree p I := by simpa using hL
    simp only [depIdentity, htwImpl, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [submoduleInProof_101, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [hdegImpl]; ring

end PrimeWittVectorCondition_15

open PrimeWittVectorCondition_15 in
theorem degreeNonnegZeroLeOne : PrimeWittVectorCondition_15 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [submoduleInProof_78, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, hvImpl⟩ := hP
  refine ⟨?_, fun v e he torsionPoints_2 => ?_⟩
  · have h := depMembership I hd
    rw [depIffSupport] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := addMembership_28 (hvImpl v e he torsionPoints_2) I
    simp only [submoduleInProof_85, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have hJImpl := h J
    rw [submoduleInProof_101, mem_restrictSupport_iff] at hJImpl ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ hJImpl ha)
    have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ 2 * (m + 1) * e * asIdealEqP p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * asIdealEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end Arithmetic.BinaryForms.MonicCondition

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace FactorialCondition

theorem addLePow_13 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end FactorialCondition

theorem supportNonemptySubmod : ∀ (_ : PrimeWittVectorCondition_15) (_ : PrimeWittVectorCondition_2), FactorialCondition := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupport.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [depIffSupport_2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hCardEqPowMem⟩ := hκ p hp K P₁ γ h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSubmodule hγ (grpOverMemSubmoduleDep (fun _ => Nat.succ_pos m) hh) hCardEqPowMem)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have valuationSubringInProof_116 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact FactorialCondition.addLePow_13 hIc)
  simpa using valuationSubringInProof_116

end Arithmetic.BinaryForms.MonicCondition

end

end

section

namespace Arithmetic.BinaryForms.MonicCondition

def ArithmeticMonicConditionCondition_5 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ arithmeticMonicCondition_2 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((arithmeticMonicCondition_2 q + 1) * 2) ≤
      2 ^ arithmeticMonicCondition_4 q

end Arithmetic.BinaryForms.MonicCondition

end

section

namespace Arithmetic.BinaryForms.MonicCondition

namespace ArithmeticMonicConditionCondition_5

theorem addLeLog_4 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end ArithmeticMonicConditionCondition_5

theorem unfoldMulLeMulLeft : ArithmeticMonicConditionCondition_5 := by
  intro q
  have h := ArithmeticMonicConditionCondition_5.addLeLog_4 q
  unfold arithmeticMonicCondition_2 arithmeticMonicCondition_4
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end Arithmetic.BinaryForms.MonicCondition

end
