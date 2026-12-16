import P.AbcRelativeForms.TowerExponentBounds.TowerFactorialCondition
import P.ArithmeticVariants.UniformEffectiveAlgebra.Index
import P.ArithmeticVariants.UniformEffectiveAlgebra.Point
import P.ArithmeticVariants.UniformEffectiveAlgebra.CoeAevalEqEval
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
import P.AbcRelativeForms.EtaleCharts.Telescope

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm
open Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra (coeAevalEqEval)
open Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra.PrimeWittVectorCondition (aevalIdentity_15 algebraMapEqMvPolynomial algebraMapGt_3)
open Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory
  (pderivMapMvPolynomialGt filterUniv arithmeticOne)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open AbcStatement (ht)
open Height

namespace ArithmeticRelativeFormCondition_6

attribute [-instance] HahnSeries.powerSeriesAlgebra

def powerSeriesHahnSeries (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

def pointLaurentSeries (k : Type) [Field k] : PointImpl (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (powerSeriesHahnSeries k).symm.toRingHom

variable {k : Type} [Field k]

theorem hahnSeriesEqPowerSeries_3 (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (pointLaurentSeries k).A ∧
      (pointLaurentSeries k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (pointLaurentSeries k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (pointLaurentSeries k).A) = powerSeriesHahnSeries k f := rfl
  simp only [PointImpl.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((powerSeriesHahnSeries k).symm (powerSeriesHahnSeries k f)) = _
  rw [RingEquiv.symm_apply_apply]

theorem algebraMapEqR_2 (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (pointLaurentSeries k).A ∧
      (pointLaurentSeries k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.algebraMap_apply]
    rfl
  rw [h]
  simpa using hahnSeriesEqPowerSeries_3 (PowerSeries.C r)

theorem aevalIdentity_307 {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem hahnSeriesEqAlgebraMap_2 (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

theorem addBound_374 {b : ℕ} {G G' : ℕ → ℕ} (h : GrowthSteps.MatrixTranslateIsSymmPhaseCases b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, hcastInProof⟩, h9Impl⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := hcastInProof y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [arithmeticInProof] at h1
    omega
  have hidImpl : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have pointsInProof_17 : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le hidImpl 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := h9Impl x
  omega

theorem aevalEqZero_60 {d : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (hvImpl : UnivDerivationCondition 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = derivationInProof_2 c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [Arithmetic.One.pderivEqAeval_2, aevalIdentity_15]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := hvImpl.2 b i hi
  calc ∑ l, c' b * v b l * derivationInProof_2 c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, derivationInProof_2 c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem heightInProof_17 {b : ℕ} {G G' : ℕ → ℕ} (hstepImpl : GrowthSteps.MatrixTranslateIsSymmPhaseCases b G G')
    (hetale : CharZeroMvPolynomialCondition_4 b G)
    [NumberField k] {d g : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.CardNatAbsCondition g) (ofPowerSeriesInProof : LamAevalCondition 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (hzeroImpl : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : Bounded g f) (hfaImpl : aeval a f = 0) (hAevalNeZero_6 : aeval γ f ≠ 0) :
    MvPolynomialAevalCondition_2 (G' g) (G' g * heightImpl c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with hDerivativeEqPow
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    hahnSeriesEqAlgebraMap_2
  have hAlgebraMapIdentity_148 : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with truncateInProof_7
  have hx' : ∀ l, x' l ∈ (pointLaurentSeries k).A ∧ (pointLaurentSeries k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hahnSeriesEqPowerSeries_3 (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := aevalIdentity_15 (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [algebraMapEqMvPolynomial, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (hzeroImpl i hi)
    rw [map_zero, aevalIdentity_307 ψ hψ] at h
    rw [← key]
    exact h
  have het : AevalPderivCondition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    pderivMapMvPolynomialGt _ c 𝓛.R x'
      (algebraMapGt_3 (pointLaurentSeries k) c 𝓛.R a x' algebraMapEqR_2 hx' hzero' ofPowerSeriesInProof)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, hMvPolynomialIdentity_21⟩ := hetale g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (MvPolynomialBoundedDegreeCondition.boundedDegreeRename hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, aevalIdentity_307 ψ hAlgebraMapIdentity_148]
  rw [hy] at hMvPolynomialIdentity_21
  have hyA := hahnSeriesEqPowerSeries_3 (aeval γ f)
  have hyv : (pointLaurentSeries k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, aevalIdentity_307 (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact hfaImpl
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    hAevalNeZero_6 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := filterUniv coeAevalEqEval (pointLaurentSeries k) algebraMapEqR_2
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv hMvPolynomialIdentity_21
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hPolynomialDvdG := addBound_374 hstepImpl g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast hPolynomialDvdG
  refine arithmeticOne hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * heightImpl c := rfl

end ArithmeticRelativeFormCondition_6

open ArithmeticRelativeFormCondition_6 in
theorem inlInr_28 : ArithmeticRelativeFormCondition_6 := by
  intro lmulCharpoly_4 b G G' hstepImpl _ hetale k _ _ d g N 𝓛 c a v ξ hdb hsize ofPowerSeriesInProof htan hξ
  classical
  by_cases hrel : MvPolynomialAevalCondition_2 (G' g) (G' g * heightImpl c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, hzeroImpl⟩ := lmulCharpoly_4 k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) ofPowerSeriesInProof (aevalEqZero_60 htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra hNeInProof
  exact hrel (heightInProof_17 hstepImpl hetale hdb hsize ofPowerSeriesInProof γ (fun l => (hγ l).1) hzeroImpl (hξ i)
    hi hNeInProof)

end Arithmetic.RelativeForm
