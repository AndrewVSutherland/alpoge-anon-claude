module

public import P.GaloisReductionEstimates.FiltrationReduction.MonotoneGt
public import P.IntegralSubmoduleSystems.IntegralModelReduction.SupportMonomialEqMatrix
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.RationalPointApproximation.TruncationBounds.SupportMonomialEqRed
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqFam
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
public import P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem comapSubmoduleEqAdd {K : Type} [CommRing K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A : M.Sub ι) (L : M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (A ⊓ L.comap t) = FiniteMassSubmoduleSystem.rank A - FiniteMassSubmoduleSystem.rank (A.map t) + FiniteMassSubmoduleSystem.rank (A.map t ⊓ L) := by
  have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t (A ⊓ L.comap t)
  have h2 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t A
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_2] at h1
  have h3 : A ⊓ L.comap t ⊓ SubmoduleSystem.Sub.comap t ⊥ = A ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (SubmoduleSystem.Sub.monotoneSetoid t bot_le)]
  rw [h3] at h1
  linarith

theorem matrixBound_43 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (matrixInProof_66 g q e) ≤ 𝔟.supportMemIdeal g q := by
  have hF : IsUnit (symPowMatrix g e).det := isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e)
  have h1 : (symPowMatrix g e)⁻¹ * symPowMatrix g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : symPowMatrix g e * (symPowMatrix g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold matrixInProof_66
  rw [← SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.comapSubmoduleIdentity h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix g e)).map (trunc K q e)) e

theorem toFInProof_12 {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem redBound_10 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : M.Sub κ)
    (L : M.Sub κ') : Z.red (A ⊓ L.comap (toF t)) ≤ Z.red A ⊓ (Z.red L).comap (t.map ι) := by
  refine le_inf (Z.red.mono inf_le_left) ((SubmoduleSystem.Sub.galoisConnectionSub_2 _).le_iff_le.1 ?_)
  refine (Z.polynomialIdentityBound t _).trans (Z.red.mono ?_)
  exact (SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans ((SubmoduleSystem.Sub.galoisConnectionSub_2 _).l_u_le L)

theorem toFLeMatrix_2 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {z : M.F} {n : ℕ} (hz : IsIntegerStepWithin z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    𝔟.matrixLimUnder (toF g) z n ≤ (Z.resInProof_4 𝔟).matrixLimUnder (toZeroMatrix x) (Z.resInProof z) n + Z.valuationIdentity 𝔟 x q := by
  have hHcoordEachIdentity := toFInProof_12 (𝔽 := 𝔽) hg
  obtain ⟨-, hrk, -, -⟩ := Z.resIdentity_11 h
  have hL : Z.red (mulEqPrime z n) = mulEqPrime (Z.resInProof z) n := (Z.supportMonomialEqRed z n).symm
  have key : ∀ e, FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (toF g) (2 * n) ⊓ mulEqPrime z n) ≤
      FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (toF g) (2 * n)) +
        FiniteMassSubmoduleSystem.rank (M := R) ((Z.resInProof_4 𝔟).supportMemIdeal (toZeroMatrix x) (2 * n) ⊓ mulEqPrime (Z.resInProof z) n) -
        FiniteMassSubmoduleSystem.rank (M := R) ((Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix x) (2 * n) e)) := by
    intro e
    set t : Matrix (Fin (2 * n)) (Fin e) O := trunc O (2 * n) e * symPowMatrix g.adjugate e with ht
    have hj : matrixInProof_66 (toF (𝔽 := 𝔽) g) (2 * n) e = toF t := supportMonomialMatrix_3 hg (2 * n) e
    have hjb : matrixInProof_66 (toZeroMatrix x) (2 * n) e = t.map ι := by
      rw [← hgx]; exact supportMonomialIdentity_7 ι hg (2 * n) e
    have e1 := comapSubmoduleEqAdd (toF (𝔽 := 𝔽) t) (𝔟.b e) (mulEqPrime z n)
    have e2 : FiniteMassSubmoduleSystem.rank (𝔟.b e ⊓ (mulEqPrime z n).comap (toF t)) ≤
        FiniteMassSubmoduleSystem.rank (M := R) (Z.red (𝔟.b e) ⊓ (mulEqPrime (Z.resInProof z) n).comap (t.map ι)) := by
      rw [← Z.finrankBoundPolynomialIdentity (𝔟.b e ⊓ (mulEqPrime z n).comap (toF t)), ← hL]
      exact FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (Z.redBound_10 t _ _)
    have e3Impl := comapSubmoduleEqAdd (t.map ι) (Z.red (𝔟.b e)) (mulEqPrime (Z.resInProof z) n)
    have hsub : (Z.red (𝔟.b e)).map (t.map ι) ≤ (Z.resInProof_4 𝔟).supportMemIdeal (toZeroMatrix x) (2 * n) := by
      rw [← hjb]
      exact (le_iSup (fun e => (Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix x) (2 * n) e)) e).trans
        (Z.resSubLeRes h x (2 * n))
    have e4 : FiniteMassSubmoduleSystem.rank (M := R) ((Z.red (𝔟.b e)).map (t.map ι) ⊓ mulEqPrime (Z.resInProof z) n) ≤
        FiniteMassSubmoduleSystem.rank (M := R) ((Z.resInProof_4 𝔟).supportMemIdeal (toZeroMatrix x) (2 * n) ⊓ mulEqPrime (Z.resInProof z) n) :=
      FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (inf_le_inf_right _ hsub)
    have e5 := Z.finrankBoundPolynomialIdentity (𝔟.b e)
    have hX : (𝔟.b e).map (toF t) ≤ 𝔟.supportMemIdeal (toF g) (2 * n) := by
      rw [← hj]; exact matrixBound_43 𝔟 hHcoordEachIdentity (2 * n) e
    have hm := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf ((𝔟.b e).map (toF t)) (𝔟.supportMemIdeal (toF g) (2 * n) ⊓ mulEqPrime z n)
    have h7 : (𝔟.b e).map (toF t) ⊓ (𝔟.supportMemIdeal (toF g) (2 * n) ⊓ mulEqPrime z n) =
        (𝔟.b e).map (toF t) ⊓ mulEqPrime z n := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have h8Impl : FiniteMassSubmoduleSystem.rank ((𝔟.b e).map (toF t) ⊔ (𝔟.supportMemIdeal (toF g) (2 * n) ⊓ mulEqPrime z n)) ≤
        FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (toF g) (2 * n)) := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - FiniteMassSubmoduleSystem.rank (M := R) ((Z.red (𝔟.b e)).map (matrixInProof_66 (toZeroMatrix x) (2 * n) e))
    rw [hjb]
    linarith
  have hlim := (Z.filterGt 𝔟 x (2 * n)).const_sub
    (FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (toF g) (2 * n)) +
      FiniteMassSubmoduleSystem.rank (M := R) ((Z.resInProof_4 𝔟).supportMemIdeal (toZeroMatrix x) (2 * n) ⊓ mulEqPrime (Z.resInProof z) n))
  have hJImpl := ge_of_tendsto' hlim key
  have hMulIdentityIdentity := SaturatedFamily.mulIdentity_17 𝔟 hHcoordEachIdentity (2 * n)
  have hom : Z.valuationIdentity 𝔟 x (2 * n) ≤ Z.valuationIdentity 𝔟 x q := Z.monotoneGtValuationIdentity h x hq
  unfold SaturatedFamily.matrixLimUnder
  unfold valuationIdentity at hom
  rw [hrk]
  unfold valuationIdentity
  push_cast at hMulIdentityIdentity hom ⊢
  linarith

theorem toFLeMatrix (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x) {z : M.F} {n : ℕ} (hz : IsIntegerStepWithin z n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.matrixLimUnder (toF g) z n ≤ (Z.stepRes c).matrixLimUnder (toZeroMatrix x) (Z.resInProof z) n + Z.ValuationLamCondition c x q := by
  have hHcoordEachIdentity := toFInProof_12 (𝔽 := 𝔽) hg
  have hdx : (toZeroMatrix x).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hz' := Z.supportMonomialRes_2 hz
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).matrixLimUnder (toF g) z n - if a < 0 then z.firstMoment else 0 :=
    AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => 𝔟.matrixLimUnder (toF g) z n)
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hHcoordEachIdentity hz, ValBotLintegralLiminfLeTheory.matrixEqZero_16])
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hHcoordEachIdentity hz, L2Filtration.topIdentity_3])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.stepRes c).step a).matrixLimUnder (toZeroMatrix x) (Z.resInProof z) n - if a < 0 then (Z.resInProof z).firstMoment else 0 :=
    AntiSumRangeSuccTheory.integrableGtStep_4 (Z.stepRes c) (fun 𝔟 => 𝔟.matrixLimUnder (toZeroMatrix x) (Z.resInProof z) n)
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hdx hz', ValBotLintegralLiminfLeTheory.matrixEqZero_16])
      (by rw [AntiSumRangeSuccTheory.constEqMatrix hdx hz', L2Filtration.topIdentity_3])
  have hO := Z.integrableGtValuationIdentity c x q
  have hm : (Z.resInProof z).firstMoment = z.firstMoment := (Z.resIdentity_2 z).1
  have hptImpl : ∀ a, ((c.step a).matrixLimUnder (toF g) z n - if a < 0 then z.firstMoment else 0) ≤
      (((Z.stepRes c).step a).matrixLimUnder (toZeroMatrix x) (Z.resInProof z) n - if a < 0 then (Z.resInProof z).firstMoment else 0) +
        Z.valuationIdentity (c.step a) x q := by
    intro a
    have hs := Z.toFLeMatrix_2 (c.deg a) hg hgx hz hq
    have hst : (Z.stepRes c).step a = Z.resInProof_4 (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.matrixLimUnder (toF g) z n = ∫ a, ((c.step a).matrixLimUnder (toF g) z n - if a < 0 then z.firstMoment else 0) := rfl
    _ ≤ ∫ a, ((((Z.stepRes c).step a).matrixLimUnder (toZeroMatrix x) (Z.resInProof z) n -
          if a < 0 then (Z.resInProof z).firstMoment else 0) + Z.valuationIdentity (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) hptImpl
    _ = (Z.stepRes c).matrixLimUnder (toZeroMatrix x) (Z.resInProof z) n + Z.ValuationLamCondition c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
