import P.MixedShimuraVarieties.MixedShimuraData.EvalEqZero
import P.MixedShimuraVarieties.MixedShimuraData.FrameIsForm
import P.MixedShimuraVarieties.DatumProducts.MatrixSubmoduleCompletionCondition
import P.SiegelModularVarieties.SiegelSpaceAction.SubringMap
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant3
import P.MixedShimuraVarieties.DatumProducts.CompOfEqSumDotProduct
import P.PureShimuraBounds.ZariskiClosureBounds.Vright

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimuraBounds.SubalgebraEndFilterRelData
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimura.ModelSequenceOfBlowupsCondition Set Filter MvPolynomial
open SiegelOptimalBounds (SubfieldWittVectorCondition)
theorem matrixInProof_845 (n δ : ℕ) : {χ : MatrixMvPolynomialCondition n ℚ | matrixInProof_38 δ χ}.Finite := Finite.pi' fun _ => (((finite_Icc (-δ : ℤ) δ).prod (finite_le_nat δ)).preimage
  (f := fun q : ℚ => (q.num, q.den)) fun _ _ _ _ e => Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e)).subset
    fun q (u : q.num.natAbs ≤ δ ∧ q.den ≤ δ) => ⟨⟨show _ ≤ q.num by omega, show q.num ≤ _ by omega⟩, u.2⟩
theorem coreConditionForAllData (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (zilberPinkConjectureEqToL : IsAlgClosedDenCondition) (auImpl : SubfieldCountableCondition) (ch : RangeAdjoinCondition) (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition)
    (he : PureShimuraBounds.K.MatrixMvPolynomialCondition_9) : MonotoneConstantFamilyCondition := fun n D μ₀ h₀ g r B 𝔲 e M κ _ θ Γ lm gp => by
  obtain ⟨M0, M3Impl, ⟨c, hMinpolyIdentityPar, valuationLtOne⟩, hBaseInProof_4, b⟩ := lm.subMembership
  obtain ⟨𝒯, minpolyIdentity⟩ := lm.mod
  obtain ⟨B₀, k₀, χ₀, E, K⟩ := SeparatingForms.centerInvariant y.cone ch auImpl h₀
  have top : existsSurjectiveMapRingHom D μ₀ ⊤ = hermitianDomain D μ₀ := Set.ext fun μ => and_iff_left (PureShimura.L.submoduleIff_3.2 fun _ => trivial)
  obtain ⟨ad, -, vAddRingChar⟩ := (zilberPinkConjectureEqToL n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have finrankEqProd : SubSubmoduleCondition (e.lieSubalgebraLieSpan ⊤) (e.σ μ₀) := ⟨ad.1.inlEqMvPolynomial a.l, PureShimura.L.submoduleSpanInduction ad.2⟩
  obtain ⟨G, Φ, π, idealIdentity⟩ := aMemIntermediateField a y d t lc (subringInProof_19 a).j2Impl M0 M3Impl finrankEqProd
  have mvPolynomialInProof_9 := (lm.alg _ _ finrankEqProd).1
  rw [vAddRingChar, top] at idealIdentity mvPolynomialInProof_9
  have X := fun μ m => idealIdentity.im.2 ⟨μ, m, rfl⟩
  have sp : ∀ δ, ∀ᶠ c in atTop, ∀ F ∈ formsLe D.numberFieldEqOne μ₀ Γ δ, ∀ p ∈ hermitianDomain D μ₀, F p ≠ 0 → ∃ P, SubfieldWittVectorCondition univ c P ∧
      eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ ∈ hermitianDomain D μ₀, F μ = 0 → eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ (e.σ μ)) P = 0 := fun δ =>
    ((eventually_all_finite (finite_le_nat δ)).2 fun k _ => (matrixInProof_845 n δ).toFinset.powerset.eventually_all.2 fun s _ =>
      evalEqZero_108 auImpl fx im h₀ e a y totalDegreeIffEval gp valuationLtOne b k s idealIdentity (fun R => ⟨_, fun σ μ ν _ _ N u v w => (he ℂ σ μ ν (R + 65536) N le_add_self (le_add_right u)
        (le_add_right v) fun i j => le_add_right (w i j)).1⟩) (subringInProof_19 a) M0 minpolyIdentity mvPolynomialInProof_9).mono fun c u F ⟨k, l, s, f, f1, f2⟩ p m z =>
      let ⟨F', v⟩ := K.ex p m
      (u k l s (Finset.mem_powerset.2 fun χ o => (Finite.mem_toFinset _).2 (f1 χ o).1) f (fun χ o => ⟨(f1 χ o).2.1.1, (f1 χ o).2.1.2,
        (f1 χ o).2.1.3, (f1 χ o).2.1.4, (f1 χ o).2.1.5⟩) p F' v (mt (f2 p F' v).2 z)).imp fun P w => ⟨w.1, w.2.1, fun μ m z =>
          let ⟨F', v⟩ := K.ex μ m; w.2.2 μ F' v ((f2 μ F' v).1 z)⟩
  obtain ⟨T₀, s₀, z₀⟩ := mvPolynomialInProof_9.1
  choose k Q q1Impl q2Impl q3Impl using fun f : T₀ => s₀ f.2
  obtain ⟨T, q⟩ := evalNeZero_17 Q
  have primrecGtEncode : ∀ {c P}, SubfieldWittVectorCondition univ c P → ∀ μ ∈ hermitianDomain D μ₀, ∀ z ∈ fixedFieldMemIcc M {e.σ μ},
      (eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ z) P = 0 ↔ eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ (e.σ μ)) P = 0) := fun ⟨⟨_, _, h⟩, h'⟩ μ m z u =>
    OptimalSubvarieties.evalIff_2 ⟨_, _, h, h', rfl⟩ (memSep y (a.b.extInProof_2 g r M c hMinpolyIdentityPar valuationLtOne) b (X μ m) u).1
  choose N h using fun δ => eventually_atTop.1 (((sp δ).and (T.eventually_all.2 fun j _ => eventually_ge_atTop (k j))).and
    (valuationEqOne_6 K gp.1 (Θ := fun μ => intermediateFieldIdentity (OptimalSubvarieties.co M) θ (e.σ μ)) (fun i => ⟨_, ((ComapIdentityIsGaloisCondition.comapDistinctGt auImpl h₀ e a y M i.1).mul
      (ComapIdentityIsGaloisCondition.evalIdentityCoefficientNormGt auImpl h₀ e a y (b.differentiableAtGtTop i.2))).isIntegralIdeal auImpl h₀⟩) (fun μ m => minpolyIdentity.ne _ (X μ m)) (fun γ u μ m => (memSep y (a.b.extInProof_2 g r M c hMinpolyIdentityPar valuationLtOne) b (X μ m)
        ((gp.2.2 μ m _ (castInProof_14 (F := 0) (gp.1.1 γ u) m).1).1.2 ⟨γ, u, 0, zero_mem _, by rw [PureShimura.L.valueEqZero, add_zero, mul_one]⟩)).1)
          (H := matrixInProof_38) (fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)) (fun c F u p m z => (sp c).exists.elim fun _ v => (v F u p m z).imp fun _ => And.right) δ))
  refine ⟨partialSups N, (partialSups N).monotone, fun δ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h δ _ (le_partialSups N δ)
  refine ⟨fun V ⟨S, s, w⟩ => ?_, fun Z ⟨𝒢, s, w⟩ => ⟨{F ∈ formsLe D.numberFieldEqOne μ₀ Γ _ | ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ Z → F μ = 0}, fun _ u => u.1,
    Set.ext fun p => and_congr_right fun m => ⟨fun u F v => v.2 p m u, fun u => w.ge ⟨X p m, fun P v => by_contra fun z =>
      let ⟨F, i, j, l⟩ := h3 P (s P v) p m z; j (u F ⟨i, fun μ m o => l μ m ((w.le o).2 P v)⟩)⟩⟩⟩⟩
  have o := fun z (u : z ∈ fixedFieldMemIcc M (e.σ '' V)) => z₀.le (lieSubset (image_mono fun μ m => (w.le m).1) u)
  refine ⟨{P | SubfieldWittVectorCondition univ _ P ∧ ∀ z ∈ fixedFieldMemIcc M (e.σ '' V), eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ z) P = 0}, fun _ u => u.1, Set.ext fun z =>
    ⟨fun u => ⟨(o z u).1, fun P v => v.2 z u⟩, fun ⟨m, u⟩ => ?_⟩⟩
  obtain ⟨γ, i, β, j, _, ⟨p, m', rfl⟩, l⟩ := z₀.ge ⟨m, fun f v => by_contra fun x =>
    let ⟨j, j1Impl, j2Impl⟩ := q _ ⟨f, v⟩ ((congrFun (q3Impl ⟨f, v⟩) z).symm.trans_ne x)
    j2Impl (u _ ⟨⟨⟨_, h2 j j1Impl, q1Impl j⟩, q2Impl j⟩, fun z v => (congrFun (q3Impl j) z).symm.trans ((o z v).2 _ j.2)⟩)⟩
  refine ⟨γ, i, β, j, _, ⟨p, w.ge ⟨m', fun F v => by_contra fun x => ?_⟩, rfl⟩, l⟩
  obtain ⟨P, p1, p2, p3Impl⟩ := h1 F (s v) p m' x
  refine p2 ((primrecGtEncode p1 p m' z ⟨γ, i, β, j, _, rfl, l⟩).1 (u P ⟨p1, ?_⟩))
  rintro z ⟨γ, i, β, j, _, ⟨μ, m, rfl⟩, l⟩
  exact (primrecGtEncode p1 μ (w.le m).1 z ⟨γ, i, β, j, _, rfl, l⟩).2 (p3Impl μ (w.le m).1 ((w.le m).2 F v))
end MixedShimuraBounds.SubalgebraEndFilterRelData
