module
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe
public import P.SmallPlaneModels.AdmissibleFamilies.IntegrableEqExp
public import P.SmallPlaneModels.AdmissibleFamilies.ValueIdentity
import P.SmallPlaneModels.BranchClasses.BranchCore
import P.SmallPlaneModels.SectionLatticeNorms.Points
import P.SmallPlaneModels.ChartEquations.AbcAndLogarithmicRadicalBound
import P.SmallPlaneModels.SectionLatticeNorms.OneBound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ}

structure NumData.IsHomogeneousEvalCondition {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ}
    (t : NumData κ N F) (η : Frame F K) (u : κ → K) : Prop where
  eqn : ∀ c, t.χ c = η.rangeMonomial (u c)
  trace : ∀ γ, t.τ γ = η.aevalIdentityTrace (∏ c, u c ^ (γ c : ℕ))

theorem LamLogCardBoundAdmissibleData.scaleEqValue {Ω φ : Type} (V : LamLogCardBoundAdmissibleData hT s d Ω) {b : CoreBranchComputableGtBranchData s V.SubringCarrier}
    (hb : ∀ o, (V.C o).SpecCommRingCatCondition (V.f o) (b.toFunAdditive (V.valueImpl o))) (sc : φ → BranchCarrierCarrier s.σ.g → V.SubringCarrier) :
    ∃ t : PadicValNatData s φ V.SubringCarrier, t.scale = sc ∧
      (∀ o (c : LinesBranchData s φ), (t.toFunAdditive (V.valueImpl o)).LeadingDenominatorCondition c (b.toFunAdditive (V.valueImpl o))) ∧
      ∀ o f η, ((t.toFunAdditive (V.valueImpl o)).table f η).IsHomogeneousEvalCondition ((V.C o).fieldIdentity η)
        fun c => V.valueImpl o (sc f c) • (V.C o).jumpInProof (V.f o) η c := by
  have hBijOnGt : b.LeadingDenominatorCondition :=
    CoreBranchComputableGtBranchData.LeadingDenominatorCondition.polynomialMonic subringInProof_31.valueGt fun o => (hb o).fieldIdentityChart
  have hn : 0 < s.σ.irredInProof := by have := s.σ.twoLeUnfoldLe; omega
  have key := fun (f : φ) (η : s.ArithmeticCarrierCarrier) =>
    valueIdentity_27 (F := fun o => (V.X o).F) (K := fun o => (V.X o).K) (J := V.J)
      (x := fun o => (V.C o).toAffinePoint_4 (s.opensInProof_2 η)) (y := fun o => (V.C o).toAffinePoint_5 (s.opensInProof_2 η))
      (η := fun o => (V.C o).fieldIdentity η) (D := (8 * s.σ.irredInProof + 2) * s.irredInProof_3) s.branchInProof_2 hn
      (s.valuePos_43 η) (CoreBranchComputableGtBranchData.fieldIdentity_6 hBijOnGt.branch (sc f) η)
      (fun o => by rw [← CoreBranchComputableGtBranchData.fieldIdentityIdentity]; exact (hb o).fieldIdentity_2 _ η)
      (fun o => by rw [← CoreBranchComputableGtBranchData.fieldIdentityIdentity]; exact (hb o).conjNeZero _ η)
      (fun o => by rw [← CoreBranchComputableGtBranchData.fieldIdentityIdentity]; exact ((hb o).coordEqAlgebraMap _ η).symm)
      (fun o c => by
        rw [← CoreBranchComputableGtBranchData.fieldIdentityIdentity, (hb o).integrableEqExp]
        exact ((V.C o).fieldIdentity_4 (fun i => (V.bounded i).mem o) η c).smul _)
  choose tb htbImpl using key
  refine ⟨⟨sc, tb⟩, rfl, fun o c f η _ => ?_, fun o f η => ⟨fun c => ?_, fun γ => ?_⟩⟩
  · change ((tb f η).toFunAdditive (V.valueImpl o)).MonicEqnRangeNumData
      ((b.toFunAdditive (V.valueImpl o)).fieldIdentity (fun i => V.valueImpl o (sc f i)) η) _ _
    rw [CoreBranchComputableGtBranchData.fieldIdentityIdentity]
    exact (htbImpl f η o).1
  · change ((tb f η).toFunAdditive (V.valueImpl o)).χ c = _
    rw [(htbImpl f η o).2.1 c, ← CoreBranchComputableGtBranchData.fieldIdentityIdentity, (hb o).integrableEqExp]
  · change ((tb f η).toFunAdditive (V.valueImpl o)).τ γ = _
    rw [(htbImpl f η o).2.2 γ, ← CoreBranchComputableGtBranchData.fieldIdentityIdentity]
    simp only [(hb o).integrableEqExp]

variable {F K κ : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ} {t : NumData κ N F}
  {η : Frame F K} {u : κ → K}

theorem NumData.IsHomogeneousEvalCondition.finitePlaceLeOne (h : t.IsHomogeneousEvalCondition η u) {l : HeightOneSpectrum (𝓞 F)}
    (hu : ∀ c, u c ∈ η.abc_and_logarithmicRadicalBound l) : ∀ z ∈ t.matrixInProof_74, FinitePlace.mk l z ≤ 1 := by
  rintro z (hz | hz)
  · obtain ⟨c, ijImpl, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    exact (finitePlaceIffValuation l _).2 (Frame.rangeMonomialCoeff (hu c) ijImpl.2 ijImpl.1)
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    exact (finitePlaceIffValuation l _).2
      (Frame.aevalEvalIsIntegral (prod_mem fun c _ => pow_mem (hu c) _) i)

theorem NumData.IsHomogeneousEvalCondition.rangeLagrangeBound (h : t.IsHomogeneousEvalCondition η u) {v : InfinitePlace F} {B D n : ℕ}
    (hD : ∀ c, η.AddSubmonoidTotalDegreeCondition D (u c)) (hn : η.transcendentalEqFinrank ≤ n) (hB : n * D ≤ B) (hB' : Fintype.card κ * N * D ≤ B) {M : ℝ}
    (hM : 1 ≤ M) (hu : ∀ c, η.univSup v B (u c) ≤ M) :
    ∀ z ∈ t.matrixInProof_74, v z ≤ rangeLagrange B * 2 ^ n * M ^ (n + Fintype.card κ * N) := by
  have hC : (0 : ℝ) ≤ rangeLagrange B := zero_le_one.trans (oneLeRangeLagrange B)
  rintro z (hz | hz)
  · obtain ⟨c, ijImpl, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    refine ((hD c).rangeMonomialLeRangeLagrange ((Nat.mul_le_mul_right D hn).trans hB) ijImpl.1 ijImpl.2).trans ?_
    have h1 : max 1 (η.univSup v B (u c)) ≤ M := max_le hM (hu c)
    have h2 : max 1 (η.univSup v B (u c)) ^ η.transcendentalEqFinrank ≤ M ^ (n + Fintype.card κ * N) :=
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 _).trans (pow_le_pow_right₀ hM (by omega))
    have h3 : (2 : ℝ) ^ η.transcendentalEqFinrank ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    gcongr
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    have hsum : ∑ c, (γ c : ℕ) ≤ Fintype.card κ * N := by
      calc ∑ c, (γ c : ℕ) ≤ ∑ _c : κ, N := Finset.sum_le_sum fun c _ => (γ c).isLt.le
        _ = Fintype.card κ * N := by simp
    have hb : η.AddSubmonoidTotalDegreeCondition B (∏ c, u c ^ (γ c : ℕ)) :=
      (Frame.sumMulUniv hD _).mono ((Nat.mul_le_mul_right D hsum).trans hB')
    have hs : η.univSup v B (∏ c, u c ^ (γ c : ℕ)) ≤ M ^ (n + Fintype.card κ * N) := by
      refine (Frame.univSupBound_2 _ _).trans ?_
      simp only [Frame.univSupIdentity_2]
      calc ∏ c, η.univSup v B (u c) ^ (γ c : ℕ) ≤ ∏ c, M ^ (γ c : ℕ) := by
            gcongr
            all_goals first | exact hu _ | exact Frame.univSupNonneg (η := η) (v := v) (B := B) _ |
              exact fun c _ => pow_nonneg (Frame.univSupNonneg (η := η) (v := v) (B := B) _) _
        _ = M ^ (∑ c, (γ c : ℕ)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ (n + Fintype.card κ * N) := pow_le_pow_right₀ hM (by omega)
    have hdegImpl : (η.transcendentalEqFinrank : ℝ) ≤ 2 ^ n := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
    refine (hb.coeffLeRangeLagrange i).trans ?_
    gcongr
    exact Frame.univSupNonneg _

end Arithmetic.CurveReduction
