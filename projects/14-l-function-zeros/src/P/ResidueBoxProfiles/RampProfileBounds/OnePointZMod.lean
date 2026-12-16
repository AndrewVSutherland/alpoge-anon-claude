module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.RationalPointApproximation.BoxShearEstimates.OnePointZMod
public import P.RationalPointApproximation.FamilyOperations.RationalPoint
public import P.ResidueBoxProfiles.RampProfileBounds.RationalPointFam
public import P.ResidueBoxProfiles.RampProfileBounds.FullGtCore
public import P.ResidueBoxProfiles.RampProfileBounds.MaxBoundLeTrans
public import P.ResidueBoxProfiles.RampProfileBounds.PowBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def onePointZMod_21 (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

def onePointZMod_20 {k : ℕ} (P : Nat.Primes) (n : ℕ) (ν : Fin k → ℤ) (nd : Fin k → SpecAlgebraicClosureCarrier) (t : ℝ≥0) (c ρ₀ : Fin k → ℝ≥0)
    (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun u =>
  if h : ∃ i, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν i)) = u then
    (t * c h.choose) • coreInProof_5 P n (mulVecInProof (ρ₀ h.choose) (g h.choose)) E (nd h.choose)
  else 0

theorem fullGtFam {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (hkT : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (heightLeFinrank : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (realInProof_49 : (t : ℝ) ≤ sc.G) (R : ℕ) (isOfFinAddOrderInProof_5 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → SpecAlgebraicClosureCarrier)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, MeasurableCondition sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (differentiableOnEqExp : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q' α)] (J : ∀ i α, w.AtTopMeasureCondition sc (Q i α) (g i α))
    (hQ : ∀ i α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q i α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) {o : ℝ}
    (ho : ∀ i, CoeffCondition_3 (FamImpl.smul (c i) (evalIdentity_2 Q' (nd i) (ρ₀ i) (famZMod (ρ₀ i) (J i)))) (R / t) o) :
    FullImpl.ArithmeticSearchHeightsCondition sc (sc.τ / sc.T)
      (aevalEqAlgebraMap hν pt t R fun i => FamImpl.smul (c i) (evalIdentity_2 Q' (nd i) (ρ₀ i) (famZMod (ρ₀ i) (J i))))
      (fun P E => ((k : ℝ≥0) * t)⁻¹ •
        fibZMod (P : ℕ) (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν i))) (onePointZMod_20 P sc.n ν nd t c ρ₀ g E)
          (onePointZMod_21 (P : ℕ) pt))
      (ResidueFamilyEstimates.oneInProof sc 6 + 10 * o) := by
  intro X hX
  obtain ⟨hBernoulliEqBernoulli'EqZeroOfOdd, hbT, -, -, -, -⟩ := MeasureTheoryBigOperatorsTheory_2.powBoundInProof_161 hscImpl
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hONonneg_2 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hu
  have h6Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg hT0Impl.le _
  have hLogLeR_2 : ∀ i, FamilyOperations.RationalPointInProof (FamImpl.smul (c i) (evalIdentity_2 Q' (nd i) (ρ₀ i) (famZMod (ρ₀ i) (J i))))
      (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := fun i =>
    MeasureTheoryBigOperatorsTheory_2.rationalPointFam hscImpl (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i) (hQ i) hQ' (differentiableOnEqExp i) hnm
  have hred := MeasureTheoryBigOperatorsTheory_2.coreLeDist hscImpl hν hk hkT hptImpl heightLeFinrank t htT realInProof_49 R isOfFinAddOrderInProof_5 hΛ _ ho hLogLeR_2 X hX
  have hρ : ∀ i, (r : ℝ) + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    have h1 := hc i
    have h2 := (c i).2
    linarith
  have hsh := fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
    fullGtCore_2 hscImpl (nd i) (hnd i) (ρ₀ i) (hρ i) (J i) (hst i) (hg i) (hQ i) hQ' (differentiableOnEqExp i) hnm X hX
  have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => ResidueFamilyEstimates.oneInProof sc 5) _ hsh
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hallImpl hred) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (k : ℝ) * ResidueFamilyEstimates.oneInProof sc 5 ≤ sc.T ^ (1 / 1000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 5 :=
      mul_le_mul_of_nonneg_right hkT (Real.rpow_nonneg hT0Impl.le _)
    linarith
  · rintro P - ⟨h4, hinj, hInjBound⟩ E hE submoduleZMod_124
    have hy4Impl : ∀ i, dist (w.A.reduceFiltration P ((evalIdentity_2 Q' (nd i) (ρ₀ i) (famZMod (ρ₀ i) (J i))).Y X))
        ((w.core P).evalEqZero_2 (coreInProof_5 P sc.n (mulVecInProof (ρ₀ i) (g i)) E (nd i))) ≤ ResidueFamilyEstimates.oneInProof sc 5 :=
      fun i => h4 i (Finset.mem_univ i) E hE submoduleZMod_124
    set y : Fin k → (w.core P).W'.M.F := fun i => c i • coreInProof_5 P sc.n (mulVecInProof (ρ₀ i) (g i)) E (nd i) with hy
    have hZImpl : ∀ v, onePointZMod_20 P sc.n ν nd t c ρ₀ g E (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v))) = t • y v := by
      intro v
      have hex : ∃ i, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν i)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν v)) := ⟨v, rfl⟩
      have hch : hex.choose = v := hinj hex.choose_spec
      rw [onePointZMod_20, dif_pos hex, hch, hy, mul_smul]
    have hd : ∀ v, dist (w.A.reduceFiltration P ((FamImpl.smul (c v) (evalIdentity_2 Q' (nd v) (ρ₀ v) (famZMod (ρ₀ v) (J v)))).Y X))
        ((w.core P).evalEqZero_2 (y v)) ≤ sc.T ^ (1 / 1000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 5 := by
      intro v
      have hcvImpl : (c v : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h1 := hc v
        have h2 := (ρ₀ v).2
        have h3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      show dist (w.A.reduceFiltration P (c v • (evalIdentity_2 Q' (nd v) (ρ₀ v) (famZMod (ρ₀ v) (J v))).Y X))
        ((w.core P).evalEqZero_2 (c v • coreInProof_5 P sc.n (mulVecInProof (ρ₀ v) (g v)) E (nd v))) ≤ _
      rw [ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity, (w.core P).isometryDistEqEq, RadialMetricAction.distIdentity]
      exact mul_le_mul hcvImpl (hy4Impl v) dist_nonneg (Real.rpow_nonneg hT0Impl.le _)
    have hsum : ∑ v, dist (w.A.reduceFiltration P ((FamImpl.smul (c v) (evalIdentity_2 Q' (nd v) (ρ₀ v) (famZMod (ρ₀ v) (J v)))).Y X))
        ((w.core P).evalEqZero_2 (y v)) ≤ k * (sc.T ^ (1 / 1000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 5) := by
      calc _ ≤ ∑ _v : Fin k, sc.T ^ (1 / 1000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 5 := Finset.sum_le_sum fun v _ => hd v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdivImpl : 2 * (∑ v, dist (w.A.reduceFiltration P ((FamImpl.smul (c v) (evalIdentity_2 Q' (nd v) (ρ₀ v) (famZMod (ρ₀ v) (J v)))).Y X))
        ((w.core P).evalEqZero_2 (y v))) / k ≤ 2 * (sc.T ^ (1 / 1000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 5) := by
      rw [div_le_iff₀ hk0Impl]
      linarith
    have hLogIdentity_12 : 20 / (t : ℝ) ≤ 20 / sc.T := div_le_div_of_nonneg_left (by norm_num) hT0Impl htT
    have memComplSingletonIff : 20 / sc.T = 20 * (1 / sc.T) := by ring
    have h10Impl : 10 / sc.T = 10 * (1 / sc.T) := by ring
    refine le_trans (hInjBound y _ hZImpl) ?_
    beta_reduce
    linarith

theorem famGt_6 {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hk : 3 ≤ k) (hkT : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (heightLeFinrank : (∀ i, (|ν i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (realInProof_49 : (t : ℝ) ≤ sc.G) (R : ℕ) (isOfFinAddOrderInProof_5 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (nd : Fin k → SpecAlgebraicClosureCarrier)
    (hnd : ∀ i (u : ℤ), nd i = some u → |u| ≤ 2) (c ρ₀ : Fin k → ℝ≥0)
    (hc : ∀ i, (c i : ℝ) + r + ρ₀ i ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ i α, MeasurableCondition sc.n (g i α)) (hg : ∀ i α m μ, g i α m μ ≤ 1)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : Fin k → Φ × Fin (r + 1) → ℕ} [∀ i α, NeZero (Q i α)]
    (differentiableOnEqExp : ∀ i α, Real.log (Q i α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ i α, w.AtTopMeasureCondition sc (Q i α) (g i α)) (q₀ : ℕ) [NeZero q₀]
    (hQ : ∀ i α, 3 ^ r * (r + 1) * (q₀ : ℝ) * sc.T ^ 10 ≤ Q i α) (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀)
    {o : ℝ} (hPrimrecSuccIdentity : o ≤ 1 / 100) (ho : ∀ i, CoeffCondition_3 (FamImpl.smul (c i) (evalIdentity_2 (fun _ => q₀) (nd i) (ρ₀ i) (famZMod (ρ₀ i) (J i)))) (R / t) o)
    (c' : ℝ≥0) (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, MeasurableCondition sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.AtTopMeasureCondition sc q₀ (a' α)) (δ₀ : ℝ)
    (hSLeUniv : sc.ω.EvalGtNcardCondition (1 / 8) fun P => ∀ E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E →
      dist (((((k : ℝ≥0) * t)⁻¹ •
        fibZMod (P : ℕ) (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (ν i))) (onePointZMod_20 P sc.n ν nd t c ρ₀ g E)
          (onePointZMod_21 (P : ℕ) pt)) : (w.core P).W'.M.F)) (c' • coreInProof_5 P sc.n (fun φ l => a' (φ, l)) E (some 0)) ≤ δ₀) :
    CondSuccCondition (aevalEqAlgebraMap hν pt t R fun i => FamImpl.smul (c i) (evalIdentity_2 (fun _ => q₀) (nd i) (ρ₀ i) (famZMod (ρ₀ i) (J i))))
      (FamImpl.smul c' (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (δ₀ + ResidueFamilyEstimates.oneInProof sc 7 + 50 * o) := by
  intro X hX
  obtain ⟨-, -, hLe_77, depInProof_132, hLe_56, hPowEqPowLePowLeft_4⟩ := MeasureTheoryBigOperatorsTheory_2.powBoundInProof_161 hscImpl
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hk0Impl : 0 < k := by omega
  have hONonneg_2 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := ho ⟨0, hk0Impl⟩ X hX
    exact dist_nonneg.trans hu
  have h7 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 7 := Real.rpow_nonneg hT0Impl.le _
  have h6Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg hT0Impl.le _
  have hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    have hq1Impl : (1 : ℝ) ≤ q₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₀)
    have a1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.tEqLeSelfPowLe])
    have hfac : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    have hle : (q₀ : ℝ) ≤ Q ⟨0, hk0Impl⟩ α := by
      have h1 := hQ ⟨0, hk0Impl⟩ α
      nlinarith [mul_le_mul_of_nonneg_left hfac (by linarith : (0 : ℝ) ≤ q₀)]
    exact (Real.log_le_log (by linarith) hle).trans (differentiableOnEqExp ⟨0, hk0Impl⟩ α)
  have hS := fullGtFam (Q' := fun _ => q₀) hscImpl hν hk hkT hptImpl heightLeFinrank t htT realInProof_49 R isOfFinAddOrderInProof_5 hΛ nd hnd c ρ₀ hc hst hg
    hnm differentiableOnEqExp J (fun i α _ => hQ i α) (fun _ => hq₀) ho
  obtain ⟨hTS, hTR⟩ := MeasureTheoryBigOperatorsTheory_2.fullGtCore hscImpl q₀ c' hc' hst' ha' J' hnm hq₀ hlq
  have hLogLeR_2 := fun i => MeasureTheoryBigOperatorsTheory_2.rationalPointFam (Q' := fun _ => q₀) hscImpl (nd i) (hnd i) (c i) (ρ₀ i) (hc i) (J i)
    (fun α _ => hQ i α) (fun _ => hq₀) (differentiableOnEqExp i) hnm
  have subfieldInvFun := MeasureTheoryBigOperatorsTheory_2.rationalPoint_3 hscImpl hν hk hkT hptImpl heightLeFinrank t htT realInProof_49 R isOfFinAddOrderInProof_5 _ ho hLogLeR_2
  have hτ : 0 < sc.τ / sc.T := div_pos sc.valuePos_2 hT0Impl
  have tendstoAtTop_25 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.valuePos_2.le (by linarith [sc.tEqLeSelfPowLe])
  have hq : ∀ _ : Φ × Fin (r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q₀ := by
    intro _
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0Impl]
    linarith
  have hε : ResidueFamilyEstimates.oneInProof sc 6 + 10 * o + ResidueFamilyEstimates.oneInProof sc 6 ≤ 1 / 2 := by linarith
  have hN := MeasureTheoryBigOperatorsTheory_2.maxBoundLeTrans hscImpl hΛ hτ tendstoAtTop_25 hnm hq hlq subfieldInvFun hTR hε hS hTS hSLeUniv
  refine (hN X hX).trans ?_
  have memComplSingletonIff : 20 / sc.T = 20 * (1 / sc.T) := by ring
  linarith

end ArtinLSeries.ShiftedCoefficientFamilies
