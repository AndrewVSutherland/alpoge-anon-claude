module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.Injective
public import P.EntropyEstimates.ScaleWindowEstimates.UnivLeExp
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SubmoduleCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries

section FrameRangeBoundCondition

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem bijectiveInProof_22 {κ m N : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (b : ℤ) (x : CoeffEvalCondition 𝓔 N) : Function.Bijective fun A : AffineHeightSubfieldCondition (κ := κ) Q => zMod_19 b A x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun A A' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [zMod_19] using this

theorem artinLSeriesIdentity_7 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' → Γ) (hf : SubmoduleCondition_3 f)
    (t : ℕ → FamImpl w Γ) (n : ℕ) (X : MixedSampleSpace → Γ') :
    (ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.differentialEqAevalAeval (fun i => FamilyOperations.comapSubmodule f hf (t i)) n).Y X =
      (ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.differentialEqAevalAeval t n).Y (fun o => f (X o)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.differentialEqAevalAeval (fun i => FamilyOperations.comapSubmodule f hf (t i)) n).Y X ⊞₂ (t n).Y (fun o => f (X o)) =
      (ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.differentialEqAevalAeval t n).Y (fun o => f (X o)) ⊞₂ (t n).Y (fun o => f (X o))
    rw [ih]

def univImage_31 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (v : SpecAlgebraicClosureCarrier) (i' : ℕ) (x : CoeffEvalCondition 𝓔 N) :
    ↥(Finset.univ.image fun x : CoeffEvalCondition 𝓔 N => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)) :=
  ⟨artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

def matrixZMod_8 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (v : SpecAlgebraicClosureCarrier) (i' : ℕ) (b : ℤ) (α : matrixInProof_2 κ m)
    (θ : ↥(Finset.univ.image fun x : CoeffEvalCondition 𝓔 N => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x))) : ℤ :=
  if h : (α.2 : ℕ) ≤ i' then b * θ.1 (α.1, ⟨α.2, h⟩) else 0

theorem zModCard_2 {sc : UltrafilterTendstoAtTopRepData} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {q' : matrixInProof_2 κ m → ℕ} [∀ α, NeZero (q' α)]
    (f : AffineHeightSubfieldCondition (κ := κ) Q → ∀ α, ZMod (q' α)) (hbal_2 : SubmoduleCondition_3 f)
    (hCardIdentity_30 : Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q) = Fintype.card (∀ α, ZMod (q' α)))
    (b : ℤ) (v : SpecAlgebraicClosureCarrier) (st : matrixInProof_2 κ m → ℕ → ℝ → ℝ≥0) (castAddNatAdd : ∀ α, w.AtTopMeasureCondition sc (q' α) (st α))
    (hinj : ∀ (S : Finset (matrixInProof_2 κ m)) x, Function.Injective fun A => zMod_121 f (zMod_19 (𝓔 := 𝓔) (N := N) b) S A x)
    {p : ℝ} (hp : p ≤ 1 / 4)
    (hcar : ∀ (A : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N), IsUniformLocal (pairVariables A X) → ∀ α,
      eventProbability (fun o => lieLeNorm (fun o => f (zMod_19 b (A o) (X o)) α) o ≠
        lieLeNorm (fun o => f (A o) α + ((b * revAevalIdentity v (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (q' α))) o) ≤ p)
    (hInrGt_2 : ∀ (A : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N), IsUniformLocal (pairVariables A X) → ∀ α,
      eventProbability (fun o => lieLeNorm (fun o => f (A o) α + ((b * revAevalIdentity v (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
        ZMod (q' α))) o ≠ b * revAevalIdentity v (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 + lieLeNorm (fun o => f (A o) α) o) ≤
        sc.τ / 4)
    (hrows : ∀ i', ((Finset.univ.image fun x : CoeffEvalCondition 𝓔 N => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)).card : ℝ) ≤
      Real.exp sc.T) :
    Le (zMod_19 (𝓔 := 𝓔) (N := N) b)
      (FamilyOperations.comapSubmodule f hbal_2 (FamImpl.productSubmodules fun α => FamImpl.smul ((m : ℝ≥0) - (α.2 : ℕ)) (castAddNatAdd α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (famInProof m v (matrixInProof_47 𝓔 N))
      (m * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * binEntropyBound (2 * p + 2 * sc.τ) sc.T)))) := by
  classical
  set FractionRingMvPolynomialCarrier : ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (q' α)) := fun α => (castAddNatAdd α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hKf
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * binEntropyBound (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have hValueNonneg_65 : 0 ≤ δ₁ := by
    have := sc.valuePos
    have : 0 ≤ binEntropyBound (2 * p + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have nonnegativeLeMax : ∀ i' < m, Le (zMod_19 (𝓔 := 𝓔) (N := N) b) (FamilyOperations.comapSubmodule f hbal_2 (famZMod_21 FractionRingMvPolynomialCarrier i'))
      (ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.famInProof_11 1 fun x => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)) (((κ * (m + 1) : ℕ) : ℝ) * δ₁) := by
    intro i' _
    have h := actComapSubmodule_4 (sc := sc) f hbal_2 hCardIdentity_30 (zMod_19 b) (bijectiveInProof_22 b)
      (Finset.univ.filter fun α : matrixInProof_2 κ m => (α.2 : ℕ) ≤ i')
      (fun α => if (α.2 : ℕ) ≤ i' then FractionRingMvPolynomialCarrier α else FamilyOperations.aevalIff)
      (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα])
      st castAddNatAdd (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα, hKf]; rfl)
      (fun x => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)) (univImage_31 𝓔 v i')
      (fun x x' => by simp [univImage_31])
      (by simpa using hrows i') (matrixZMod_8 𝓔 v i' b) hp (hinj)
      (fun A X modInProof α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := hcar A X modInProof α
        simpa [matrixZMod_8, univImage_31, hα, artinLSeriesFilter_3] using this)
      (fun A X modInProof α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := hInrGt_2 A X modInProof α
        simpa [matrixZMod_8, univImage_31, hα, artinLSeriesFilter_3] using this)
    refine FamilyOperations.actInProof h ?_
    have hc : ((Finset.univ.filter fun α : matrixInProof_2 κ m => (α.2 : ℕ) ≤ i').card : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
    exact mul_le_mul_of_nonneg_right hc hValueNonneg_65
  have hch := ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.actMemRange (bijectiveInProof_22 b) m nonnegativeLeMax
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hch
  have hN1 : FamilyOperations.CondSuccCondition (ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.differentialEqAevalAeval (fun i' => FamilyOperations.comapSubmodule f hbal_2 (famZMod_21 FractionRingMvPolynomialCarrier i')) m)
      (FamilyOperations.comapSubmodule f hbal_2 (FamImpl.productSubmodules fun α => FamImpl.smul ((m : ℝ≥0) - (α.2 : ℕ)) (FractionRingMvPolynomialCarrier α))) 0 := by
    intro X hX
    rw [artinLSeriesIdentity_7, dist_comm]
    exact famGt_10 FractionRingMvPolynomialCarrier _ (FamilyOperations.comapGt hbal_2 X hX)
  have hN2 : FamilyOperations.CondSuccCondition (ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.differentialEqAevalAeval (fun i' => ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.famInProof_11 (w := w) 1
      fun x => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)) m) (famInProof (w := w) m v (matrixInProof_47 𝓔 N)) 0 := by
    intro X hX
    rw [dist_comm]
    exact ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory.famInProof_16 (w := w) m v (matrixInProof_47 𝓔 N) X hX
  have h3 := FamilyOperations.actInProof_2 (FamilyOperations.actInProof_3 hch hN1) hN2
  simpa using h3

end FrameRangeBoundCondition

section Main

theorem neZeroLeLast_3 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (qInProof : ℝ),
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) →
      (κ : ℝ) * (m + 1) * (1 + Real.log qInProof) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * qInProof * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) (Cone.coneInProof_2 n' (𝒥.indicator 1))) (v : SpecAlgebraicClosureCarrier),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (zMod_19 (𝓔 := 𝓔) (N := N) b) (famInProof_7 (κ := κ) J v) (famInProof m v (matrixInProof_47 𝓔 N)) (ResidueFamilyEstimates.oneInProof sc 5) := by
  refine ⟨10, ?_⟩
  intro w sc g hE κ m N _ 𝓔 qInProof matrixInProof_955 realInProof_62 Q _ hF _ b hb n' 𝒥 J v hvImpl
  classical
  have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
  by_cases htrivImpl : ∀ x α, b * matrixInProof_47 𝓔 N x α = 0
  · refine ⟨bijectiveInProof_22 b, fun A X _ => ?_⟩
    have hidImpl : (fun o => zMod_19 (𝓔 := 𝓔) (N := N) b (A o) (X o)) = A := by
      funext o α
      simp [zMod_19, htrivImpl]
    rw [hidImpl, dist_self]
    exact hUnfoldIdentity_2
  push_neg at htrivImpl
  obtain ⟨x0, α0, hNeInProof⟩ := htrivImpl
  have hR1 : 1 ≤ qInProof := by
    have h1 : matrixInProof_47 𝓔 N x0 α0 ≠ 0 := fun h => hNeInProof (by rw [h, mul_zero])
    have h2 : (1 : ℝ) ≤ |(matrixInProof_47 𝓔 N x0 α0 : ℝ)| := by
      have : (1 : ℤ) ≤ |matrixInProof_47 𝓔 N x0 α0| := Int.one_le_abs h1
      exact_mod_cast this
    exact h2.trans (matrixInProof_955 x0 α0)
  have hOneStrictBound_3 : 1 ≤ κ := Nat.pos_of_ne_zero fun h => by subst h; exact α0.1.elim0
  have hLogLePow_15 : 0 ≤ Real.log qInProof := Real.log_nonneg hR1
  have hPowEqBy_590 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
    nlinarith
  obtain ⟨hp, algebraMapInProof_148, hErrBound⟩ := submoduleExtLePow (c := 10) le_rfl hE hOneStrictBound_3 hPowEqBy_590
  have hOfComplex : 2 / (g.β * sc.T) ^ 10 ≤ sc.τ / 4 := by
    obtain ⟨⟨_, hArithmeticActionMemSubmodule⟩, _, _, hPowBound_72, _⟩ := hE.logBound
    have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
    have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hPowBound_72
    have logInProof_149 : 100 * g.β ≤ (g.β * sc.T) ^ 10 := by
      have h1 : 1 ≤ g.β * sc.T := by nlinarith
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ (g.β * sc.T) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    have hExpPosIdentity : 0 < g.β := by linarith
    have hDominantModulusEqLtOfLeOfNe : 0 < (g.β * sc.T) ^ 10 := by positivity
    rw [div_le_iff₀ hDominantModulusEqLtOfLeOfNe]
    have inlInProof_57 : 0 ≤ sc.τ := sc.valuePos_2.le
    have h1 : g.β⁻¹ / 4 * (100 * g.β) ≤ sc.τ / 4 * (g.β * sc.T) ^ 10 :=
      mul_le_mul (by linarith) logInProof_149 (by positivity) (by positivity)
    have h2 : g.β⁻¹ / 4 * (100 * g.β) = 25 := by field_simp; norm_num
    linarith
  have hrows := fun v hvImpl i' => univLeExp hE.subfieldIdentity_2 𝓔 hR1 matrixInProof_955 realInProof_62 v hvImpl i'
  have hLogEqMulNonneg_7 : 0 ≤ (m : ℝ) / (g.β * sc.T) ^ 10 := by positivity
  refine FamilyOperations.actInProof ?_ hErrBound
  rcases hvImpl with rfl | rfl | rfl
  · exact zModCard_2 (existsEquivPerm (-1)) (cardOfBijectiveCardCongrGt (bijectiveInProof (-1))) rfl b (some (-1))
      (fun _ => Cone.coneInProof_2 n' (𝒥.indicator 1)) (fun α => J α.2) (injectiveInProof_108 (-1) b) hp
      (fun A X modInProof α => submoduleMatrix_121 algebraMapInProof_148 hF (-1) b (by norm_num) matrixInProof_955 hb A X modInProof α)
      (fun A X modInProof α => (submoduleMatrix_128 algebraMapInProof_148 hF (-1) b (by norm_num) matrixInProof_955 hb A X modInProof α).trans hOfComplex)
      (hrows _ (Or.inl rfl))
  · exact zModCard_2 (existsEquivPerm (-2)) (cardOfBijectiveCardCongrGt (bijectiveInProof (-2))) rfl b (some (-2))
      (fun _ => Cone.coneInProof_2 n' (𝒥.indicator 1)) (fun α => J α.2) (injectiveInProof_108 (-2) b) hp
      (fun A X modInProof α => submoduleMatrix_121 algebraMapInProof_148 hF (-2) b (by norm_num) matrixInProof_955 hb A X modInProof α)
      (fun A X modInProof α => (submoduleMatrix_128 algebraMapInProof_148 hF (-2) b (by norm_num) matrixInProof_955 hb A X modInProof α).trans hOfComplex)
      (hrows _ (Or.inr (Or.inl rfl)))
  · refine zModCard_2 matrixZMod_12 (cardOfBijectiveCardCongrGt bijectiveMatrixZMod) (Fintype.card_of_bijective bijectiveMatrixZMod) b none
      (fun _ => Cone.coneInProof_2 n' (𝒥.indicator 1)) (fun α => J (Fin.rev α.2)) (injectiveInProof_151 b) hp
      (fun A X modInProof α => ?_)
      (fun A X modInProof α => (submoduleMatrix_119 algebraMapInProof_148 hF b matrixInProof_955 hb A X modInProof α).trans (le_trans (by
        rw [div_le_div_iff_of_pos_right (by positivity)] <;> norm_num) hOfComplex))
      (hrows _ (Or.inr (Or.inr rfl)))
    refine le_trans (le_of_eq ?_) hLogEqMulNonneg_7
    unfold eventProbability
    rw [show {o | lieLeNorm (fun o => matrixZMod_12 (zMod_19 (𝓔 := 𝓔) (N := N) b (A o) (X o)) α) o ≠
        lieLeNorm (fun o => matrixZMod_12 (A o) α + ((b * revAevalIdentity none (fun l => matrixInProof_47 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
          ZMod (Q (Fin.rev α.2)))) o} = ∅ from
      Set.eq_empty_of_forall_notMem fun o ho => ho (by simp [lieLeNorm, matrixZMod_12, zMod_19, revAevalIdentity])]
    simp

end Main

end ArtinLSeries.SubmoduleCondition_2

namespace ArtinLSeries.Filter.CardOfBijectiveMainTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem neZeroLeLast_2 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (qInProof : ℝ),
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) →
      (κ : ℝ) * (m + 1) * (1 + Real.log qInProof) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * qInProof * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) (Cone.coneInProof_2 n' (𝒥.indicator 1))) (v : SpecAlgebraicClosureCarrier),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (zMod_19 (𝓔 := 𝓔) (N := N) b) (famInProof_7 (κ := κ) J v) (famInProof m v (matrixInProof_47 𝓔 N)) (ResidueFamilyEstimates.oneInProof sc 5) :=
  ArtinLSeries.SubmoduleCondition_2.neZeroLeLast_3

end ArtinLSeries.Filter.CardOfBijectiveMainTheory
