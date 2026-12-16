module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistBound
public import P.ResidueBoxFamilies.BoxPlaceSplittings.PowIdentityLogBoundLe
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ArtinLSeries.BoxShearEstimates.BoxStTheory.LtEdivAddOneMulSelfEdivMulLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

namespace StNegRightTheory

theorem xIdentity_75 {A : ArithmeticGaussianGeometry} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := addIdentity_5 (0 : ℝ≥0) 1 x
  rwa [RadialMetricAction.zero_smul', one_smul, zero_add, one_smul] at h

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ)

def spaceInProof_6 (a : ℕ) (q : σ → ℕ) (S : Finset Pl) (c : Pl → Fin 3) : Pl → ℤ := fun π =>
  if π ∈ S then -((a : ℤ) * q (e.up π) * artinLSeries_59 (c π)) else 0

theorem spaceEqZero_4 (a : ℕ) (q : σ → ℕ) (c : Pl → Fin 3) : spaceInProof_6 e a q ∅ c = 0 := by
  funext π
  simp [spaceInProof_6]

theorem injectiveInProof_8 : Function.Injective e.up := by
  intro π π' h
  simpa [InjectiveElimCondition.up] using h

end StNegRightTheory

theorem mvPolynomialGt_11 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a q) (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hHn : 1 ≤ Hn) (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hJImpl : 4 ≤ J)
    (boxInProof_31 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α)) (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π))) :
    Le (fun b c => mvPolynomialInProof_92 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.boxInProof_9 a wi c π)) b)
      (famBox_6 e fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (distDistBound 1 (e.boxInProof_6 a wi) (aevalIff : FamImpl w (Box (e.matrixInProof_10 a q))))
      (ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ)) := by
  refine ⟨fun d => bijectiveMvPolynomial e _, fun A X modInProof => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, hIndepIff_5⟩ := indepIff.mp modInProof
  set β : MixedSampleSpace → Pl → Fin 3 := fun o => e.boxInProof_6 a wi (X o) with hSqrtBound_3
  have hMulEqLeMulOfOneLeRight_4 : IsDeterminedBy β X := fun ω ω' h => by simp only [hSqrtBound_3, h]
  have hLocIdentity_46 : Loc β := hX.1.rootSharpMordellConjecture hMulEqLeMulOfOneLeRight_4
  set frameInProof := famBox_6 e fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl) with hLinearIndependentGt
  set c0 : ℝ := 50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T with hc0
  have hy : (distDistBound 1 (e.boxInProof_6 a wi) (aevalIff : FamImpl w (Box (e.matrixInProof_10 a q)))).Y X = entropyFiltration w.A.toGaussianGeometry β := by
    show (0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry β = entropyFiltration w.A.toGaussianGeometry β
    rw [one_smul, StNegRightTheory.xIdentity_75]
  set B : Finset Pl → MixedSampleSpace → Box (e.matrixInProof_10 a Q) :=
    fun S o => mvPolynomialInProof_92 e 0 (StNegRightTheory.spaceInProof_6 e a q S (β o)) (A o) with hBd
  have hact : (fun o => mvPolynomialInProof_92 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.boxInProof_9 a wi (X o) π)) (A o)) =
      B Finset.univ := by
    funext o
    simp only [hBd]
    congr 1
    funext π
    simp only [StNegRightTheory.spaceInProof_6, Finset.mem_univ, if_true, hSqrtBound_3]
    rw [unfoldH1Eq e ha.1 ha2Impl hw hwH hHn hMatrixBound hJImpl (X o) π]
  rw [hy, hact]
  have hBuImpl : ∀ S, IsUniformLocal (B S) ∧ Indep β (B S) := by
    intro S
    have h := Indep.mvPolynomialDvdAeval hA hIndepIff_5 (fun x : Box (e.matrixInProof_10 a q) =>
      Equiv.ofBijective _ (bijectiveMvPolynomial e (Q' := e.matrixInProof_10 a Q) (StNegRightTheory.spaceInProof_6 e a q S (e.boxInProof_6 a wi x))))
    exact ⟨h.1, (h.2.mono (fun _ _ h => h) hMulEqLeMulOfOneLeRight_4).symm⟩
  have hCardEqCardLeOfInjective_2 : Fintype.card Pl ≤ Fintype.card σ := Fintype.card_le_of_injective _ (StNegRightTheory.injectiveInProof_8 e)
  have hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by exact_mod_cast hCardEqCardLeOfInjective_2) hσ
  have hH : H β ≤ sc.G := powIdentityLogBoundLe hLocIdentity_46 sc hT hPl
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.tEqLeSelfPowLe 10)
  have isSymmInProof_32 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hcoordEach_2
    simpa [one_div] using h1
  have hκ : ∀ (π₀ : Pl) (c : Pl → Fin 3), |(((-((a : ℤ) * q (e.up π₀) * artinLSeries_59 (c π₀))) : ℤ) : ℝ)| ≤
      (sc.T ^ 10)⁻¹ * (e.matrixInProof_10 a Q (e.up π₀) : ℝ) := by
    intro π₀ c
    have hd : |((artinLSeries_59 (c π₀) : ℤ) : ℝ)| ≤ 1 := by
      generalize c π₀ = i
      fin_cases i <;> simp [artinLSeries_59]
    have hq : (q (e.up π₀) : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q (e.up π₀) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [hQ (e.up π₀)]
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have hq0Impl : (0 : ℝ) ≤ q (e.up π₀) := by positivity
    rw [matrixEqMul_19 e a Q π₀]
    push_cast
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hq0Impl]
    calc (a : ℝ) * q (e.up π₀) * |((artinLSeries_59 (c π₀) : ℤ) : ℝ)| ≤ a * q (e.up π₀) * 1 := by gcongr
      _ ≤ a * ((sc.T ^ 10)⁻¹ * Q (e.up π₀)) := by rw [mul_one]; gcongr
      _ = (sc.T ^ 10)⁻¹ * (a * Q (e.up π₀)) := by ring
  have hstepImpl : ∀ (S : Finset Pl) (π₀ : Pl), π₀ ∉ S →
      dist (frameInProof.Y (B S) ⊞₂ entropyFiltration w.A.toGaussianGeometry β) (frameInProof.Y (B (insert π₀ S)) ⊞₂ entropyFiltration w.A.toGaussianGeometry β) ≤ c0 := by
    intro S π₀ hπ₀
    set k : (Pl → Fin 3) → ℤ := fun c => -((a : ℤ) * q (e.up π₀) * artinLSeries_59 (c π₀)) with factorialInProof_2
    have hk : ∀ c, (a : ℤ) ∣ k c := fun c => by
      simp only [factorialInProof_2]
      exact (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _).neg_right
    have hB' : B (insert π₀ S) = fun o => mvPolynomialInProof_92 e 0 (fun π => if π = π₀ then k (β o) else 0) (B S o) := by
      funext o
      simp only [hBd]
      rw [mvPolynomialIdentity_52]
      congr 1
      funext π
      simp only [factorialInProof_2, Pi.add_apply, StNegRightTheory.spaceInProof_6, Finset.mem_insert]
      by_cases hπ : π = π₀
      · rw [hπ]
        simp [hπ₀]
      · simp [hπ]
    refine (distBound_206 fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl) hLocIdentity_46
      (hBuImpl S).1 (hBuImpl _).1 (hBuImpl S).2 (hBuImpl _).2 π₀ k hk hB').trans ?_
    have hU : IsUniformLocal (fun o => B S o (e.up π₀)) := IsUniformLocal.comp (hBuImpl S).1 (projInProof_2 (Q := e.matrixInProof_10 a Q) (e.up π₀))
    have hIndepIdentity_162 : Indep (fun o => B S o (e.up π₀)) β :=
      (hBuImpl S).2.symm.mono (fun ω ω' h => congrFun h _) (fun _ _ h => h)
    exact PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 w (J' (e.up π₀)) hU hLocIdentity_46 hIndepIdentity_162 hH k isSymmInProof_32 (hκ π₀)
  have hchain : ∀ S : Finset Pl,
      dist (frameInProof.Y A ⊞₂ entropyFiltration w.A.toGaussianGeometry β) (frameInProof.Y (B S) ⊞₂ entropyFiltration w.A.toGaussianGeometry β) ≤ S.card * c0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : B ∅ = A := by
        funext o
        simp only [hBd, StNegRightTheory.spaceEqZero_4, bIdentity_3]
      rw [h0, dist_self]
      simp
    · intro π₀ S hπ₀ ih
      calc dist (frameInProof.Y A ⊞₂ entropyFiltration w.A.toGaussianGeometry β) (frameInProof.Y (B (insert π₀ S)) ⊞₂ entropyFiltration w.A.toGaussianGeometry β)
          ≤ dist (frameInProof.Y A ⊞₂ entropyFiltration w.A.toGaussianGeometry β) (frameInProof.Y (B S) ⊞₂ entropyFiltration w.A.toGaussianGeometry β) +
            dist (frameInProof.Y (B S) ⊞₂ entropyFiltration w.A.toGaussianGeometry β) (frameInProof.Y (B (insert π₀ S)) ⊞₂ entropyFiltration w.A.toGaussianGeometry β) :=
            dist_triangle _ _ _
        _ ≤ S.card * c0 + c0 := add_le_add ih (hstepImpl S π₀ hπ₀)
        _ = (insert π₀ S).card * c0 := by
            rw [Finset.card_insert_of_notMem hπ₀]
            push_cast
            ring
  refine (hchain Finset.univ).trans ?_
  rw [Finset.card_univ]
  exact powLeMul_18 sc hT hCardEqCardLeOfInjective_2 Fintype.card_pos hσ

end ArtinLSeries.BoxShearEstimates.BoxStTheory
