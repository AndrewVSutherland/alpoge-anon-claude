module

public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsNeZeroPrime
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZModFinrankIdentity
public import P.RationalPointApproximation.BoxShearEstimates.PowBound3
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.ResidueConePoints.TransvectionCones.MatrixBound
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
public import P.BoxTileEstimates.TiledBoxFamilies.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxIndicatorApplyLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

private theorem matrixBound_265 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (e : InjectiveElimCondition Unit Empty (Fin 2)) (P : Nat.Primes) (n : ℕ)
    (st : Fin 2 → ℕ → ℝ → ℝ≥0) (s : ℕ → ℝ → ℝ≥0) (hst : ∀ α, MeasurableCondition n (st α)) (hs : MeasurableCondition n s)
    (hle : ∀ α j μ, st α j μ ≤ s j μ) (u : ℤ) (E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal fun ω α => E α ω) {Γ : Type} (V : MixedSampleSpace → Γ) (hV : Loc V) :
    conePairing (w.coneImpl P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
             w.coneImpl P n (st (e.lo ())) (E (e.lo ()))) (entropyFiltration (w.A.res P) V) ≤
      conePairing (boxSum Finset.univ fun α => w.coneImpl P n s (E α)) (entropyFiltration (w.A.res P) V) := by
  have hNeInProof : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset (Fin 2)) = {e.up (), e.lo ()} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with ⟨⟨⟩, i⟩ | y
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact y.elim
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, h7, ↓reduceDIte]
    rw [← ArithmeticProofFramework.ResidueGeometry.Core.coneIdentityMatrixEq, ← ZeroFreeHalfPlane.Core.spanIdentity_10, ← ArithmeticProofFramework.ResidueGeometry.Core.rangeStepEq (w.core P) hV,
      ((w.core P).isometryDistEqEq_2 _ _).1, ((w.core P).isometryDistEqEq_2 _ _).1]
    have key := ArtinLSeries.MatrixDimDimData.zModLeMatrix_6 (w.sys P h7) (n := n) hst hs hle
      (Matrix.transvection (e.up ()) (e.lo ()) u)
      (by rw [Matrix.det_transvection_of_ne _ _ hNeInProof]; simp) hE hV
    refine le_of_eq_of_le ?_ key
    congr 1
    simp only [ZeroFreeHalfPlane.Cone.lNeCard]
    rw [huniv, ArithmeticProofFramework.ResidueGeometry.LevelLift.spanIdentity_14 hNeInProof]
    congr 2
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at hNeInProof ⊢
      generalize e.lo () = b at hNeInProof ⊢
      fin_cases a <;> fin_cases b <;> simp at hNeInProof ⊢ <;> ring
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at hNeInProof ⊢
      generalize e.lo () = b at hNeInProof ⊢
      fin_cases a <;> fin_cases b <;> simp at hNeInProof ⊢
  · simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, h7, ↓reduceDIte]
    rw [huniv, ArithmeticProofFramework.ResidueGeometry.LevelLift.spanIdentity_14 hNeInProof]

private theorem measurableCondition_58 (g : TendstoFinsetSumCondition) {m n : ℕ} (hm : m ≤ n) (l L : ℕ) :
    MeasurableCondition n (BoxDepthTheory.icoInProof_6 g m l L) := by
  have hI : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.tendstoGtElimDistinct i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold BoxDepthTheory.icoInProof_6 ZeroFreeHalfPlane.elimEqMatrix
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold BoxDepthTheory.icoInProof_6 ZeroFreeHalfPlane.elimEqMatrix
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · simp
  · unfold BoxDepthTheory.icoInProof_6 ZeroFreeHalfPlane.elimEqMatrix
    by_cases h : j + 1 < m
    · simp only [h, (by omega : j < m), ↓reduceIte]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact zero_le
  · have hjm : ¬ j < m := by omega
    unfold BoxDepthTheory.icoInProof_6    ZeroFreeHalfPlane.elimEqMatrix
    simp [hjm]

private theorem zeroLeSuppLe {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Pl rInProof_4 σ : Type} [Fintype σ]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ}
    (hC : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H) (α : σ) (j : ℕ) (μ : ℝ) :
    st α j μ ≤ BoxDepthTheory.icoInProof_6 g m l L j μ := by
  by_cases h0 : st α j μ = 0
  · rw [h0]
    exact zero_le
  obtain ⟨i, hi, hμ⟩ := hC.supp α j μ h0
  have hj : j < m := by
    by_contra hj
    exact h0 (by rw [(hC.of_applyInProof α).2.2.2 j (by omega)]; rfl)
  unfold BoxDepthTheory.icoInProof_6 ZeroFreeHalfPlane.elimEqMatrix
  have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.tendstoGtElimDistinct i := Set.mem_biUnion (s := (Finset.Ico l (l + L) : Set ℕ)) hi hμ
  simp only [hj, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
  exact hC.le_one α j μ

private theorem boxGt (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (e : InjectiveElimCondition Unit Empty (Fin 2))
      (st : Fin 2 → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : Fin 2 → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
        conePairing ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)))
          (entropyFiltration w.A.toGaussianGeometry B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨toXInProof, hK⟩ := BoxDepthTheory.existsNeZeroPrime hS (c₁ + 1)
  obtain ⟨matrixInProof_11, hRed⟩ := TsubTsubLeInvRpowTheory.powBoundInProof_172 (c₁ + 4)
  refine ⟨max toXInProof matrixInProof_11, ?_⟩
  intro c hc w sc g hR hG e st m l L q₀ N Q _ _ H hC J u hu B' Z hBZ
  have hcKImpl : toXInProof ≤ c := le_trans (le_max_left _ _) hc
  have hcR : matrixInProof_11 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have hV : IsUniformLocal fun o => zMod_2 (B' o) (Z o) :=
    FamilyOperations.comapGt (boxGtZMod (Q := Q) (N := N)) _ hBZ
  have hMatrixBound : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.tilesInProof ()
    have h1 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ hT0Impl.le (by nlinarith) c
    have hH0 : 0 ≤ H := le_trans zero_le_one hC.oneBound_4
    have hAevalGtElim : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hH0) hAevalGtElim
      _ ≤ Q (e.up ()) := h
  have hcard : (Fintype.card (Fin 2) : ℝ) ≤ 2 := by simp
  obtain ⟨-, parInProof_21⟩ := hRed c hcR e J hC.oneBound_4 hu hMatrixBound hR.1.1 _ hV
  have hB' : IsUniformLocal B' := (indepIff.1 hBZ).1
  have sqrtLog_7 : ∀ P : Nat.Primes, radius (entropyFiltration (w.A.res P) B') ≤ sc.T := by
    intro P
    have hH : ArithmeticProofFramework.ResidueGeometry.H B' ≤ sc.T ^ 2 := by
      rw [logIdentity_4 hB', Fintype.card_pi]
      simp only [ZMod.card]
      rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
      calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Fin 2, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogBound_3 α
        _ = 2 * (sc.T / 100) := by simp
        _ ≤ sc.T ^ 2 := by nlinarith
    have h2 := radius_sq_entropyFiltration_eq_entropy (W := w.A.res P) hB'.1
    nlinarith [valueNonneg (entropyFiltration (w.A.res P) B')]
  refine (hK c hcKImpl w sc g hR hG m l L q₀ N Q hC.prime hC.oneLtHaveIMem hC.logPos hC.expLeMul hC.depth hC.posCardLe
    hC.hLe_4 hC.hLogBound_3 hC.hPowBound_17 hcard B' Z hBZ _ ((sc.T ^ (c₁ + 1))⁻¹) (by positivity) ?_).trans ?_
  · refine ZeroFreeHalfPlane.TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω parInProof_21 ?_ ?_
    · have h4 : (4 : ℝ) ≤ sc.T ^ (c₁ + 4) := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by omega))
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    · intro P _ hP E hE hpr
      obtain ⟨hd, -⟩ := hP E ⟨hE, hpr⟩
      have hmono := matrixBound_265 w e P sc.n st (BoxDepthTheory.icoInProof_6 g m l L) (fun α => (J α).of_applyInProof)
        (measurableCondition_58 g hC.depth l L) (zeroLeSuppLe hC) u E hE B' hB'.1
      set F := entropyFiltration (w.A.res P) B'
      set y := w.coneImpl P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
        E (e.lo ()) ω) ⊞₂ w.coneImpl P sc.n (st (e.lo ())) (E (e.lo ()))
      set x := w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y fun o => zMod_2 (B' o) (Z o))
      have hlip : conePairing x F ≤ conePairing y F + radius F * dist x y := by
        have h := matrixLeDist_2 F x y
        rw [matrixIdentity F x, matrixIdentity F y] at h
        linarith [(abs_le.1 h).2]
      have hprodImpl : radius F * dist x y ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
        mul_le_mul (sqrtLog_7 P) hd dist_nonneg hT0Impl.le
      have hnum : sc.T * (sc.T ^ (c₁ + 4))⁻¹ ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
        have hp : sc.T ^ (c₁ + 4) = sc.T ^ (c₁ + 1) * sc.T * sc.T ^ 2 := by ring
        have hT2Impl : 1 ≤ sc.T ^ 2 := one_le_pow₀ coefficientNormInProof
        have hA : 0 < sc.T ^ (c₁ + 1) := by positivity
        rw [hp, mul_inv, mul_inv, ← mul_assoc]
        calc sc.T * ((sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹) * (sc.T ^ 2)⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * (sc.T ^ 2)⁻¹ := by
              field_simp
          _ ≤ (sc.T ^ (c₁ + 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hT2Impl) (inv_nonneg.2 hA.le)
          _ = (sc.T ^ (c₁ + 1))⁻¹ := mul_one _
      linarith
  · have hp : sc.T ^ (c₁ + 1) = sc.T ^ c₁ * sc.T := pow_succ _ _
    have hA : 0 < sc.T ^ c₁ := by positivity
    rw [hp, mul_inv]
    have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ hT0Impl]; linarith
    nlinarith [inv_pos.2 hA]

theorem boxGt_5 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
        conePairing ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o)))
          (entropyFiltration w.A.toGaussianGeometry B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, h₂⟩ := boxGt hS (c₁ + 2)
  obtain ⟨c₃, h₃⟩ := ArtinLSeries.MatrixDimDimData.existsPrimeExp hS (c₁ + 2)
  refine ⟨max (max c₂ c₃) 10, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z hBZ
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hC1Nonneg : 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hT0Impl : 0 < sc.T := by linarith
  rw [ArtinLSeries.DisjointBiUnionLeftHkkTheory.matrixIdentity_591 e _ u B' Z hBZ]
  have hP : ∀ π : Pl, conePairing ((famBox BoxDepthTheory.emptyInProof (fun i => (J (BoxDepthTheory.inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y
          (fun o => zMod_2 (fun i => B' o (BoxDepthTheory.inlInProof_15 e π i)) (fun i => Z o (BoxDepthTheory.inlInProof_15 e π i))))
          (entropyFiltration w.A.toGaussianGeometry fun o i => B' o (BoxDepthTheory.inlInProof_15 e π i)) ≤ (sc.T ^ (c₁ + 2))⁻¹ := fun π =>
    h₂ c hc₂ w sc g hR hG BoxDepthTheory.emptyInProof (fun i => st (BoxDepthTheory.inlInProof_15 e π i)) m l L q₀
      (fun i => N (BoxDepthTheory.inlInProof_15 e π i)) (fun i => Q (BoxDepthTheory.inlInProof_15 e π i)) H
      (BoxDepthTheory.emptyGtInl e hC π) (fun i => J (BoxDepthTheory.inlInProof_15 e π i)) u hu _ _
      (BoxDepthTheory.submoduleZModFinrankIdentity e hBZ π)
  have hI : ∀ i : rInProof_4, conePairing ((J (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_2 (B' o) (Z o) (e (Sum.inr i))))
          (entropyFiltration w.A.toGaussianGeometry fun o => B' o (e (Sum.inr i))) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    set α := e (Sum.inr i) with hα
    have pairInProof_27 : IsUniformLocal (pairVariables (fun o => B' o α) (fun o => Z o α)) := by
      let φ : (Box Q × Box N) →+ ZMod (Q α) × ZMod (N α) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α).prodMap (Pi.evalAddMonoidHom (fun β => ZMod (N β)) α)
      have hφ : Function.Surjective φ := fun y =>
        ⟨(Pi.single α y.1, Pi.single α y.2), by simp [φ]⟩
      exact FamilyOperations.comapGt (BoxDepthTheory.kerToFun φ hφ) _ hBZ
    have hAevalNeZero_4 : (N α : ℝ) * sc.T ^ 10 ≤ Q α := by
      refine le_trans ?_ (hC.hLe_4 α)
      gcongr
    have hLogLePow_12 : Real.log (Q α) ≤ sc.T / 2 := by
      have := hC.hLogBound_3 α
      linarith
    have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hR.2.2.2.1
    have hOneBound_47 : (g.β * sc.T) ^ c₃ ≤ sc.G :=
      le_trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof) hc₃) hG
    have hN₃ : (q₀ : ℝ) ^ m * sc.T ^ c₃ ≤ N α :=
      le_trans (by gcongr) (hC.posCardLe α)
    have h := h₃ w sc g (ParWidthFactorialBoundTestData.mono hc₃ hR) hOneBound_47 q₀ hC.prime hC.oneLtHaveIMem l L hC.logPos hC.expLeMul (st α) m
      hC.depth (hC.of_applyInProof α) (hC.le_one α) (hC.tiles α) (hC.supp α) (N α) hN₃ (Q α) hAevalNeZero_4 hLogLePow_12 (J α)
      (fun o => B' o α) (fun o => Z o α) pairInProof_27
    have hY : (fun o => zMod_2 (B' o) (Z o) α) = mvPolynomialPolynomial_2 (fun o => B' o α) (lieLeNorm fun o => Z o α) := by
      funext o
      simp [zMod_2, mvPolynomialPolynomial_2, lieLeNorm]
    rw [hY]
    exact h
  have hCardIdentity_9 : (Fintype.card Pl : ℝ) * 2 + Fintype.card rInProof_4 = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have cardInProof_130 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hsP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hP π
  have hsIImpl := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hI i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsP hsIImpl
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e2] at hsP hsIImpl
  have hPl : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
  have hCardEqCastNonneg_2 : (0 : ℝ) ≤ Fintype.card rInProof_4 := Nat.cast_nonneg _
  have hsum : ((Fintype.card Pl : ℝ) + Fintype.card rInProof_4) ≤ sc.T := by linarith
  have hTT : ((Fintype.card Pl : ℝ) + Fintype.card rInProof_4) * (a * sc.T⁻¹ * sc.T⁻¹) ≤ a * sc.T⁻¹ := by
    calc ((Fintype.card Pl : ℝ) + Fintype.card rInProof_4) * (a * sc.T⁻¹ * sc.T⁻¹)
        ≤ sc.T * (a * sc.T⁻¹ * sc.T⁻¹) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have hTi : a * sc.T⁻¹ ≤ a := by
    have : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ coefficientNormInProof
    nlinarith
  nlinarith

end ArtinLSeries.BoxTileEstimates.BoxIndicatorApplyLeTheory
