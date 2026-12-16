module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.BoxTileEstimates.RationalApproximation.ZModLeE
public import P.BoxTileEstimates.RationalApproximation.ZModLeAdd
public import P.BoxTileEstimates.RationalApproximation.HgLoc
public import P.BoxTileEstimates.RationalApproximation.SubmoduleGt
public import P.BoxTileEstimates.RationalApproximation.IsUnitIdentity
public import P.BoxTileEstimates.RationalApproximation.LogBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.MapZeroNeZeroTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem powLeAdd {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    116 * o + 124 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hderivPowAt : (1000 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (1000 : ℝ) ^ 6 ≤ 10 ^ 18).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hT0Impl _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast hT0Impl.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast hT0Impl.le]; congr 1; norm_num
  have h6Impl : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast hT0Impl.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hByIdentity_187 : a ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    have h1 : (1 / 1000 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h1Impl : 1 / T ≤ (1 / 1000 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) hderivPowAt
    linarith
  rw [h2]
  rw [h3] at ho
  have e1 : 124 / T = 124 * a ^ 6 := by rw [← h6Impl]; ring
  rw [e1]
  have hsq : 0 ≤ a ^ 2 := by positivity
  have k1Impl : a ^ 3 ≤ a ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left hByIdentity_187 hsq; nlinarith
  have k2Impl : a ^ 6 ≤ a ^ 2 * (1 / 1000) := by
    have h4 : a ^ 4 ≤ 1 / 1000 := by
      have : a ^ 4 ≤ a := by
        have h1 : a ≤ 1 := by linarith
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le h1) ha0.le
          _ = a := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 hsq
    nlinarith
  nlinarith

theorem addGtSpan (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ)
    (cardInProof_127 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (logInProof_156 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : FamImpl w (∀ α, ZMod (Q α))} {y : FamImpl w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le zMod_2 ξ (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ sc.G sc.G o) (hyR : FamilyOperations.RationalPointInProof y sc.G sc.G o)
    {primesSubmodule_3 yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (eqvInProof_54 : ∀ P, Eqv (primesSubmodule_3 P)) (isAlgebraicInProof_148 : ∀ P, Eqv (yp P)) (hξ : ArithmeticSearchHeightsCondition sc τ' ξ primesSubmodule_3 ε) (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε) :
    sc.ω.EvalGtNcardCondition (2 * ε + ResidueFamilyEstimates.oneInProof sc 1) fun P => DistSubmoduleCondition (δ + 4 * ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 1) (primesSubmodule_3 P)
      (fun E => boxSum Finset.univ (fun α => θ • entropyFiltration (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  classical
  have he : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z₀, dependsOnInProof_13, -⟩ := isRatLeSqrt (∀ α, ZMod (Q α)) (Z := fun _ : MixedSampleSpace => (0 : ℕ)) ⟨∅, by intro x y _; rfl⟩
  have hONonneg_2 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := rationalPoint_11 Z₀ dependsOnInProof_13
    exact dist_nonneg.trans hz
  have hCastNonnegIdentity := powLeAdd hT.1 ho
  have coefficientNormInProof : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω
    (DistSmulCoreTheory.zModLeE eqvInProof_54 hξ) (DistSmulCoreTheory.zModLeE isAlgebraicInProof_148 hy))
    (SetoidSizeCarrier.isUnitIdentity_3 hT cardInProof_127 hlq θ hθ ho rationalPoint_11 hyR)
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM ?_ ?_
  · rw [he]
    have : (0 : ℝ) ≤ 124 / sc.T := by positivity
    have h2 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
    linarith
  rintro P errInProof_14 ⟨⟨g1, g2⟩, rr⟩
  set m : ℕ := (P : ℕ) ^ sc.n with hMEqAdd
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ sc.Y ^ sc.n := by
    rw [hMEqAdd]; push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
  have hEBound : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.addLeLog]
  have hτ1 : τ' ≤ 1 := tendstoAtTop_25.trans (sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg sc.valuePos.le (by linarith)) hEBound))
  have hConstantCoeffEqZero_2 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hAevalGtElim : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hLeMulOfOneLeRightIdentity_2 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [hAevalGtElim α])
  have hmqImpl : ∀ α, (m : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (hConstantCoeffEqZero_2 α)]; nlinarith [hq α]
  have hMLeIntermediateField : ∀ α, (m : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (hConstantCoeffEqZero_2 α) (hLeMulOfOneLeRightIdentity_2 α)).trans (hmqImpl α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [hAevalGtElim α])]; nlinarith [hQ α]
  have hCore_13 : ∀ α, m ≤ q α := fun α => by
    have h1 : (m : ℝ) ≤ q α := by
      have := hmqImpl α
      rw [div_le_iff₀ (hConstantCoeffEqZero_2 α)] at this
      nlinarith [hConstantCoeffEqZero_2 α]
    exact_mod_cast h1
  have hCore_12 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast hLeMulOfOneLeRightIdentity_2 α
  have : NeZero m := ⟨by rw [hMEqAdd]; exact pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨A, X, ContainsSpecialLinearCharZero, SubmonoidSubmoduleCondition, T, modInProof, hE, hEAImpl, hEX, hESImpl, hIndepGt_2, funUniqueInProof, hENNRealBound, hCore_37⟩ :=
    SetoidSizeCarrier.submoduleGt_93 (Q := Q) m hCore_13 hCore_12
  have hA : IsUniformLocal A := submoduleSubmoduleHA modInProof
  have hX : IsUniformLocal X := submoduleHASubmodule modInProof
  have hA' : IsUniformLocal fun o => zMod_2 (A o) (X o) := (SubtypeProdEquivProdMulModLeftTheory.zModLeAdd_2 1 modInProof).1
  have hKP : ∃ a : AlgebraicClosureZMod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  refine PiSplitAtProdAssocTheory.hgLoc (eqvInProof_54 P) (SetoidSizeCarrier.zModGtSpan θ (isAlgebraicInProof_148 P)) hE ?_
  rw [SetoidSizeCarrier.distIdentity_110 hKP (w.core P) hE hIndepGt_2 funUniqueInProof (eqvInProof_54 P) (isAlgebraicInProof_148 P) θ]
  have d1 := g1 _ hA' _ (PiSplitAtProdAssocTheory.addGt_2 hE) fun α => (hESImpl α).trans (by linarith [hMLeIntermediateField α, hmqImpl α, hwr α])
  have d2 := g1 A hA ContainsSpecialLinearCharZero (submoduleSubmoduleHA hE) fun α => (hEAImpl α).trans (by linarith [hMLeIntermediateField α, hmqImpl α])
  have d3 := g2 X hX SubmonoidSubmoduleCondition (submoduleHASubmodule hE) fun α => (hEX α).trans (by linarith [hmqImpl α])
  have supportEqUpdate := (SetoidSizeCarrier.distLeLog_13 (w.A.res P) hKP hX funUniqueInProof hENNRealBound hCore_37 hCore_13 θ).trans
    (SetoidSizeCarrier.logBound_380 hT cardInProof_127 hlq (fun α => (hmqImpl α).trans (by linarith)) θ hθ)
  obtain ⟨r1, r2⟩ := rr A X modInProof
  have hq0Impl := hle.2 A X modInProof
  have t3Impl : dist (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂
      (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y).Y X))
      (w.A.reduceFiltration P (ξ.Y A ⊞₂ (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y).Y X)) ≤ δ :=
    (w.distBound_9 P _ _).trans (by rw [dist_comm]; exact hq0Impl)
  set submoduleInProof_31 := normLeBoundedContinuousFunction (w.A.res P) (fun α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) (fun _ => θ)
  set matrixDim := normLeBoundedContinuousFunction (w.A.res P) (fun α o => X o α) (fun _ => θ)
  set a' := w.A.reduceFiltration P (ξ.Y fun o => zMod_2 (A o) (X o))
  set a := w.A.reduceFiltration P (ξ.Y A)
  set b := w.A.reduceFiltration P (y.Y X)
  set i' := (w.core P).evalEqZero_2 (primesSubmodule_3 P fun o => ContainsSpecialLinearCharZero o + SubmonoidSubmoduleCondition o)
  set i := (w.core P).evalEqZero_2 (primesSubmodule_3 P ContainsSpecialLinearCharZero)
  set j := (w.core P).evalEqZero_2 (yp P SubmonoidSubmoduleCondition)
  have u1 := RadialMetricAction.distBound i' (submoduleInProof_31 ⊞₂ j) a' (matrixDim ⊞₂ b)
  have primrecGtUnpair := RadialMetricAction.distBound a (matrixDim ⊞₂ b) i (submoduleInProof_31 ⊞₂ j)
  have wittVector := RadialMetricAction.distBound submoduleInProof_31 j matrixDim b
  have u4 := RadialMetricAction.distBound matrixDim b submoduleInProof_31 j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have c3Impl : dist j b = dist b j := dist_comm _ _
  have ofNatCond_2 : dist matrixDim submoduleInProof_31 = dist submoduleInProof_31 matrixDim := dist_comm _ _
  have hsmImpl : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  set R' := w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂
      (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y).Y X) with hR'
  set R := w.A.reduceFiltration P (ξ.Y A ⊞₂ (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y).Y X) with hR
  have s1 : dist (i' ⊞₂ (submoduleInProof_31 ⊞₂ j)) (a' ⊞₂ (matrixDim ⊞₂ b)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm submoduleInProof_31 matrixDim]
  have s2 : dist (a' ⊞₂ (matrixDim ⊞₂ b)) R' ≤ 60 * o + 61 / sc.T := by rw [dist_comm]; exact r2
  have s3Impl : dist R R' ≤ δ := by rw [dist_comm]; exact t3Impl
  have s4Impl : dist R (a ⊞₂ (matrixDim ⊞₂ b)) ≤ 60 * o + 61 / sc.T := r1
  have cardGt : dist (a ⊞₂ (matrixDim ⊞₂ b)) (i ⊞₂ (submoduleInProof_31 ⊞₂ j)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm a i, dist_comm b j]
  rw [he]
  show dist (i' ⊞₂ (submoduleInProof_31 ⊞₂ j)) (i ⊞₂ (submoduleInProof_31 ⊞₂ j)) ≤ _
  have k1Impl := dist_triangle (i' ⊞₂ (submoduleInProof_31 ⊞₂ j)) (a' ⊞₂ (matrixDim ⊞₂ b)) (i ⊞₂ (submoduleInProof_31 ⊞₂ j))
  have k2Impl := dist_triangle (a' ⊞₂ (matrixDim ⊞₂ b)) R' (i ⊞₂ (submoduleInProof_31 ⊞₂ j))
  have k3 := dist_triangle R' R (i ⊞₂ (submoduleInProof_31 ⊞₂ j))
  have k4 := dist_triangle R (a ⊞₂ (matrixDim ⊞₂ b)) (i ⊞₂ (submoduleInProof_31 ⊞₂ j))
  have k5 : dist R' R ≤ δ := by rw [dist_comm]; exact s3Impl
  have k6 : dist (i' ⊞₂ (submoduleInProof_31 ⊞₂ j)) (i ⊞₂ (submoduleInProof_31 ⊞₂ j)) ≤
      δ + 4 * ε + (120 * o + 124 / sc.T) := by
    have : (120 : ℝ) * o + 124 / sc.T = (60 * o + 61 / sc.T) + (60 * o + 61 / sc.T) + 2 / sc.T := by ring
    have hEncardEqLtOfLeOfLt : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  linarith

end ArtinLSeries.FullImpl.MapZeroNeZeroTheory
