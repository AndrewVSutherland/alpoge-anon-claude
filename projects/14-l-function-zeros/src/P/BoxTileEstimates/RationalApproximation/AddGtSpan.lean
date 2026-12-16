module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.BoxTileEstimates.RationalApproximation.ZModLeE
public import P.BoxTileEstimates.RationalApproximation.ZModLeAdd
public import P.BoxTileEstimates.RationalApproximation.DistGt
public import P.BoxTileEstimates.RationalApproximation.HgLoc
public import P.BoxTileEstimates.RationalApproximation.AddGtSpan2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

namespace RpowMulNatCastRpowNegOneTheory

theorem powLeAdd {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    4 * o + 2 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hderivPowAt : (8 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (8 : ℝ) ^ 6 ≤ 10 ^ 6).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hT0Impl _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast hT0Impl.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast hT0Impl.le]; congr 1; norm_num
  have h6Impl : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast hT0Impl.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hByIdentity_187 : a ≤ 1 / 8 := by
    by_contra hc
    push_neg at hc
    have h1 : (1 / 8 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h1Impl : 1 / T ≤ (1 / 8 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) hderivPowAt
    linarith
  rw [h2]
  rw [h3] at ho
  have hsq : 0 ≤ a ^ 2 := by positivity
  have hb : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have k1Impl : a ^ 2 * a ≤ a ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left hByIdentity_187 hsq
  have k2Impl : a ^ 2 * (a * a ^ 3) ≤ a ^ 2 * (1 / 8 * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hByIdentity_187 hb (by positivity) (by norm_num)) hsq
  have e3Impl : a ^ 3 = a ^ 2 * a := by ring
  have e6 : a ^ 6 = a ^ 2 * (a * a ^ 3) := by ring
  have : 2 / T = 2 * a ^ 6 := by rw [← h6Impl]; ring
  nlinarith

end RpowMulNatCastRpowNegOneTheory

theorem oneSmulGe (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ)
    (cardInProof_127 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (logInProof_156 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : FamImpl w (∀ α, ZMod (Q α))} {y : FamImpl w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le zMod_2 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ sc.G sc.G o) (hyR : FamilyOperations.RationalPointInProof y sc.G sc.G o)
    {primesSubmodule_3 yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (eqvInProof_54 : ∀ P, Eqv (primesSubmodule_3 P)) (isAlgebraicInProof_148 : ∀ P, Eqv (yp P)) (hξ : ArithmeticSearchHeightsCondition sc τ' ξ primesSubmodule_3 ε) (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε) :
    sc.ω.EvalGtNcardCondition (2 * ε + ResidueFamilyEstimates.oneInProof sc 1) fun P => DistSubmoduleCondition (δ + 4 * ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 1) (primesSubmodule_3 P) (yp P) := by
  classical
  have he : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z, hZImpl, -⟩ := isRatLeSqrt ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : MixedSampleSpace => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : MixedSampleSpace → ∀ α, ZMod (Q α) := fun o => (Z o).1 with gam_3
  set X : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => (Z o).2 with hDerivativeIdentity_3
  have modInProof : IsUniformLocal fun o => (A o, X o) := hZImpl
  have hA : IsUniformLocal A := submoduleSubmoduleHA modInProof
  have hX : IsUniformLocal X := submoduleHASubmodule modInProof
  have hA' : IsUniformLocal fun o => zMod_2 (A o) (X o) := (SubtypeProdEquivProdMulModLeftTheory.zModLeAdd_2 1 modInProof).1
  have hq0Impl := hle.2 A X modInProof
  have hONonneg_2 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := rationalPoint_11 A hA
    exact dist_nonneg.trans hz
  have hCastNonnegIdentity := RpowMulNatCastRpowNegOneTheory.powLeAdd hT.1 ho
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω
    (DistSmulCoreTheory.zModLeE eqvInProof_54 hξ) (DistSmulCoreTheory.zModLeE isAlgebraicInProof_148 hy)) (OneDivMulEqDivPowLePowIffLeftTheory.distGt_7 (rationalPoint_11 A hA) (hyR X hX)))
    (OneDivMulEqDivPowLePowIffLeftTheory.distGt_7 (rationalPoint_11 _ hA') (hyR X hX))
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM ?_ ?_
  · rw [he]
    have h2 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  rintro P errInProof_14 ⟨⟨⟨g1, g2⟩, r1⟩, r2⟩
  obtain ⟨-, ContainsSpecialLinearCharZero, SubmonoidSubmoduleCondition, hEE, hEAImpl, hEX, hESImpl⟩ := SubtypeProdEquivProdMulModLeftTheory.zModLeAdd_2 ((P : ℕ) ^ sc.n) modInProof
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hm0 : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
  have coefficientNormInProof : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hEBound : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.addLeLog]
  have hτ1 : τ' ≤ 1 := tendstoAtTop_25.trans (sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg sc.valuePos.le (by linarith)) hEBound))
  have hConstantCoeffEqZero_2 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hAevalGtElim : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hLeMulOfOneLeRightIdentity_2 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [hAevalGtElim α])
  have hmqImpl : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (hConstantCoeffEqZero_2 α)]; nlinarith [hq α]
  have hMLeIntermediateField : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (hConstantCoeffEqZero_2 α) (hLeMulOfOneLeRightIdentity_2 α)).trans (hmqImpl α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [hAevalGtElim α])]; nlinarith [hQ α]
  refine PiSplitAtProdAssocTheory.hgLoc (eqvInProof_54 P) (isAlgebraicInProof_148 P) hEE ?_
  have d1 := g1 _ hA' _ (PiSplitAtProdAssocTheory.addGt_2 hEE) fun α => (hESImpl α).trans (by linarith [hMLeIntermediateField α, hmqImpl α, hwr α])
  have d2 := g1 A hA ContainsSpecialLinearCharZero (submoduleSubmoduleHA hEE) fun α => (hEAImpl α).trans (by linarith [hMLeIntermediateField α, hmqImpl α])
  have d3 := g2 X hX SubmonoidSubmoduleCondition (submoduleHASubmodule hEE) fun α => (hEX α).trans (by linarith [hmqImpl α])
  have t3Impl : dist (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ y.Y X)) (w.A.reduceFiltration P (ξ.Y A ⊞₂ y.Y X)) ≤ δ :=
    (w.distBound_9 P _ _).trans (by rw [dist_comm]; exact hq0Impl)
  rw [← (w.core P).isometryInProof.dist_eq, Core.coneIdentityMatrixEq, Core.coneIdentityMatrixEq]
  set a' := w.A.reduceFiltration P (ξ.Y fun o => zMod_2 (A o) (X o))
  set a := w.A.reduceFiltration P (ξ.Y A)
  set b := w.A.reduceFiltration P (y.Y X)
  set i' := (w.core P).evalEqZero_2 (primesSubmodule_3 P fun o => ContainsSpecialLinearCharZero o + SubmonoidSubmoduleCondition o)
  set i := (w.core P).evalEqZero_2 (primesSubmodule_3 P ContainsSpecialLinearCharZero)
  set j := (w.core P).evalEqZero_2 (yp P SubmonoidSubmoduleCondition)
  have u1 := RadialMetricAction.distBound i' j a' b
  have primrecGtUnpair := RadialMetricAction.distBound a b i j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have c3Impl : dist j b = dist b j := dist_comm _ _
  have ofNatCond : dist (a' ⊞₂ b) (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ y.Y X)) =
      dist (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ y.Y X)) (a' ⊞₂ b) := dist_comm _ _
  have hPowEqLeTrans_3 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
  linarith [dist_triangle (i' ⊞₂ j) (a' ⊞₂ b) (i ⊞₂ j),
    dist_triangle (a' ⊞₂ b) (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ y.Y X))
      (w.A.reduceFiltration P (ξ.Y A ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.reduceFiltration P (ξ.Y A ⊞₂ y.Y X)) (a ⊞₂ b) (i ⊞₂ j)]

theorem addGtSpan_3 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ)
    (cardInProof_127 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (logInProof_156 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : FamImpl w (∀ α, ZMod (Q α))} {y : FamImpl w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le zMod_2 ξ (FamImpl.famInProof_4 (FamImpl.productSubmodules fun _ : σ => FamImpl.filterLocal θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ sc.G sc.G o) (hyR : FamilyOperations.RationalPointInProof y sc.G sc.G o)
    {primesSubmodule_3 yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (eqvInProof_54 : ∀ P, Eqv (primesSubmodule_3 P)) (isAlgebraicInProof_148 : ∀ P, Eqv (yp P)) (hξ : ArithmeticSearchHeightsCondition sc τ' ξ primesSubmodule_3 ε) (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε) :
    sc.ω.EvalGtNcardCondition (2 * ε + ResidueFamilyEstimates.oneInProof sc 1) fun P => DistSubmoduleCondition (δ + 4 * ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 1) (primesSubmodule_3 P)
      (fun E => boxSum Finset.univ (fun α => θ • entropyFiltration (w.core P).W' fun o => E o α) ⊞₂ yp P E) :=
  MapZeroNeZeroTheory.addGtSpan hT hτ tendstoAtTop_25 cardInProof_127 hq hlq hQ logInProof_156 θ hθ hle ho rationalPoint_11 hyR eqvInProof_54 isAlgebraicInProof_148 hξ hy

end ArtinLSeries.FullImpl
