module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsTop
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeSqrt
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.EntropyEstimates.ScaleWindowEstimates.BinEntropyLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.HgoalCoprimeOneLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones


private theorem distBound_290 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private def toFunInvFun_28 {σ : Type} {Γ Δ : σ → Type} : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem distLeSum_10 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q₂ : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (s α)) (J₂ : ∀ α, w.AtTopMeasureCondition sc (Q₂ α) (s α))
    (hQ₂ : ∀ α, 4 * (Q α : ℝ) ≤ sc.τ * Q₂ α) (hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc.T)
    {Γ : Type} [Fintype Γ] {B : MixedSampleSpace → ∀ α, ZMod (Q α)} {X : MixedSampleSpace → Γ} {D : MixedSampleSpace → ∀ α, ZMod (Q₂ α)}
    (hU : IsUniformLocal fun ω => (B ω, X ω, D ω)) (ν : Γ → σ → ℤ) {qInProof : ℝ} (hR : ∀ x α, |(ν x α : ℝ)| ≤ qInProof)
    (extInProof_16 : ∀ α, qInProof / Q α ≤ 1 / 8) :
    dist ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α))) ⊞₂
        entropyFiltration w.A.toGaussianGeometry D)
      ((FamImpl.productSubmodules fun α => (J₂ α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
          (fun ω α => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))) ⊞₂
        entropyFiltration w.A.toGaussianGeometry D) ≤
      ∑ α, (70 * sc.e + 20 * binEntropyBound (2 * (qInProof / Q α) + 2 * sc.τ) sc.T) := by
  classical
  set A := w.A with hA
  set V : MixedSampleSpace → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α)) with hVdef
  have hIndepIdentity_40 : IsUniformLocal (pairVariables B (pairVariables X D)) := hU
  have hByIdentity_485 : IsUniformLocal (pairVariables V (pairVariables X D)) := by
    have := IsUniformLocal.addGt hIndepIdentity_40 (fun p : Γ × (∀ α, ZMod (Q₂ α)) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
    exact this
  obtain ⟨hV, hXD, hIndepIff_57⟩ := (indepIff).1 hByIdentity_485
  obtain ⟨hX, hD, hEvalAddMonoidHom⟩ := (indepIff).1 hXD
  have hIndepEqMono_23 : Indep V D := hIndepIff_57.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h; exact h.2)
  have hVD : IsUniformLocal (pairVariables V D) := (indepIff).2 ⟨hV, hD, hIndepEqMono_23⟩
  have hAddBound_18 : IsUniformLocal fun ω α => (V ω α, D ω α) :=
    ExportDependsOnTheory.submoduleIndep hVD (toFunInvFun_28 (Γ := fun α => ZMod (Q α)) (Δ := fun α => ZMod (Q₂ α)))
  obtain ⟨hIndep_22, hIndep_19⟩ := (iffCardSubmoduleIndep (E := fun α ω => (V ω α, D ω α))).1 hAddBound_18
  have hByIdentity_11 : ∀ α, IsUniformLocal fun ω => V ω α := fun α => ((indepIff).1 (hIndep_22 α)).1
  have hValueEqZero_33 : ∀ α, IsUniformLocal fun ω => D ω α := fun α => ((indepIff).1 (hIndep_22 α)).2.1
  have hIndepIdentity_77 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((indepIff).1 (hIndep_22 α)).2.2
  have hIndepIdentity_77 : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((indepIff).1 (hIndep_22 α)).2.2
  have valuationSubringInProof_116 : MutuallyIndependent fun α ω => D ω α := ((iffCardSubmoduleIndep (E := fun α ω => D ω α)).1 hD).2
  have hB : IsUniformLocal B := ((indepIff).1 hIndepIdentity_40).1
  have hCells : ∀ α, IsUniformLocal fun ω => B ω α := fun α => ((iffCardSubmoduleIndep (E := fun α ω => B ω α)).1 hB).1 α
  have hIndepEqIndepIff_10 : Indep B (pairVariables X D) := ((indepIff).1 hIndepIdentity_40).2.2
  set submoduleZMod_162 : ∀ α, MixedSampleSpace → ZMod (Q₂ α) := fun α ω => D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) with submoduleZMod_158
  set submoduleZMod_163 : ∀ α, MixedSampleSpace → ZMod (Q₂ α) := fun α ω => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
    with indepInProof_60
  have hEvalIdentity_5 : ∀ α, IsUniformLocal (submoduleZMod_162 α) := by
    intro α
    have hp : IsUniformLocal (pairVariables (fun ω => D ω α) (fun ω => V ω α)) := (indepIff).2 ⟨hValueEqZero_33 α, hByIdentity_11 α, (hIndepIdentity_77 α).symm⟩
    exact IsUniformLocal.computableGt (IsUniformLocal.addGt hp (fun v : ZMod (Q α) => (((v.val : ℤ)) : ZMod (Q₂ α))))
  have hIndepIffIdentity_16 : IsUniformLocal (pairVariables D (pairVariables B X)) := by
    exact ExportDependsOnTheory.submoduleIndep hIndepIdentity_40
      (Equiv.mk (fun p => (p.2.2, (p.1, p.2.1))) (fun p => (p.2.1, (p.2.2, p.1))) (fun _ => rfl) (fun _ => rfl) :
        ((∀ α, ZMod (Q α)) × Γ × (∀ α, ZMod (Q₂ α))) ≃ ((∀ α, ZMod (Q₂ α)) × (∀ α, ZMod (Q α)) × Γ))
  have hByIdentity_354 : ∀ α, IsUniformLocal (submoduleZMod_163 α) := by
    have h1 := IsUniformLocal.computableGt (IsUniformLocal.addGt hIndepIffIdentity_16 (fun p : (∀ α, ZMod (Q α)) × Γ =>
      fun α => ((((p.1 α).val : ℤ) + ν p.2 α : ℤ) : ZMod (Q₂ α))))
    exact fun α => ((iffCardSubmoduleIndep (E := fun α ω => submoduleZMod_163 α ω)).1 h1).1 α
  have hunit : ∀ α, dist ((J₂ α).Y (submoduleZMod_162 α) ⊞₂ entropyFiltration A.toGaussianGeometry (fun ω => D ω α))
      ((J α).Y (fun ω => V ω α) ⊞₂ entropyFiltration A.toGaussianGeometry (fun ω => D ω α)) ≤ 50 * sc.e := by
    intro α
    have hDV : Indep (fun ω => D ω α) (fun ω => V ω α) := (hIndepIdentity_77 α).symm
    have hIndepEqMono_10 : Indep (fun ω => D ω α) (lieLeNorm fun ω => V ω α) :=
      hDV.mono (fun _ _ h => h) (fun ω ω' h => by simp only [lieLeNorm, h])
    have hPosOfNeZeroIdentity_4 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    refine ArtinLSeries.MatrixDimDimData.distLeMul_10 w (J₂ α) (J α) (submoduleInProof_35 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      (hValueEqZero_33 α).1 (by simpa [ZMod.card] using hcard α) (hByIdentity_11 α) (hIndepIdentity_77 α)
      (fun d : ZMod (Q₂ α) => ((d.val : ℕ) : ℤ)) (hEvalIdentity_5 α) ?_
    have hInrGt_2 := submoduleZModLePow (X := fun ω => D ω α) (V := lieLeNorm fun ω => V ω α) (hValueEqZero_33 α) hIndepEqMono_10 (m := Q α) (fun ω => by
      have h1 : (((V ω α).val : ℕ) : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (V ω α)
      simp only [lieLeNorm]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ hPosOfNeZeroIdentity_4 (by norm_num)]
      linarith [hQ₂ α]
    refine le_trans (le_of_eq ?_) (hInrGt_2.trans hle)
    simp [lieLeNorm, submoduleZMod_162, mvPolynomialPolynomial_2]
  have hCardEqBy : ∀ α, dist ((J₂ α).Y (submoduleZMod_162 α)) ((J₂ α).Y (submoduleZMod_163 α)) ≤
      20 * sc.e + 20 * binEntropyBound (2 * (qInProof / Q α) + 2 * sc.τ) sc.T := by
    intro α
    refine PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w (J₂ α) (J₂ α) (hEvalIdentity_5 α) (hByIdentity_354 α) (by linarith [extInProof_16 α]) ?_
    have hValueNonneg_115 : Indep (fun ω => B ω α) (fun ω => ν (X ω) α) :=
      hIndepEqIndepIff_10.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by
        simp only [pairVariables, Prod.mk.injEq] at h; rw [h.1])
    have hInrGt_2 := submoduleZModLePow (X := fun ω => B ω α) (V := fun ω => ν (X ω) α) (hCells α) hValueNonneg_115 (m := qInProof)
      (fun ω => hR (X ω) α)
    refine le_trans ?_ hInrGt_2
    unfold eventProbability
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hNeInProof
    apply hω
    have hne' : (((mvPolynomialPolynomial_2 (fun ω => B ω α) (fun ω => ν (X ω) α) ω).val : ℤ)) = ((B ω α).val : ℤ) + ν (X ω) α := hNeInProof
    have hMulIdentity_14 : submoduleZMod_162 α ω = submoduleZMod_163 α ω := by
      show D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) =
        D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
      rw [← hne']
      rfl
    show (((submoduleZMod_162 α ω).val : ℤ)) = ((submoduleZMod_163 α ω).val : ℤ)
    rw [hMulIdentity_14]
  have hSubmoduleMatrixIdentity_80 : ∀ α, (J α).Y (fun ω => V ω α) ∈ ZeroFreeHalfPlane.submoduleMatrix_14 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨IsFixedByStabilizer.mono ((J α).fix _ (hByIdentity_11 α)) (fun ω ω' h => congrArg Prod.fst h), (J α).mean _ (hByIdentity_11 α)⟩
  have hSubmoduleMatrixIdentity_75 : ∀ α, (J₂ α).Y (submoduleZMod_162 α) ∈ ZeroFreeHalfPlane.submoduleMatrix_14 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨IsFixedByStabilizer.mono ((J₂ α).fix _ (hEvalIdentity_5 α)) (fun ω ω' h => by
      have h1 : V ω α = V ω' α := congrArg Prod.fst h
      have h2 : D ω α = D ω' α := congrArg Prod.snd h
      simp only [submoduleZMod_162, h1, h2]), (J₂ α).mean _ (hEvalIdentity_5 α)⟩
  have hSubmoduleMatrixIdentity_86 : ∀ α, entropyFiltration A.toGaussianGeometry (fun ω => D ω α) ∈ ZeroFreeHalfPlane.submoduleMatrix_14 A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨IsFixedByStabilizer.mono (submoduleMatrix_3 (hValueEqZero_33 α).1) (fun ω ω' h => congrArg Prod.snd h),
      ArtinLSeries.FamilyOperations.valueEqZero_63 (w := w) _ (hValueEqZero_33 α).1⟩
  have hcomapEq : entropyFiltration A.toGaussianGeometry D = boxSum Finset.univ fun α => entropyFiltration A.toGaussianGeometry fun ω => D ω α :=
    (ZeroFreeHalfPlane.spanIdentity_11 A valuationSubringInProof_116 (fun α => (hValueEqZero_33 α).1)).symm
  have hDimIdentity_3 := (ZeroFreeHalfPlane.distIdentity_18 A hIndep_19 hSubmoduleMatrixIdentity_80 hSubmoduleMatrixIdentity_86).2
  have hDimIdentity_5 := (ZeroFreeHalfPlane.distIdentity_18 A hIndep_19 hSubmoduleMatrixIdentity_75 hSubmoduleMatrixIdentity_86).2
  change dist (boxSum Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ entropyFiltration A.toGaussianGeometry D)
    (boxSum Finset.univ (fun α => (J₂ α).Y (submoduleZMod_163 α)) ⊞₂ entropyFiltration A.toGaussianGeometry D) ≤ _
  have h1 : dist (boxSum Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ entropyFiltration A.toGaussianGeometry D)
      (boxSum Finset.univ (fun α => (J₂ α).Y (submoduleZMod_162 α)) ⊞₂ entropyFiltration A.toGaussianGeometry D) ≤ ∑ α : σ, 50 * sc.e := by
    rw [hcomapEq, hDimIdentity_3, hDimIdentity_5]
    refine (distBound_290 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [dist_comm]
    exact hunit α
  have h2 : dist (boxSum Finset.univ (fun α => (J₂ α).Y (submoduleZMod_162 α)) ⊞₂ entropyFiltration A.toGaussianGeometry D)
      (boxSum Finset.univ (fun α => (J₂ α).Y (submoduleZMod_163 α)) ⊞₂ entropyFiltration A.toGaussianGeometry D) ≤
      ∑ α, (20 * sc.e + 20 * binEntropyBound (2 * (qInProof / Q α) + 2 * sc.τ) sc.T) := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact (distBound_290 _ _ _).trans (Finset.sum_le_sum fun α _ => hCardEqBy α)
  calc _ ≤ _ := dist_triangle _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring


private theorem matrixEqZero_157 {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type} {Z : MixedSampleSpace → Γ}
    {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : IsPolarToInvariants N) (hEvalEqNorm : IsFixedByStabilizer Z N) (hu : IsFixedByStabilizer Z' u) : conePairing N u = 0 := by
  have e := IndepIsDenseTheory.matrixIdentity_51 h hN hEvalEqNorm (ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z') hu
  rwa [boxEqTop, matrixEqZero_2] at e

private theorem spanEqSum_2 (A : ArithmeticGaussianGeometry) {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k}
    (hX : MutuallyIndependent submoduleExpIdentity_31) {x : κ → A.M.F} (hx : ∀ k, x k ∈ ZeroFreeHalfPlane.submoduleMatrix_14 A (submoduleExpIdentity_31 k)) :
    radius (boxSum Finset.univ x) ^ 2 = ∑ k, radius (x k) ^ 2 := by
  have h0 : ∀ k, (0 : A.M.F) ∈ ZeroFreeHalfPlane.submoduleMatrix_14 A (submoduleExpIdentity_31 k) := fun k => ⟨ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _, L2Filtration.valueEqZero_6⟩
  have e := (ZeroFreeHalfPlane.distIdentity_18 A hX hx h0).1
  rw [ArithmeticProofFramework.ResidueGeometry.LevelLift.spanEqZero_4 (fun _ _ => rfl)] at e
  exact e

private theorem matrixIdentity_76 (A : ArithmeticGaussianGeometry) {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k}
    (hX : MutuallyIndependent submoduleExpIdentity_31) {x f : κ → A.M.F} (hx : ∀ k, x k ∈ ZeroFreeHalfPlane.submoduleMatrix_14 A (submoduleExpIdentity_31 k))
    (hf : ∀ k, f k ∈ ZeroFreeHalfPlane.submoduleMatrix_14 A (submoduleExpIdentity_31 k)) :
    conePairing (boxSum Finset.univ x) (boxSum Finset.univ f) = ∑ k, conePairing (x k) (f k) := by
  have hxf : ∀ k, x k ⊞₂ f k ∈ ZeroFreeHalfPlane.submoduleMatrix_14 A (submoduleExpIdentity_31 k) :=
    fun k => (ZeroFreeHalfPlane.submoduleMatrix_19 A (submoduleExpIdentity_31 k)).box (x k) (hx k) (f k) (hf k)
  have e1 := powEqMatrix (boxSum Finset.univ x) (boxSum Finset.univ f)
  rw [(ZeroFreeHalfPlane.distIdentity_18 A hX hx hf).2, spanEqSum_2 A hX hxf, spanEqSum_2 A hX hx, spanEqSum_2 A hX hf] at e1
  have e2 : ∀ k, radius (x k ⊞₂ f k) ^ 2 = radius (x k) ^ 2 + radius (f k) ^ 2 + 2 * conePairing (x k) (f k) :=
    fun k => powEqMatrix _ _
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
  linarith

theorem matrixLeCard_5 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {N : ℕ} [NeZero N] (F : ∀ α, FamImpl w (ZMod (Q α))) {Γ : Type} [Fintype Γ]
    {B : MixedSampleSpace → ∀ α, ZMod (Q α)} {E : MixedSampleSpace → Γ} {Ξ : MixedSampleSpace → σ → ZMod N} (hU : IsUniformLocal (pairVariables B (pairVariables E Ξ)))
    (ν : Γ → σ → ℤ) {o : ℝ}
    (submoduleZMod_126 : ∀ α (B₀ : MixedSampleSpace → ZMod (Q α)) (X₀ : MixedSampleSpace → ZMod N), IsUniformLocal (pairVariables B₀ X₀) →
      conePairing ((F α).Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X₀))) (entropyFiltration w.A.toGaussianGeometry B₀) ≤ o) :
    conePairing ((FamImpl.productSubmodules F).Y (fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α))))
      (entropyFiltration w.A.toGaussianGeometry B) ≤ Fintype.card σ * o := by
  classical
  set constantZeroImpl : MixedSampleSpace → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α : ℤ) : ZMod (Q α)) with constantZeroInProof_9
  have hConstantZeroIdentity_5 : IsUniformLocal (pairVariables constantZeroImpl (pairVariables E Ξ)) :=
    IsUniformLocal.addGt hU (fun p : Γ × (σ → ZMod N) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
  obtain ⟨hB0, hIndepIff_65, hIndepIff_76⟩ := (indepIff).1 hConstantZeroIdentity_5
  obtain ⟨hE, powerSeriesCoeff_13, hIndepIff_59⟩ := (indepIff).1 hIndepIff_65
  obtain ⟨hB, -, hBi⟩ := (indepIff).1 hU
  have hBEImpl : Indep B E := hBi.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h; exact h.1)
  have hIndepEqMono_32 : Indep constantZeroImpl E := hIndepIff_76.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h; exact h.1)
  have hIndepIdentity_112 : Indep E (pairVariables constantZeroImpl Ξ) := (Indep.elimInProof hIndepIff_76 hIndepIff_59).2
  have hConstantZeroEqIndepIff : IsUniformLocal (pairVariables constantZeroImpl Ξ) := (indepIff).2 ⟨hB0, powerSeriesCoeff_13, hIndepIff_76.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h; exact h.2)⟩
  let e : (∀ α, ZMod (Q α)) × (σ → ZMod N) ≃ ∀ α, ZMod (Q α) × ZMod N :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZU : IsUniformLocal (fun ω α => ((fun α ω => (constantZeroImpl ω α, Ξ ω α)) : ∀ α, MixedSampleSpace → ZMod (Q α) × ZMod N) α ω) :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hConstantZeroEqIndepIff e
  obtain ⟨hValLt, submoduleSize_26⟩ := iffCardSubmoduleIndep.1 hZU
  obtain ⟨hConstantZeroSubmodule, hConstantZeroSubmodule_2⟩ := iffCardSubmoduleIndep.1 (show IsUniformLocal (fun ω α => ((fun α ω => constantZeroImpl ω α) : ∀ α, MixedSampleSpace → ZMod (Q α)) α ω)
    from hB0)
  set V : MixedSampleSpace → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α)) with hVdef
  set x : σ → w.A.M.F := fun α => (F α).Y (mvPolynomialPolynomial_2 (fun ω => constantZeroImpl ω α) (lieLeNorm (fun ω => Ξ ω α))) with hxdef
  set f : σ → w.A.M.F := fun α => entropyFiltration w.A.toGaussianGeometry (fun ω => constantZeroImpl ω α) with hfdefImpl
  have hVeqImpl : V = fun ω => constantZeroImpl ω + (fun α => (((Ξ ω α).val : ℤ) : ZMod (Q α))) := by
    funext ω α
    simp only [hVdef, constantZeroInProof_9, Pi.add_apply]
    push_cast
    ring
  have hVU : IsUniformLocal V := by
    rw [hVeqImpl]
    exact IsUniformLocal.computableGt (IsUniformLocal.addGt hConstantZeroEqIndepIff (fun ξ : σ → ZMod N => fun α => (((ξ α).val : ℤ) : ZMod (Q α))))
  have hptImpl : (FamImpl.productSubmodules F).Y V = boxSum Finset.univ x := by
    show FamImpl.spanUniv_5 F V = _
    unfold FamImpl.spanUniv_5
    refine spanIdentity (fun α _ => ?_)
    simp only [hxdef]
    congr 1
    funext ω
    simp only [hVdef, constantZeroInProof_9, mvPolynomialPolynomial_2, lieLeNorm]
    push_cast
    ring
  have hsh : ∀ α, IsUniformLocal (mvPolynomialPolynomial_2 (fun ω => constantZeroImpl ω α) (lieLeNorm (fun ω => Ξ ω α))) := fun α =>
    IsUniformLocal.computableGt (IsUniformLocal.addGt (hValLt α) (fun ξ : ZMod N => ((ξ.val : ℤ) : ZMod (Q α))))
  have hx : ∀ α, x α ∈ ZeroFreeHalfPlane.submoduleMatrix_14 w.A (fun ω => (constantZeroImpl ω α, Ξ ω α)) := fun α =>
    ⟨IsFixedByStabilizer.mono ((F α).fix _ (hsh α)) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [mvPolynomialPolynomial_2, lieLeNorm, h.1, h.2]), (F α).mean _ (hsh α)⟩
  have hf : ∀ α, f α ∈ ZeroFreeHalfPlane.submoduleMatrix_14 w.A (fun ω => (constantZeroImpl ω α, Ξ ω α)) := fun α =>
    ⟨IsFixedByStabilizer.mono (submoduleMatrix_3 (hConstantZeroSubmodule α).1) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.1), ArtinLSeries.FamilyOperations.valueEqZero_63 _ (hConstantZeroSubmodule α).1⟩
  have hMapZeroDistinct_7 : entropyFiltration w.A.toGaussianGeometry constantZeroImpl = boxSum Finset.univ f :=
    (ZeroFreeHalfPlane.spanIdentity_11 w.A hConstantZeroSubmodule_2 (fun α => (hConstantZeroSubmodule α).1)).symm
  have hSubmoduleMatrixIdentity_124 : IsFixedByStabilizer (pairVariables constantZeroImpl Ξ) ((FamImpl.productSubmodules F).Y V) := IsFixedByStabilizer.mono ((FamImpl.productSubmodules F).fix V hVU) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp only [hVeqImpl, h.1, h.2])
  have h1 : conePairing ((FamImpl.productSubmodules F).Y V) (entropyFiltration w.A.toGaussianGeometry B) + conePairing ((FamImpl.productSubmodules F).Y V) (entropyFiltration w.A.toGaussianGeometry E) ≤
      conePairing ((FamImpl.productSubmodules F).Y V) (entropyFiltration w.A.toGaussianGeometry (pairVariables B E)) := by
    rw [(entropyFiltration_pair_and_orthogonal_of_indep hBEImpl).1]
    exact RadialMetricAction.matrixBound _ _ _
  have h2 : entropyFiltration w.A.toGaussianGeometry (pairVariables B E) = entropyFiltration w.A.toGaussianGeometry (pairVariables constantZeroImpl E) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [pairVariables, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      have h' := congrFun h.1 α
      simp only [constantZeroInProof_9, h.2] at h'
      exact add_right_cancel h'
    · simp only [pairVariables, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      simp only [constantZeroInProof_9, h.1, h.2]
  have h3 : conePairing ((FamImpl.productSubmodules F).Y V) (entropyFiltration w.A.toGaussianGeometry (pairVariables constantZeroImpl E)) =
      conePairing ((FamImpl.productSubmodules F).Y V) (entropyFiltration w.A.toGaussianGeometry constantZeroImpl) := by
    rw [(entropyFiltration_pair_and_orthogonal_of_indep hIndepEqMono_32).1, matrixIdentity, boxMidIdentityEq, matrixIdentity ((FamImpl.productSubmodules F).Y V)]
    exact IndepIsDenseTheory.matrixIdentity_51 hIndepIdentity_112 (matrixCondition hE.1) (submoduleMatrix_3 hE.1)
      (IsFixedByStabilizer.mono (submoduleMatrix_3 hB0.1) (fun ω ω' h => by simp only [pairVariables, Prod.mk.injEq] at h; exact h.1)) hSubmoduleMatrixIdentity_124
  have h4 : conePairing ((FamImpl.productSubmodules F).Y V) (entropyFiltration w.A.toGaussianGeometry E) = 0 := by
    rw [matrixIdentity]
    exact matrixEqZero_157 hIndepIdentity_112 (matrixCondition hE.1) (submoduleMatrix_3 hE.1) hSubmoduleMatrixIdentity_124
  have h5 : conePairing ((FamImpl.productSubmodules F).Y V) (entropyFiltration w.A.toGaussianGeometry constantZeroImpl) = ∑ α, conePairing (x α) (f α) := by
    rw [hptImpl, hMapZeroDistinct_7]
    exact matrixIdentity_76 w.A submoduleSize_26 hx hf
  have h6Impl : ∑ α, conePairing (x α) (f α) ≤ ∑ _α : σ, o :=
    Finset.sum_le_sum fun α _ => submoduleZMod_126 α (fun ω => constantZeroImpl ω α) (fun ω => Ξ ω α) (hValLt α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h6Impl
  show conePairing ((FamImpl.productSubmodules F).Y V) (entropyFiltration w.A.toGaussianGeometry B) ≤ _
  rw [h2, h3, h4] at h1
  linarith

end ArtinLSeries.HgoalCoprimeOneLeftTheory
