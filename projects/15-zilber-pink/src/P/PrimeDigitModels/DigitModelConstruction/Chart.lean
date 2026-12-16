module

public import P.PrimeDigitModels.DigitModelConstruction.ZModOnePoint

import P.PrimeDigitModels.DigitModelConstruction.SpanUnivGeMatrixCondition

import P.PrimeDigitModels.DigitModelConstruction.MatrixLeMul

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (SetoidKerCondition)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Eqv
export _root_.ArithmeticProofFramework.ResidueGeometry.Eqv (aevalEqU)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Eqv
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.IsPolarToInvariants (smul)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Le
export _root_.ArithmeticProofFramework.ResidueGeometry.Le (smul)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Le
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixIdentity_58 matrixBound_2 shiftProj addIdentity_17 projFixedByStabilizer projMonoEq)
export _root_.ArithmeticProofFramework.ResidueGeometry (distBoundUIdentityEq projIdentity up)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem spanUnivIdentity {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : spanUniv_4 W n (fun α => natDegreeNeEval (g α) E) = spanUniv_4 W n E ∧
      spanUniv_4 W n E = boxSum (Finset.range n) fun i => entropyFiltration W fun ω α => lowDigits p i (E α ω) :=
  ⟨PolynomialIdentityCondition_2.subgroupInProof_22 (mapSumMapMulGt E hg) hE, spanUnivEqSpan hE⟩

private theorem matrixIdentity_556 {Γ Δ Θ : Type} {A : MixedSampleSpace → Γ} {C : MixedSampleSpace → Δ} {J : MixedSampleSpace → Θ}
    (hind : Indep A C) (hsplit : entropyFiltration W A ⊞₂ entropyFiltration W C = entropyFiltration W J) {y : W.M.F} (hy : IsFixedByStabilizer A y ∨ IsFixedByStabilizer C y) :
    conePairing y (entropyFiltration W J) = conePairing y (entropyFiltration W A) + conePairing y (entropyFiltration W C) := by
  rw [← hsplit, ← (entropyFiltration_pair_and_orthogonal_of_indep hind).1]
  rcases hy with hy | hy
  · rw [(matrixIdentity_19 hind hy).1, (matrixIdentity_19 hind hy).2, add_zero]
  · rw [(entropyFiltration_pair_and_orthogonal_of_indep hind).1, boxMidIdentityEq, ← (entropyFiltration_pair_and_orthogonal_of_indep hind.symm).1, (matrixIdentity_19 hind.symm hy).1,
      (matrixIdentity_19 hind.symm hy).2, zero_add]

theorem existsSpanUnivMatrixCondition_2 {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {B : FamElimInrDepNilData}
    (hB : B.Is fun ω α => E α ω) : ∃ hyInProof_2, L2Filtration.IsOpposite (spanUniv_4 W n E) hyInProof_2 ∧
        (IsPolarToInvariants (spanUniv_4 W n E) ∧ B.subringInProof_3 (spanUniv_4 W n E)) ∧
      (IsPolarToInvariants hyInProof_2 ∧ B.subringInProof_3 hyInProof_2) ∧ (∀ y, B.subalgebraMvPolynomial W y → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W n E) hyInProof_2 y) ∧
      ∀ i < n, ∀ y, IsFixedByStabilizer (fun ω α => digitAt p i (E α ω)) y → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W n E) hyInProof_2 y := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  obtain ⟨𝒦, hK'⟩ := existsFlatIndicatorIdentity D hE
  have hK := hK'.flat
  have hKN : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x := fun x hx => ⟨hK'.topInProof_2 x hx, hK'.fix x hx⟩
  have hxiV := spanUnivEqSpan (W := W) hE
  have hind : ∀ k ≤ n, Indep (zModQ k E) (submoduleZMod_39 k E) := fun k hk => indepSubmoduleZMod hE hk
  have hsplit : ∀ k ≤ n, entropyFiltration W (zModQ k E) ⊞₂ entropyFiltration W (submoduleZMod_39 k E) = entropyFiltration W fun ω α => E α ω :=
      fun k hk => by
    rw [← submoduleZModIdentity_9 hk, (entropyFiltration_pair_and_orthogonal_of_indep (hind k hk)).1]
  have hJImpl : (entropyFiltration W fun ω α => E α ω) ∈ 𝒦 := by
    rw [← hsplit 0 (Nat.zero_le _)]; exact hK.box _ (hK'.low (Nat.zero_le _)) _ (hK'.high 0)
  have hlo : ∀ k ∈ Finset.range n, entropyFiltration W (zModQ k E) ∈ 𝒦 := fun k hk => hK'.low
      (Finset.mem_range.1 hk).le
  have hhi : ∀ k ∈ Finset.range n, entropyFiltration W (submoduleZMod_39 k E) ∈ 𝒦 := fun k _ => hK'.high k
  have hx : spanUniv_4 W n E ∈ 𝒦 := hxiV ▸ hK.spanMembership hlo
  have hxc : (boxSum (Finset.range n) fun k => entropyFiltration W (submoduleZMod_39 k E)) ∈ 𝒦 := hK.spanMembership hhi
  have hon : ∀ z ∈ 𝒦, B.subringInProof_3 z := fun z hz => IsFixedByStabilizer.on (hKN z hz).2 (le_of_eq hB.symm)
  have htop : FamElimInrDepNilData.top W B = entropyFiltration W fun ω α => E α ω := FamElimInrDepNilData.Is.top hB
  have hsum : spanUniv_4 W n E ⊞₂ (boxSum (Finset.range n) fun k => entropyFiltration W (submoduleZMod_39 k E)) = (n : NNReal) •
      FamElimInrDepNilData.top W B := by
    rw [htop]
    refine hK.ext (hK.box _ hx _ hxc) (hK.smul _ _ hJImpl) fun z hz => ?_
    rw [hK.add _ hx _ hxc _ hz, hxiV, hK.matrixBound_2 hz hlo, hK.matrixBound_2 hz hhi,
      ← Finset.sum_add_distrib, matrixIdentity_2,
      Finset.sum_congr rfl fun k hk => (hK.add _ (hlo k hk) _ (hhi k hk) _ hz).symm]
    rw [Finset.sum_congr rfl fun k hk => by rw [hsplit k (Finset.mem_range.1 hk).le]]
    simp
  obtain ⟨ihInProof_2, hN', hBoxConditionGtAlgebraMap, edgeInProof_6⟩ := pointSubmoduleMatrixCondition ⟨(hKN _ hxc).1, hon _ hxc⟩ (hon _ hx) hsum
  refine ⟨_, ihInProof_2, ⟨(hKN _ hx).1, hon _ hx⟩, ⟨hN', hBoxConditionGtAlgebraMap⟩,
    fun y hy => (matrixIdentity_58 ihInProof_2 ⟨(hKN _ hx).1, hon _ hx⟩ ⟨hN', hBoxConditionGtAlgebraMap⟩ hy).1, fun i hi y hy => ?_⟩
  have comapInProof_11 : IsDeterminedBy (fun ω α => digitAt p i (E α ω)) fun ω α => E α ω := fun ω ω' e => by
    funext α; exact congrArg (digitAt p i) (congrFun e α)
  have subringInProof_508 : B.subringInProof_3 y := IsFixedByStabilizer.on hy (by unfold FamElimInrDepNilData.SetoidKerCondition; rw [← hB]; exact setoidBound_2 comapInProof_11)
  refine edgeInProof_6 y subringInProof_508 ?_
  have heq : ∀ k ∈ Finset.range n, conePairing y (FamElimInrDepNilData.top W B) = conePairing y (entropyFiltration W (zModQ k E)) + conePairing y
      (entropyFiltration W (submoduleZMod_39 k E)) :=
    fun k hk => by
      have hknImpl := (Finset.mem_range.1 hk).le
      rw [htop]
      refine matrixIdentity_556 (hind k hknImpl) (hsplit k hknImpl) ?_
      by_cases hik : k ≤ i
      · exact .inr (IsFixedByStabilizer.mono hy fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      · refine .inl (IsFixedByStabilizer.mono hy fun ω ω' e => funext fun α => ?_)
        rw [← zModIdentity_7 (not_le.1 hik) hknImpl, show lowDigits p k (E α ω) = _ from congrFun e α,
          zModIdentity_7 (not_le.1 hik) hknImpl]
  have h1 := matrixBound_2 y (Finset.range n) fun k => entropyFiltration W (zModQ k E)
  have h2 := matrixBound_2 y (Finset.range n) fun k => entropyFiltration W (submoduleZMod_39 k E)
  rw [hxiV]
  calc ((n : NNReal) : ℝ) * conePairing y (FamElimInrDepNilData.top W B)
      = ∑ k ∈ Finset.range n, (conePairing y (entropyFiltration W (zModQ k E)) + conePairing y (entropyFiltration W (submoduleZMod_39 k E))) := by
        rw [← Finset.sum_congr rfl heq]; simp
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

theorem chartImpl {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0)
        (hγ : ∀ α i, IsBoundedWeight p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, IsFixedByStabilizer (natDegreeNeEval (g α) E) (x α))
    (h : ∀ α, IsAsymptotic (truncEntropySum W (n + 1) (natDegreeNeEval (g α) E)) (x α) (digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E)))
        (hp : 3 ≤ p) :
    IsAsymptotic (spanUniv_4 W (n + 1) E) (boxSum Finset.univ x) (boxSum Finset.univ fun α =>
      boxSum (Finset.range (n + 1)) fun i => D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E)) := by
  have key := spanUnivGtAdd (D := D) hE hg hγ hx h hp
  convert key using 2
  funext α
  rw [digitFiltration]
  exact spanIdentity fun i hi => by rw [zModEqSubmoduleZMod _ _ (Finset.mem_range.1 hi)]

theorem spanUnivIff {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : IsFixedByStabilizer (fun ω β => E (i β) ω) x) (hy : IsFixedByStabilizer (fun ω β => E (i β) ω) y) :
    IsAsymptotic (spanUniv_4 W n E) x y ↔ IsAsymptotic (spanUniv_4 W n (E ∘ i)) x y := by
  show asymptoticDist _ x y = 0 ↔ asymptoticDist _ x y = 0
  rw [spanUnivIdentity_3 hE i hx hy]

theorem spanUnivGeMatrixCondition_2 (h : IsAdmissibleWindow p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : IsBoundedWeight p γ)
    {q y : PrimePowerFiltrationRule W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (instValuationSubringMax : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (q L) (liftDigitFiltration D η l j ϱ γ L))
    (ny : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (y L) (liftDigitFiltration D η l j ϱ 0 L))
        {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p ≤
        radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      IsAsymptotic (spanUniv_4 W (j + 1) ![E₁, E₂]) (fibZMod p C (lab q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂ ⊞₂ indicatorIdentityZMod D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, IsPolarToInvariants (fibZMod p C (lab q y E₁ E₂) s ⊞₂ t • spanUniv_4 W (j + 1) ![E₁, E₂])) :=
  spanUnivGeMatrixCondition_3 hE h hγ hq hy instValuationSubringMax ny C s

private theorem xEqY_48 {x y : W.M.F} (h : radius x ≤ radius y)
    (h' : radius y ^ 2 ≤ conePairing x y) : x = y := by
  have hx : 0 ≤ radius x := dist_nonneg
  have hd : dist x y ^ 2 ≤ 0 := by simp only [conePairing] at h'; nlinarith
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

private theorem eqvGt_3 {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : Eqv G) (t : ℝ≥0) : Eqv fun L => t • G L :=
  fun g L hL => by rw [smul_comm, hG g L hL]

theorem IsGoodRule.indZModGt (h : IsAdmissibleWindow p η l) {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
    {c ϱ : ℝ≥0} (hLamBound_3 : c ≤ ϱ)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : shiftProj W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', hEImpl, hI⟩ := isRatLeSqrt (ZMod (p ^ j)) hE.1
  have hP : IsUniformLocal (pairVariables E E') := indepIff.mpr ⟨hE, hEImpl, hI.symm⟩
  rw [addIdentity_17 (eqvGt_3 hG.isCenteredEquivariant.eqv ϱ) c hP]
  obtain ⟨-, -, hI⟩ := indepIff.mp hP
  have hK := submoduleMatrixIsClosed (X := W.M.F) E
  have hpr := projIdentity hK.1 hK.2 (ϱ • G E' ⊞₂ c • entropyFiltration W fun ω => E ω + E' ω)
  cases j with
  | zero =>
    have hz : ∀ {L : MixedSampleSpace → ZMod (p ^ 0)}, IsUniformLocal L → G L = 0 := fun hL => by
      have h := IsGoodRule.powEqFinrank h hG hL
      rw [Nat.cast_zero, zero_mul] at h
      exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have hA : (fun ω => E ω + E' ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ =>
        Subsingleton.elim _ _
    rw [hA, valueEqZero_20, hz hE, hz hEImpl, RadialMetricAction.valueEqZero_10, RadialMetricAction.valueEqZero_10, boxEqTop]
    have h2 := (projIdentity hK.1 hK.2 0).2.1
    rw [matrixEqZero_2] at h2
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2.symm)
  | succ n =>
  set A : MixedSampleSpace → ZMod (p ^ (n + 1)) := fun ω => E ω + E' ω with hA
  have hMulLeExp_5 : Indep A E := (Indep.mvPolynomialDvdAeval hEImpl hI.symm fun a => Equiv.addLeft a).2
  have hIndepIdentity_16 : Indep A E' := (Indep.mvPolynomialDvdAeval hE hI fun a => Equiv.addRight a).2
  have hSuppLogBound : IsUniformLocal A := (Indep.mvPolynomialDvdAeval hE hI fun a => Equiv.addRight a).1
  have hfix : ∀ {Γ : Type} (Z : MixedSampleSpace → Γ), _ := fun {Γ} Z => (submoduleMatrixIsClosed (X := W.M.F) Z).1
  have hSubmoduleMatrixIdentity_35 : ∀ {L : MixedSampleSpace → ZMod (p ^ (n + 1))}, IsUniformLocal L → IsFixedByStabilizer L (G L) := fun hL =>
      Eqv.aevalEqU hG.isCenteredEquivariant.eqv hL
  have encodeInProof_9 : ∀ {L : MixedSampleSpace → ZMod (p ^ (n + 1))}, IsUniformLocal L → IsPolarToInvariants (G L) := fun hL => hG.isCenteredEquivariant.isCentered _ hL
  have analyticAtInProof_74 : IsFixedByStabilizer A (c • entropyFiltration W A) := (hfix A).smul c _ (submoduleMatrix_3 hSuppLogBound.1)
  have hu : IsFixedByStabilizer E (c • G E) := (hfix E).smul c _ (hSubmoduleMatrixIdentity_35 hE)
  set z := ϱ • G E' ⊞₂ c • entropyFiltration W A with hz
  show proj {y | IsFixedByStabilizer E y} z = c • G E
  set m := proj {y : W.M.F | IsFixedByStabilizer E y} z
  have hnm : radius m ^ 2 ≤ radius (c • G E) * radius m := by
    rw [← hpr.2.1, hz, boxMidIdentityEq]; exact IsGoodRule.matrixLeMul_3 hP h hG hLamBound_3 hpr.1
  have h1 : radius m ≤ radius (c • G E) := by
    by_contra hlt
    have h0 : 0 ≤ radius (c • G E) := dist_nonneg
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) (h0.trans_lt (not_le.1 hlt))]
  have hX : ϱ • G E' = (ϱ - c) • G E' ⊞₂ c • G E' := by rw [addIdentity_5, tsub_add_cancel_of_le hLamBound_3]
  have hXN : IsPolarToInvariants ((ϱ - c) • G E' ⊞₂ c • G E') := by rw [← hX]; exact IsPolarToInvariants.smul (encodeInProof_9 hEImpl) ϱ
  have hassoc := (distIdentity_2 hIndepIdentity_16.symm (IsPolarToInvariants.smul (encodeInProof_9 hEImpl) (ϱ - c)) (IsPolarToInvariants.smul (encodeInProof_9 hEImpl) c) hXN
    ((hfix E').smul _ _ (hSubmoduleMatrixIdentity_35 hEImpl)) ((hfix E').smul _ _ (hSubmoduleMatrixIdentity_35 hEImpl)) (hfix A).zero analyticAtInProof_74).2.2
  rw [boxEqTop, boxMidIdentityEq 0, boxEqTop] at hassoc
  have hneg : (fun ω => E ω + -A ω) = fun ω =>
      (((-1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E' ω) := by
    funext ω; simp only [hA, Units.val_neg, Units.val_one]; ring
  have hshift := addIdentity_10 (eqvGt_3 hG.isCenteredEquivariant.eqv c) (Le.smul (IsGoodRule.succHG h hG) c) hE
      hMulLeExp_5.symm fun a => -a
  beta_reduce at hshift
  rw [hneg, hG.unit _ E' hEImpl] at hshift
  have hzeq : z = (ϱ - c) • G E' ⊞₂ (c • G E ⊞₂ c • entropyFiltration W A) := by rw [hz, hX, ← hassoc, hshift]
  have hMatrixEqMatrixCondition : conePairing (c • G E) ((ϱ - c) • G E') = 0 := matrixEqZero_3 hI (IsPolarToInvariants.smul (encodeInProof_9 hE) c) hu
      ((hfix E').smul _ _ (hSubmoduleMatrixIdentity_35 hEImpl))
  have h0F : conePairing (c • G E) (c • entropyFiltration W A) = 0 := matrixEqZero_3 hMulLeExp_5.symm (IsPolarToInvariants.smul (encodeInProof_9 hE) c) hu analyticAtInProof_74
  have hlowImpl : radius (c • G E) ^ 2 ≤ conePairing (c • G E) z := by
    rw [hzeq]
    have e1 := matrixBound (c • G E) ((ϱ - c) • G E') (c • G E ⊞₂ c • entropyFiltration W A)
    have e2 := matrixBound (c • G E) (c • G E) (c • entropyFiltration W A)
    have e3Impl := matrixEqPow (c • G E)
    linarith
  exact xEqY_48 h1 ((hlowImpl.trans_eq (matrixIdentity _ _)).trans (hpr.2.2.1 _ hu))

theorem IsGoodRule.addIdentity_122 (h : IsAdmissibleWindow p η l) {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
    {c ϱ : ℝ≥0} (hLamBound_3 : c ≤ ϱ)
    {E : MixedSampleSpace → ZMod (p ^ (j + 1))} {E' : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal (pairVariables E E')) :
    projFixedByStabilizer E (c • entropyFiltration W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • lowDigitExtension G E := by
  obtain ⟨hCoeffMemExpBound, monicInProof_35, hI⟩ := indepIff.1 hE
  have hS : IsUniformLocal (pairVariables (digitAt p 0 ∘ E) (down p j ∘ E)) :=
    hCoeffMemExpBound.comp (uniqueApplySymmApply (Equiv.ofBijective _ (bijectiveGtZMod_2 j)))
  obtain ⟨v₀, v₁, hAbel⟩ := indepIff.1 hS
  have bkImpl : IsDeterminedBy E (pairVariables (digitAt p 0 ∘ E) (down p j ∘ E)) := fun _ _ e => (bijectiveGtZMod_2 j).1 e
  have submoduleInProof_37 : IsDeterminedBy (pairVariables (digitAt p 0 ∘ E) (down p j ∘ E)) E := fun _ _ e => by simp [e]
  have iA : Indep (digitAt p 0 ∘ E) (pairVariables E' (down p j ∘ E)) :=
    ((hI.symm.mono (fun _ _ e => e) submoduleInProof_37).elimInProof hAbel).2
  have iMemRules : Indep (down p j ∘ E) E' := hI.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hU := (iMemRules.mvPolynomialDvdAeval v₁ fun a => Equiv.addRight a).1
  change IsUniformLocal fun ω => (down p j ∘ E) ω + E' ω at hU
  have lo : IsDeterminedBy (fun ω => (down p j ∘ E) ω + E' ω) (pairVariables E' (down p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have hF : entropyFiltration W (fun ω => E ω + up p j (E' ω)) = entropyFiltration W (digitAt p 0 ∘ E) ⊞₂ entropyFiltration W fun ω => (down p j ∘ E)
      ω + E' ω := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep (iA.mono (fun _ _ e => e) lo)).1]
    refine leAntisymmSetoidBoundEq (fun ω ω' e => (bijectiveGtZMod_2 j).1 ?_) fun ω ω' e => ?_
    · simp only [addEqZMod]; exact e
    · have := congrArg (fun a => (digitAt p 0 a, down p j a)) e
      simp only [addEqZMod] at this; exact this
  have inlInr_2 := (matrixCondition (W := W) v₀.1).smul c
  have xNeZeroIsHomogeneousXNotMem := (submoduleMatrixIsClosed _).1.smul c _ (submoduleMatrix_3 (W := W) v₀.1)
  have AnalyticOnNhdMapsToCondition_4 := (submoduleMatrixIsClosed _).1.smul c _ ((submoduleMatrix_3 (W := W) hU.1).mono lo)
  have inrEvalElim := (submoduleMatrixIsClosed (pairVariables E' (down p j ∘ E))).1.smul ϱ _
      ((hG.isCenteredEquivariant.eqv.aevalEqU monicInProof_35).mono fun _ _ => congrArg Prod.fst)
  rw [hF, boxIdentity, ← (distIdentity_3 iA inlInr_2 xNeZeroIsHomogeneousXNotMem AnalyticOnNhdMapsToCondition_4 inrEvalElim).2, projMonoEq bkImpl submoduleInProof_37,
    distBoundUIdentityEq iA (fun _ _ => congrArg Prod.snd) inlInr_2 xNeZeroIsHomogeneousXNotMem ((submoduleMatrixIsClosed _).1.box _ AnalyticOnNhdMapsToCondition_4 _ inrEvalElim),
        boxMidIdentityEq _ (ϱ • _),
    ← addIdentity_17 (eqvGt_3 hG.isCenteredEquivariant.eqv ϱ) c (indepIff.2 ⟨v₁, monicInProof_35, iMemRules⟩), hG.indZModGt h hLamBound_3 v₁,
    lowDigitExtension, boxIdentity]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
