import P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

private theorem eqvLeSucc {x : PrimePowerFiltrationRule W j} (hx : IsCenteredEquivariant x) : IsCenteredEquivariant (x.up (j + 1)) :=
  ⟨hx.eqv.comp (polynomialIdentityZMod (Nat.le_succ j)), fun _ hE =>
      hx.isCentered _ (hE.comp (polynomialIdentityZMod (Nat.le_succ j)))⟩

private theorem preIdentity_3 (x : PrimePowerFiltrationRule W j) : lowDigitExtension x = pre 1 x := funext fun L => by simp [lowDigitExtension, pre]

private theorem addIdentity_328 (x : PrimePowerFiltrationRule W j) : (lowDigitExtension x).up (j + 1 + 1) = lowDigitExtension (x.up (j + 1)) :=
  funext fun L => by
  have low : digitAt p 0 ∘ lowDigits p (j + 1) ∘ L = digitAt p 0 ∘ L :=
      funext fun ω => zModIdentity_7 (by omega) (by omega) _
  have high : down p j ∘ lowDigits p (j + 1) ∘ L = lowDigits p j ∘ down p (j + 1) ∘ L :=
    funext fun ω => (IndepIsDenseTheory.polynomialIdentityIdentity_8 (Nat.le_succ j) _).symm
  simp only [PrimePowerFiltrationRule.up, lowDigitExtension, low, high]

theorem casesZero_2 (preInProof_6 : PrimeNeZeroCondition_15) (preInProof_5 : PrimeNeZeroCondition_8) :
    PrimeNeZeroCondition_53 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨casesZero, hPowIdentity_28, instValuationSubringMax⟩, ⟨lx, hCasesZero, lq⟩, split⟩ := h
  have one : ∀ {k} {y : PrimePowerFiltrationRule W k}, Le y (entropyFiltration W) → Le y fun E => (1 : ℝ≥0) • entropyFiltration W E := fun hy => by
    simpa using hy
  have hSubringIdentity_2 := preInProof_5 casesZero (one lx)
  have hPre_3 := preInProof_5 hPowIdentity_28 (one hCasesZero)
  have lamToNNReal := preInProof_5 instValuationSubringMax lq
  have nu := eqvLeSucc hPowIdentity_28
  refine ⟨⟨preIdentity_3 x ▸ hSubringIdentity_2.1, preIdentity_3 x' ▸ hPre_3.1, lamToNNReal.1⟩, ⟨?_, ?_, lamToNNReal.2.1⟩, ?_⟩
  · rw [preIdentity_3]
    simpa using hSubringIdentity_2.2.1
  · rw [preIdentity_3]
    simpa using hPre_3.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : IsUniformLocal (pairVariables (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂))
      (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂))) :=
    (IndepIsDenseTheory.equivOfBijective hA ((bijectiveGtZMod_2 (j + 1)).prodMap
        (bijectiveGtZMod_2 (j + 1)))).comp
      (uniqueApplySymmApply (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := indepIff.1 all
  have hIndepIdentity_39 : Indep (pairVariables (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂))
      (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂))) Z :=
    hi.mono (IndepIsDenseTheory.dependsOnGt (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((digitAt p 0 a.1, digitAt p 0 a.2), (down p (j + 1) a.1, down p (j + 1) a.2)))
          (pairVariables A₁ A₂)) fun _ _ e => e
  have hNZ := indepGt_2 hNB hIndepIdentity_39
  have hBZ := ENNRealIsDenseTheory.indepInProof_3 hIndepIdentity_39 (ENNRealIsDenseTheory.submoduleInjective_2 _ _)
  have hAddIdentity_50 : IsDeterminedBy (down p (j + 1) ∘ A₁) (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have hAddIdentity_96 : IsDeterminedBy (down p (j + 1) ∘ A₂) (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have hPre_2 : ∀ (y : PrimePowerFiltrationRule W (j + 1)), IsCenteredEquivariant y → ∀ s : ℤ,
      IsFixedByStabilizer (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z)
              (y (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.aevalEqU (indepIff.1 (shiftZMod hB s)).1).mono (shiftZMod_2 hAddIdentity_50 hAddIdentity_96 s)
  have hEqvIdentity_3 := (nu.eqv.aevalEqU (indepIff.1 hB).2.1).mono hAddIdentity_96
  have isCartanSubalgebraEqC : ∀ v, IsFixedByStabilizer (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _)
  have hSubmoduleMatrix : ∀ v : Fin 3, IsFixedByStabilizer (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z)
      ((l • x (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1)
          (down p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => submoduleMatrixGt (submoduleMatrixGt (submoduleMatrix_7 (hPre_2 x casesZero _) l) (submoduleMatrix_7 hEqvIdentity_3 l)) (isCartanSubalgebraEqC v)
  have label : ∀ v : Fin 3, (l • lowDigitExtension x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (lowDigitExtension x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • entropyFiltration W (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) ⊞₂
        ((l • x (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1)
            (down p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [addIdentity_328, preIdentity_3, preIdentity_3, ← boxIdentity, preInProof_6 casesZero (one lx) nu A₁ A₂ hA,
        one_smul, boxIdentity, boxIdentity]
    exact (distIdentity_3 hNZ ((matrixCondition hN.1).smul l) (submoduleMatrix_7 (submoduleMatrix_3 hN.1) l)
      (submoduleMatrixGt (submoduleMatrix_7 (hPre_2 x casesZero _) l) (submoduleMatrix_7 hEqvIdentity_3 l)) (isCartanSubalgebraEqC v)).2.symm
  have hAddIdentity_89 : (isDenseSubmodule θ fun v => (l • lowDigitExtension x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (lowDigitExtension x').up (j + 1 + 1) A₂)
      ⊞₂ c v) =
      R • entropyFiltration W (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) ⊞₂ isDenseSubmodule θ fun v =>
        (l • x (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1)
            (down p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have sumMemSubmodule_2 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [isDenseSubmodule, mulIdentity_104 (injectiveGtAlgebraicClosure hp) hN hNZ hSubmoduleMatrix l 6, Nat.cast_ofNat,
      lamSubmoduleIdentity hN hNZ (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hSubmoduleMatrix 6) weight, sumMemSubmodule_2]
  have hPreIdentity_2 : (pre R q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ R • (lowDigitExtension x').up (j + 1 + 1) A₂) ⊞₂ isDenseSubmodule θ c =
      R • entropyFiltration W (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) ⊞₂
        ((q (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1)
            (down p (j + 1) ∘ A₂)) ⊞₂ isDenseSubmodule θ c) := by
    have injectiveEqAlgebraMap : R • lowDigitExtension (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [lowDigitExtension, pre, boxIdentity]
    rw [addIdentity_328, injectiveEqAlgebraMap, preInProof_6 instValuationSubringMax lq (LevelLift.eqvSmulGt nu R) A₁ A₂ hA 6]
    exact (distIdentity_3 hNZ ((matrixCondition hN.1).smul R) (submoduleMatrix_7 (submoduleMatrix_3 hN.1) R)
      (submoduleMatrixGt (hPre_2 q instValuationSubringMax 6) (submoduleMatrix_7 hEqvIdentity_3 R)) (submoduleLoc hp hNZ.2.1 isCartanSubalgebraEqC θ)).2.symm
  rw [hAddIdentity_89, hPreIdentity_2]
  exact (pow_le_pow_left₀ dist_nonneg (ShareDistSmulTheory.distBound_18 _ _ _) 2).trans
      (split _ _ Z c hB hBZ hc)

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

private theorem bijectiveIffHasInverseGt {α β : Type} [Fintype α] [Fintype β] {V : MixedSampleSpace → α} (h : IsUniformLocal V)
    (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : IsUniformLocal fun ω => f (V ω) :=
  IndepIsDenseTheory.equivOfBijective h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem hyEq {Γ Δ : Type} {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
    {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y)
    (hy' : IsFixedByStabilizer Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [boxMidIdentityEq y' (x ⊞₂ y), (distIdentity_3 h hN hx hy hy').2]

theorem hEInd : PrimeNeZeroCondition_52 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt (ZMod (p ^ (j + 1))) hE.1
  have u : IsUniformLocal (pairVariables E E') := indepIff.2 ⟨hE, hEImpl, ind.symm⟩
  obtain ⟨κ, hκ⟩ := zModIdentity_20 (p := p) j
  have four : IsUniformLocal fun ω => ((digitAt p 0 (E ω), digitAt p 0 (E' ω)), (down p j (E ω), down p j (E' ω))) :=
    (IndepIsDenseTheory.equivOfBijective u ((bijectiveGtZMod_2 j).prodMap (bijectiveGtZMod_2 j))).comp
      (uniqueApplySymmApply (Equiv.prodProdProdComm _ _ _ _))
  let N : MixedSampleSpace → ZMod p := digitAt p 0 ∘ E
  let N' : MixedSampleSpace → ZMod p := digitAt p 0 ∘ E'
  let L : MixedSampleSpace → ZMod (p ^ j) := down p j ∘ E
  let L' : MixedSampleSpace → ZMod (p ^ j) := down p j ∘ E'
  let S : MixedSampleSpace → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : IsUniformLocal (pairVariables N (pairVariables N' (pairVariables L' S))) :=
      bijectiveIffHasInverseGt four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : IsUniformLocal (pairVariables N' (pairVariables N (pairVariables S L'))) :=
      bijectiveIffHasInverseGt four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : IsUniformLocal (pairVariables N (pairVariables N' (pairVariables L L'))) := bijectiveIffHasInverseGt four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨iccSelf, hA₁, iA⟩ := indepIff.1 hA
  obtain ⟨hIndepIff_12, hA₂, hIndepIdentity_7⟩ := indepIff.1 hA₁
  obtain ⟨hIndepIffIdentity_5, uS, -⟩ := indepIff.1 hA₂
  obtain ⟨-, hB₁, iMemRules⟩ := indepIff.1 hB
  obtain ⟨-, -, iB'⟩ := indepIff.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := indepIff.1 hC
  obtain ⟨-, hMonoIdentity_10, fractionRing_15⟩ := indepIff.1 hC₁
  obtain ⟨hIndepIffAddGt, -, hFilterIdentity_5⟩ := indepIff.1 (IndepIsDenseTheory.addGt_2 u)
  have hAddIdentity_76 : IsDeterminedBy (pairVariables N' fun ω => E ω + E' ω) (pairVariables N' (pairVariables N S)) := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (bijectiveGtZMod_2 j).1 ?_⟩
    simp only [Prod.mk.injEq, zModIdentity_5, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have hAddIdentity_95 : IsDeterminedBy (pairVariables N' (pairVariables N S)) (pairVariables N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (digitAt p 0) e.2
    have h := congrArg (down p j) e.2
    rw [zModIdentity_5, zModIdentity_5, e.1] at d
    have matrixInProof_52 := add_right_cancel d
    rw [hκ, hκ, e.1, matrixInProof_52] at h
    exact ⟨e.1, matrixInProof_52, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (moveVar g E)
    rw [smul_comm, hq.eqv g E hE]
  have hEqvIdentity_2 : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (indepIff (E := digitAt p 0 ∘ E) (E' := down p j ∘ E)).1
      (IndepIsDenseTheory.equivOfBijective hE (bijectiveGtZMod_2 j))
    show g • ρ • pre R q E = ρ • pre R q (moveVar g E)
    rw [smul_comm, pre, pre, isometrySmulLipschitzWithEq, smul_comm g R, locIdentity g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := entropyFiltration W N'
  set Q := ρ • q L'
  set F' := l • entropyFiltration W fun ω => E ω + E' ω with hF'
  have sumLeMul : IsPolarToInvariants a := matrixCondition hIndepIff_12.1
  have fa : IsFixedByStabilizer N' a := submoduleMatrix_3 hIndepIff_12.1
  have nb : IsPolarToInvariants (l • entropyFiltration W N) := (matrixCondition iccSelf.1).smul l
  have fb : IsFixedByStabilizer N (l • entropyFiltration W N) := (submoduleMatrixIsClosed N).1.smul l _ (submoduleMatrix_3 iccSelf.1)
  have traceEqZero : IsFixedByStabilizer S (l • entropyFiltration W S) := (submoduleMatrixIsClosed S).1.smul l _ (submoduleMatrix_3 uS.1)
  have mvPolynomialEval_2 : IsFixedByStabilizer L' Q := (submoduleMatrixIsClosed L').1.smul ρ _ (hq.eqv.aevalEqU hIndepIffIdentity_5)
  have hLamEqLamSubmodule : IsPolarToInvariants F' := (matrixCondition hIndepIffAddGt.1).smul l
  have submoduleZMod_2 : IsFixedByStabilizer (fun ω => E ω + E' ω) F' := (submoduleMatrixIsClosed _).1.smul l _ (submoduleMatrix_3 hIndepIffAddGt.1)
  have isBigOInProof : IsDeterminedBy N' E' := fun _ _ e => congrArg (digitAt p 0) e
  have hPre : IsDeterminedBy L' E' := fun _ _ e => congrArg (down p j) e
  have hSubmoduleMatrixEqSmul_5 : ∀ c : ℝ≥0, IsFixedByStabilizer N' (c • a) := fun c => (submoduleMatrixIsClosed N').1.smul c _ fa
  have submoduleZMod_11 : IsFixedByStabilizer E' (Q ⊞₂ s • a) := (submoduleMatrixIsClosed E').1.box _ (mvPolynomialEval_2.mono hPre) _ ((hSubmoduleMatrixEqSmul_5 s).mono isBigOInProof)
  have key : ρ • pre R q E' ⊞₂ F' = l • entropyFiltration W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • entropyFiltration W S)) := by
    have hIndepEqMono_8 : Indep N' (pairVariables N S) := iMemRules.mono (DependsOnIndATheory.submoduleInjectiveSubmodule _) fun _ _ e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • entropyFiltration W N ⊞₂ l • entropyFiltration W S) := by
      rw [hF', ← boxIdentity, ← boxIdentity, ← boxIdentity,
          ← (entropyFiltration_pair_and_orthogonal_of_indep (hFilterIdentity_5.symm.mono isBigOInProof (DependsOnIndATheory.submoduleInjectiveSubmodule _))).1,
        leAntisymmSetoidBoundEq hAddIdentity_76 hAddIdentity_95, (entropyFiltration_pair_and_orthogonal_of_indep hIndepEqMono_8).1,
            (entropyFiltration_pair_and_orthogonal_of_indep (iB'.mono (DependsOnIndATheory.submoduleInjectiveSubmodule _) (DependsOnIndATheory.submoduleInjective _ _))).1]
    have o₁ : IsDeterminedBy S (pairVariables N' (pairVariables L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : IsDeterminedBy N' (pairVariables N' (pairVariables L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have curInProof : IsDeterminedBy L' (pairVariables N' (pairVariables L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have hSubmoduleMatrixEqBox_2 : IsFixedByStabilizer (pairVariables N' (pairVariables L' S)) (l • entropyFiltration W S ⊞₂ l • a) :=
        (submoduleMatrixIsClosed _).1.box _ (traceEqZero.mono o₁) _ ((hSubmoduleMatrixEqSmul_5 l).mono o₂)
    have hSubmoduleMatrixEqBox : IsFixedByStabilizer (pairVariables N' (pairVariables L' S)) (Q ⊞₂ s • a) :=
        (submoduleMatrixIsClosed _).1.box _ (mvPolynomialEval_2.mono curInProof) _ ((hSubmoduleMatrixEqSmul_5 s).mono o₂)
    have prod := (distIdentity_2 hIndepIdentity_7 (sumLeMul.smul l) (sumLeMul.smul s) (by rw [addIdentity_5]; exact sumLeMul.smul _)
        (hSubmoduleMatrixEqSmul_5 l) (hSubmoduleMatrixEqSmul_5 s)
      (traceEqZero.mono (DependsOnIndATheory.submoduleInjective_2 _ _)) (mvPolynomialEval_2.mono (DependsOnIndATheory.submoduleInjective _ _))).2.2
    rw [pre, boxIdentity, smul_smul, boxMidIdentityEq _ Q, ← hs, ← ZeroSmulMetricSpaceTheory.addIdentity_100,
      boxMidIdentityEq (Q ⊞₂ s • a ⊞₂ l • a) F', boxMidIdentityEq (Q ⊞₂ s • a) (l • a),
      ← hyEq hFilterIdentity_5 hLamEqLamSubmodule submoduleZMod_2 ((hSubmoduleMatrixEqSmul_5 l).mono isBigOInProof) submoduleZMod_11, boxMidIdentityEq F' (l • a), split,
      hyEq iA nb fb (traceEqZero.mono o₁) ((hSubmoduleMatrixEqSmul_5 l).mono o₂), hyEq iA nb fb hSubmoduleMatrixEqBox_2 hSubmoduleMatrixEqBox,
          boxMidIdentityEq (l • entropyFiltration W S) (l • a),
      boxMidIdentityEq Q (s • a), prod, addIdentity_5, add_comm l s, boxMidIdentityEq (l • entropyFiltration W S) Q]

  have fU : IsFixedByStabilizer (pairVariables L L') (Q ⊞₂ l • entropyFiltration W S) :=
      (submoduleMatrixIsClosed _).1.box _ (mvPolynomialEval_2.mono (DependsOnIndATheory.submoduleInjective_2 _ _)) _
    (traceEqZero.mono fun _ _ e => by simp only [pairVariables, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have hPre_5 : IsDeterminedBy E (pairVariables N L) := fun _ _ e => (bijectiveGtZMod_2 j).1 e
  have hPre_4 : IsDeterminedBy (pairVariables N L) E := fun _ _ e => by simp only [pairVariables, N, L, Function.comp, e]
  calc shiftProj W l (fun E => ρ • pre R q E) E = projFixedByStabilizer E (ρ • pre R q E' ⊞₂ F') := addIdentity_17 hEqvIdentity_2 l u
    _ = projFixedByStabilizer (pairVariables N L) (l • entropyFiltration W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • entropyFiltration W S))) := by
      rw [key, projMonoEq hPre_5 hPre_4]
    _ = l • entropyFiltration W N ⊞₂ projFixedByStabilizer L (Q ⊞₂ l • entropyFiltration W S) :=
      boxMonoEq iC fractionRing_15 (DependsOnIndATheory.submoduleInjective _ _) nb fb (sumLeMul.smul _) (hSubmoduleMatrixEqSmul_5 _) fU
    _ = pre l (shiftProj W l fun E => ρ • q E) E := by rw [pre, addIdentity_17 eqv l hMonoIdentity_10]

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

private theorem indepInProof_10 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    IsUniformLocal (digitAt p 0 ∘ L) ∧ IsUniformLocal (down p j ∘ L) ∧ Indep (digitAt p 0 ∘ L) (down p j ∘ L) :=
  indepIff.1 (IndepIsDenseTheory.equivOfBijective hL (bijectiveGtZMod_2 j))

private theorem indepEq {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    entropyFiltration W L = entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ entropyFiltration W (down p j ∘ L) := by
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_10 hL).2.2).1]
  exact leAntisymmSetoidBoundEq (fun _ _ e => (bijectiveGtZMod_2 j).1 e) fun _ _ e => by
    simp only [pairVariables, Function.comp, e]

private theorem submoduleZMod_93 {D : PrimeDigitModel W} {η l : ℝ} (L : GoodRuleTower D η l) :
    ∀ j (E : MixedSampleSpace → ZMod (p ^ j)), IsUniformLocal E → logHeightLeFinrank_3 L j j E = entropyFiltration W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show logHeightLeFinrank_3 L 0 0 = L.G 0 from rfl, L.zero]
    exact ((leAntisymmSetoidBoundEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans
        (valueEqZero_20 ())).symm
  | j + 1, E, hE => by
    rw [indepEq hE, ← submoduleZMod_93 L j _ (indepInProof_10 hE).2.1]
    rfl

theorem submoduleZMod_54 : PrimeNeZeroCondition_20 := by
  intro p _ _ W _ j l η D L E hE
  exact submoduleZMod_93 L j E hE

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimeNeZeroCondition_10
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [Fintype Γ]

theorem eqvLoc {x y : (MixedSampleSpace → Γ) → W.M.F} (h : ∀ E, IsUniformLocal E → x E = y E) (hy : IsCenteredEquivariant y) : IsCenteredEquivariant x where
  eqv g E hE := by rw [h E hE, h _ (hE.locInProof g), hy.eqv g E hE]
  isCentered E hE := h E hE ▸ hy.isCentered E hE

theorem actInProof_8 [AddCommGroup Γ] {x y z : (MixedSampleSpace → Γ) → W.M.F} (h : ∀ E, IsUniformLocal E → x E = y E)
    (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show IsUniformLocal fun ω => E ω + E' ω from (hE.addGt id).computableGt), h E hE.computableGt,
                      hy E E' hE]

theorem eqvSmulGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (c : ℝ≥0) : IsCenteredEquivariant fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  isCentered E hE := (hx.isCentered E hE).smul c

theorem preIdentity_4 {j : ℕ} (x : PrimePowerFiltrationRule W j) : pre 1 x = lowDigitExtension x :=
  funext fun L => by simp only [pre, lowDigitExtension, one_smul]

theorem preIdentity {j : ℕ} (c : ℝ≥0) (x : PrimePowerFiltrationRule W j) : pre c (fun E => c • x E) = fun E => c • lowDigitExtension x E :=
  funext fun L => by simp only [pre, lowDigitExtension, RadialMetricAction.boxIdentity]

theorem addIdentity_600 {D : PrimeDigitModel W} {η l : ℝ} (L : GoodRuleTower D η l) (i j : ℕ) :
    logHeightLeFinrank_3 L (i + 1) (j + 1) = lowDigitExtension (logHeightLeFinrank_3 L i j) := by
  simp only [logHeightLeFinrank_3]

theorem goodEqvRefl [NeZero p] [W.IsDense] (preInProof_5 : PrimeNeZeroCondition_8) {D : PrimeDigitModel W} {η l : ℝ}
    (hparImpl : ResidueGeometry.IsAdmissibleWindow p η l)
    (L : GoodRuleTower D η l) : ∀ i j, IsCenteredEquivariant (logHeightLeFinrank_3 L i j) ∧ Le (logHeightLeFinrank_3 L i j) (entropyFiltration W)
  | 0, j => ⟨(L.good j).isCenteredEquivariant, (L.good j).succHG hparImpl⟩
  | i + 1, 0 => ⟨(L.good 0).isCenteredEquivariant, (L.good 0).succHG hparImpl⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := goodEqvRefl preInProof_5 hparImpl L i j
    have h := preInProof_5 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [preIdentity_4, one_smul] at h
    rw [addIdentity_600]
    exact ⟨h.1, h.2.1⟩

end PrimeNeZeroCondition_10

open PrimeNeZeroCondition_10 in
theorem succPre (preInProof_8 : PrimeNeZeroCondition_49) (preInProof_5 : PrimeNeZeroCondition_8)
    (preInProof_9 : PrimeNeZeroCondition_53) (preInProof_7 : PrimeNeZeroCondition_52) : PrimeNeZeroCondition_10 := by
  intro p _ _ W _ n i j l ρ t J η D L hN hparImpl hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, preInProof_8 L hN hparImpl hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (hiN η l) q, preInProof_9 hN.idealLeOne hN.sum hq, ?_⟩
    have eq := preInProof_7 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.eqvRefl.2.2
    have hu := goodEqvRefl preInProof_5 hparImpl L i (j + 1)
    have h := preInProof_5 hm (liftLeCard (hq.eqvRefl.2.2.eqv.smul ρ) l)
    refine ⟨eqvLoc eq h.1, actInProof_8 eq ?_⟩
    have := h.2.2 _ (eqvSmulGt hu.1 l) hle
    rwa [preIdentity] at this

end Arithmetic.E.DenseGeometryEstimates

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_12

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Q : ℕ} {Δ : Type}

theorem eqvIndepIdentity {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (hZImpl : Loc Z) (ha : IsFixedByStabilizer Z a)
    {V : MixedSampleSpace → ℤ} (hV : Loc V) {g : mixedRenamingGroup} (hg : moveVar g Z = Z) :
    g • eqvIndep Z x a l V = eqvIndep Z x a l (moveVar g V) := by
  have loc : Loc (mvPolynomialPolynomial_2 (x ∘ Z) V) := (hZImpl.evalEqZero hV).rootSharpMordellConjecture fun ω ω' h => by
    simp only [pairVariables, mvPolynomialPolynomial_2, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [eqvIndep, eqvIndep, locIdentity_3, isometrySmulLipschitzWithEq, ha g hg, smul_comm, locIdentity g loc]
  have move : moveVar g (mvPolynomialPolynomial_2 (x ∘ Z) V) = mvPolynomialPolynomial_2 (x ∘ moveVar g Z) (moveVar g V) := rfl
  rw [move, hg]

end PrimeNeZeroCondition_12

open PrimeNeZeroCondition_12 in
theorem zModLoc : PrimeNeZeroCondition_12 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := isRatLeSqrt (ZMod (p ^ j)) hs.loc
  have submoduleMatrixEvalIdentity : IsFixedByStabilizer E₀ (eqvIndep Z x a l (lieLeNorm E₀)) :=
    (submoduleMatrix_11 (lieLeNorm E₀) _).mono fun ω ω' h => by simp only [lieLeNorm, h]
  obtain ⟨eqv, -⟩ := eqvEqY h₀ submoduleMatrixEvalIdentity
  refine ⟨locInProof_3 E₀ (eqvIndep Z x a l (lieLeNorm E₀)), eqv, fun E hE hBoundedDegreeIdentity_2 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.evalEqZero i₀.2.1) (hBoundedDegreeIdentity_2.1.evalEqZero hBoundedDegreeIdentity_2.2.1)
    (ExportDependsOnTheory.extIffHE i₀ hBoundedDegreeIdentity_2 (ExportDependsOnTheory.bothInProof h₀ hE) fun _ => rfl)
  have inlInProof_2 : moveVar g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have dualNumberModel_2 : moveVar g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← inlInProof_2, locIdentity_6 submoduleMatrixEvalIdentity, eqvIndepIdentity l hs.loc hs.fix
      (i₀.1.rootSharpMordellConjecture fun ω ω' h => by simp only [lieLeNorm, h]) dualNumberModel_2]
  rfl

end Arithmetic.E.DenseGeometryEstimates

end

end
