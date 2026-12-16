module

public import P.ResidueGeometry.SplittingSteps.LocGtLam2

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (distIdentity_2 locIdentity_5 projectionToBaseCongrMatrixEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
export _root_.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData (submoduleMatrixGt hiHX)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {Γ Δ Θ : Type}

theorem zInProof {Γ' : Type} {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Γ'} (hA : IsDeterminedBy A Z)
    (hB : IsDeterminedBy B Z) : IsDeterminedBy (pairVariables A B) Z :=
  fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem submoduleMatrixMonoEq {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {A : MixedSampleSpace → Γ}
    {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hA : Indep A (pairVariables B Z)) (hB : Indep B Z) {a b y d : W.M.F}
    (sumLeMul : IsPolarToInvariants a) (fa : IsFixedByStabilizer A a) (nb : IsPolarToInvariants b) (fb : IsFixedByStabilizer B b) (xEqZero : IsFixedByStabilizer Z y) (fd : IsFixedByStabilizer Z d) :
    (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hAB : Indep A B := hA.mono submoduleInjectiveSubmodule fun _ _ e => (Prod.mk.inj e).1
  exact (distIdentity_2 (hA.elimInProof hB).1 sumLeMul nb ((polynomialIffMatrixCondition hAB sumLeMul fa fb).2 nb)
    (fa.mono fun _ _ e => (Prod.mk.inj e).1) (fb.mono fun _ _ e => (Prod.mk.inj e).2) xEqZero
    fd).2.2.symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstantsImpl W n lam η} {j : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

abbrev polynomialInProof_2 (T : TowerConstantsImpl W n lam η) (j : ℕ) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ hiN η lam • T.G j E₂

omit [Fact p.Prime] in
theorem indepInProof_22 {Z : MixedSampleSpace → Θ} (h₁ : IsUniformLocal E₁) (hi : Indep E₁ (pairVariables E₂ Z)) (s : ℤ) :
    IsUniformLocal (isHomogeneousMemAlgebraMap E₁ E₂ s) ∧ Indep (isHomogeneousMemAlgebraMap E₁ E₂ s) (pairVariables E₂ Z) :=
  hi.mvPolynomialDvdAeval h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem shiftZMod (h : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) : IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) E₂) :=
  ExportDependsOnTheory.submoduleIndep h
    { toFun := fun x => (x.1 + (s : ZMod (p ^ n)) * x.2, x.2)
      invFun := fun x => (x.1 - (s : ZMod (p ^ n)) * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

theorem matrixConditionPolynomial (hj : j < n) (h : IsUniformLocal (pairVariables E₁ E₂)) (s : ℤ) :
    IsPolarToInvariants (polynomialInProof_2 T j E₁ E₂ s) ∧ IsFixedByStabilizer (pairVariables E₁ E₂) (polynomialInProof_2 T j E₁ E₂ s) := by
  obtain ⟨hL, h₂, hi⟩ := indepIff.1 (shiftZMod h s)
  have algebraMapIdentity_5 := (T.hLtInProof_2 j hj).eqv.aevalEqU hL
  have subgroupInProof_16 := submoduleMatrix_7 ((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU h₂) (hiN η lam)
  refine ⟨(polynomialIffMatrixCondition hi ((T.hLtInProof_2 j hj).isCentered _ hL) algebraMapIdentity_5 subgroupInProof_16).2 (((T.eqvReflSubmoduleMatrix j hj.le).isCentered _ h₂).smul _),
    submoduleMatrixGt (algebraMapIdentity_5.mono fun _ _ e => ?_) (subgroupInProof_16.mono fun _ _ e => (Prod.mk.inj e).2)⟩
  simp only [isHomogeneousMemAlgebraMap, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (MixedSampleSpace → ZMod q) → W.M.F} {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Θ}

abbrev finrankBound (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem distLeAdd_30 (hj : j < n) (h : submoduleInProof_7 T j δ yo) (hX : IsUniformLocal X) (hi : Indep X Z)
    {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (submoduleZMod : IsDeterminedBy E Z) (h₁ : IsUniformLocal E₁) (h₂ : IsUniformLocal E₂)
    (i₁ : Indep E₁ (pairVariables E₂ (pairVariables X Z))) (i₂ : Indep E₂ (pairVariables X Z)) {g : mixedRenamingGroup}
    (g₁ : moveVar g E₁ = fun ω => E₁ ω + finrankBound p n (X ω))
    (g₂ : moveVar g E₂ = fun ω => E₂ ω + E ω) (dualNumberModel_2 : moveVar g (pairVariables X Z) = pairVariables X Z) (s : ℤ) (f : Θ → ℤ)
    {τ κ : ℝ}
    (wrap : eventProbability (fun ω => finrankBound p n (X ω) + s * E ω ≠ finrankBound p n (mvPolynomialPolynomial_2 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', IsUniformLocal L → IsUniformLocal L' → eventProbability (fun ω => L ω ≠ L' ω) ≤ τ →
      dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (polynomialInProof_2 T j E₁ E₂ s ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ⊞₂ hiN η lam • T.G j E)))
      (polynomialInProof_2 T j E₁ E₂ s ⊞₂ (yo (mvPolynomialPolynomial_2 X fun ω => f (Z ω)) ⊞₂ hiN η lam • T.G j E)) ≤ δ + κ := by
  set V := mvPolynomialPolynomial_2 X fun ω => f (Z ω)
  set L := isHomogeneousMemAlgebraMap E₁ E₂ s
  set L' : MixedSampleSpace → ZMod (p ^ n) := fun ω => L ω + finrankBound p n (V ω)
  set c := hiN η lam
  have hq := T.hLtInProof_2 j hj
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have hSubmoduleZModIdentity_14 : IsDeterminedBy E (pairVariables X Z) := fun _ _ e => submoduleZMod _ _ (Prod.mk.inj e).2
  obtain ⟨hL, iL⟩ := indepInProof_22 (s := s) h₁ i₁
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  have fVImpl := (h.eqv.aevalEqU hV).mono (injGt f)
  have hSubmoduleMatrixIdentity_28 := submoduleMatrix_7 ((hG.eqv.aevalEqU hE).mono hSubmoduleZModIdentity_14) c
  have hIndepEqMono_12 : Indep L V := iL.mono submoduleInjectiveSubmodule fun _ _ e => injGt f _ _ (Prod.mk.inj e).2
  have isOpenMemTarget : dist (T.q j (moveVar g L)) (T.q j L') ≤ κ := by
    obtain ⟨hL', -⟩ := hIndepEqMono_12.mvPolynomialDvdAeval hL fun v => Equiv.addRight (finrankBound p n v)
    refine mod _ _ (hL.locInProof g) hL' (le_of_eq_of_le (congrArg eventProbability (funext fun ω => propext ?_)) wrap)
    rw [show moveVar g L = isHomogeneousMemAlgebraMap (moveVar g E₁) (moveVar g E₂) s from rfl, g₁, g₂]
    simp only [L', L, isHomogeneousMemAlgebraMap]
    exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [polynomialInProof_2, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, fVImpl g dualNumberModel_2, hSubmoduleMatrixIdentity_28 g dualNumberModel_2, hq.eqv g L hL, smul_comm, hG.eqv g E₂ h₂,
    submoduleMatrixMonoEq (dualNumberModel_2 ▸ iL.locInProof g) (dualNumberModel_2 ▸ i₂.locInProof g) (hq.isCentered _ (hL.locInProof g)) (hq.eqv.aevalEqU (hL.locInProof g))
      ((hG.isCentered _ (h₂.locInProof g)).smul c) (submoduleMatrix_7 (hG.eqv.aevalEqU (h₂.locInProof g)) c) fVImpl hSubmoduleMatrixIdentity_28,
    submoduleMatrixMonoEq iL i₂ (hq.isCentered _ hL) (hq.eqv.aevalEqU hL) ((hG.isCentered _ h₂).smul c)
      (submoduleMatrix_7 (hG.eqv.aevalEqU h₂) c) fVImpl hSubmoduleMatrixIdentity_28, g₂,
    (T.hLe_15 j hj.le).smul c E₂ E (indepIff.2 ⟨h₂, hE, i₂.mono submoduleInjectiveSubmodule hSubmoduleZModIdentity_14⟩)]
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  linarith [dist_triangle (T.q j (moveVar g L) ⊞₂ yo V) (T.q j L' ⊞₂ yo V) (T.q j L ⊞₂ yo V),
    distBound (T.q j (moveVar g L)) (yo V) (T.q j L') (yo V), dist_self (yo V), h.totalDegreeIffEval V hV L hL hIndepEqMono_12]

omit [NeZero q] in
theorem distBound_181 (hj : j < n) (h₁ : IsUniformLocal E₁) (h₂ : IsUniformLocal E₂)
    (i₁ : Indep E₁ (pairVariables E₂ (pairVariables X Z))) (i₂ : Indep E₂ (pairVariables X Z)) {g : mixedRenamingGroup}
    (g₁ : moveVar g E₁ = fun ω => E₁ ω + finrankBound p n (X ω))
    (mvPolynomialInl : moveVar g X = X) {u : W.M.F} (hu : IsFixedByStabilizer (pairVariables X Z) u) :
    dist (T.q j (fun ω => E₁ ω + finrankBound p n (X ω)) ⊞₂ projFixedByStabilizer X u) (T.q j E₁ ⊞₂ projFixedByStabilizer X u) ≤
      dist (g • (polynomialInProof_2 T j E₁ E₂ 0 ⊞₂ u)) (polynomialInProof_2 T j E₁ E₂ 0 ⊞₂ u) := by
  have hq := T.hLtInProof_2 j hj
  have hG := T.eqvReflSubmoduleMatrix j hj.le
  have algebraMapIdentity_5 := hq.eqv.aevalEqU h₁
  have subgroupInProof_16 := submoduleMatrix_7 (hG.eqv.aevalEqU h₂) (hiN η lam)
  have hSubmoduleMatrixIdentity_22 : IsFixedByStabilizer (pairVariables E₂ (pairVariables X Z)) (hiN η lam • T.G j E₂) :=
    subgroupInProof_16.mono fun _ _ e => (Prod.mk.inj e).1
  have primeInProof : IsFixedByStabilizer (pairVariables E₂ (pairVariables X Z)) u := hu.mono fun _ _ e => (Prod.mk.inj e).2
  have analyticAtInProof : isHomogeneousMemAlgebraMap E₁ E₂ 0 = E₁ := funext fun ω => by simp [isHomogeneousMemAlgebraMap]
  have split : projFixedByStabilizer (pairVariables E₁ X) (polynomialInProof_2 T j E₁ E₂ 0 ⊞₂ u) = T.q j E₁ ⊞₂ projFixedByStabilizer X u := by
    rw [polynomialInProof_2, analyticAtInProof, ← (distIdentity_3 i₁ (hq.isCentered _ h₁) algebraMapIdentity_5 hSubmoduleMatrixIdentity_22 primeInProof).2,
      distBoundUIdentityEq i₁ (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) (hq.isCentered _ h₁) algebraMapIdentity_5
        (submoduleMatrixGt hSubmoduleMatrixIdentity_22 primeInProof),
      projectionToBaseCongrMatrixEq i₂ (fun _ _ e => (Prod.mk.inj e).1) ((hG.isCentered _ h₂).smul _) subgroupInProof_16 hu]
  have mvPolynomialInl_2 : moveVar g (pairVariables E₁ X) = pairVariables (fun ω => E₁ ω + finrankBound p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun mvPolynomialInl ω)
  have hLocEqBy_11 : IsDeterminedBy (pairVariables E₁ X) (moveVar g (pairVariables E₁ X)) := by
    rw [mvPolynomialInl_2]; intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa only [e₂, add_left_inj] using e₁) e₂
  have back : IsDeterminedBy (moveVar g (pairVariables E₁ X)) (pairVariables E₁ X) := by rw [mvPolynomialInl_2]; intro ω ω' e; simp_all
  have existsMatrixFull := distBound_70 hLocEqBy_11 back (polynomialInProof_2 T j E₁ E₂ 0 ⊞₂ u)
  rwa [split, isometrySmulLipschitzWithEq, hq.eqv g E₁ h₁, g₁, submoduleMatrix_11 X u g mvPolynomialInl] at existsMatrixFull

theorem finrankBoundLoc (hj : j < n) (h : submoduleInProof_7 T j δ yo) (hX : IsUniformLocal X) (hi : Indep X Z)
    {ε : Θ → ZMod (p ^ n)} (hE : IsUniformLocal fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ)
    (f : ι → Θ → ℤ) {y : W.M.F}
    {L : SubBoundedLatticeHomData W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i)
    {ϑ R τ τ' κ D : ℝ} {u : W.M.F} (hu : IsFixedByStabilizer (pairVariables X Z) u)
    (hs : LowOrbitRangeActionData L ν ϑ R τ D (pairVariables X Z) (fun i => yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (hiN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, IsUniformLocal (pairVariables E₁ E₂) → dist (polynomialInProof_2 T j E₁ E₂ s) ((polynomialInProof_2 T j E₁ E₂ s).truncate a) ≤ τ)
    (aevalEqAlgebraMap : ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) → ∃ χ : L2Filtration L.S, StepCondition χ R ∧ L.stepSub_2 χ ≠ ∞ ∧
      ϑ * (L.stepSub_2 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evalIdentity_14 (s : AlgebraicClosure (ZMod p)) χ) (polynomialInProof_2 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, eventProbability (fun ω => finrankBound p n (X ω) + c i * ε (Z ω) ≠
      finrankBound p n (mvPolynomialPolynomial_2 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', IsUniformLocal L → IsUniformLocal L' → eventProbability (fun ω => L ω ≠ L' ω) ≤ τ' →
      dist (T.q j L) (T.q j L') ≤ κ) (X' : MixedSampleSpace → ZMod q) (hX' : IsUniformLocal X') :
    IndepDistCondition (δ + κ + 4 * τ + D) (T.q j) X' (finrankBound p n) (locInProof_3 X (projFixedByStabilizer X u) X') := by
  obtain ⟨F, hF, fractionRingMvPolynomial_13⟩ := isRatLeSqrt (ZMod (p ^ n) × ZMod (p ^ n)) (hX.1.evalEqZero hi.2.1)
  set F₁ : MixedSampleSpace → ZMod (p ^ n) := fun ω => (F ω).1
  set F₂ : MixedSampleSpace → ZMod (p ^ n) := fun ω => (F ω).2
  have hF' : IsUniformLocal (pairVariables F₁ F₂) := hF
  have hIndepIdentity_48 : Indep (pairVariables F₁ F₂) (pairVariables X Z) := fractionRingMvPolynomial_13
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hF'
  have i₁ : Indep F₁ (pairVariables F₂ (pairVariables X Z)) := (hIndepIdentity_48.symm.elimInProof h₁₂).2.mono submoduleInjectiveSubmodule
    fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have i₂ : Indep F₂ (pairVariables X Z) := hIndepIdentity_48.mono (fun _ _ e => (Prod.mk.inj e).2) submoduleInjectiveSubmodule
  obtain ⟨g, equivFinInProof, dualNumberModel_2⟩ := locIdentity_5 hF' hIndepIdentity_48 fun v => Equiv.addRight (finrankBound p n v.1, ε v.2)
  have g₁ : moveVar g F₁ = fun ω => F₁ ω + finrankBound p n (X ω) :=
    funext fun ω => congrArg Prod.fst (congrFun equivFinInProof ω)
  have g₂ : moveVar g F₂ = fun ω => F₂ ω + ε (Z ω) := funext fun ω => congrArg Prod.snd (congrFun equivFinInProof ω)
  obtain ⟨χ, hχ, fin, dg, isOpenMemTarget⟩ := aevalEqAlgebraMap F₁ F₂ hF'
  set G := hiN η lam • T.G j fun ω => ε (Z ω)
  have move := hs F (fun i => polynomialInProof_2 T j F₁ F₂ (c i)) (fun i => (polynomialInProof_2 T j F₁ F₂ (c i)).truncate a)
    (polynomialInProof_2 T j F₁ F₂ 0) χ g (δ + κ + 4 * τ) hF fractionRingMvPolynomial_13
    (fun i => ⟨(matrixConditionPolynomial hj hF' _).1, (matrixConditionPolynomial hj hF' _).2, (stepCondition_2 a _).mono ha,
      by rw [dist_comm]; exact clip F₁ F₂ (c i) hF'⟩)
    (matrixConditionPolynomial hj hF' 0).1 (matrixConditionPolynomial hj hF' 0).2 hχ fin dg (fun i => by rw [hν]; exact isOpenMemTarget (c i))
    (by have := isOpenMemTarget 0; rwa [Int.cast_zero] at this) fun i => by
      beta_reduce
      set V := yo (mvPolynomialPolynomial_2 X fun ω => f i (Z ω))
      set x := polynomialInProof_2 T j F₁ F₂ (c i)
      linarith [distBound_51 g (x.truncate a ⊞₂ (V ⊞₂ y)) (x ⊞₂ (V ⊞₂ G)), dist_self V,
        distBound (x.truncate a) (V ⊞₂ y) x (V ⊞₂ G), distBound V y V G, dist_comm x (x.truncate a),
        clip F₁ F₂ (c i) hF', distLeAdd_30 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂
          dualNumberModel_2 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := eqvEqY hX (submoduleMatrix_11 X u)
  refine hiHX (T.hLtInProof_2 j hj).eqv eqv (E := F₁)
    (indepIff.2 ⟨h₁, hX, i₁.mono submoduleInjectiveSubmodule fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩)
    ?_ X' hX'
  rw [self]
  linarith [distBound_181 (T := T) hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) dualNumberModel_2) hu]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
