module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition

public import P.PrimeDigitModels.DigitModelConstruction.Chart

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift.SmulBoxMatrixInfixlData
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift.SmulBoxMatrixInfixlData (elimBoxEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift.SmulBoxMatrixInfixlData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (SubmoduleSumNegDisjointData spanIdentity_5 spanIdentity spanIdentity_9 spanEqZero_4 dependsOnGt)
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (submoduleInjective submoduleInjective_2 equivOfBijective)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (zModZMod bijectiveGtZMod adjoinEqTop)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift

open RadialMetricAction IsCompleteCAT0

section Prod

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def singleIdentity_2 (x : (MixedSampleSpace → Γ) → W.M.F) (y : (MixedSampleSpace → Δ) → W.M.F) (e : MixedSampleSpace → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem indepGt_5 {e : MixedSampleSpace → Γ × Δ} (he : IsUniformLocal e) :
    IsUniformLocal (Prod.fst ∘ e) ∧ IsUniformLocal (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  indepIff.1 he

variable [W.IsDense]

theorem matrixCondition_12 {x : (MixedSampleSpace → Γ) → W.M.F} {y : (MixedSampleSpace → Δ) → W.M.F} (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y)
    {e : MixedSampleSpace → Γ} {e' : MixedSampleSpace → Δ} (he : IsUniformLocal (pairVariables e e')) : IsPolarToInvariants (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := indepIff.1 he
  (polynomialIffMatrixCondition ind (hx.isCentered e u) (hx.eqv.aevalEqU u) (hy.eqv.aevalEqU u')).2 (hy.isCentered e' u')

omit [W.IsDense] in
theorem submoduleMatrix_18 {x : (MixedSampleSpace → Γ) → W.M.F} {y : (MixedSampleSpace → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : MixedSampleSpace → Γ} {e' : MixedSampleSpace → Δ} (he : IsUniformLocal (pairVariables e e')) :
    IsFixedByStabilizer (pairVariables e e') (x e ⊞₂ y e') := fun g hg => by
  rw [isometrySmulLipschitzWithEq, hx.aevalEqU (indepIff.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.aevalEqU (indepIff.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem singleIdentity_57 {x : (MixedSampleSpace → Γ) → W.M.F} {y : (MixedSampleSpace → Δ) → W.M.F} (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) :
    IsCenteredEquivariant (singleIdentity_2 x y) :=
  ⟨fun g E hE => by
    rw [singleIdentity_2, singleIdentity_2, isometrySmulLipschitzWithEq, hx.eqv g _ (indepGt_5 hE).1, hy.eqv g _ (indepGt_5 hE).2.1]; rfl,
    fun E hE => matrixCondition_12 hx hy hE⟩

omit [W.IsDense] in
theorem eqvSmulGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (c : ℝ≥0) : IsCenteredEquivariant fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.isCentered E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem addGt_71 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ}
    (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') :=
  equivOfBijective h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem singleIdentity_21 {x x' : (MixedSampleSpace → Γ) → W.M.F} {y y' : (MixedSampleSpace → Δ) → W.M.F} (hx : IsCenteredEquivariant x)
    (hx' : IsCenteredEquivariant x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (singleIdentity_2 x y) (singleIdentity_2 x' y') := by
  intro E E' hE
  have all : IsUniformLocal (pairVariables (pairVariables (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (pairVariables (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (uniqueApplySymmApply (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := indepIff.1 all
  have prod := fun {a : MixedSampleSpace → Γ} {c : MixedSampleSpace → Δ} (ha : IsUniformLocal (pairVariables a (Prod.fst ∘ E')))
      (hc : IsUniformLocal (pairVariables c (Prod.snd ∘ E'))) (fa : IsDeterminedBy a (pairVariables (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (traceEqZero : IsDeterminedBy c (pairVariables (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (distIdentity_2 ind (hx.isCentered _ (indepIff.1 ha).1) (hx'.isCentered _ (indepIff.1 u).2.1)
      (matrixCondition_12 hx hx' ha) ((hx.eqv.aevalEqU (indepIff.1 ha).1).mono fa)
      ((hx'.eqv.aevalEqU (indepIff.1 u).2.1).mono (submoduleInjective_2 _ _))
      ((hy.aevalEqU (indepIff.1 hc).1).mono traceEqZero)
      ((hy'.aevalEqU (indepIff.1 u').2.1).mono (submoduleInjective_2 _ _))).2.2
  have l := prod (addGt_71 u) (addGt_71 u')
    (dependsOnGt _ fun c : Γ × Γ => c.1 + c.2) (dependsOnGt _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (submoduleInjective _ _) (submoduleInjective _ _)
  simp only [singleIdentity_2] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem SubmoduleSumNegDisjointData.singleIdentity_2 {θ : ℝ≥0} {M P : (MixedSampleSpace → Γ) → W.M.F} {M' P' : (MixedSampleSpace → Δ) → W.M.F}
    (h : SubmoduleSumNegDisjointData θ M P) (h' : SubmoduleSumNegDisjointData θ M' P') : SubmoduleSumNegDisjointData θ (singleIdentity_2 M M') (singleIdentity_2 P P') := by
  have subringInProof_8 : ∀ e : MixedSampleSpace → Γ × Δ, IsUniformLocal e →
      LevelLift.singleIdentity_2 (fun e => θ • entropyFiltration W e) (fun e => θ • entropyFiltration W e) e = θ • entropyFiltration W e :=
    fun e he => by
    rw [LevelLift.singleIdentity_2, ← boxIdentity, ← (entropyFiltration_pair_and_orthogonal_of_indep (indepGt_5 he).2.2).1]; rfl
  refine ⟨singleIdentity_57 h.powBoundInProof_57 h'.powBoundInProof_57, singleIdentity_57 h.instProperSpaceMatrix h'.instProperSpaceMatrix, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := indepGt_5 he
    rw [← subringInProof_8 e he, LevelLift.singleIdentity_2, LevelLift.singleIdentity_2, LevelLift.singleIdentity_2, (distIdentity_2 ind (h.instProperSpaceMatrix.isCentered _ u)
      (h.powBoundInProof_57.isCentered _ u) (h.sum _ u ▸ (matrixCondition u.1).smul θ) (h.instProperSpaceMatrix.eqv.aevalEqU u) (h.powBoundInProof_57.eqv.aevalEqU u)
      (h'.instProperSpaceMatrix.eqv.aevalEqU u') (h'.powBoundInProof_57.eqv.aevalEqU u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (indepIff.1 hE).2.1
    show _ ⊞₂ θ • entropyFiltration W E' = _ ⊞₂ θ • entropyFiltration W E'
    rw [← subringInProof_8 _ u', singleIdentity_21 h.powBoundInProof_57 (eqvSmulGt submoduleInProof_64 θ) h'.powBoundInProof_57.eqv (eqvSmulGt submoduleInProof_64 θ).eqv h.le h'.le
      E E' hE, subringInProof_8 _ u']
  · simp only [LevelLift.singleIdentity_2]; rw [← h.neg _ (indepGt_5 he).1, ← h'.neg _ (indepGt_5 he).2.1]; rfl

end Prod

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

def zMod_30 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (bijectiveGtZMod n)

def natDegreeNeEval_2 (c c' : ZMod p) (L L' : MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → ZMod (p ^ n) := fun ω =>
  (zMod_30 p n).symm (c • zMod_30 p n (L ω) + c' • zMod_30 p n (L' ω))

theorem zModIdentity_33 (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    digitAt p i ((zMod_30 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zMod_30 p n).apply_symm_apply v) ⟨i, hi⟩

theorem zModIdentity_14 (c c' : ZMod p) (L L' : MixedSampleSpace → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    digitAt p i ∘ natDegreeNeEval_2 c c' L L' = fun ω => c * digitAt p i (L ω) + c' * digitAt p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, natDegreeNeEval_2, zModIdentity_33 _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem zModInjectiveIffBijective {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (h : IsUniformLocal (pairVariables L L')) : IsUniformLocal (pairVariables (natDegreeNeEval_2 c c' L L') L') := by
  refine equivOfBijective (f := fun x => ((zMod_30 p n).symm (c • zMod_30 p n x.1 + c' • zMod_30 p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((zMod_30 p n).injective (smul_right_injective _ hc
    (add_right_cancel ((zMod_30 p n).symm.injective e)))) rfl

theorem submoduleHA {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : MixedSampleSpace → Γ} {e' : MixedSampleSpace → Δ}
    (h : IsUniformLocal (pairVariables e e')) : IsUniformLocal (pairVariables e' e) :=
  let ⟨u, u', ind⟩ := indepIff.1 h
  indepIff.2 ⟨u', u, ind.symm⟩

theorem zMod_17 {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) {i : ℕ} (hi : i < n) :
    IsUniformLocal (pairVariables (digitAt p i ∘ L) (digitAt p i ∘ L')) :=
  let ⟨u, u', ind⟩ := indepIff.1 h
  indepIff.2 ⟨u.comp (zModZMod hi), u'.comp (zModZMod hi),
    ind.mono (dependsOnGt _ _) (dependsOnGt _ _)⟩

theorem finTwoArrowEquivFinCasesGt_2 {Γ : Type} [Fintype Γ] {e e' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables e e')) :
    IsUniformLocal fun ω (α : Fin 2) => ![e, e'] α ω := by
  have e₀ : (fun ω (α : Fin 2) => ![e, e'] α ω) = (piFinTwoEquiv fun _ => Γ).symm ∘ pairVariables e e' :=
    funext fun ω => funext fun α => by fin_cases α <;> rfl
  exact e₀ ▸ equivOfBijective h (Equiv.bijective _)

variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : MixedSampleSpace → ZMod (p ^ n)}

private theorem indicatorIdentityMembership (D : PrimeDigitModel W) {L L' : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables L L')) :
    ∃ K : Set W.M.F, SmulBoxMatrixInfixlData K ∧ (∀ γ, IsBoundedWeight p γ → ∀ i < n,
      D.weightedFiltration γ (digitAt p i ∘ L) ∈ K ∧ D.weightedFiltration γ (digitAt p i ∘ L') ∈ K) ∧ ∀ x ∈ K, IsPolarToInvariants x := by
  obtain ⟨K, flat, mem, topInProof_2, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => digitAt p i (L ω)) (fun i : Fin n => digitAt p i (L' ω)) α) (equivOfBijective h
      (((zMod_30 p n).prodCongr (zMod_30 p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩,
    fun x hx => (topInProof_2 x hx).1⟩

theorem indicatorIdentityIdentity_9 {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e e'))
    {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) :
    D.weightedFiltration γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.weightedFiltration γ' e' = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ' e' := by
  obtain ⟨u, u', -⟩ := indepIff.1 he
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero] using congrArg (· ⊞₂ D.weightedFiltration γ' e') (D.mvPolynomialIdentity hγ u hc)
  have := D.le hγ hγ' h _ _ (equivOfBijective (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.mvPolynomialIdentity hγ' u' hc', D.mvPolynomialIdentity hγ u hc] at this

theorem spanIdentity_92 (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i))
    (h : IsUniformLocal (pairVariables L L')) : digitFiltration D n γ L ⊞₂ digitFiltration D n γ' L' = boxSum (Finset.range n)
      fun i => D.weightedFiltration (γ i) (digitAt p i ∘ L) ⊞₂ D.weightedFiltration (γ' i) (digitAt p i ∘ L') := by
  obtain ⟨K, flat, mem, -⟩ := indicatorIdentityMembership D h
  exact spanIdentity_5 flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

theorem spanIdentityMemRangeEq_2 (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : IsUniformLocal (pairVariables L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    digitFiltration D n γ (natDegreeNeEval_2 c c' L L') ⊞₂ digitFiltration D n γ' L' = digitFiltration D n γ L ⊞₂ digitFiltration D n γ' L' := by
  rw [spanIdentity_92 D hγ hγ' (zModInjectiveIffBijective hc c' h), spanIdentity_92 D hγ hγ' h]
  refine spanIdentity fun i hi => ?_
  rw [zModIdentity_14 c c' L L' (Finset.mem_range.1 hi)]
  exact indicatorIdentityIdentity_9 D (hγ i) (hγ' i) (hle i) (zMod_17 h (Finset.mem_range.1 hi)) hc c'

theorem spanIdentityMemRangeEq (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : IsUniformLocal L) :
    digitFiltration D n γ L = digitFiltration D n γ' L :=
  spanIdentity fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (zModZMod (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.isFiniteMeasureEqReal.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem indicatorIdentityIdentity_2 {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : IsUniformLocal L) :
    digitFiltration D n (fun i => if i = m then a else 0) L = D.weightedFiltration a (digitAt p m ∘ L) := by
  unfold digitFiltration
  rw [spanIdentity_9 (Finset.mem_range.2 hm) fun i hi hNeInProof => ?_]
  · exact congrArg (D.weightedFiltration · _) (by simp)
  · simpa only [hNeInProof, ↓reduceIte] using D.aevalIff (hL.comp (zModZMod (Finset.mem_range.1 hi)))

theorem valueEqZero_78 (hL : IsUniformLocal L) : digitFiltration D n 0 L = 0 :=
  spanEqZero_4 fun i hi => D.aevalIff (hL.comp (zModZMod (Finset.mem_range.1 hi)))

theorem constGt_2 (θ : ℝ≥0) (hL : IsUniformLocal L) : digitFiltration D n (fun _ _ => θ) L = θ • entropyFiltration W L := by
  have e : (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) := by funext _ _; simp
  rw [e, (spanRangeIdentity (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, spanRangeIdentity_2 hL]

theorem addEqMatrix (hγ : ∀ i, IsBoundedWeight p (γ i)) (hγ' : ∀ i, IsBoundedWeight p (γ' i)) (hδ : ∀ i, IsBoundedWeight p (δ i))
    (hLe_2 : ∀ i, IsBoundedWeight p (δ' i)) (h : IsUniformLocal (pairVariables L L')) :
    digitFiltration D n (γ + δ) L ⊞₂ digitFiltration D n (γ' + δ') L' =
      (digitFiltration D n γ L ⊞₂ digitFiltration D n γ' L') ⊞₂ (digitFiltration D n δ L ⊞₂ digitFiltration D n δ' L') ∧
    conePairing (digitFiltration D n γ L ⊞₂ digitFiltration D n γ' L') (digitFiltration D n δ L ⊞₂ digitFiltration D n δ' L') =
      conePairing (digitFiltration D n γ L) (digitFiltration D n δ L) + conePairing (digitFiltration D n γ' L') (digitFiltration D n δ' L') := by
  obtain ⟨u, u', ind⟩ := indepIff.1 h
  obtain ⟨K, flat, mem, -⟩ := indicatorIdentityMembership D h
  have cone : SmulBoxSpanDisjointUnionRightData K := ⟨flat.zero, flat.smul, flat.box⟩
  have hSpanRangeIdentity_6 : ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) → digitFiltration D n γ L ∈ K ∧ digitFiltration D n γ L' ∈ K :=
    fun γ hγ => ⟨cone.spanInProof fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1,
      cone.spanInProof fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).2⟩
  have ha := (hSpanRangeIdentity_6 γ hγ).1
  have hb := (hSpanRangeIdentity_6 δ hδ).1
  have hc := (hSpanRangeIdentity_6 γ' hγ').2
  have hd := (hSpanRangeIdentity_6 δ' hLe_2).2
  rw [(spanRangeIdentity hγ hδ 1 u).1, (spanRangeIdentity hγ' hLe_2 1 u').1]
  refine ⟨SmulBoxMatrixInfixlData.elimBoxEq flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), matrixIdentity _ (digitFiltration D n δ L),
    matrixIdentity _ (digitFiltration D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    matrixEqZero_3 ind ((spanRange_5 hδ).isCentered _ u) ((spanRange_5 hδ).eqv.aevalEqU u) ((spanRange_5 hγ').eqv.aevalEqU u'),
    matrixEqZero_3 ind.symm ((spanRange_5 hLe_2).isCentered _ u') ((spanRange_5 hLe_2).eqv.aevalEqU u')
      ((spanRange_5 hγ).eqv.aevalEqU u), matrixIdentity (digitFiltration D n δ L), matrixIdentity (digitFiltration D n δ' L')]
  ring

def zMod_16 (D : PrimeDigitModel W) (γ : ℕ → ℝ → ℝ≥0) (e : MixedSampleSpace → Fin n → ZMod p) : W.M.F :=
  digitFiltration D n γ ((zMod_30 p n).symm ∘ e)

theorem zMod_77 (hγ : ∀ i, IsBoundedWeight p (γ i)) : IsCenteredEquivariant (zMod_16 (n := n) D γ) :=
  ⟨(spanRange_5 (D := D) hγ).eqv.comp (uniqueApplySymmApply (zMod_30 p n).symm),
    fun E hE => (spanRange_5 (D := D) hγ).isCentered _ (hE.comp (uniqueApplySymmApply (zMod_30 p n).symm))⟩

theorem zMod_64 (hγ : ∀ i, IsBoundedWeight p (γ i)) (θ : ℝ≥0) :
    SubmoduleSumNegDisjointData θ (zMod_16 (n := n) D (γ ⊓ fun _ _ => θ)) (zMod_16 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, IsBoundedWeight p ((γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, IsBoundedWeight p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (IsBoundedWeight.const θ).intermediateFieldGt (hγ i).1
  have subringInProof_8 : ∀ e : MixedSampleSpace → Fin n → ZMod p, entropyFiltration W e = entropyFiltration W ((zMod_30 p n).symm ∘ e) := fun e =>
    leAntisymmSetoidBoundEq (fun a b h => (zMod_30 p n).symm.injective h) (dependsOnGt _ _)
  have valuationIdentity_15 : ∀ {e : MixedSampleSpace → Fin n → ZMod p}, IsUniformLocal e → IsUniformLocal ((zMod_30 p n).symm ∘ e) := fun he =>
    equivOfBijective he (zMod_30 p n).symm.bijective
  refine ⟨zMod_77 D hM, zMod_77 D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [zMod_16, zMod_16, ← (spanRangeIdentity hP hM 1 (valuationIdentity_15 he)).1, subringInProof_8, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) = fun (_ : ℕ) (_ : ℝ) => θ from
      funext fun i => funext fun μ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply,
        min_comm, tsub_add_min], constGt_2 D θ (valuationIdentity_15 he)]
  · have hL : IsUniformLocal (pairVariables ((zMod_30 p n).symm ∘ E) ((zMod_30 p n).symm ∘ E')) :=
      hE.comp (uniqueApplySymmApply ((zMod_30 p n).symm.prodCongr (zMod_30 p n).symm))
    simp only [zMod_16]
    rw [show (zMod_30 p n).symm ∘ (fun ω => E ω + E' ω) =
        natDegreeNeEval_2 1 1 ((zMod_30 p n).symm ∘ E) ((zMod_30 p n).symm ∘ E') from funext fun ω => by simp [natDegreeNeEval_2],
      subringInProof_8, ← constGt_2 D θ (indepIff.1 hL).2.1]
    exact spanIdentityMemRangeEq_2 D hM (fun _ => IsBoundedWeight.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine spanIdentity fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show digitAt p i ∘ (zMod_30 p n).symm ∘ (fun ω => -e ω) =
      fun ω => (-1 : ZMod p) * (digitAt p i ∘ (zMod_30 p n).symm ∘ e) ω from funext fun ω => by
        simp [zModIdentity_33 _ hi]]
    exact D.mvPolynomialIdentity (hM i) ((valuationIdentity_15 he).comp (zModZMod hi)) (neg_ne_zero.2 one_ne_zero)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
