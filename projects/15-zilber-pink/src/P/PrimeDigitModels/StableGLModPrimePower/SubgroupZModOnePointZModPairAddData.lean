module

public import P.PrimeDigitModels.StableGLModPrimePower.Congr

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (SizeCarrier_2 cardEqQ dependsOnInProof_3 dependsOnInProof_2 dependsOnInProof locEqMove)
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (setoidIff bothInProof extIffHE submoduleSubmoduleHA injInjective submoduleHASubmodule)
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (locIdentity_4)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
export _root_.ArithmeticProofFramework.ResidueGeometry.Indep (locInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
export _root_.ArithmeticProofFramework.ResidueGeometry.Loc (evalEqZero)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (locInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (grpOver subgroupIdentity submoduleSize_4 finsuppIdentityEquivFinGt zModInfty iffCardSubmoduleIndep)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

private theorem zModIdentity_8 (x : ZMod (p ^ (j + 1))) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ((x.val / p ^ 0 : ℕ) : ZMod p) = _
  rw [pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem zModIdentity_149 (c : ZMod (p ^ (j + 1))) (a : VectorModPow p j) :
    reduceModP (c • a) = digitAt p 0 c • reduceModP a :=
  Finsupp.ext fun _ => zModIdentity_6 _ _

theorem powBoundInProof_21 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b :=
  Finsupp.ext fun _ => zModIdentity_5 _ _

theorem zModIdentity_11 (s : ZMod p) (a : VectorModPow p j) :
    reduceModP ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduceModP a := by
  rw [zModIdentity_149, zModIdentity_8, map_natCast, ZMod.natCast_zmod_val]

theorem zModEqFinsupp (i : ℕ) : reduceModP (basisVec i : VectorModPow p j) = Finsupp.single i 1 := by
  ext m; simp [reduceModP, basisVec, Finsupp.single_apply, zModIdentity_8]

private theorem subgroupIdentity_7 (g : stableGLModPow p j) (l : ℕ) :
    ((subgroupIdentity (p := p) (n := j)).choose g : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p))
      (Finsupp.single l 1) = reduceModP (column g l) := by
  rw [← zModEqFinsupp]; exact (subgroupIdentity (p := p) (n := j)).choose_spec.2.1 g _

private theorem zModNeZero_26 (g : stableGLModPow p j) (l : ℕ) : reduceModP (column g l) ≠ 0 := by
  rw [← subgroupIdentity_7]
  exact fun e => Finsupp.single_ne_zero.2 one_ne_zero
    (((subgroupIdentity (p := p) (n := j)).choose g).1.map_eq_zero_iff.1 e)

theorem linearIndependentZMod (g : stableGLModPow p j) : LinearIndependent (ZMod p) ![reduceModP (column g 0), reduceModP (column g 1)] := by
  have hs : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ℕ →₀ ZMod p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      simpa using And.intro (congrArg (· 0) e) (congrArg (· 1) e)
  convert hs.map' ((subgroupIdentity (p := p) (n := j)).choose g).1.toLinearMap
    ((subgroupIdentity (p := p) (n := j)).choose g).1.ker using 1
  ext1 i; fin_cases i <;> exact (subgroupIdentity_7 g _).symm

def onePointZMod_15 : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty

theorem sDistinct (s : OnePoint (ZMod p)) : s ≠ onePointZMod_15 s := by
  induction s using OnePoint.rec <;> simp [onePointZMod_15]

theorem linearIndependentZMod_4 {d d' : FpSpace p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![onePointZMod_9 p d d' s, onePointZMod_9 p d d' (onePointZMod_15 s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [onePointZMod_9, onePointZMod_15] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h

theorem valueNeZero_60 {d d' : FpSpace p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    onePointZMod_9 p d d' s ≠ 0 :=
  (linearIndependentZMod_4 h s).ne_zero 0

structure SubgroupZModOnePointZModPairAddData (g g' : stableGLModPow p j) (s : OnePoint (ZMod p)) : Prop where
  line : evenForm (column g' 0) = onePointZMod (evenForm (column g 0)) (evenForm (column g 1)) s
  hSubmoduleZModIdentity : evenForm (column g' 1) = onePointZMod_2 (evenForm (column g 0)) (evenForm (column g 1)) s
  hZModIdentity_5 : reduceModP (column g' 0) = onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) s
  hZModIdentity_4 : reduceModP (column g' 1) = onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) (onePointZMod_15 s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (column g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (column g '' ({0, 1} : Finset ℕ))

theorem fieldIdentityEqCoord (g : stableGLModPow p j) (s : OnePoint (ZMod p)) : ∃ g', SubgroupZModOnePointZModPairAddData g g' s := by
  have h := linearIndependentZMod g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', hg⟩ := derivationIdentity ![column g 1, column g 0]
      (by convert LinearIndependent.pair_symm_iff.1 h using 1; ext1 i; fin_cases i <;> rfl)
      Fin.valEmbedding
    have e₀ : column g' 0 = column g 1 := hg 0
    have e₁ : column g' 1 = column g 0 := hg 1
    refine ⟨g', congrArg evenForm e₀, congrArg evenForm e₁, congrArg reduceModP e₀, by simp [e₁, onePointZMod_9, onePointZMod_15], ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      e₀, e₁, Set.pair_comm]
  | coe s =>
    have grpOver : reduceModP (column g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • column g 1) =
        reduceModP (column g 0) + s • reduceModP (column g 1) := by
      rw [zModIdentity_4, zModIdentity_11]
    obtain ⟨g', hg⟩ := derivationIdentity ![column g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • column g 1, column g 1]
      (by
        convert (LinearIndependent.pair_add_smul_left_iff s).2 h using 1
        ext1 i; fin_cases i
        · exact grpOver
        · rfl)
      Fin.valEmbedding
    have e₀ : column g' 0 = column g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • column g 1 := hg 0
    have e₁ : column g' 1 = column g 1 := hg 1
    refine ⟨g', ?_, congrArg evenForm e₁, (congrArg reduceModP e₀).trans grpOver, congrArg reduceModP e₁, ?_⟩
    · rw [e₀, evenForm, formEqSym, mulEqMvPolynomial]
      rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        e₀, e₁]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        simp only [SetLike.mem_coe, Submodule.mem_span_pair]
      · exact ⟨⟨1, _, by rw [one_smul]⟩, 0, 1, by simp⟩
      · exact ⟨⟨1, -((s.val : ℕ) : ZMod (p ^ (j + 1))), by simp⟩, 0, 1, by simp⟩

omit [Fact p.Prime] in
theorem finrankLeTotalDegree (i : ℕ) : evenForm (column (1 : stableGLModPow p j) i) = coordVar (p ^ (j + 1)) (evenEmbedding i) :=
  finsuppEqCoord evenEmbedding i

theorem submoduleZModFinrankIdentity_4 (g : stableGLModPow p j) : IsUniformLocal (pairVariables (evenForm (column g 0)) (evenForm (column g 1))) :=
  ExportDependsOnTheory.submoduleIndep (finsuppIdentityEquivFinGt evenEmbedding ![column g 0, column g 1] (by
    convert linearIndependentZMod g using 1; ext1 i; fin_cases i <;> rfl))
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))

theorem submoduleZModFinrankIdentity_6 (g : stableGLModPow p j) (i : ℕ) : IsUniformLocal (evenForm (column g i)) :=
  (iffCardSubmoduleIndep.1 (finsuppIdentityEquivFinGt evenEmbedding (fun _ : Fin 1 => column g i)
    (linearIndependent_unique_iff.2 (zModNeZero_26 g i)))).1 0

theorem algebraicNumbersEqConj {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    ∃ σ : mixedRenamingGroup, moveVar σ E₁ = evenForm (column (1 : stableGLModPow p j) 0) ∧ moveVar σ E₂ = evenForm (column (1 : stableGLModPow p j) 1) :=
  ExportDependsOnTheory.residualByPowEqDecayLog hE.1 (submoduleZModFinrankIdentity_4 1).1
    (ExportDependsOnTheory.bothInProof hE (submoduleZModFinrankIdentity_4 1))

private theorem dependsOnCoord_3 (q l : ℕ) : DependsOn (coordVar q l) ({coordIndex q l} : Finset MixedAlphabetIndex) :=
  fun ω ω' h => by simp only [coordVar, h (coordIndex q l) (by simp)]

theorem locEqSubmoduleZMod_2 {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂))
    {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep (pairVariables E₁ E₂) Z) :
    ∃ σ : mixedRenamingGroup, moveVar σ E₁ = evenForm (column (1 : stableGLModPow p j) 0) ∧ moveVar σ E₂ = evenForm (column (1 : stableGLModPow p j) 1) ∧
      DependsOnSubgroupZModCondition p j (moveVar σ Z) := by
  have hq := powBoundInProof_21 p j
  obtain ⟨I₁, hI₁⟩ := hZImpl.2.1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (I₁.image Prod.snd)
  obtain ⟨k', hk'⟩ :=
    Infinite.exists_notMem_finset ((insert (coordIndex (p ^ (j + 1) + 1) k) I₁).image Prod.snd)
  have hN : p ^ (j + 1) + 1 ≤ Fintype.card
      (ExportDependsOnTheory.SizeCarrier_2 (insert (coordIndex (p ^ (j + 1) + 1) k) I₁)) := by
    simp only [ExportDependsOnTheory.SizeCarrier_2, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort _ CoordinateAlphabet.size]
    refine le_trans ?_ (Nat.le_of_dvd (Finset.prod_pos fun a _ => by change 0 < a.1 + 2; omega)
      (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)))
    change _ ≤ p ^ (j + 1) + 1 - 2 + 2; omega
  set J := insert (coordIndex (p ^ (j + 1) + 1) k) I₁ with hJImpl
  set N := Fintype.card (ExportDependsOnTheory.SizeCarrier_2 J) with denInProof_14
  have hn : coordIndex N k' ∉ J := fun h => hk' (Finset.mem_image_of_mem Prod.snd h)
  have hcard : Fintype.card (ExportDependsOnTheory.SizeCarrier_2 {coordIndex N k'}) = N :=
    ExportDependsOnTheory.cardEqQ (by omega) k'
  let e := Fintype.equivOfCardEq hcard
  have hSubmoduleSizeIdentity_5 : (FamElimInrDepNilData.cardLeMul {coordIndex N k'}).Is fun ω => e (submoduleSize {coordIndex N k'} ω) :=
    ExportDependsOnTheory.setoidIff.2 (by rw [← setoidIdentity {coordIndex N k'}]; ext ω ω'; exact e.injective.eq_iff)
  have hXLeExp : IsUniformLocal fun ω => e (submoduleSize {coordIndex N k'} ω) := ExportDependsOnTheory.injInjective hSubmoduleSizeIdentity_5 hcard
  obtain ⟨g, hMulMemDep, -⟩ := ExportDependsOnTheory.locEqMove (Finset.disjoint_singleton_left.2 hn)
    hSubmoduleSizeIdentity_5 (ExportDependsOnTheory.setoidIff.2 (setoidIdentity J)) hXLeExp (submoduleSize_4 J)
  have hValueEqZero_21 : DependsOn (moveVar g Z) ↑({coordIndex N k'} : Finset MixedAlphabetIndex) := by
    refine ExportDependsOnTheory.dependsOnInProof_3 (ExportDependsOnTheory.dependsOnInProof_2 hSubmoduleSizeIdentity_5) ?_
    rw [← hMulMemDep]
    have hJ' : DependsOn Z (J : Set MixedAlphabetIndex) :=
      hI₁.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hf : IsDeterminedBy Z (submoduleSize J) := fun ω ω' e => hJ' (by
      have e' : (Setoid.ker (submoduleSize J)) ω ω' := e
      rw [setoidIdentity] at e'; exact fun n hn => congrFun e' ⟨n, hn⟩)
    exact fun ω ω' e => hf _ _ e
  have hDepPos_3 : ∀ l, DependsOn (evenForm (column (1 : stableGLModPow p j) l)) ↑({coordIndex (p ^ (j + 1)) (evenEmbedding l)} : Finset MixedAlphabetIndex) :=
    fun l => by rw [finrankLeTotalDegree]; exact dependsOnCoord_3 _ _
  have hsize : N - 2 ≠ p ^ (j + 1) - 2 := by omega
  have updateInProof_20 : Indep (pairVariables (evenForm (column (1 : stableGLModPow p j) 0)) (evenForm (column (1 : stableGLModPow p j) 1))) (moveVar g Z) := by
    refine indepInProof (ExportDependsOnTheory.dependsOnInProof (hDepPos_3 0) (hDepPos_3 1)) hValueEqZero_21
      (Finset.disjoint_singleton_right.2 fun h => ?_)
    rcases Finset.mem_union.1 h with h | h <;>
      exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 h))
  have hU := submoduleZModFinrankIdentity_4 (1 : stableGLModPow p j)
  obtain ⟨h, hValuationIdentity_16, hLieSubalgebraIdentity⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (Loc.evalEqZero (IsUniformLocal.locInProof hE g).1 ⟨_, hValueEqZero_21⟩)
      (Loc.evalEqZero hU.1 ⟨_, hValueEqZero_21⟩)
    (ExportDependsOnTheory.extIffHE (Indep.locInProof hZImpl g) updateInProof_20
        (ExportDependsOnTheory.bothInProof (IsUniformLocal.locInProof hE g) hU) fun _ => rfl)
  refine ⟨h * g, ?_, ?_, ⟨{coordIndex N k'}, ?_, fun l hl => ?_⟩⟩
  · rw [ExportDependsOnTheory.locIdentity_4]; exact congrArg (fun F ω => (F ω).1) hValuationIdentity_16
  · rw [ExportDependsOnTheory.locIdentity_4]; exact congrArg (fun F ω => (F ω).2) hValuationIdentity_16
  · rw [ExportDependsOnTheory.locIdentity_4, hLieSubalgebraIdentity]; exact hValueEqZero_21
  · exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 hl)).symm

theorem distSmulEqvEq (σ : mixedRenamingGroup) (x : W.M.F) : radius (σ • x) = radius x :=
  (congrArg (dist _) (valueEqZero_4 σ).symm).trans (dist_smul σ x 0)

theorem labIdentity_5 {q y : PrimePowerFiltrationRule W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (σ : mixedRenamingGroup) (s) : σ • lab q y E₁ E₂ s = lab q y (moveVar σ E₁)
        (moveVar σ E₂) s := by
  have hl := zModInfty hE s
  rw [lab, lab, isometrySmulLipschitzWithEq, hq σ _ (ExportDependsOnTheory.submoduleSubmoduleHA hl.1),
    hy σ _ (ExportDependsOnTheory.submoduleHASubmodule hl.1)]
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]

theorem depDependsOn {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (g : stableGLModPow p j) : (matrixZModSubgroupZMod evenEmbedding g 0).subalgebraMvPolynomial W
    (x (evenForm (column g 1))) := by
  have hq := powBoundInProof_21 p j
  have hvImpl : moveVar (stableGLToRenaming (p ^ (j + 1)) evenEmbedding g)⁻¹ (evenForm (column g 1)) = evenForm (column (1 : stableGLModPow p j) 1) := by
    rw [← map_inv, evenForm, matrixZModIdentity_2 evenEmbedding hq]
    congr 1
    show (g⁻¹ * g).1 (basisVec 1) = basisVec 1
    rw [inv_mul_cancel]
    rfl
  change StepIntegrableCondition W {coordIndex (p ^ (j + 1)) (evenEmbedding 0)} ((stableGLToRenaming (p ^ (j + 1)) evenEmbedding g)⁻¹ • x (evenForm (column g 1)))
  rw [hx _ _ (submoduleZModFinrankIdentity_6 g 1), hvImpl]
  have hl : RenamingDisjointCondition {coordIndex (p ^ (j + 1)) (evenEmbedding 1)} (x (evenForm (column (1 : stableGLModPow p j) 1))) :=
    IsFixedByStabilizer.renamingZIdentity (Eqv.aevalEqU hx (submoduleZModFinrankIdentity_6 1 1))
      (by rw [finrankLeTotalDegree]; exact dependsOnCoord_3 _ _)
  refine RenamingDisjointCondition.existsMvPolynomialAeval hl (Finset.disjoint_singleton.2 fun h => ?_)
  exact absurd (congrArg Prod.snd h) (by change 2 * 0 ≠ 2 * 1; omega)

theorem SubmoduleDependsOnCondition.existsMvPolynomialAeval {y : W.M.F} (hy : SubmoduleDependsOnCondition p j y) (i : ℕ) : (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).subalgebraMvPolynomial W y := by
  obtain ⟨I, hI, hA⟩ := hy
  change StepIntegrableCondition W {coordIndex (p ^ (j + 1)) (evenEmbedding i)} ((stableGLToRenaming (p ^ (j + 1)) evenEmbedding 1)⁻¹ • y)
  rw [map_one, inv_one, one_smul]
  exact RenamingDisjointCondition.existsMvPolynomialAeval hI (Finset.disjoint_singleton_left.2 (hA _))

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
