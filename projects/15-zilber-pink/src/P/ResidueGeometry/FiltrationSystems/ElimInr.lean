module
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.ResidueGeometry.FiltrationSystems.Forms
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FlatPar
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

def logHeightLeFinrank_3 (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) :=
  ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijectiveGtPolynomialIdentity {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (lowDigits p j x, logHeightLeFinrank_3 p n j x) := by
  have lt : ∀ x : ZMod (p ^ n), x.val / p ^ j < p ^ (n - j) := fun x =>
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact x.val_lt)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ZMod.val_injective _ ?_, ?_⟩
  · have e₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.fst e)
    have e₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.snd e)
    rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at e₂
    rw [← Nat.div_add_mod x.val (p ^ j), ← Nat.div_add_mod y.val (p ^ j), e₁, e₂]
  · simp [← pow_add, Nat.add_sub_of_le h]
variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : subringInProof_5 p m}

abbrev elimBind (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : MixedAlphabetIndex := coordIndex (p ^ (m + 1)) (ι l)

def elimInr_4 (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset MixedAlphabetIndex :=
  (coordIndices (p ^ (m + 1)) ι d).erase (elimBind p m ι l)

omit [Fact p.Prime] in
theorem disjointElimBind : Disjoint {elimBind p m ι l} (elimInr_4 p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
omit [Fact p.Prime] in
theorem elimBindMemElimInr {k : ℕ} (hk : k < d) (ne : k ≠ l) : elimBind p m ι k ∈ elimInr_4 p m ι l d :=
  Finset.mem_erase.2
    ⟨fun e => ne (ι.injective (RenamingSupportSingleSubsetTheory.iffBoth.1 e)), RenamingSupportSingleSubsetTheory.iffDisjointDisjointRight.2 ⟨k, hk, rfl⟩⟩
omit [Fact p.Prime] in
theorem elimInrEqRangeImage (hl : l < d) : elimInr_4 p m ι l d ∪ {elimBind p m ι l} = coordIndices (p ^ (m + 1)) ι d := by
  rw [elimInr_4, Finset.union_comm, ← Finset.insert_eq,
    Finset.insert_erase (RenamingSupportSingleSubsetTheory.iffDisjointDisjointRight.2 ⟨l, hl, rfl⟩)]
omit [Fact p.Prime] in
theorem dependsOnSubmoduleSubfield {I : Finset MixedAlphabetIndex} (h : elimBind p m ι l ∈ I) :
    DependsOn (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (I : Set MixedAlphabetIndex) := by
  simp only [isHomogeneousIdentity, basisVec, finsuppEqCoord]
  exact RenamingSupportSingleSubsetTheory.dependsOnCoord_2 h
omit [Fact p.Prime] in
private theorem subgroupZModEqFinsupp : hyp (1 : stableGLModPow p m) l = Finsupp.supported _ _ {l}ᶜ :=
  (Finsupp.supported_eq_span_single _ _).symm
omit [Fact p.Prime] in
theorem valueEqZero_529 {a : VectorModPow p m} (h : a ∈ hyp 1 l) : a l = 0 :=
  (Finsupp.mem_supported' _ _).1 (subgroupZModEqFinsupp ▸ h) l (by simp)
omit [Fact p.Prime] in
theorem dependsOnElimInr (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (submoduleZMod_58 ι N) (elimInr_4 p m ι l d : Set MixedAlphabetIndex) :=
  fun ω ω' e => funext fun a => SupportSingleSubsetIsDenseTheory.dependsOnImageInjective ι subset_rfl fun n hn => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    exact e _ (elimBindMemElimInr ((Finsupp.mem_supported _ _).1 (h a.2) hk)
      fun e' => Finsupp.mem_support_iff.1 hk (e' ▸ valueEqZero_529 (h' a.2)))
theorem elimBindSubmoduleSubfield : (FamElimInrDepNilData.cardLeMul {elimBind p m ι l}).Is (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := by
  simp only [isHomogeneousIdentity, basisVec, finsuppEqCoord]
  exact coordInProof (IsDenseAtTopTheory.powBoundInProof_21 (p := p) (j := m)) _
theorem submoduleSubfield_7 : SubgroupZModFinrankIdentityCondition (basisVec l : VectorModPow p m) :=
  finrankIdentity_4 1 l
theorem submoduleZModSubmoduleSubfield : IsUniformLocal (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) :=
  lowDependsOn submoduleSubfield_7
variable {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  (ok : SubringLamCondition p γ lam)
namespace PrimePowerFiltrationSystem
include ok

theorem existsCommuteStab {n j : ℕ} (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    ∃ y, IsPolarToInvariants y ∧ IsFixedByStabilizer E y ∧
    S.G γ n j E ⊞₂ y = lam • entropyFiltration W E ∧
    ∀ j' ≤ j, lam * conePairing (S.G γ n j' E) (entropyFiltration W E) ≤
      conePairing (S.G γ n j' E) (S.G γ n j E) + conePairing (S.G γ n j' E) y := by
  have hγ := ok.pf
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1
    (show IsUniformLocal (pairVariables (lowDigits p j ∘ E) fun ω => logHeightLeFinrank_3 p n j (E ω)) from
      hE.comp (uniqueApplySymmApply (Equiv.ofBijective _ (bijectiveGtPolynomialIdentity hj))))
  have up : ∀ i ≤ j, S.G γ n i E = S.G γ j i (lowDigits p j ∘ E) := fun i hi =>
    (congrFun (S.addIdentityFilterEq hi hj) E).symm
  have fU := (submoduleMatrixIsClosed (fun ω => logHeightLeFinrank_3 p n j (E ω))).1.smul lam _ (submoduleMatrix_3 (W := W) h₂.1)
  have fN := (matrixCondition (W := W) h₂.1).smul lam
  have cN := (S.lamInProof_15 hγ lam j).isCentered _ h₁
  have subalgebraMatrixOfReal := (S.lamInProof_15 hγ lam j).eqv.aevalEqU h₁
  refine ⟨_ ⊞₂ S.co γ lam j (lowDigits p j ∘ E), (polynomialIffMatrixCondition ind.symm fN fU subalgebraMatrixOfReal).2 cN,
    (submoduleMatrixIsClosed E).1.box _ (IsFixedByStabilizer.mono fU fun _ _ e => congrArg (logHeightLeFinrank_3 p n j) e) _
      (subalgebraMatrixOfReal.mono fun _ _ e => congrArg (lowDigits p j) e), ?_,
    fun j' hj' => ?_⟩
  · rw [up j le_rfl, boxMidIdentityEq,
      ← (distIdentity_3 ind.symm fN fU subalgebraMatrixOfReal ((S.eqvReflSubmoduleMatrix hγ le_rfl).eqv.aevalEqU h₁)).2,
      boxMidIdentityEq (S.co _ _ _ _), S.lamIdentity_10 hγ ok.le h₁, boxMidIdentityEq, ← boxIdentity, ← (entropyFiltration_pair_and_orthogonal_of_indep ind).1]
    exact congrArg _ (leAntisymmSetoidBoundEq (fun _ _ e => by simp only [pairVariables, Function.comp, e])
      fun _ _ e => (bijectiveGtPolynomialIdentity hj).1 e)
  · have d := matrixEqZero_3 ind ((S.eqvReflSubmoduleMatrix hγ hj').isCentered _ h₁) ((S.eqvReflSubmoduleMatrix hγ hj').eqv.aevalEqU h₁) fU
    have c := S.matrixEqLam hγ ok.le hj' h₁
    rw [← up j' hj'] at d c
    have b := matrixBound (S.G γ n j' E) (lam • entropyFiltration W fun ω => logHeightLeFinrank_3 p n j (E ω))
      (S.co γ lam j (lowDigits p j ∘ E))
    rw [matrixIdentity, S.matrixEqMul_2 hγ (hj'.trans hj) hE, S.gram γ γ n j' j E hγ hγ (hj'.trans hj) hj hE,
      min_eq_left hj']
    linarith
theorem submoduleSubfieldBound (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    L2Filtration.IsOpposite (S.G γ (m + 1) j (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) o ∧ IsPolarToInvariants o ∧ RenamingDisjointCondition {elimBind p m ι l} o ∧
      ∀ j' ≤ j, L2Filtration.PairingsCancelOnSteps (S.G γ (m + 1) j (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) o
        (S.G γ (m + 1) j' (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) := by
  have hB := elimBindSubmoduleSubfield (p := p) (m := m) (ι := ι) (l := l)
  have hE : IsUniformLocal (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := submoduleZModSubmoduleSubfield
  obtain ⟨y, computableGtMatrix, normBoundInProof, sum, valuationLePow⟩ := S.existsCommuteStab ok hj hE
  have on : ∀ {x : W.M.F}, IsFixedByStabilizer (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) x → (FamElimInrDepNilData.cardLeMul {elimBind p m ι l}).subringInProof_3 x :=
    fun h => h.on hB.ge
  obtain ⟨topInProof, topInProof_2, hcovInProof, comapBound⟩ := pointSubmoduleMatrixCondition ⟨computableGtMatrix, on normBoundInProof⟩ (on ((S.eqvReflSubmoduleMatrix ok.pf hj).eqv.aevalEqU hE))
    (by rw [hB.top]; exact sum)
  exact ⟨_, topInProof, topInProof_2, SupportSingleSubsetIsDenseTheory.subringIff_3.1 hcovInProof, fun j' hj' =>
    comapBound _ (on ((S.eqvReflSubmoduleMatrix ok.pf (hj'.trans hj)).eqv.aevalEqU hE)) (by rw [hB.top]; exact valuationLePow j' hj')⟩
theorem spanEqLam (hl : l < d) :
    (boxSum (Finset.range d) fun k => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec k : VectorModPow p m))) =
      S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) ⊞₂
        boxSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec k : VectorModPow p m)) := by
  have ind : MutuallyIndependent fun k : Finset.range d => isHomogeneousIdentity ι (basisVec k : VectorModPow p m) := by
    simpa [isHomogeneousIdentity, basisVec, finsuppEqCoord] using (iffCardSubmoduleIndep.1
      (coordGt (IsDenseAtTopTheory.powBoundInProof_21 (p := p) (j := m))
        ((Function.Embedding.subtype (· ∈ Finset.range d)).trans ι))).2
  exact (SupportSingleSubsetIsDenseTheory.flatMem (Z := fun k => isHomogeneousIdentity ι (basisVec k : VectorModPow p m)) ind fun k _ =>
    ⟨(S.lamInProof_15 ok.pf lam _).isCentered _ submoduleZModSubmoduleSubfield, (S.lamInProof_15 ok.pf lam _).eqv.aevalEqU submoduleZModSubmoduleSubfield⟩).erase
      (Finset.mem_range.2 hl)
theorem elimInrLam (hl : l < d) (signIdentity : ∀ k, d ≤ k → basisVec k ∈ N) (mem : basisVec l ∈ N) :
    RenamingDisjointCondition (elimInr_4 p m ι l d) (S.wittVectorLow γ lam ι N) := by
  have hd : elimBind p m ι l ∈ coordIndices (p ^ (m + 1)) ι d := RenamingSupportSingleSubsetTheory.iffDisjointDisjointRight.2 ⟨l, hl, rfl⟩
  have hE : IsUniformLocal (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := submoduleZModSubmoduleSubfield
  have contDiffAtInProof := dependsOnSubmoduleSubfield hd
  have co := S.lamInProof_15 ok.pf lam (m + 1)
  have toAffinePoint := S.lamIdentity_10 ok.pf ok.le hE
  have hA : isHomogeneousMemAlgebraMap (basisVec l : VectorModPow p m) (m + 1) = Finsupp.supported _ _ {l} := by
    rw [isHomogeneousMemAlgebraMap, Nat.sub_self, pow_zero, one_smul, Finsupp.supported_eq_span_single, Set.image_singleton]
  have hle : isHomogeneousMemAlgebraMap (basisVec l : VectorModPow p m) (m + 1) ≤ N ⊓ low p m d :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_inf.2
      ⟨N.smul_mem _ mem, (low p m d).smul_mem _ (Finsupp.single_mem_supported _ _ hl)⟩)
  have sup : isHomogeneousMemAlgebraMap (basisVec l : VectorModPow p m) (m + 1) ⊔ hyp 1 l ⊓ (N ⊓ low p m d) = N ⊓ low p m d := by
    rw [← sup_inf_assoc_of_le _ hle, hA, subgroupZModEqFinsupp, ← Finsupp.supported_union, Set.union_compl_self,
      Finsupp.supported_univ, top_inf_eq]
  have inf : isHomogeneousMemAlgebraMap (basisVec l : VectorModPow p m) (m + 1) ⊓ (hyp 1 l ⊓ (N ⊓ low p m d)) = ⊥ := by
    rw [hA, subgroupZModEqFinsupp, ← inf_assoc, ← Finsupp.supported_inter, Set.inter_compl_self,
      Finsupp.supported_empty, bot_inf_eq]
  have le' : hyp 1 l ⊓ (N ⊓ low p m d) ≤ low p m d := inf_le_right.trans inf_le_right
  have fg := leLowIff (lowInProof d) le'
  have traceEqZero := (S.matrixConditionEqBot (ι := ι) ok.pf fg).2.1.mono
    (SupportSingleSubsetIsDenseTheory.submoduleSize_2 (dependsOnElimInr le' inf_le_left))
  have specInProof_3 : IsFixedByStabilizer (submoduleSize (elimInr_4 p m ι l d)) (boxSum ((Finset.range d).erase l) _) :=
    (submoduleMatrixIsClosed _).1.spanInProof fun k hk => (co.eqv.aevalEqU submoduleZModSubmoduleSubfield).mono (SupportSingleSubsetIsDenseTheory.submoduleSize_2
      (dependsOnSubmoduleSubfield (elimBindMemElimInr (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk))))
  have subgroupInProof_16 := (S.eqvReflSubmoduleMatrix ok.pf le_rfl).eqv.aevalEqU hE
  have submoduleMembership_58 := co.eqv.aevalEqU hE
  have topInProof := valueEqZero_12 ((boxMidIdentityEq _ _).trans (submoduleSize_3 (W := W) (coordIndices (p ^ (m + 1)) ι d))) lam
  have par := fun {x : W.M.F} (h : RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) x) =>
    (UnionSdiffOfSubsetDisjointSdiffTheory.topInProof_9 h).symm.stepCondition lam
  have lc := traceEqZero.renamingZIdentity (SupportSingleSubsetIsDenseTheory.dependsOnSubmoduleSize _)
  have linearIndependentInProof_56 := specInProof_3.renamingZIdentity (SupportSingleSubsetIsDenseTheory.dependsOnSubmoduleSize _)
  have pc := par (lc.mono (Finset.erase_subset _ _))
  have pB := par (linearIndependentInProof_56.mono (Finset.erase_subset _ _))
  have hF : entropyFiltration W (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) = entropyFiltration W (submoduleSize {elimBind p m ι l}) := elimBindSubmoduleSubfield.top.symm
  rw [S.lamEqWittVector_2 ok signIdentity, ← sup, ← boxEqTop (S.wittVector_4 γ ι (_ ⊔ _)), ← S.wittVectorEqZero (ι := ι) (m := m) ok.pf,
    ← inf,
    ← S.wittVectorIdentity_15 (ι := ι) (N := isHomogeneousMemAlgebraMap (basisVec l : VectorModPow p m) (m + 1)) ok.pf (Submodule.fg_span_singleton _) fg,
    S.wittVectorEqAdd ok.pf submoduleSubfield_7 le_rfl, spanRange_6, S.spanEqLam ok hl,
    ← IdealIndRenameBindData.elimInProof topInProof ((par (subgroupInProof_16.renamingZIdentity contDiffAtInProof)).box topInProof pc)
      ((par (submoduleMembership_58.renamingZIdentity contDiffAtInProof)).box topInProof pB),
    (distIdentity_2 (indepInProof (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
      (SupportSingleSubsetIsDenseTheory.dependsOnSubmoduleSize _) disjointElimBind) ((S.eqvReflSubmoduleMatrix ok.pf le_rfl).isCentered _ hE)
      (co.isCentered _ hE) (by rw [toAffinePoint]; exact (matrixCondition hE.1).smul lam)
      subgroupInProof_16 submoduleMembership_58 traceEqZero specInProof_3).2.2, toAffinePoint, boxMidIdentityEq (lam • _),
    IdealIndRenameBindData.elimInProof topInProof (pc.box topInProof pB) ((par ((submoduleMatrix_3 (W := W) hE.1).renamingZIdentity contDiffAtInProof)).smul lam),
    hF, ← boxIdentity, ← elimInrEqRangeImage hl, ← unionIdentity disjointElimBind.symm]
  exact (isClosedInProof _).1.box _ ((isClosedInProof _).1.box _ lc _ linearIndependentInProof_56) _
    ((isClosedInProof _).1.smul _ _ (UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition _))
theorem existsElimInrLam (h : FinrankIdentityCondition 1 l N) : ∃ d, RenamingDisjointCondition (elimInr_4 p m ι l d) (S.wittVectorLow γ lam ι N) := by
  rcases h with ⟨fg, hy⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := lowIff.1 fg
    refine ⟨d, ?_⟩
    rw [S.lamEqWittVector fg]
    exact (S.matrixConditionEqBot ok.pf fg).2.1.renamingZIdentity (dependsOnElimInr hd hy)
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    exact ⟨max d (l + 1), S.elimInrLam ok (lt_max_of_lt_right l.lt_succ_self)
      (fun k hk => hd k (le_of_max_le_left hk)) mem⟩
end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
