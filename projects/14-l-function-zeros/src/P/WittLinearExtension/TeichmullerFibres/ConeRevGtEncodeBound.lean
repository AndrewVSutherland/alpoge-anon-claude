module

public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.ConeIdentity
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleGtEncodeBound
public import P.WittLinearExtension.TeichmullerFibres.GamEncodeBound
public import P.WittLinearExtension.TeichmullerFibres.GamSum
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevMeasurableSetTheory.SumPiEquivProdPiMinLeMinRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

namespace TsubMulSingleMemSupportedTheory_3

section TruncCarrier

variable {p : ℕ} [Fact p.Prime]

private theorem spanInProof_17 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : MatrixZModCondition M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.DifferentiableOnIccCondition (u α)) : N.DifferentiableOnIccCondition (boxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.DifferentiableOnIccCondition (u α)) → N.DifferentiableOnIccCondition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.topInProof.smulStep N.topInProof.constSmul 0
    | cons a l ih =>
      intro hl
      exact N.topInProof.stepInProof (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem coneEqSpan_5 {Ω M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)
    {σ : Type} (s : Finset σ) (u : σ → Ω.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (boxSum s u) = boxSum s fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (u i) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp [FiniteMassSubmoduleSystem.coneEqZero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, FiniteMassSubmoduleSystem.coneIdentity, ih]

private theorem sumIdentity_732 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : MixedSampleSpace) :
    ResidueGeometry.linearForm q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * ResidueGeometry.linearForm q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ResidueGeometry.linearForm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ResidueGeometry.formEqSym, ResidueGeometry.mulEqMvPolynomial]
    simp only [ih]

private def submoduleSubfield_48 (p r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) : VectorModPow p m :=
  ∑ l : Fin (r + 1), matrixInProof_53 r s α l • (basisVec (l : ℕ) : VectorModPow p m)

private theorem submoduleSubfieldEqOne_3 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    submoduleSubfield_48 p r m s α (α : ℕ) = 1 := by
  unfold submoduleSubfield_48
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixInProof_53, basisVec]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [basisVec, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem submoduleSubfield_49 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    SubgroupZModFinrankIdentityCondition (submoduleSubfield_48 p r m s α) := by
  rw [iffLinearIndependentUniqueIffVal]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduceModP, Finsupp.mapRange_apply, submoduleSubfieldEqOne_3, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [digitAt] at h1

private theorem aevalIdentityEqSubmoduleSubfield_2 (ι : ℕ ↪ ℕ) (r m : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => aevalIdentity_6 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m) ω) α) =
      isHomogeneousIdentity ι (submoduleSubfield_48 p r m (v : ZMod (p ^ (m + 1))) α) := by
  funext ω
  simp only [isHomogeneousIdentity, submoduleSubfield_48, sumIdentity_732, aevalIdentity_6, Matrix.mulVec, dotProduct]

private theorem gamIdentity_52 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ windowRange p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (gam_2 c U α j - gam_2 c U α (j + 1)) = (c α j - c α (j + 1)) • gam U := by
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, gam_2, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [ArithmeticProofFramework.PrimePowerModules.gam, hμ]

private def finsuppSingle_36 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem finsuppSingleEqR (r : ℕ) (l : Fin (r + 1)) : finsuppSingle_36 r (l : ℕ) = r := by
  unfold finsuppSingle_36
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem submoduleSubfieldMemSubring_6 (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    submoduleSubfield_48 p r m s α ∈ subringInProof_44 p m (finsuppSingle_36 r) (r : ℤ) := by
  unfold submoduleSubfield_48 subringInProof_44
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (finsuppSingleEqR r l)

private theorem finsuppSingleSubmoduleSubfield (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) (i : ℕ) :
    ConstantHAbcStatementCondition (finsuppSingle_36 r) (isHomogeneousMemAlgebraMap (submoduleSubfield_48 p r m s α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => isHomogeneousMemAlgebraMap (submoduleSubfield_48 p r m s α) i ⊓ subringInProof_44 p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (submoduleSubfieldMemSubring_6 r m s α)))

theorem matrixEqOne_7 {R : Type*} [CommRing R] (r : ℕ) : matrixInProof_53 r (0 : R) = 1 := by
  ext i l
  simp only [matrixInProof_53, Matrix.one_apply]
  by_cases h : i = l
  · subst h
    simp
  · rw [if_neg h]
    have hNeInProof : (i : ℕ) ≠ l := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne hNeInProof with hl | hl
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hl), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simp

theorem coneIdentity_36 {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ} (a : FinSignTypeAttributeData r)
    (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) : coneAevalIdentity S n a Z 0 = ZeroFreeHalfPlane.Cone.lNeCard S n a Z := by
  simp only [coneAevalIdentity, aevalIdentity_6, Int.cast_zero, matrixEqOne_7, Matrix.one_mulVec]

theorem coneRevEqGam {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0)
    (U : Set ℝ) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) :
    coneRev_2 S n (gam_2 y U) Z = coneAevalIdentity S n (gam_2 (fun i => y (Fin.rev i)) U) Z 0 := by
  rw [coneIdentity_36]
  rfl

end TruncCarrier

theorem coneEqGam_2 {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) =
      gam_2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [gam_2, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem antitoneConditionGt {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) :
    AntitoneCondition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem antitoneCondition {r n : ℕ} {c d : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition n c) (hd : AntitoneCondition n d) :
    AntitoneCondition n (c + d) :=
  ⟨fun i => (hc.1 i).add (hd.1 i), fun i j hj => by simp [hc.2 i j hj, hd.2 i j hj]⟩

theorem gamIdentity_38 {r : ℕ} (c d : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : gam_2 (c + d) U = gam_2 c U + gam_2 d U := by
  funext i j
  simp [gam_2, add_smul]

theorem gamIdentity_39 {r : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    gam_2 (fun i j => if j < n then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U +
             (gam_2 y U + gam_2 (fun i j => if j < n then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) =
      gam_2 y U + gam_2 (fun _ j => if j < n then ((r : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have hri : (((r - (i : ℕ) : ℕ)) : ℝ≥0) + ((i : ℕ) : ℝ≥0) = (r : ℝ≥0) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simp only [gam_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← hri]
    ring
  · simp

end TsubMulSingleMemSupportedTheory_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

namespace TsubMulSingleMemSupportedTheory_3

theorem encodeBoundGt : IsUniformLocal (fun ω α => encodeBound (p := p) (m := m) ι r α ω) := by
  have h := matrixZModZModGt (p := p) (m := m) (ι := ι) (1 : stableGLModPow p m) (r + 1)
  simpa [encodeBound, ResidueGeometry.column] using h

theorem powBoundEqGam_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    ∃ y : Ω.F, (X.powBoundInProof_16 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).DifferentiableOnIccCondition y ∧
      isHomogeneousInProof hφ y = coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) v := by
  classical
  have hγ : IsWindowRangeWeight p (gam U) := filterGam hU.measurableSet hUI
  refine ⟨boxSum Finset.univ fun α : Fin (r + 1) => boxSum (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (isHomogeneousMemAlgebraMap (submoduleSubfield_48 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)), ?_, ?_⟩
  · exact spanInProof_17 _ _ _ fun α _ => spanInProof_17 _ _ _ fun j _ =>
      (X.powBoundInProof_16 _).topInProof.smulStep (X.powBoundInProof_24 (.inl (submoduleFgSpanSingleton _ _)) (finsuppSingleSubmoduleSubfield r m _ α (j + 1))) _
  · show FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) _ = _
    rw [coneEqSpan_5]
    unfold coneAevalIdentity ZeroFreeHalfPlane.Cone.lNeCard
    congr 1
    funext α
    rw [coneEqSpan_5]
    unfold ZeroFreeHalfPlane.spanRange boxSum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (isHomogeneousMemAlgebraMap (submoduleSubfield_48 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : SubgroupZModFinrankIdentityCondition (submoduleSubfield_48 p r m (v : ZMod (p ^ (m + 1))) α) := submoduleSubfield_49 r m _ α
    have hE := aevalIdentityEqSubmoduleSubfield_2 (p := p) ι r m v α
    rw [FiniteMassSubmoduleSystem.coneIdentity_2, hX (isHomogeneousMemAlgebraMap (submoduleSubfield_48 p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)) (Or.inl hN), S.lamEqWittVector hN,
      S.wittVectorEqAdd hγ hu hj', gamIdentity_52 hUI, ← S.powIdentity_10 hγ _ hj' (lowDependsOn (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

theorem submoduleGtEncodeBound_3 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    L2Filtration.PairingsCancelOnSteps (coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0)
      (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up)
      (coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound (m := m) ι r α ω) v) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have hNormLeT_2 : coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0 =
      FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact IsDenseLamTheory.coneIdentity_17 S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up =
      FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).totalDegreeIffEval := by
    rw [finsuppSingle_17, X.powBoundIdentity]
    rfl
  obtain ⟨y, hy, hyΦ⟩ := powBoundEqGam_2 S ι hφ (c := c) hU hUI hX v
  have hptImpl : coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound (m := m) ι r α ω) v = isHomogeneousInProof hφ y := hyΦ.symm
  rw [hNormLeT_2, hneg, hptImpl]
  exact (ResidueGeometry.coneInProof_4 φ (hφ Unit)).2 hy

end TsubMulSingleMemSupportedTheory_3

theorem coneRevGtEncodeBound (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : AntitoneCondition (m + 1) y) (hfy : UnivFilterCondition_2 p (gam_2 y U)) :
    coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) =
        (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval ⊞₂
          ((coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) ⊞₂
              coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0) ⊞₂
            (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up)) ∧
      (powBoundFinsuppSingle hφ (X := X) r).DifferentiableOnIccCondition
        ((coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) ⊞₂
            coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0) ⊞₂
          (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up)) := by
  classical
  have hZImpl : IsUniformLocal (fun ω α => encodeBound (p := p) (m := m) ι r α ω) := TsubMulSingleMemSupportedTheory_3.encodeBoundGt ι
  have measurableSetInProof_34 : MeasurableSet U := hU.measurableSet
  have hyr : AntitoneCondition (m + 1) (fun i => y (Fin.rev i)) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hu := TsubMulSingleMemSupportedTheory_3.antitoneConditionGt (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1)
  have hd := TsubMulSingleMemSupportedTheory_3.antitoneConditionGt (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have hvImpl := TsubMulSingleMemSupportedTheory_3.antitoneConditionGt (fun _ : Fin (r + 1) => r) (m + 1)
  have hUT : coneInProof_6 r (m + 1) (gam U) =
      gam_2 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U :=
    TsubMulSingleMemSupportedTheory_3.coneEqGam_2 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) U
  have hNormLeT_2 : submoduleInProof_86 r (m + 1) (gam U) = gam_2 (fun _ j => if j < m + 1 then ((r : ℕ) : ℝ≥0) else 0) U :=
    TsubMulSingleMemSupportedTheory_3.coneEqGam_2 (fun _ : Fin (r + 1) => r) (m + 1) U
  have hbalanced : (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) =
      gam_2 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U :=
    TsubMulSingleMemSupportedTheory_3.coneEqGam_2 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hdn : (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval =
      coneAevalIdentity S (m + 1) (gam_2 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => encodeBound (m := m) ι r α ω) 0 := by
    rw [(coneGam_2 S ι hφ hU hUI ok hX).1, hbalanced]
  have hRev := RevPermApplyRevRevTheory.submoduleGtEncodeBound S ι hφ (r := r) hU hUI ok hX
  have mvPolynomialInl_2 := TsubMulSingleMemSupportedTheory_3.submoduleGtEncodeBound_3 S ι hφ (r := r) (c := fun i => y (Fin.rev i)) hU hUI ok hX 0
  have hMemOfMemNhdsWithinIdentity := TsubMulSingleMemSupportedTheory_3.submoduleGtEncodeBound_3 S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) hU hUI ok hX 0
  have explicitBounds_11 := TsubMulSingleMemSupportedTheory_3.submoduleGtEncodeBound_3 S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) hU hUI ok hX 0
  have algebraMapTrace := MeasureTheoryBigOperatorsTheory.gam_7 hyr measurableSetInProof_34 hUI
  have nInProof_4 := MeasureTheoryBigOperatorsTheory.gam_7 hu measurableSetInProof_34 hUI
  have explicitBounds_8 := MeasureTheoryBigOperatorsTheory.gam_7 hd measurableSetInProof_34 hUI
  have tV := MeasureTheoryBigOperatorsTheory.gam_7 hvImpl measurableSetInProof_34 hUI
  have hGamGtRev : MeasurableConditionCondition (m + 1) (gam_2 (fun i => y (Fin.rev i)) U +
      gam_2 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) := by
    rw [← TsubMulSingleMemSupportedTheory_3.gamIdentity_38]
    exact MeasureTheoryBigOperatorsTheory.gam_7 (TsubMulSingleMemSupportedTheory_3.antitoneCondition hyr hu) measurableSetInProof_34 hUI
  have a1 := addIdentity_40 S algebraMapTrace nInProof_4 hZImpl (some 0)
  have a2 := addIdentity_40 S explicitBounds_8 hGamGtRev hZImpl (some 0)
  have a3 := addIdentity_40 S algebraMapTrace tV hZImpl (some 0)
  simp only [coneRev] at a1 a2 a3
  have e1 : coneAevalIdentity S (m + 1) (gam_2 (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => encodeBound (m := m) ι r α ω) 0 ⊞₂
        (coneAevalIdentity S (m + 1) (gam_2 (fun i => y (Fin.rev i)) U) (fun ω α => encodeBound (m := m) ι r α ω) 0 ⊞₂
          coneAevalIdentity S (m + 1) (gam_2 (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U)
            (fun ω α => encodeBound (m := m) ι r α ω) 0) =
      coneAevalIdentity S (m + 1) (gam_2 (fun i => y (Fin.rev i)) U) (fun ω α => encodeBound (m := m) ι r α ω) 0 ⊞₂
        coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0 := by
    rw [← a1, ← a2, TsubMulSingleMemSupportedTheory_3.gamIdentity_39, hNormLeT_2, a3]
  have kY := TsubMulSingleMemSupportedTheory.gamEncodeBound_2 S ι hφ hU hUI ok hX hyr
  have kUImpl := TsubMulSingleMemSupportedTheory.gamEncodeBound_2 S ι hφ hU hUI ok hX hu
  have kV : L2Filtration.PairingsCancelOnSteps (powBoundFinsuppSingle hφ (X := X) r).up (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval
      (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up) :=
    (ResidueGeometry.coneInProof_4 φ (hφ Unit)).2 (X.powBoundInProof_86 _ _).1
  rw [TsubMulSingleMemSupportedTheory_3.coneRevEqGam, hUT, hdn]
  refine ⟨?_, (powBoundFinsuppSingle hφ (X := X) r).topInProof.stepInProof ((powBoundFinsuppSingle hφ (X := X) r).topInProof.stepInProof kY kUImpl) kV⟩
  calc _ = coneAevalIdentity S (m + 1) (gam_2 (fun i => y (Fin.rev i)) U) (fun ω α => encodeBound (m := m) ι r α ω) 0 ⊞₂
          coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0 ⊞₂
          FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up := (hRev.xIdentity_4 mvPolynomialInl_2).symm
    _ = _ := by rw [← e1]
    _ = _ := hRev.symm.elimShiftEq explicitBounds_11.symm (hRev.stepInProof mvPolynomialInl_2 hMemOfMemNhdsWithinIdentity).symm

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevMeasurableSetTheory.SumPiEquivProdPiMinLeMinRightTheory
