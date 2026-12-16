module
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.Matrix
public import P.WittLinearExtension.TeichmullerFibres.GamEqSubmoduleSubfield
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleSubfieldIdentity
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt
public import P.WittLinearExtension.TeichmullerFibres.IsHomogeneousIdentity
public import P.WittLinearExtension.TeichmullerFibres.ConeIdentity
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleGtSubmoduleSubfield
public import P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

def encodeBound (r : ℕ) : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1)) := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)

def finsuppSingle_17 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) 1

def finsuppSingle_19 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ)

def powBoundFinsuppSingle (r : ℕ) : MatrixZModCondition W.M := (X.powBoundInProof_16 (-finsuppSingle_19 r)).map hφ

namespace SingleSubHstartTheory

theorem hcAnd_4 {L : Type} [CompleteRankLattice L] {x x' : ℕ → L2Filtration L} {y : L2Filtration L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, CondSuccCondition (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : AtTopCondition_2 p x' y) :
    AtTopCondition_2 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', (hc.and hc').mono fun D hD => ?_⟩
  rw [add_div]
  exact hD.1.trans hD.2

theorem gamEncodeBound_4 {ξ : SubmoduleZModCarrier W (m + 1)} (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (l : Fin (r + 1)) :
    MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) ξ (encodeBound ι r) l ((X.nlImpl l).map hφ) := by
  obtain ⟨N, hN, hupImpl, hdn⟩ := hξ.1.2 ι Fin.valEmbedding l (Pi.single l 1) (by simp)
  have hsum : (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
      (basisVec (Fin.valEmbedding k) : VectorModPow p m)) = basisVec (l : ℕ) := by
    simp [Pi.single_apply, ite_smul]
  have hZImpl : Function.update (fun k : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (Fin.valEmbedding k) : VectorModPow p m)) l
      (isHomogeneousIdentity ι (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
        (basisVec (Fin.valEmbedding k) : VectorModPow p m))) = encodeBound ι r := by
    rw [hsum]
    funext k
    by_cases hk : k = l
    · subst hk
      simp [encodeBound]
    · simp [Function.update_of_ne hk, encodeBound]
  rw [hZImpl] at hN
  have hNe : N = (X.nlImpl l).map hφ := by
    apply MatrixZModCondition.ext
    · rw [hupImpl, hsum]
      show _ = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.nlImpl (l : ℕ)).up
      rw [X.aevalIdentityIdentity_2]
      exact (hX _ (Or.inl (Submodule.fg_span_singleton _))).symm
    · rw [hdn]
      show _ = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.nlImpl (l : ℕ)).totalDegreeIffEval
      rw [X.submoduleIdentityPowBoundEq]
      exact (hX _ (Or.inr (filterUpwardsEventuallyNeAtTop _ _))).symm
  exact hNe ▸ hN

theorem subgroupSubGt_5 {ξ : SubmoduleZModCarrier W (m + 1)} (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (s : (PrimeFieldClosure p)ˣ)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) (j : ℕ) (hj : j ≤ r + 1) :
    AtTopCondition_2 p (fun D => subgroupSub (IsDenseLamTheory.torInProof_4 (fun l => (X.nlImpl l).map hφ) p D (adjoinRoot D s) j) •
        ξ (encodeBound ι r) (matrixInProof_53 r (1 : WittVectorSubfieldCarrier p)) a)
      (ξ (encodeBound ι r) (IsDenseLamTheory.matrixInProof_473 r (WittVector.teichmuller p (s : PrimeFieldClosure p)) j) a) := by
  have ht : IsUnit (WittVector.teichmuller p (s : PrimeFieldClosure p)) := s.isUnit.map (WittVector.teichmuller p)
  induction j with
  | zero =>
    have h0 : IsDenseLamTheory.matrixInProof_473 r (WittVector.teichmuller p (s : PrimeFieldClosure p)) 0 = matrixInProof_53 r (1 : WittVectorSubfieldCarrier p) := by
      ext i l
      simp [IsDenseLamTheory.matrixInProof_473]
    refine ⟨0, Filter.Eventually.of_forall fun D => ?_⟩
    simp only [IsDenseLamTheory.torInProof_4, map_one, one_smul, h0, zero_div]
    exact CondSuccCondition.reflImpl _ le_rfl
  | succ j ih =>
    have hJNeR : j < r + 1 := by omega
    obtain ⟨c, hc⟩ := ih (by omega)
    have hlev := (gamEncodeBound_4 S ι hφ hξ hX ⟨j, hJNeR⟩).2
      (IsDenseLamTheory.matrixInProof_473 r (WittVector.teichmuller p (s : PrimeFieldClosure p)) j) a (s ^ j)
      (IsDenseLamTheory.matrixIdentityMatrix ht j)
    have hscImpl : matrixInProof_90 (⟨j, hJNeR⟩ : Fin (r + 1)) (s ^ j)
        (IsDenseLamTheory.matrixInProof_473 r (WittVector.teichmuller p (s : PrimeFieldClosure p)) j) =
        IsDenseLamTheory.matrixInProof_473 r (WittVector.teichmuller p (s : PrimeFieldClosure p)) (j + 1) := by
      ext i l
      simp only [matrixInProof_90, IsDenseLamTheory.matrixInProof_473, Matrix.of_apply]
      by_cases hl : (l : ℕ) = j
      · have hl' : l = ⟨j, hJNeR⟩ := Fin.ext hl
        subst hl'
        simp [Units.val_pow_eq_pow_val, map_pow]
      · have hl' : l ≠ ⟨j, hJNeR⟩ := fun h => hl (by simp [h])
        have hlt : ((l : ℕ) < j + 1) ↔ ((l : ℕ) < j) := by omega
        simp only [hl', if_false, hlt]
    rw [hscImpl] at hlev
    refine hcAnd_4 ⟨c, hc.mono fun D hD => ?_⟩ hlev
    have hdescInProof : IsDenseLamTheory.torInProof_4 (fun l => (X.nlImpl l).map hφ) p D (adjoinRoot D s) (j + 1) =
        ((X.nlImpl j).map hφ).tor p D (adjoinRoot D (s ^ j)) *
          IsDenseLamTheory.torInProof_4 (fun l => (X.nlImpl l).map hφ) p D (adjoinRoot D s) j := by
      simp [IsDenseLamTheory.torInProof_4, adjoinRoot, map_pow]
    rw [hdescInProof, map_mul, mul_smul]
    exact CondSuccCondition.smul _ hD

end SingleSubHstartTheory

open SingleSubHstartTheory in
theorem subgroupSubGt_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) {ξ : SubmoduleZModCarrier W (m + 1)}
    (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) (s : (PrimeFieldClosure p)ˣ) :
    AtTopCondition_2 p (fun D => subgroupSub ((powBoundFinsuppSingle hφ (X := X) r).tor p D (adjoinRoot D s))⁻¹ •
        coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound ι r α ω) 1)
      (ξ (encodeBound ι r) (matrixInProof_53 r (WittVector.teichmuller p (s : PrimeFieldClosure p))) (evalEqZero_2 (m + 1) c)) := by
  have ht : IsUnit (WittVector.teichmuller p (s : PrimeFieldClosure p)) := s.isUnit.map (WittVector.teichmuller p)
  obtain ⟨y, hy, hyΦ⟩ := IsDenseLamTheory.isHomogeneousIdentity_3 S ι hφ hU hUI ok hX hc
  have hIsHomogeneousEqGam : isHomogeneousInProof hφ y = coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound ι r α ω) 1 := hyΦ
  have hstart : coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound ι r α ω) 1 =
      ξ (encodeBound ι r) (matrixInProof_53 r (1 : WittVectorSubfieldCarrier p)) (evalEqZero_2 (m + 1) c) :=
    IsDenseLamTheory.gamEqSubmoduleSubfield S ι hU hUI hξ hc
  have hfin : ξ (encodeBound ι r) (IsDenseLamTheory.matrixInProof_473 r (WittVector.teichmuller p (s : PrimeFieldClosure p)) (r + 1))
      (evalEqZero_2 (m + 1) c) = ξ (encodeBound ι r) (matrixInProof_53 r (WittVector.teichmuller p (s : PrimeFieldClosure p))) (evalEqZero_2 (m + 1) c) :=
    IsDenseLamTheory.submoduleSubfieldIdentity_9 S ι hξ ht (evalEqZero_2 (m + 1) c)
  have hchain := subgroupSubGt_5 S ι hφ hξ hX s (evalEqZero_2 (m + 1) c) (r + 1) le_rfl
  rw [hfin] at hchain
  obtain ⟨c₀, hc₀⟩ := IsDenseLamTheory.subgroupSubGt_3 X r hy (fun D => adjoinRoot D s)
  refine hcAnd_4 ⟨c₀, hc₀.mono fun D hD => ?_⟩ hchain
  have h1 := (isHomogeneousIff hφ).2 (hD ())
  rw [isHomogeneousEqSubgroupSub, isHomogeneousEqSubgroupSub, hIsHomogeneousEqGam, map_inv, MatrixZModCondition.unitsEqTor _ hφ, IsDenseLamTheory.unitsEqTor_2 hφ, hstart] at h1
  rw [hstart]
  exact h1

theorem coneGam_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) :
    (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval =
        coneAevalIdentity S (m + 1) (fun i => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0 ∧
      (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval = coneRev_2 S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) := by
  have hdn : (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (finsuppSingle_19 r)).up := by
    show FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-finsuppSingle_19 r)).totalDegreeIffEval = _
    rw [X.powBoundIdentity]
    rfl
  have hb : coneAevalIdentity S (m + 1) (fun i => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))
      (fun ω α => encodeBound ι r α ω) 0 = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (finsuppSingle_19 r)).up :=
    IsDenseLamTheory.coneIdentity_17 S ι hφ hU hUI ok hX (fun i => (i : ℕ))
  have hinf : coneRev_2 S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) =
      coneAevalIdentity S (m + 1) (fun i => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0 := by
    unfold coneRev_2 coneAevalIdentity aevalIdentity_6
    have hUT : (coneInProof_6 r (m + 1) (gam U) ∘ Fin.rev) = fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U) := by
      funext i
      have hi : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
      simp only [Function.comp, coneInProof_6, Fin.val_rev, hi]
    rw [hUT]
    congr 1
    funext ω
    simp [matrixEqOne_7]
  exact ⟨hdn.trans hb.symm, hdn.trans (hb.symm.trans hinf.symm)⟩

theorem submoduleGam (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) :
    (powBoundFinsuppSingle hφ (X := X) r).up ⊞₂ coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0 =
      coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0 := by
  have hV : coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0 =
      FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ))).up :=
    IsDenseLamTheory.coneIdentity_17 S ι hφ hU hUI ok hX (fun _ => r)
  have hUt : coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0 =
      FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ))).up :=
    IsDenseLamTheory.coneIdentity_17 S ι hφ hU hUI ok hX (fun l => r - (l : ℕ))
  have hk : -finsuppSingle_19 r + ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ) =
      ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ) := by
    rw [finsuppSingle_19, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finsupp.single_sub, Nat.cast_sub (Nat.lt_succ_iff.mp l.2)]
  rw [hV, hUt, ← hk, powBoundIdentity_3 X, FiniteMassSubmoduleSystem.coneIdentity]
  rfl

theorem submoduleGtEncodeBound_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) :
    L2Filtration.PairingsCancelOnSteps (coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0)
        (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up)
        (coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound ι r α ω) 1) ∧
      L2Filtration.PairingsCancelOnSteps (coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0)
        (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up) (powBoundFinsuppSingle hφ (X := X) r).up :=
  IsDenseLamTheory.submoduleGtSubmoduleSubfield S ι hφ hU hUI ok hX hc

end ArtinLSeries.ProjectiveLineCones
