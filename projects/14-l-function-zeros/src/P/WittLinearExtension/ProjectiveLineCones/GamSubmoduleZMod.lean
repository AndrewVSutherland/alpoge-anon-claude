module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import P.WittLinearExtension.ProjectiveLineCones.ConeRevCone3
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam
public import P.WittLinearExtension.ProjectiveLineCones.ShiftIdentity
public import P.WittLinearExtension.ProjectiveLineCones.LamLow
public import P.WittLinearExtension.ProjectiveLineCones.LamEqMatrixZMod
public import P.WittLinearExtension.ProjectiveLineCones.LamConeRev
public import P.WittLinearExtension.ProjectiveLineCones.LamIsOpen

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}

def submoduleZMod_53 (ι : ℕ ↪ ℕ) (r : ℕ) : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p 0) ω

def gamSubmoduleZMod (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (s : OnePoint (PrimeFieldClosure p)) : W.M.F :=
  coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) s)) ⊞₂
    ((r : ℝ≥0) / 2) • S.spanRange_6 (gam U) lam ι 0 (r + 1)

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier}

omit [W.IsDense] in
theorem subfieldZMod_2 : onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [onePointEmbedding]

omit [W.IsDense] in
theorem subfieldZMod_3 : onePointEmbedding (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [onePointEmbedding]

omit [W.IsDense] in
theorem subfieldOnePoint_3 : onePointEmbedding (K := PrimeFieldClosure p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl

omit [W.IsDense] in
theorem lamInProof_77 (s : OnePoint (ZMod p)) :
    gamSubmoduleZMod S U lam ι r ℓ (onePointEmbedding (K := PrimeFieldClosure p) p s) = IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ s) := by
  unfold gamSubmoduleZMod
  rw [Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective s]
  rfl

theorem lamInProof_42 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) : OnePointTopPlaceData p (gamSubmoduleZMod S U lam ι r ℓ) := by
  classical
  have hb := IsOpenIsDenseTheory.coneGam (r := r) hW hUo hUI
  refine ⟨fun s s' h => ?_, fun s => ?_⟩
  · rw [lamInProof_77, lamInProof_77]
    exact IsOpenIsDenseTheory.lamInProof_31 S hW hUo hUI hok (by rw [hℓ, hℓ]; exact h)
  · have hN : ({((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty} :
          Finset (OnePoint (PrimeFieldClosure p))) =
        ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
          Finset (OnePoint (ZMod p))).map (onePointEmbedding (K := PrimeFieldClosure p) p) := by
      simp [Finset.map_insert, subfieldZMod_2, subfieldZMod_3, subfieldOnePoint_3]
    rw [hN, lamInProof_77]
    rw [rangeConditionOnePointEq (p := p) (z := gamSubmoduleZMod S U lam ι r ℓ)
      (z' := fun w => IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w)))
      (h := fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
        rw [lamInProof_77, Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective v])]
    have ihInProof_2 := (S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)).1.symm
    have e := sumIdentity_6 (p := p)
      (N := ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).map (onePointEmbedding (K := PrimeFieldClosure p) p))
      (z := fun w => coneRev S 1 (coneInProof_6 r 1 (gam U)) (IsOpenIsDenseTheory.dNotMemAdjoin ι r) (ℓ (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w)))
      (s := onePointEmbedding (K := PrimeFieldClosure p) p s) ihInProof_2 (fun w _ => IsOpenIsDenseTheory.spanRangeGam S hW hUo hUI hok _)
      (fun _ => (r : ℝ≥0) / 2)
    refine e.trans ?_
    have h01Impl : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
    have h0 : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h1 : ((1 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h2 := insertEqCard S hW le_rfl (IsOpenIsDenseTheory.subgroupZModFinrankIdentity (ι := ι)) hUo hUI hok hb IsOpenIsDenseTheory.coneGam_4
      IsOpenIsDenseTheory.toNNRealGt_3 IsOpenIsDenseTheory.coneEqZero_5 h01Impl h0 h1 ℓ hℓ s
    have htlImpl : coneRevCone_2 S U (coneInProof_6 r 1 (gam U)) (IsOpenIsDenseTheory.dNotMemAdjoin ι r) ((0 : ZMod p) : OnePoint (ZMod p))
        ((1 : ZMod p) : OnePoint (ZMod p)) ℓ = fun v => coneRev S 1 (coneInProof_6 r 1 (gam U)) (IsOpenIsDenseTheory.dNotMemAdjoin ι r) (ℓ v) := by
      funext v; unfold coneRevCone_2; split_ifs <;> rfl
    rw [htlImpl] at h2
    have hc : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp
    show fibZMod p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
      (fun v => coneRev S 1 (coneInProof_6 r 1 (gam U)) (IsOpenIsDenseTheory.dNotMemAdjoin ι r) (ℓ v)) s ⊞₂ _ = _
    rw [h2, Finset.card_singleton, Nat.cast_one, one_smul]
    simp only [Finset.sum_const, Finset.card_map, hc, nsmul_eq_mul, Nat.cast_ofNat]
    exact IsOpenIsDenseTheory.shiftIdentity_2 S hW hUo hUI hok _

theorem lamInProof_68 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) (s : OnePoint (ZMod p)) :
    radius (gamSubmoduleZMod S U lam ι r ℓ (onePointEmbedding (K := PrimeFieldClosure p) p s)) ^ 2 = (∑ i, matrixZMod r i ^ 2) * weightInner p (gam U) (gam U) := by
  rw [lamInProof_77]
  exact IsOpenIsDenseTheory.lamEqMatrixZMod S hW hUo hUI hok _

theorem lamInProof_66 (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {y : W.M.F}
    (hk : ∀ u v : OnePoint (ZMod p), u ≠ v →
      L2Filtration.PairingsCancelOnSteps (IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ u)) (IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ v)) y) :
    OnePointInftyCondition (gamSubmoduleZMod S U lam ι r ℓ) y := by
  unfold OnePointInftyCondition
  rw [← subfieldZMod_2, ← subfieldZMod_3, ← subfieldOnePoint_3, lamInProof_77, lamInProof_77, lamInProof_77]
  exact ⟨hk _ _ (by simp), hk _ _ (by simp), hk _ _ (by simp)⟩

theorem lamSubmoduleZMod_2 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0)
    (v : SpecAlgebraicClosureCarrier) : OnePointInftyCondition (gamSubmoduleZMod S U lam ι r ℓ) (coneRev S 1 a (submoduleZMod_53 ι r) v) :=
  lamInProof_66 S hℓ fun u w h =>
    IsOpenIsDenseTheory.lamConeRev S hW hUo hUI hok (by rw [hℓ, hℓ]; exact h) ha haU v

theorem lamInProof_43 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {y : W.M.F} (hy : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subalgebraMvPolynomial W y) :
    OnePointInftyCondition (gamSubmoduleZMod S U lam ι r ℓ) y :=
  lamInProof_66 S hℓ fun u w h =>
    IsOpenIsDenseTheory.lamInProof_4 S hW hUo hUI hok (by rw [hℓ, hℓ]; exact h) hy

end ArtinLSeries.ProjectiveLineCones
