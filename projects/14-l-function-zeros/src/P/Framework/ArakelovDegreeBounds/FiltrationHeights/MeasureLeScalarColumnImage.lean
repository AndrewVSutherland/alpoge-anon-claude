module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.StepBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem mulEqOne_56 {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : intMatrixCast R s * intMatrixCast R t = 1 := by
  exact Matrix.map_mul.symm.trans
    ((congrArg (Matrix.map · (Int.castRingHom R)) h).trans (Matrix.map_one _ (map_zero _) (map_one _)))

theorem applyIteCastEq {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : intMatrixCast R (reindexMatrix ℤ e) = reindexMatrix R e := by
  ext k i; by_cases h : e i = k <;> simp [intMatrixCast, reindexMatrix, h]

theorem matrixEqOne_36 {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : reindexMatrix ℤ e.symm * reindexMatrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [reindexMatrix, Ne.symm hk]) (by simp)]
  by_cases hij : i = j <;> simp [reindexMatrix, Matrix.one_apply, hij, eq_comm]

theorem SubmoduleSystem.Sub.submoduleSystemEqUniv {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (SubmoduleSystem.Sub.pi U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  classical
  show (SubmoduleSystem.Sub.pi U).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) = _
  refine le_antisymm (SubmoduleSystem.Sub.comapSubmoduleIff.2 fun v hvImpl => ?_) (Finset.sup_le fun j _ w hw => ?_)
  · show arithmeticAction M.W _ v ∈ (Finset.univ.sup U).1
    rw [show arithmeticAction M.W (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) v = ∑ j, fun _ => v ((), j) by
      funext ⟨⟩; simp [arithmeticActionEqSum, Fintype.sum_prod_type, Finset.sum_apply], SubmoduleSystem.Sub.supIdentity_2]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => (U j).1) (Finset.mem_univ j) (SubmoduleSystem.Sub.submoduleSystemIff.1 hvImpl j)
  · refine SubmoduleSystem.Sub.specIffTop.2 ⟨fun p => if p.2 = j then w p.1 else 0, SubmoduleSystem.Sub.submoduleSystemIff.2 fun k => ?_, ?_⟩
    · obtain rfl | hk := eq_or_ne k j; exacts [by simpa using hw, by simp only [hk, ite_false]; exact zero_mem _]
    · funext ⟨⟩; simp [arithmeticActionEqSum, Fintype.sum_prod_type]

namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem botIdentity_19 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    restrictedKernel t S = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  simpa [← arithmeticActionIdentity, mulEqOne_56 ℚ h, arithmeticActionEqEval] using
    congrArg (arithmeticAction A.M.W (intMatrixCast ℚ s)) ((Submodule.mem_bot ℚ).1 hx.2)

theorem subEqZero_5 (n : A.X ℓ) : A.grpOverPrimes ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [ArithmeticGaussianGeometry.grpOverPrimes, subEqBot]; exact (A.pl ℓ).T.subEqZero_2 n.pt.2

theorem subEqZero_4 {n : A.X ℓ} (hn : (A.pl ℓ).integralIdentity n = 0) : A.grpOverPrimes ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [grpOverPrimes, subIdentity_2, (A.pl ℓ).T.cardIdentity_6 n.pt.2, show (A.pl ℓ).T.toLatticeSystem.logIndex n.pt.1 = 0 from hn, mul_zero]

theorem addIdentity_266 (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.grpOverPrimes ℓ (directSumSubspace S S') n = A.grpOverPrimes ℓ S n + A.grpOverPrimes ℓ S' n := by
  rw [grpOverPrimes, grpOverPrimes, grpOverPrimes, directSumSubspace, A.realize_directSum]; exact ClosedSubmoduleSystem.directSumSubmodulesEqAdd_3 (A.isPure_and_localRank_eq_rank ℓ S).1 (A.isPure_and_localRank_eq_rank ℓ S').1 n.pt.2

theorem evalDistinctIdentity_6 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.grpOverPrimes ℓ (rationalImage t S) n = A.grpOverPrimes ℓ S n := by
  rw [grpOverPrimes, grpOverPrimes, grpOverIdentity_3 ℓ h]; exact ClosedSubmoduleSystem.limUnderEqInfCommEq h (A.isPure_and_localRank_eq_rank ℓ S).1 n.pt.2

theorem evalDistinctEq (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.grpOverPrimes ℓ (reindexSubspace e S) n = A.grpOverPrimes ℓ S n := by
  classical
  rw [reindexSubspace, ← applyIteCastEq]; exact evalDistinctIdentity_6 ℓ (matrixEqOne_36 e) S n

theorem sumIdentity_69 (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.grpOverPrimes ℓ (BinaryForms.piSubspace U) n = ∑ j, A.grpOverPrimes ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ U : ι → A.M.Sub Unit, A.grpOverPrimes ℓ (BinaryForms.piSubspace U) n = ∑ j, A.grpOverPrimes ℓ (U j) n) ?_ ?_ ?_ ι
  · intro α β _ e ih U
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [show BinaryForms.piSubspace U = reindexSubspace e (BinaryForms.piSubspace (U ∘ e)) by rw [AnalyticOnNhdBallMapsToKroneckerData.sIdentityEq_2]; congr 1; funext b; simp, evalDistinctEq, ih]
    exact e.sum_comp (fun b => A.grpOverPrimes ℓ (U b) n)
  · intro U; rw [show U = fun _ => ⊥ from funext (·.elim), AnalyticOnNhdBallMapsToKroneckerData.subEqBot_6, subEqZero_5]; simp
  · intro α _ ih U
    rw [show BinaryForms.piSubspace U = reindexSubspace (Equiv.optionEquivSumPUnit α).symm (BinaryForms.piSubspace (Sum.elim (U ∘ some) fun _ => U none))
      by rw [AnalyticOnNhdBallMapsToKroneckerData.sIdentityEq_2]; congr 1; funext o; cases o <;> rfl, evalDistinctEq, AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_5, addIdentity_266, ih,
      AnalyticOnNhdBallMapsToKroneckerData.uIdentity, Fintype.sum_option, add_comm]
    rfl

theorem stepIdentity_5 {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).integralIdentity n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.grpOverPrimes ℓ (y.step a) n := by
  rw [(A.pl ℓ).grpOverIdentity_2 y hy n hn]; simp only [ArithmeticGaussianGeometry.grpOverPrimes, A.realize_eq_pl]

theorem matrixEqRel [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') =
      (A.pl ℓ).T.rel (A.realize ℓ (S ⊔ S')) (A.realize ℓ S ⊔ A.realize ℓ S') := by
  simp [localImageDefectENNReal, intMatrixCast, Matrix.fromCols_map, Matrix.map_one, SubmoduleSystem.Sub.directSumSubmodulesIdentity, A.realize_directSum]

theorem addBound_86 (d : ArakelovDegree A) {S S' : A.M.Sub ι} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (n : A.X ℓ) :
    A.grpOverPrimes ℓ S n + A.grpOverPrimes ℓ S' n - A.localJoinDefect ℓ S S' ≤ A.grpOverPrimes ℓ (S ⊔ S') n + A.grpOverPrimes ℓ (S ⊓ S') n := by
  classical
  simpa only [ArithmeticGaussianGeometry.grpOverPrimes, localJoinDefect, comapMatrixEq] using (A.pl ℓ).T.relLeS (A.isPure_and_localRank_eq_rank ℓ S).1 (A.isPure_and_localRank_eq_rank ℓ S').1
    (A.isPure_and_localRank_eq_rank ℓ (S ⊔ S')).1 (sup_le ((A.realize ℓ).monotone le_sup_left) ((A.realize ℓ).monotone le_sup_right))
    (by rw [← matrixEqRel]; exact matrixDistinct ℓ (d.summable _ _ (submoduleSystemDirectSumSubmodules hS hS'))) n.pt.2

theorem resLeRel (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.realize P (s.sup S)) (s.sup fun j => A.realize P (S j)) := by
  have c : ∀ (K : Type) [CommRing K], intMatrixCast K (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) =
      fun _ _ => 1 := fun K _ => by ext; simp [intMatrixCast]
  have key := (A.map_red_le_and_rel_le P (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SubmoduleSystem.Sub.pi fun j : s => S j)).2
  rw [c, c, redEqSubmoduleSystem, grpOverEqSubmoduleSystem, show (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 from rfl,
    SubmoduleSystem.Sub.submoduleSystemEqUniv, SubmoduleSystem.Sub.submoduleSystemEqUniv, SubmoduleSystem.Sub.submoduleSystemEqUniv, Finset.univ_eq_attach, Finset.sup_attach] at key
  convert key using 2 <;> exact le_antisymm
    (Finset.sup_le fun j hj => Finset.le_sup_of_le (Finset.mem_attach s ⟨j, hj⟩) le_rfl)
    (Finset.sup_le fun j _ => Finset.le_sup_of_le j.2 le_rfl)

theorem resInProof_11 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : StepLogCondition y δ R) : StepLogCondition (A.reduceFiltration P y) δ R :=
  ⟨fun a => by simp only [resEqRed, hy.1 a], by rw [resEqRed, hy.2.1, redEqTop],
    fun a ha => by rw [resEqRed, hy.2.2 a ha, redEqBot]⟩

end ArithmeticGaussianGeometry

namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F} {δ R : ℝ}
include d

theorem relBound_59 (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (P : Nat.Primes) (i : ℤ) :
    RealValuedLattice.rel ((A.reduceFiltration P (y ⊞₂ z)).step (i * δ)) ((A.reduceFiltration P y ⊞₂ A.reduceFiltration P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.realize P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.realize P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have hfin := d.relDistinct_13 hδ xEqZero subringInProof_8 hy hz P i
  simp only [StepLogCondition.stepEqIcc hδ (resInProof_11 P hy) (resInProof_11 P hz) i, resEqRed]
  refine (RealValuedLattice.relBound _ (Finset.sup_mono_fun
    (f := fun j : ℤ => A.red P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))
    fun j _ => (A.red P).monotone.map_inf_le _ _)).trans ?_
  rw [StepLogCondition.stepEqIcc hδ hy hz i] at hfin ⊢; rw [← FiniteMassSubmoduleSystem.relIdentity_4]
  exact ENNReal.toReal_mono hfin (resLeRel P _ _)

theorem measureLeScalarColumnImage (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂ L2Filtration.jointRankMeasure (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ≤ 2 * A.scalarColumnImage P y z := by
  have hX := resInProof_11 P (StepLogCondition.box hδ (StepLogCondition.leOrGtNegDiv hδ hy) (StepLogCondition.leOrGtNegDiv hδ hz))
  have hY := StepLogCondition.box hδ (resInProof_11 P (StepLogCondition.leOrGtNegDiv hδ hy)) (resInProof_11 P (StepLogCondition.leOrGtNegDiv hδ hz))
  have hI := integralEqIoc (r := 2 * ⌊R / δ⌋₊)
    (f := fun a => RealValuedLattice.rel ((A.reduceFiltration P (y ⊞₂ z)).step a) ((A.reduceFiltration P y ⊞₂ A.reduceFiltration P z).step a)) hδ
    (fun a => by simp only [← hX.1 a, ← hY.1 a])
    (fun a ha => by
      have h : a ≤ -(⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ) := by push_cast at ha; linarith
      simp [top_unique (hX.2.1.symm.trans_le (L2Filtration.anti _ h)), top_unique (hY.2.1.symm.trans_le (L2Filtration.anti _ h)),
        RealValuedLattice.rel])
    (fun a ha => by simp [hX.2.2 a (by push_cast at ha; linarith), RealValuedLattice.rel])
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hI
  rw [L2Filtration.measureEqRel (by simp only [resIdentity_2, L2Filtration.addIdentity]), hI, scalarColumnImageEqIoc P hδ hy hz]
  gcongr with i; exact relBound_59 d hδ xEqZero subringInProof_8 hy hz P i

end ArakelovDegree
end ArithmeticProofFramework
