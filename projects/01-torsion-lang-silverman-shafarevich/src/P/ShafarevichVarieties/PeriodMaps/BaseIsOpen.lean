import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.ProjectiveImmersions.FinsuppAntidiagHasDerivAt
import P.ShafarevichVarieties.ProjectiveImmersions.TendstoGtAtTop

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.Hodge
namespace SubalgebraAddBoundMatrixIdentityData

theorem analyticOnNhdGtDet {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype ι] [DecidableEq ι] {M : B → Matrix ι ι ℂ}
    {x : B} (h : ∀ i j, AnalyticAt ℂ (fun q => M q i j) x) : AnalyticAt ℂ (fun q => (M q).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem analyticAtGtEval_7 {N k d : ℕ} {U : Set (E k)} (o : IsOpen U) {f : E k → addSubmonoidInProof N} (h : AnalyticOnNhdCoeffCondition U f)
    (hd : ∀ y ∈ U, (f y).IsHomogeneous d) (q : E N × E k) (m : q.2 ∈ U) (i : Fin N) :
    AnalyticAt ℂ (fun q : E N × E k => eval q.1 (pderiv i (f q.2))) q := by
  refine logLeSubmodule.analyticAtGtPolynomial (d := d - 1) (f := fun y => pderiv i (f y)) o (fun α y hy => ?_) (fun y hy => (hd y hy).pderiv) q m
  simp only [coeff_pderiv]
  exact (h _ y hy).mul analyticAt_const

end SubalgebraAddBoundMatrixIdentityData

open SubalgebraAddBoundMatrixIdentityData in
theorem baseIsOpen : ProjectiveVarietiesAnalyticAt := by
  intro σ J J' p U G G' P hc y hy x β
  have o := hc.base.isOpen
  have submoduleGt_4 : ∀ y ∈ U, ((P y).h β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).1
  have euImpl : ∀ y ∈ U, ((P y).u β).IsHomogeneous σ.e := fun y hy => ((hc.patch y hy).hom β).2.1
  have hValueEqZero_31 : ∀ i j, ∀ y ∈ U, ((P y).ψ β i j).IsHomogeneous σ.e := fun i j y hy => (((hc.patch y hy).hom β).2.2 i).2 j
  have decreasingByInProof := logLeSubmodule.analyticAtGtPolynomial o (hc.holo β).1 submoduleGt_4 (x, y) hy
  have auImpl := logLeSubmodule.analyticAtGtPolynomial o (hc.holo β).2.1 euImpl (x, y) hy
  have hMulEqMapMul_2 := fun i j => logLeSubmodule.analyticAtGtPolynomial o ((hc.holo β).2.2 i j) (hValueEqZero_31 i j) (x, y) hy
  have detIsHomogeneous := analyticAtGtEval_7 o (hc.holo β).1 submoduleGt_4 (x, y) hy
  have subRightInProof := fun i j => analyticAtGtEval_7 o ((hc.holo β).2.2 i j) (hValueEqZero_31 i j) (x, y) hy
  refine ⟨decreasingByInProof, fun a ha => ⟨submoduleZMod_5.evalEqCoeff (submoduleGt_4 y hy) a x, ?_⟩, fun h0 => ⟨fun i => ?_, fun w => ?_⟩⟩
  · funext i j
    show eval (a • x) ((P y).ψ β i j) / eval (a • x) ((P y).h β) = eval x ((P y).ψ β i j) / eval x ((P y).h β)
    rw [submoduleZMod_5.evalEqCoeff (submoduleGt_4 y hy), submoduleZMod_5.evalEqCoeff (hValueEqZero_31 i j y hy), mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  · exact AnalyticAt.pi fun j => (hMulEqMapMul_2 i j).div decreasingByInProof h0
  · have B : ∀ {g : E σ.N' × E p → ℂ}, AnalyticAt ℂ g (x, y) →
        AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => g q.1) ((x, y), w) := fun h =>
      AnalyticAt.comp (f := Prod.fst) (x := ((x, y), w)) h analyticAt_fst
    have W : ∀ a m, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') => q.2 a m) ((x, y), w) :=
      fun a m => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.N' => ℂ) m).analyticAt _).comp
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin σ.r × Fin σ.n => E σ.N') a).analyticAt _).comp analyticAt_snd)
    unfold GenData.natDegreeIdentity
    simp only [eval₂_id, map_sub, map_mul]
    refine (B (auImpl.div decreasingByInProof h0)).mul (analyticOnNhdGtDet fun a b => ?_)
    simp only [Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun m _ => AnalyticAt.mul ?_ (W a m)
    exact B (((decreasingByInProof.mul (subRightInProof _ _ m)).sub ((hMulEqMapMul_2 _ _).mul (detIsHomogeneous m))).div (decreasingByInProof.pow 2) (pow_ne_zero 2 h0))

end ProjectiveVarieties.Hodge
