import P.PadicFrobeniusMethod.WeightSupportedMatrices.PowerSeriesMvPowerSeries
import P.PadicFrobeniusMethod.WeightSupportedMatrices.TruncTotalCoeffTruncTotal
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.M
open MvPowerSeries PureShimura.PadicFrobenius PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.L Matrix Ideal.Quotient Topology
open Filter hiding mk

variable {D : Dt} {addSubgroupLam : D.BaseBaseIsAlgebraicYData} {s : submoduleInProof_7} {K : IntermediateField ℚ ℂ} {N k : ℕ} {g : matrixInProof_3.DomIsDomainIsUnitSubringData addSubgroupLam s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ ψ' : g.R →+* SubmoduleSystemMatrixCondition σ} {Y Y' G : FlipCondition s.s.N (SubmoduleSystemMatrixCondition σ)}
theorem valuationLtOne {B : Type} [CommRing B] (j : ℂ →+* B) : TwoFamGenSymData s.H s.μ B :=
  TwoFamGenSymData.map (A := ℚ) ⟨s.hH.1.isKillingDistinct.isUnit, by norm_num, fun i => by
    have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ (j.comp (algebraMap ℚ ℂ))
theorem lowIdentity_20 (j : Fin s.s.m) : s.H.wt (s.s.low j).1 ⬝ᵥ s.μ = -1 := by
  have := s.hH.2.2 (s.s.low j).1; rw [(s.s.low j).2] at this; simpa [add_eq_zero_iff_eq_neg] using this
section
variable {B : Type} [CommRing B] {I I' : Ideal B} {n : ℕ} {P Q : FlipCondition n B}
theorem mulMemMatrix_2 (a : P ∈ I.matrix _) (b : Q ∈ I'.matrix _) : P * Q ∈ (I * I').matrix _ := fun i j =>
  show ∑ l, P i l * Q l j ∈ I * I' from sum_mem fun l _ => Ideal.mul_mem_mul (a i l) (b l j)
theorem matrixMembership_25 {v : MatrixMvPolynomialCondition s.s.N B} (a : ∀ c, v c ∈ I) : ad s.H.L B v ∈ I.matrix _ := fun i j =>
  sumIdentity_18 v i j ▸ sum_mem fun c _ => Ideal.mul_mem_right _ _ (a c)
end
theorem subMemMatrix (h : Y.map constantCoeff = Y'.map constantCoeff) : Y - Y' ∈ (idealMvPowerSeries_5 σ ℂ).matrix _ := fun i j =>
  constantCoeffIff.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ h i j)))
omit [Fintype σ] in
theorem constantCoeffEqOne_2 : (1 : FlipCondition s.s.N (SubmoduleSystemMatrixCondition σ)).map constantCoeff = 1 := Matrix.map_one _ (map_zero _) (map_one _)
variable (g) in
def submoduleMvPowerSeries (δ : Derivation ℂ (SubmoduleSystemMatrixCondition σ) (SubmoduleSystemMatrixCondition σ)) (ψ : g.R →+* SubmoduleSystemMatrixCondition σ) (Y : FlipCondition s.s.N (SubmoduleSystemMatrixCondition σ)) : Prop :=
  Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
theorem pderivMatrix (h : ∀ i, submoduleMvPowerSeries g (pderiv i) ψ Y) {η : SubmoduleSystemMatrixCondition σ →+* SubmoduleSystemMatrixCondition τ} (l : ConstantCoeffRingHomCondition η) (δ : Derivation ℂ (SubmoduleSystemMatrixCondition τ) (SubmoduleSystemMatrixCondition τ)) :
    submoduleMvPowerSeries g δ (η.comp ψ) (Y.map η) := by
  have : (Y.map η).map δ = ∑ i, δ (η (X i)) • (Y.map (pderiv i)).map η := Matrix.ext fun a b => by
    rw [Matrix.sum_apply]; exact l.differentialEqAevalAeval δ _
  unfold submoduleMvPowerSeries at h ⊢
  simp only [this, h, Matrix.map_mul, ← algebraMapIdentity_2, ← smul_mul_assoc, ← matrixMapSmulEq, ← Finset.sum_mul, ← sumIdentity_2]
  congr 2; funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply, Function.comp_apply, map_sum, map_mul,
    fun j => l.differentialEqAevalAeval δ (ψ (g.t j)), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem pderivMatrixXIdentity (h : ∀ i, submoduleMvPowerSeries g (pderiv i) ψ Y) (δ : Derivation ℂ (SubmoduleSystemMatrixCondition σ) (SubmoduleSystemMatrixCondition σ)) : submoduleMvPowerSeries g δ ψ Y :=
  pderivMatrix h (η := .id _) ⟨fun _ => rfl, fun _ => rfl⟩ δ
theorem subMemPow_2 (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ idealMvPowerSeries_5 σ ℂ) (t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ idealMvPowerSeries_5 σ ℂ ^ k) (r) :
    ψ r - ψ' r ∈ idealMvPowerSeries_5 σ ℂ ^ k :=
  xIdentity_54 g.etaleLam (MvPolynomial.ringHom_ext (by simp [o]) fun j => by simpa using Ideal.Quotient.eq.2 (t j)) h r
theorem integralBoundEqMin (mvPolynomialInProof : k ≠ 0) (h : ∀ r, ψ r - ψ' r ∈ idealMvPowerSeries_5 σ ℂ ^ k) (y1Impl : Y.map constantCoeff = 1) (y : Y - Y' ∈ (idealMvPowerSeries_5 σ ℂ ^ k).matrix _)
    (e : submoduleMvPowerSeries g (evalEqCons σ) ψ Y) (e' : submoduleMvPowerSeries g (evalEqCons σ) ψ' Y') :
    Y - Y' - ad s.H.L _ (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) ∈ (idealMvPowerSeries_5 σ ℂ ^ (k + 1)).matrix _ := by
  unfold submoduleMvPowerSeries at e e'
  have a : ∀ c, (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ idealMvPowerSeries_5 σ ℂ ^ k := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)
  have b : ∀ c, (∑ j, evalEqCons σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) c ∈ idealMvPowerSeries_5 σ ℂ := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (pderivIdentitySumMemMem _)
  have c : ∀ c, ((∑ j, evalEqCons σ (ψ (g.t j)) • fun c => ψ (g.A j c)) - (∑ j, evalEqCons σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) -
      (k : SubmoduleSystemMatrixCondition σ) • ∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ idealMvPowerSeries_5 σ ℂ ^ (k + 1) := fun c => by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_mem fun j _ => (congrArg (· ∈ _) ?_).mp (add_mem (Ideal.mul_mem_right (ψ (g.A j c)) _ (mulMemPow_3 (h (g.t j))))
      (powMemO_2 (pderivIdentitySumMemMem (ψ' (g.t j))) (h (g.A j c))))
    rw [map_sub]; ring
  have d : (Y - Y').map (evalEqCons σ) - (k : SubmoduleSystemMatrixCondition σ) • (Y - Y') ∈ (idealMvPowerSeries_5 σ ℂ ^ (k + 1)).matrix _ := fun i j => mulMemPow_3 (y i j)
  have a' := mulMemMatrix_2 (matrixMembership_25 a) (subMemMatrix (y1Impl.trans constantCoeffEqOne_2.symm))
  have b' := mulMemMatrix_2 (matrixMembership_25 b) y
  have c' := mulMemMatrix_2 (I' := ⊤) (Q := Y) (matrixMembership_25 c) fun _ _ => trivial
  rw [← pow_succ] at a'; rw [← pow_succ'] at b'; rw [Ideal.mul_top, subIdentity, subIdentity, matrixMapSmulEq] at c'
  rw [Matrix.map_sub _ (map_sub _), e, e'] at d
  intro i j
  refine (Ideal.unit_mul_mem_iff_mem _ (map_natCast (C : ℂ →+* SubmoduleSystemMatrixCondition σ) k ▸ (Nat.cast_ne_zero.2 mvPolynomialInProof).isUnit.map C)).1
    ((congrArg (· ∈ _) ?_).mp (add_mem (sub_mem (add_mem (b' i j) (c' i j)) (d i j)) (Ideal.mul_mem_left _ (k : SubmoduleSystemMatrixCondition σ) (a' i j))))
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem polynomialIdentity_2 (mvPolynomialInProof : k ≠ 0) (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ idealMvPowerSeries_5 σ ℂ ^ k) (y1Impl : Y.map constantCoeff = 1)
    (y : Y - Y' ∈ (idealMvPowerSeries_5 σ ℂ ^ k).matrix _) (e : submoduleMvPowerSeries g (evalEqCons σ) ψ Y) (e' : submoduleMvPowerSeries g (evalEqCons σ) ψ' Y')
    (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ ((Y - Y').map (mk (idealMvPowerSeries_5 σ ℂ ^ (k + 1))))) :
    (∀ r, ψ r - ψ' r ∈ idealMvPowerSeries_5 σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (idealMvPowerSeries_5 σ ℂ ^ (k + 1)).matrix _ := by
  have a := integralBoundEqMin mvPolynomialInProof h y1Impl y e e'
  rw [show (Y - Y').map (mk _) = (ad s.H.L _ _).map (mk _) from Matrix.ext fun i j => Ideal.Quotient.eq.2 (a i j), ← algebraMapIdentity_2] at f
  have u := ((isUnit_iff_isUnit_det _).2 g.flipCondition).map ((mk (idealMvPowerSeries_5 σ ℂ ^ (k + 1))).comp ψ).mapMatrix
  have t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ idealMvPowerSeries_5 σ ℂ ^ (k + 1) := fun j => eq_zero_iff_mem.1 (congrFun (vecMul_injective_of_isUnit u
    (a₁ := fun j => mk _ (ψ (g.t j) - ψ' (g.t j))) (a₂ := 0) ((funext fun i => by_contra fun n => by
      have : 0 ≤ s.H.wt _ ⬝ᵥ s.μ := (valuationLtOne ((mk _).comp C)).mvPolynomialInProof_9 (blockTriangularIff.1 f) (s.s.low i).1 fun z => n (by
        simpa [vecMul, dotProduct] using z)
      have := lowIdentity_20 i; omega).trans (zero_vecMul _).symm)) j)
  refine ⟨subMemPow_2 o (fun r => Ideal.pow_le_self mvPolynomialInProof (h r)) t, sub_add_cancel (Y - Y') _ ▸ add_mem a (matrixMembership_25 fun c => ?_)⟩
  rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (t j)
theorem toPIdentity (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, constantCoeff (ψ r) = constantCoeff (ψ' r)) (y : Y.map constantCoeff = 1)
    (y' : Y'.map constantCoeff = 1) (e : submoduleMvPowerSeries g (evalEqCons σ) ψ Y) (e' : submoduleMvPowerSeries g (evalEqCons σ) ψ' Y') (u : G.map constantCoeff = 1)
    (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y * G)) (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (Y' * G)) : ψ = ψ' := by
  have : ∀ k, (∀ r, ψ r - ψ' r ∈ idealMvPowerSeries_5 σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (idealMvPowerSeries_5 σ ℂ ^ (k + 1)).matrix _ := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact ⟨fun r => constantCoeffIff.2 (by rw [map_sub, h, sub_self]), subMemMatrix (y.trans y'.symm)⟩
    | succ k ih =>
      refine polynomialIdentity_2 k.succ_ne_zero o ih.1 y ih.2 e e' fun i j l => eq_zero_iff_mem.2 ?_
      have := mulMemMatrix_2 ih.2 (subMemMatrix (constantCoeffEqOne_2.trans u.symm)) i j
      rwa [← pow_succ, mul_sub, mul_one, sub_mul, Matrix.sub_apply, Matrix.sub_apply (Y * G), f i j l, f' i j l, sub_self,
        sub_zero] at this
  exact RingHom.ext fun r => sub_eq_zero.1 (isHausdorff tendstoGtCompletion fun k => Ideal.pow_le_pow_right k.le_succ ((this k).1 r))
omit [Fintype σ] in
theorem constantCoeffEqOne_4 {W : MatrixMvPolynomialCondition s.s.N (SubmoduleSystemMatrixCondition σ)} (h : ∀ i, constantCoeff (W i) = 0) : (ex s.H W).map constantCoeff = 1 := by
  rw [(valuationLtOne (s := s) C).expIdentity_6, show constantCoeff ∘ W = 0 from funext h]; simp [ex, valueEqZero]
theorem toPIdentityMapMul : SubmoduleMatrixCondition_12 := fun _ _ _ _ _ _ _ _ _ h o ⟨_, y, f, e⟩ ⟨_, y', f', e'⟩ =>
  toPIdentity (σ := Unit) o h y y' (pderivMatrixXIdentity (fun _ => e) _) (pderivMatrixXIdentity (fun _ => e') _)
    (constantCoeffEqOne_4 fun _ => (map_mul _ _ _).trans (mul_eq_zero_of_left (constantCoeff_X ()) _)) f f'

def subringInProof_2 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg
def ev (z : ℂ) : subringInProof_2 →+* ℂ := (Pi.evalRingHom _ z).comp subringInProof_2.subtype
def integralBound : ℂ →+* subringInProof_2 := (Pi.constRingHom ℂ ℂ).codRestrict subringInProof_2 fun _ => analyticAt_const
def derivationInProof_11 (a : subringInProof_2) : subringInProof_2 := ⟨deriv a.1, AnalyticAt.deriv a.2⟩
def powerSeries : subringInProof_2 →+ PowerSeries ℂ := .mk' (fun a => PowerSeries.mk fun n => iteratedDeriv n a.1 0 / n.factorial) fun a b =>
  PowerSeries.ext fun n => by simp [iteratedDeriv_add (AnalyticAt.contDiffAt a.2) (AnalyticAt.contDiffAt b.2), add_div]
theorem powerSeriesEqIteratedDeriv (a : subringInProof_2) (n : ℕ) : PowerSeries.coeff n (powerSeries a) = iteratedDeriv n a.1 0 / n.factorial := by simp [powerSeries]
theorem powerSeriesIdentity_66 {a b : subringInProof_2} (h : ∀ᶠ z in 𝓝 0, ev z a = ev z b) : powerSeries a = powerSeries b := PowerSeries.ext fun n => by
  rw [powerSeriesEqIteratedDeriv, powerSeriesEqIteratedDeriv, EventuallyEq.iteratedDeriv_eq (f := a.1) (g := b.1) n h]
theorem powerSeriesIdentity_59 (a : subringInProof_2) : powerSeries (derivationInProof_11 a) = PowerSeries.derivative (powerSeries a) := PowerSeries.ext fun n => by
  rw [PowerSeries.coeff_derivative, powerSeriesEqIteratedDeriv, powerSeriesEqIteratedDeriv, iteratedDeriv_succ', Nat.factorial_succ, derivationInProof_11]; push_cast; field_simp
theorem powerSeriesIdentity_33 (a : subringInProof_2) : PowerSeries.constantCoeff (powerSeries a) = ev 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesEqIteratedDeriv]; simp [ev]
theorem powerSeriesIdentity_54 (c : ℂ) : powerSeries (integralBound c) = PowerSeries.C c := PowerSeries.derivative.ext (by
  rw [← powerSeriesIdentity_59, show derivationInProof_11 (integralBound c) = 0 from Subtype.ext (deriv_const' c), map_zero, PowerSeries.derivative_C]) (powerSeriesIdentity_33 _)
def T : subringInProof_2 →+* PowerSeries ℂ where
  __ := powerSeries
  map_one' := powerSeriesIdentity_54 1
  map_mul' a b := PowerSeries.ext fun n => show PowerSeries.coeff n (powerSeries (a * b)) = PowerSeries.coeff n (powerSeries a * powerSeries b) by
    induction n generalizing a b with
    | zero => simp [powerSeriesIdentity_33]
    | succ n ih =>
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, ← powerSeriesIdentity_59, Derivation.leibniz, ← powerSeriesIdentity_59, ← powerSeriesIdentity_59,
        powerSeriesIdentity_66 (b := a * derivationInProof_11 b + b * derivationInProof_11 a), map_add, map_add, ih, ih, map_add, smul_eq_mul, smul_eq_mul]
      filter_upwards [AnalyticAt.eventually_analyticAt a.2, AnalyticAt.eventually_analyticAt b.2] with z u v
      exact (deriv_mul u.differentiableAt v.differentiableAt).trans ((add_comm _ _).trans (congrArg _ (mul_comm _ _)))
theorem redDataEq {a b : subringInProof_2} : T a = T b ↔ ∀ᶠ z in 𝓝 0, ev z a = ev z b := ⟨fun h => by
  have := AnalyticAt.hasFPowerSeriesAt (a - b).2
  rw [show (fun n => _) = 0 from funext fun n => (powerSeriesEqIteratedDeriv (a - b) n).symm.trans (by
    rw [show powerSeries (a - b) = 0 from (map_sub T a b).trans (sub_eq_zero.2 h)]; rfl),
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).2 rfl] at this
  exact this.eventually_eq_zero.mono fun z => sub_eq_zero.1, powerSeriesIdentity_66⟩
theorem integralBoundEqPowerSeries (c : ℂ) : T (integralBound c) = PowerSeries.C c := powerSeriesIdentity_54 c
def onePointSubfield : subringInProof_2 := ⟨id, analyticAt_id⟩
theorem powerSeriesIdentity_71 : T onePointSubfield = PowerSeries.X := PowerSeries.derivative.ext ((powerSeriesIdentity_59 onePointSubfield).symm.trans (by
  rw [show derivationInProof_11 onePointSubfield = 1 from Subtype.ext deriv_id', PowerSeries.derivative_X]; exact map_one T))
  ((powerSeriesIdentity_33 _).trans PowerSeries.constantCoeff_X.symm)
theorem sIdentity_42 {φ S} (h : SubringDerivationMvPowerSeriesData φ S) : T ⟨φ, h.1⟩ = S := PowerSeries.ext fun n => (powerSeriesEqIteratedDeriv _ n).trans (h.2 n).symm
theorem analyticAtEventuallyEq {φ} {a : subringInProof_2} (h : ∀ᶠ z in 𝓝 0, ev z a = φ z) : SubringDerivationMvPowerSeriesData φ (T a) :=
  ⟨AnalyticAt.congr a.2 h, fun n => (powerSeriesEqIteratedDeriv a n).trans (by rw [EventuallyEq.iteratedDeriv_eq (f := a.1) n h])⟩

variable {x : g.R →+* ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} {E : frameInProof s D} {w : ℂ → MatrixMvPolynomialCondition D.n ℝ} {Z : MatrixMvPolynomialCondition s.s.N ℂ}
theorem matrixMvPolynomial_5 : matrixInProof_9 s E 0 y ↔ y ∈ D.X ∧ matrixInProof_3.Frame s.s y E := by simp [matrixInProof_9, ex, valueEqZero]
theorem matrixInProof_248 (h : g.subringInProof_3 x y E) : matrixInProof_9 s E 0 y := matrixMvPolynomial_5.2 ⟨(g.fr x y E h).1, (g.fr x y E h).2.1⟩
theorem baseThreePosNe (h : g.subringInProof_3 x y E) : addSubgroupLam.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = SiegelModularVarieties.F.totalDegreeEqAeval (addSubgroupLam.θ 3) g.i y j :=
  have n : addSubgroupLam.θ 3 y g.i ≠ 0 := fun z => (addSubgroupLam.base 3 three_pos dvd_rfl).1.model.ne y (g.fr x y E h).1 (funext fun j => by
    rw [← (g.fr x y E h).2.2.1 j, z, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n ((g.fr x y E h).2.2.1 j)⟩
theorem matrixZModEqOne (h : matrixInProof_9 s E 0 y) : ∃ S : Matrix (Fin D.n) (Fin s.s.N) ℂ, E * S = 1 := by
  obtain ⟨S, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq
    ((matrixMvPolynomial_5.1 h).2.1.trans (Module.finrank_fin_fun ℂ).symm))
  exact ⟨LinearMap.toMatrix' S, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact e)⟩
theorem expEqOne_4 {B : Type} [CommRing B] (j : ℂ →+* B) {Z : MatrixMvPolynomialCondition s.s.N B} (h : ad s.H.L B Z ^ 3 = 0) : ex s.H (-Z) * ex s.H Z = 1 := by
  have t : (Ring.inverse (2 : B) * 2) • ad s.H.L B Z ^ 2 = ad s.H.L B Z ^ 2 := by rw [(valuationLtOne (s := s) j).starIdentity, one_smul]
  rw [ex, ex, matrixMapNegEq, neg_sq]
  generalize ad s.H.L B Z = a, Ring.inverse (2 : B) = c at h t
  have h4 : a ^ 2 * a ^ 2 = 0 := by rw [← pow_add, pow_succ, h, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, smul_mul_assoc, mul_smul_comm, h4]
  simp only [← pow_succ, ← pow_succ', ← sq]
  linear_combination (norm := module) t
theorem frameEqSubring (h : g.subringInProof_3 x y E) (finsuppStrictBound : w 0 = y) (m : ∀ᶠ z in 𝓝 0, w z ∈ D.X) (analyticAtGtPolynomial : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0) :
    ∃ (ξ : ℂ → g.R →+* ℂ) (F : ℂ → frameInProof s D), ξ 0 = x ∧ F 0 = E ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g.subringInProof_3 (ξ z) (w z) (F z) ∧
      (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
        ((ad s.s.L ℂ (∑ j, deriv (ξ · (g.t j)) z • fun c' => ξ z (g.A j c')) * F z) c k) z := by
  by_cases c : ∀ᶠ z in 𝓝 0, w z = y
  · exact ⟨fun _ => x, fun _ => E, rfl, rfl, c.mono fun z e => ⟨e ▸ h, fun _ => differentiableAt_const _, fun c k => by
      simpa [valueEqZero] using hasDerivAt_const z _⟩⟩
  obtain ⟨ε, e0, b⟩ := Metric.eventually_nhds_iff_ball.1 (m.and analyticAtGtPolynomial.eventually_analyticAt)
  have e1 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 e0.ne'
  have l : ∀ t : ℂ, ε * t ∈ Metric.ball (0 : ℂ) ε ↔ t ∈ Metric.ball (0 : ℂ) 1 := fun t => by simp [abs_of_pos e0, e0]
  obtain ⟨z, n, r⟩ := ((not_eventually.1 c).and_eventually (Metric.ball_mem_nhds 0 e0)).exists
  obtain ⟨ξ, F, a0, a1, a⟩ := g.prodLeNorm x y E (fun t => w (ε * t)) h ⟨fun i t m => ((differentiableAt_pi.1
    (b _ ((l t).2 m)).2.differentiableAt i).comp t (differentiableAt_id.const_mul _)).differentiableWithinAt,
    fun t m => (b _ ((l t).2 m)).1, (ε : ℂ)⁻¹ * z, (l _).1 (by rwa [mul_inv_cancel_left₀ e1]), by
      simpa only [mul_inv_cancel_left₀ e1, mul_zero, finsuppStrictBound] using n⟩ (by rw [mul_zero, finsuppStrictBound])
  refine ⟨fun z => ξ ((ε : ℂ)⁻¹ * z), fun z => F ((ε : ℂ)⁻¹ * z), by simpa using a0, by simpa using a1,
    (((continuous_const_mul (ε : ℂ)⁻¹).tendsto' 0 0 (mul_zero _)).eventually a).mono fun z ⟨u, v, d⟩ =>
    ⟨by rwa [mul_inv_cancel_left₀ e1] at u, fun r => (v r).comp z (differentiableAt_id.const_mul _), fun c k => ?_⟩⟩
  refine ((d c k).comp z (hasDerivAt_const_mul (ε : ℂ)⁻¹)).congr_deriv ?_
  simp only [fun r => deriv_comp_mul_left (ε : ℂ)⁻¹ (ξ · r) z, smul_assoc, ← Finset.smul_sum, matrixMapSmulEq, Matrix.smul_mul,
    Matrix.smul_apply]
  exact mul_comm _ _
theorem matrixZeroSmul (memConnectedComponentInMem : MatrixLieCondition_2) : SubmoduleMatrixCondition_11 := fun D addSubgroupLam s K N g x y E Z w h l => by
  obtain ⟨u, -, -, -, b⟩ := memConnectedComponentInMem D s E y (matrixInProof_248 h)
  obtain ⟨ξ, F, rfl, rfl, a⟩ := frameEqSubring h (u _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :)) (l.2.mono fun _ => And.left) ((b Z l.1).2 w l).1
  obtain ⟨S, e⟩ := matrixZModEqOne (matrixInProof_248 h)
  let Ξ : g.R →+* subringInProof_2 := (RingHom.pi ξ).codRestrict subringInProof_2 fun r =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 (a.mono fun z k => k.2.1 r)
  have d := a.mono fun z k i j => HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (k.2.2 i c).mul_const (S c j)
  let Y : FlipCondition s.s.N subringInProof_2 := of fun i j => ⟨fun z => (F z * S) i j,
    Complex.analyticAt_iff_eventually_differentiableAt.2 (d.mono fun z k => (k i j).differentiableAt)⟩
  have y : ∀ z, Y.map (ev z) = F z * S := fun _ => rfl
  refine ⟨T.comp Ξ, fun r => powerSeriesIdentity_33 _, fun c => (redDataEq.2 (a.mono fun z k => ((g.all _).1 ⟨_, _, k.1⟩ c).trans
    ((g.all _).1 ⟨_, _, h⟩ c).symm)).trans (integralBoundEqPowerSeries _), ⟨Y.map T, (Matrix.ext fun i j => powerSeriesIdentity_33 _).trans e, fun i j o => ?_,
    Matrix.ext fun i j => (powerSeriesIdentity_59 _).symm.trans ?_⟩, fun j => analyticAtEventuallyEq (a.mono fun z k => (baseThreePosNe k.1).2 j)⟩
  · rw [show (fun i => PowerSeries.X * PowerSeries.C (Z i)) = T ∘ fun i => onePointSubfield * integralBound (Z i) from funext fun i => by simp [powerSeriesIdentity_71, integralBoundEqPowerSeries],
      ← (valuationLtOne (s := s) integralBound).expIdentity_6, ← Matrix.map_mul]
    refine (redDataEq.2 ((a.and l.2).mono fun z k => ?_)).trans (map_zero T)
    obtain ⟨q, -, f, r⟩ := (memConnectedComponentInMem D s _ _ (matrixMvPolynomial_5.2 k.2)).2.2.1 _ (matrixInProof_248 k.1.1)
    rw [map_zero, ← map_apply (f := ev z), Matrix.map_mul, (valuationLtOne (s := s) integralBound).expIdentity_6, y, show F z * S = q * ex s.H (-(z • Z)) from
      (congrArg (· * S) r).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _ ((Matrix.mul_assoc _ _ _).trans
        ((congrArg _ e).trans (mul_one _))))), mul_assoc, show ev z ∘ (fun i => onePointSubfield * integralBound (Z i)) = z • Z from rfl, expEqOne_4 (.id ℂ) (by
        rw [matrixMapSmulEq, smul_pow, l.1, smul_zero]), mul_one, f i j o]
  · refine (powerSeriesIdentity_66 (b := (ad s.H.L subringInProof_2 (∑ j, derivationInProof_11 (Ξ (g.t j)) • fun c => Ξ (g.A j c)) * Y) i j) (d.mono fun z k =>
      (k i j).deriv.trans ?_)).trans (congrFun₂ ((Matrix.map_mul (f := T)).trans ?_) i j)
    · rw [← map_apply (f := ev z), Matrix.map_mul, ← algebraMapIdentity_2, y, ← Matrix.mul_assoc, mul_apply, s.hH.2.1]
      congr! 5; funext c; simp only [Finset.sum_apply, Function.comp_apply, map_sum]; rfl
    · rw [← algebraMapIdentity_2]; congr 2; funext c
      simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (powerSeriesIdentity_59 _)

end PureShimura.PowerSeriesExpansions.M
