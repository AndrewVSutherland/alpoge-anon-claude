import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesExpand
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubmoduleSystem
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition
open Matrix MvPowerSeries FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

variable {n l p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A : Type} [CommRing A]

theorem mulEqAdd_6 (d : Derivation ℤ A A) (M N : FlipCondition n A) : (M * N).map d = M.map d * N + M * N.map d := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem hasDerivAtGt (d : Derivation ℤ A A) (M : FlipCondition n A) (v : MatrixMvPolynomialCondition n A) : d ∘ (M *ᵥ v) = M.map d *ᵥ v + M *ᵥ (d ∘ v) := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
theorem sumIdentityMulCommEq (d : Derivation ℤ A A) (v : MatrixMvPolynomialCondition n A) : (ad H.L A v).map d = ad H.L A (d ∘ v) := by
  ext i j
  simp [sumIdentity_18, mul_comm]
theorem normLeCard {I : Ideal A} {M : FlipCondition n A} (h : ∀ i j, M i j ∈ I) (P Q : FlipCondition n A) (i j) : (P * (M * Q)) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact sum_mem fun _ _ => I.mul_mem_left _ (sum_mem fun _ _ => I.mul_mem_right _ (h _ _))
theorem comapIdentity_11 (d : KillKillData A) (a b : A) : d (a * b) = a * d b + b * d a := d.leibniz a b
theorem valueEqZero_394 (d : KillKillData A) : d 1 = 0 := d.map_one_eq_zero
theorem powIdentity_99 (d : KillKillData A) (a : A) (k : ℕ) : d (a ^ k) = k * (a ^ (k - 1) * d a) := by
  rw [d.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
def restrictScalarsMatrixLog {R : Type} [CommRing R] [Algebra R A] (d : Derivation R A A) : KillKillData A := d.restrictScalars ℤ
variable (p H μ A) in
def matrixLog_2 : FlipCondition n A := diagonal fun i => (p : A) ^ (1 + H.wt i ⬝ᵥ μ).toNat
theorem matrixLogEqPow (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) : matrixLog_2 p H μ A * derivationSubmodule p H μ A = (p : A) ^ 2 • 1 := by
  rw [matrixLog_2, derivationSubmodule, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr 1
  ext i
  have := abs_le.1 (w i)
  rw [← pow_add]; congr 1; omega

variable {m : ℕ}
def pderivEqTotalDegree (i : Fin m) : KillKillData (SubmoduleSystemMatrixCondition m A) := restrictScalarsMatrixLog (pderiv i)
theorem valueEqZero_137 (i : Fin m) (c : A) : pderivEqTotalDegree i (C c : SubmoduleSystemMatrixCondition m A) = 0 := pderiv_C
variable {φ₀ : A →+* A} {φ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A} (h : LiftDerivationConditionCondition p φ₀ φ) (hp : p.Prime)
include h hp
theorem finrankIdentityMembership (i) : φ (X i) ∈ idealMvPowerSeries_5 (Fin m) A := h.2.2.1 i ▸ Ideal.pow_mem_of_mem _ (idealMembership_3 i) _ hp.pos
theorem powMembership_13 {k} {f : SubmoduleSystemMatrixCondition m A} (a : f ∈ idealMvPowerSeries_5 (Fin m) A ^ k) : φ f ∈ idealMvPowerSeries_5 (Fin m) A ^ k :=
  powMembership_12 (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact finrankIdentityMembership h hp i)) a
theorem sumIdentity_142 (d : KillKillData (SubmoduleSystemMatrixCondition m A)) (h0 : ∀ c, d (C c) = 0) (f) : d (φ f) = ∑ i, d (φ (X i)) * φ (pderivEqTotalDegree i f) :=
  differentialEqAevalAeval inferInstance φ (finrankIdentityMembership h hp) d (fun c => by rw [h.2.2.2, h0]) f
omit h hp

theorem matrixMulVec (fb : MvPolynomialSubringCondition_2) : DerivationConditionMCondition := fun n l H s => (fb n l H s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
    Λ' m'' φ₀ φ x x' G G' Γ amInProof h f f' mvPolynomialNeAeval => by
  have natDegreeEqQ := lift hp h.2.1 h.2.2.1 h.2.2.2
  have F := (((hc.2 Λ p μ hp cp w m R a ok _ φ x (mvPolynomialIdentity_6 h.1) natDegreeEqQ).2 G f).2.1)
  obtain ⟨⟨g, hg, e⟩, F', -⟩ := (hc.2 Λ' p μ hp cp w m' R' a' amInProof _ φ x' (mvPolynomialIdentity_6 h.1) natDegreeEqQ).2 G' f'
  let θ : KillKillData (SubmoduleSystemMatrixCondition m'' A) → FlipCondition n (SubmoduleSystemMatrixCondition m'' A) := fun d => Γ.map d + Γ * ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) -
    ad H.L _ (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
  have om : ∀ (d : KillKillData (SubmoduleSystemMatrixCondition m'' A)), (∀ c, d (C c) = 0) → ∀ {k} (t : Fin k → SubmoduleSystemMatrixCondition m'' A) (B : Fin k → MatrixMvPolynomialCondition n (SubmoduleSystemMatrixCondition m'' A)),
      ad H.L _ (∑ j, d (φ (t j)) • fun c => φ (B j c)) =
        ∑ i, d (φ (X i)) • (ad H.L _ (∑ j, pderivEqTotalDegree i (t j) • fun c => B j c)).map φ := fun d h0 k t B => by
    simp only [← algebraMapIdentity_2, ← L.matrixMapSmulEq, ← L.sumIdentity_2]
    congr 1
    ext1 c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sumIdentity_142 h hp d h0 (t j), Finset.sum_mul]
    simp only [mul_assoc]
  have key : ∀ d : KillKillData (SubmoduleSystemMatrixCondition m'' A), (∀ c, d (C c) = 0) → G' * θ d = (∑ i, d (φ (X i)) • (θ (pderivEqTotalDegree i)).map φ) * G := fun d h0 => by
    have e1 := congrArg (·.map d) mvPolynomialNeAeval
    have e2 := F d
    have e3Impl := F' d
    simp only [mulEqAdd_6] at e1
    simp only [MvPowerSeriesLiftCondition, RingHom.comp_apply] at e2 e3Impl
    have e4 : ∑ i, d (φ (X i)) • (θ (pderivEqTotalDegree i)).map φ = (Γ.map φ).map d +
        Γ.map φ * ad H.L _ (∑ j, d (φ (x (a.t j))) • fun c => φ (x (a.A j c))) -
        ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) * Γ.map φ := by
      rw [om d h0, om d h0, show (Γ.map φ).map d = ∑ i, d (φ (X i)) • (Γ.map (pderivEqTotalDegree i)).map φ from Matrix.ext fun i j => by
        simpa [Matrix.sum_apply] using sumIdentity_142 h hp d h0 (Γ i j), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [θ, ← RingHom.mapMatrix_apply φ, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    rw [e4]
    simp only [θ]
    replace mvPolynomialNeAeval : _ = _ := mvPolynomialNeAeval
    generalize ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) = u at *
    generalize ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) = v at *
    linear_combination (norm := noncomm_ring) e1 + mvPolynomialNeAeval * u + Γ.map φ * e2 - e3Impl * Γ - v * mvPolynomialNeAeval
  have all : ∀ k, ∀ d : KillKillData (SubmoduleSystemMatrixCondition m'' A), (∀ c, d (C c) = 0) → ∀ i j, θ d i j ∈ idealMvPowerSeries_5 (Fin m'') A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun d h0 i j => powDvdA (h.1.1.pow 2) ?_
      have := normLeCard (I := idealMvPowerSeries_5 (Fin m'') A ^ (k + 1)) (M := ∑ i, d (φ (X i)) • (θ (pderivEqTotalDegree i)).map φ) (fun i j => by
        rw [Matrix.sum_apply]
        refine sum_mem fun q _ => powMemO_2 ?_ (powMembership_13 h hp (ih _ (valueEqZero_137 q) i j))
        rw [h.2.2.1, powIdentity_99]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (idealMembership_3 q) _ (by have := hp.two_le; omega))))
        (g⁻¹ * matrixLog_2 p H μ _) G i j
      rwa [← key d h0, e, ← mul_assoc, mul_assoc g⁻¹, ← mul_assoc (matrixLog_2 p H μ _), matrixLogEqPow w, smul_mul_assoc, one_mul,
        mul_smul_comm, nonsing_inv_mul _ (analyticAtGtDet hg), smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
        ← map_natCast (C : A →+* SubmoduleSystemMatrixCondition m'' A), ← map_pow] at this
  exact fun d h0 => sub_eq_zero.1 (Matrix.ext fun i j => isHausdorff inferInstance fun k => all k d h0 i j)⟩

end PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition
