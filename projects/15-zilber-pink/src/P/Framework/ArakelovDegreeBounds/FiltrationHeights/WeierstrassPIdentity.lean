module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelBound

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix ClosedSubmoduleSystem

theorem integralIdentityLeRel {T : ClosedSubmoduleSystem} {S n : T.toSubmoduleSystem.Sub Unit} (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 S n - T.toLatticeSystem.logIndex n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((tendstoGtComapDistinct hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hP : T.scale (-φ) S ⊓ T.o.pow Unit = S := by
    simpa only [sIdentity hS.1, sIdentity hSSIdentityMem] using ZeroNeTopSupMemTheory.pureSubNonnegEq hS (neg_nonpos.2 hφ)
  obtain ⟨h1, e1⟩ := comapDistinctEqIntegralIdentity_2 hS hn φ
  obtain ⟨h2, e2⟩ := comapDistinctEqIntegralIdentity_2 hS ZeroNeTopSupMemTheory.submoduleSystemSubMem_2 φ
  rw [inf_comm, hP, ZeroNeTopSupMemTheory.comapDistinctEqZero, LatticeSystem.integralIdentityEqZero] at e2
  have h3 := T.relLeENNReal T.o (n ⊔ S) (T.scale (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (LatticeSystem.integralIdentityEqRel ⟨_, h2⟩ ⟨_, h1⟩).trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  simp only [SubmoduleSystem.Sub.nIdentity] at *
  have := ENNReal.toReal_mono (ZeroNeTopSupMemTheory.relDistinct_10 (ZeroNeTopSupMemTheory.relDistinct (T.L_le_C _ ZeroNeTopSupMemTheory.submoduleSystemSubMem_2) hn)
    ((T.rel_eq_zero_of_le le_sup_left).trans_ne ENNReal.zero_ne_top)) h3
  linarith
variable {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def weierstrassPIdentity (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toSubmoduleSystem.Sub Unit :=
  (A.pl ℓ).T.scale (q * (R₀ - j)) ((A.pl ℓ).realizeFiltration ((q : ℝ≥0) • y)).pt.1

theorem coordsMem (q j : ℕ) : weierstrassPIdentity ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := by
  exact hSTendstoMem _ ((A.pl ℓ).realizeFiltration _).pt.2
theorem grpOverEqAdd (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.limUnderAtTop_2 (A.realize ℓ S) (weierstrassPIdentity ℓ q y R₀ j) - (A.pl ℓ).T.toLatticeSystem.logIndex (weierstrassPIdentity ℓ q y R₀ j) =
      A.grpOverPrimes ℓ S ((A.pl ℓ).isUnitIffEval ((q : ℝ≥0) • y)) + q * ((1 - FiniteMassSubmoduleSystem.rank S) * (R₀ - j - y.firstMoment)) := by
  have hN := ((A.pl ℓ).realizeFiltration ((q : ℝ≥0) • y)).pt.2
  have h := fun t => addIdentity_30 (A.isPure_and_localRank_eq_rank ℓ S).1 hN (-t)
  have h0 := (A.pl ℓ).integralIdentityIdentity_8 ((q : ℝ≥0) • y)
  simp only [neg_neg, GeometryPlace.integralIdentity, L2Filtration.mulIdentity_2] at h h0
  rw [weierstrassPIdentity, grpOverPrimes, GeometryPlace.negNegPreStepEq, h, h, integralIdentityIdentity_6 _ hN, h0, L2Filtration.mulIdentity_2, (A.isPure_and_localRank_eq_rank ℓ S).2]
  push_cast [Fintype.card_unit]; ring
theorem grpOverLePadicValInt_3 (hy : A.IsFiniteStepGenerated y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ}
    (hw : u ^ (i - j) ∣ w) :
    (A.realize ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤
      weierstrassPIdentity ℓ (padicValInt ℓ u) y R₀ j := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  set q := padicValInt ℓ u
  have hq' : q ≠ 0 := by simp [q, padicValInt.eq_zero_iff, hu, hℓ, ℓ.2.ne_one]
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq'
  have hvImpl := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i - j)) w).1
    ((pow_mul (ℓ : ℤ) q (i - j) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd u) _).trans hw)).resolve_left
      hw0
  have hB := (A.isPure_and_localRank_eq_rank ℓ (y.step (R₀ - i))).1.1
  have hN := (A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration ((q : ℝ≥0) • y)).pt.2
  have h1 := ((A.pl ℓ).isLUB_realizeFiltration _ (hy.1.subset (Set.range_subset_iff.2 fun a =>
    ⟨_, (L2Filtration.stepBoundInProof hq y a).symm⟩))).1 ⟨q * (R₀ - i), rfl⟩
  dsimp only at h1
  rw [L2Filtration.stepBoundInProof hq, NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hq'),
    ← A.realize_eq_pl] at h1
  rw [A.map_smul_eq_scale_padicValInt ℓ _ hB w hw0]
  refine (subAddCancelSubNonnegLe (s := q * (R₀ - j) + -(q * (R₀ - i))) ?_ hB).trans ?_
  · have := (Nat.cast_le (α := ℝ)).2 hvImpl; push_cast at this
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      (by exact_mod_cast le_tsub_add : (i : ℝ) ≤ (i - j : ℕ) + j)]
  · rw [singleEqMul _ _ hB, weierstrassPIdentity]; exact (monotoneInProof _ ((A.pl ℓ).T.scale_mem_C _ _ hB) hN).2 h1
theorem grpOverMembership_3 {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x}
    (hx : x ∈ (A.realize ℓ (BinaryForms.piSubspace U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.realize ℓ (U j)).1 := by
  classical
  rw [grpOverEqUniv] at hx
  exact (comapSubmoduleIff_4 (f := fun _ => j)).1 (infIff.1 hx j (Finset.mem_univ j))
theorem grpOverIdentity_24 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.realize ℓ (existsIdealMvPolynomial (intMatrixCast ℚ g) y R₀ e) = (A.realize ℓ (aevalEqZero_4 y R₀ e)).map (BinaryForms.symPowMatrix g e) := by
  have h : BinaryForms.symPowMatrix (adjugate g) e * BinaryForms.symPowMatrix g e = 1 := by
    rw [← BinaryForms.matrixIdentity_16, mul_adjugate, hg, one_smul, BinaryForms.matrixEqOne_3]
  rw [existsIdealMvPolynomial, show BinaryForms.symPowMatrix (intMatrixCast ℚ g) e = intMatrixCast ℚ (BinaryForms.symPowMatrix g e) from
    (BinaryForms.matrixIdentity_35 (Int.castRingHom ℚ) g e).symm]
  exact grpOverIdentity_3 ℓ h _
variable (d : ArakelovDegree A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem padicValIntLeFromCols (hΓ : A.IsStepGenerated Γ) (hy : A.IsFiniteStepGenerated y) (hz : A.IsFiniteStepGenerated z) (hR : BinaryForms.IsIntegerStepWithin z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ existsIdealMvPolynomial (intMatrixCast ℚ g) y R₀ e)
    (top : rationalImage (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * BinaryForms.symPowMatrix g e) j i)
    (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, subInProof_50 z R₁ j * (R₀ - j - y.firstMoment) ≤
      A.localImageDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) := by
  set q := padicValInt ℓ u
  have h0 := ((A.pl ℓ).integralIdentityIdentity ((q : ℝ≥0) • y) 0).2.1
  have hX : (A.realize ℓ (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁))).map (fromCols r 1) ≤
      (A.realize ℓ (aevalEqZero_4 y R₀ e)).map (r * BinaryForms.symPowMatrix g e) ⊔ A.realize ℓ (BinaryForms.mulEqPrime z R₁) := by
    rw [directSumSubspace, A.realize_directSum, directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, ← SubmoduleSystem.Sub.hIdentity, ← grpOverIdentity_24 ℓ hg]
    exact sup_le_sup_right (SubmoduleSystem.Sub.monoIdentity _ ((A.realize ℓ).mono le)) _
  have hs := ((A.pl ℓ).T.relBound_50 (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => weierstrassPIdentity ℓ q y R₀ j ⊔ A.realize ℓ (z.step (R₁ - j))) fun x hx j => by
      obtain ⟨a, ha, b, hb, rfl⟩ := addIff_3.1 (hX hx)
      obtain ⟨c, hc, rfl⟩ := specIffTop.1 ha
      exact addIff_3.2 ⟨_, arithmeticActionMembership j (grpOverMembership_3 ℓ hc) fun i => grpOverLePadicValInt_3 ℓ hy hu hℓ (dvd j i), _,
        grpOverMembership_3 ℓ hb j, rfl⟩).trans_eq (by rw [← subIdentity_2 ℓ, ← top])
  have hf := matrixDistinct ℓ (d.summable (fromCols r 1) (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁))
    (submoduleSystemDirectSumSubmodules hΓ (submoduleSystem fun _ => hz.2 _)))
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun j _ =>
    integralIdentityLeRel (A.isPure_and_localRank_eq_rank ℓ _).1 (coordsMem ℓ _ _)).trans ((ENNReal.toReal_sum
    (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (ENNReal.toReal_mono hf hs)))
  rw [GeometryPlace.grpOverIdentity_2 _ _ hz.1 _ h0, (supportMonomialIff.2 hR).stepEqIoc one_pos
    (fun S => (A.pl ℓ).T.limUnderAtTop_2 ((A.pl ℓ).realize S) ((A.pl ℓ).isUnitIffEval ((q : ℝ≥0) • y)).pt.1)
    (by rw [GeometryPlace.subEqBot, subEqZero_2 ((A.pl ℓ).isUnitIffEval _).pt.2])
    (by rw [GeometryPlace.subIdentity_2, ← SubmoduleSystem.Sub.nIdentity (A.pl ℓ).T.o, cardIdentity_6 ((A.pl ℓ).isUnitIffEval _).pt.2]
        simpa [GeometryPlace.integralIdentity] using h0) (r := R₁) (by simp), one_mul]
  simp only [mul_one]
  rw [iocEqRange R₁ fun a =>
      (A.pl ℓ).T.limUnderAtTop_2 ((A.pl ℓ).realize (z.step a)) ((A.pl ℓ).isUnitIffEval ((q : ℝ≥0) • y)).pt.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [grpOverEqAdd]
  simp only [subInProof_50, grpOverPrimes, A.realize_eq_pl]
theorem mvPolynomialLeLog_3 (hΓ : A.IsStepGenerated Γ) (hy : A.IsFiniteStepGenerated y) (hz : A.IsFiniteStepGenerated z) (hR : BinaryForms.IsIntegerStepWithin z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ existsIdealMvPolynomial (intMatrixCast ℚ g) y R₀ e)
    (top : rationalImage (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * BinaryForms.symPowMatrix g e) j i) :
    A.mvPolynomialInProof_4 u z y + Real.log u * ∑ j, subInProof_50 z R₁ j * (R₀ - j - y.firstMoment) ≤ ∑ ℓ ∈ idealNeZero u, Real.log ℓ *
      A.localImageDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) := by
  rw [mvPolynomialEqIco hu, ← logIdentity_18 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [logPadicValInt, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (padicValIntLeFromCols ℓ d hΓ hy hz hR hg le top (by exact_mod_cast hu) dvd
    (Int.natCast_dvd_natCast.2 ((asIdealIff hu).1 hℓ)))
    (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end FromColsSubTheory
end ArithmeticProofFramework
