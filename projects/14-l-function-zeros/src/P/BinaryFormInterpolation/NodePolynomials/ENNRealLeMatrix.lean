module

public import P.BinaryFormInterpolation.NodePolynomials.Delta
public import P.BinaryFormInterpolation.NodePolynomials.OfRealMulNonposOfNonposOfNonneg
public import P.BinaryFormInterpolation.NodePolynomials.SubmoduleSystemBound
public import P.BinaryFormInterpolation.NodePolynomials.MulDivByMonicCancelLeftNode
public import P.BinaryFormInterpolation.NodePolynomials.DifferentialEqAevalAeval
public import P.BinaryFormInterpolation.NodePolynomials.MatrixBound2
public import P.BinaryFormInterpolation.NodePolynomials.GrpOverLeMul

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction
open scoped ENNReal NNReal

namespace NodeXPowCompTheory

theorem matrixEqBot_9 (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ] (S : T.Sub ι) :
    S.map (0 : Matrix κ ι ℤ) = ⊥ := by
  have h0 : (0 : Matrix κ ι ℤ) = (0 : Matrix κ (Fin 0) ℤ) * (0 : Matrix (Fin 0) ι ℤ) := by simp
  have h1 : S.map (0 : Matrix (Fin 0) ι ℤ) = ⊥ := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  rw [h0, ← SubmoduleSystem.Sub.hIdentity, h1, SubmoduleSystem.Sub.subEqBot_2]

theorem sumEqRange_9 {M : Type} [AddCommMonoid M] {intermediateFieldFrame b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame)
    (f : ℕ → M) :
    ∑ i ∈ iccImage intermediateFieldFrame b, f i = ∑ t ∈ Finset.range (2 * intermediateFieldFrame / b), f (2 * intermediateFieldFrame - t * b) := by
  unfold iccImage
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h)]
  have hnb : 2 * intermediateFieldFrame / b * b = 2 * intermediateFieldFrame := Nat.div_mul_cancel finiteIndexInProof_16
  refine Finset.sum_nbij' (fun s => 2 * intermediateFieldFrame / b - s) (fun t => 2 * intermediateFieldFrame / b - t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    have h1 : s * b ≤ 2 * intermediateFieldFrame / b * b := Nat.mul_le_mul_right _ hs.2
    rw [Nat.sub_mul, hnb]
    congr 1
    rw [hnb] at h1
    generalize s * b = u at *
    omega

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem addLeMul_56 {b t : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame) (ht : t < 2 * F.intermediateFieldFrame / b) :
    t * b + b ≤ 2 * F.intermediateFieldFrame ∧ 2 * F.intermediateFieldFrame - t * b ∈ iccImage F.intermediateFieldFrame b := by
  have hnb : 2 * F.intermediateFieldFrame / b * b = 2 * F.intermediateFieldFrame := Nat.div_mul_cancel finiteIndexInProof_16
  have h1 : (t + 1) * b ≤ 2 * F.intermediateFieldFrame / b * b := Nat.mul_le_mul_right _ ht
  rw [hnb, add_mul, one_mul] at h1
  refine ⟨h1, ?_⟩
  unfold iccImage
  refine Finset.mem_image.2 ⟨2 * F.intermediateFieldFrame / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.sub_mul, hnb]

theorem grpOverBound_22 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame)
    (B : ℕ → SaturatedFamily A.M) {t : ℕ} (ht : t < 2 * F.intermediateFieldFrame / b) (e : ℕ) :
    (A.realize ℓ ((B (2 * F.intermediateFieldFrame - t * b)).b e)).map (F.matrixInProof_231 b e) ≤
      (differentialEqAevalAeval (A.pl ℓ).T (A.realize ℓ ((F.subInProof_83 b B).map (intMatrixCast ℚ F.matrixInProof_40))) (fun s => matrixInProof_332 F b (s * b)) t).map
        (matrixInProof_332 F b (t * b)) := by
  obtain ⟨hR, hi⟩ := addLeMul_56 F hb finiteIndexInProof_16 ht
  rw [← matrixIdentity_787 F (m := t * b) hR e, ← SubmoduleSystem.Sub.hIdentity]
  apply SubmoduleSystem.Sub.monoIdentity
  have hsub : 2 * F.intermediateFieldFrame - (2 * F.intermediateFieldFrame - t * b) = t * b := by
    generalize t * b = u at hR ⊢
    omega
  have hq := matrixBound_152 F hb finiteIndexInProof_16 B hi e
  rw [hsub] at hq
  suffices h : ∀ s ≤ t, (A.realize ℓ ((B (2 * F.intermediateFieldFrame - t * b)).b e)).map (lift F (t * b) e) ≤
      differentialEqAevalAeval (A.pl ℓ).T (A.realize ℓ ((F.subInProof_83 b B).map (intMatrixCast ℚ F.matrixInProof_40))) (fun s => matrixInProof_332 F b (s * b)) s from
    h t le_rfl
  intro s
  induction s with
  | zero => intro _; exact (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone hq)
  | succ s ih =>
    intro hs
    refine le_inf (ih (by omega)) ?_
    have hsbImpl : s * b + b ≤ t * b := by
      have := Nat.mul_le_mul_right b (show s + 1 ≤ t by omega)
      rwa [add_mul, one_mul] at this
    have h0 : ((A.realize ℓ ((B (2 * F.intermediateFieldFrame - t * b)).b e)).map (lift F (t * b) e)).map
        (matrixInProof_332 F b (s * b)) = ⊥ := by
      rw [SubmoduleSystem.Sub.hIdentity, matrixEqZero_117 F hsbImpl e, matrixEqBot_9]
    exact SubmoduleSystem.Sub.comapSubmoduleIff_3.1 h0.le

theorem eNNRealBound_53 (u : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ t ∈ u, f t) ≤ ∑ t ∈ u, ENNReal.ofReal (f t) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

end NodeXPowCompTheory

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

open NodeXPowCompTheory in
theorem eNNRealLeMatrix (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame) {B : ℕ → SaturatedFamily A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) :
    ENNReal.ofReal (1 / 2 * iccImage_2 F.intermediateFieldFrame b B * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ)) ≤
      A.localImageDefectENNReal ℓ F.matrixInProof_40 (F.subInProof_83 b B) +
        ENNReal.ofReal (∑ v, F.padicValIntInProof_3 ℓ v * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b) := by
  classical
  have hAb : A.realize ℓ ((F.subInProof_83 b B).map (intMatrixCast ℚ F.matrixInProof_40)) ∈ (A.pl ℓ).T.C _ := (A.isPure_and_localRank_eq_rank ℓ _).1.1
  have hBBound_6 : (A.realize ℓ (F.subInProof_83 b B)).map F.matrixInProof_40 ∈ (A.pl ℓ).T.C _ :=
    (A.pl ℓ).T.map_mem_C F.matrixInProof_40 _ (A.isPure_and_localRank_eq_rank ℓ _).1.1
  have hBA : (A.realize ℓ (F.subInProof_83 b B)).map F.matrixInProof_40 ≤ A.realize ℓ ((F.subInProof_83 b B).map (intMatrixCast ℚ F.matrixInProof_40)) :=
    A.map_realize_le ℓ F.matrixInProof_40 _
  have hsplit := rangeLeRel (A.pl ℓ).T hAb hBBound_6 hBA (fun s => matrixInProof_332 F b (s * b))
    (2 * F.intermediateFieldFrame / b)
  have hN2 : 1 / 2 * iccImage_2 F.intermediateFieldFrame b B * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) =
      ∑ t ∈ Finset.range (2 * F.intermediateFieldFrame / b), (B (2 * F.intermediateFieldFrame - t * b)).rank *
        (((2 * F.intermediateFieldFrame - t * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) := by
    unfold iccImage_2
    generalize (∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ)) = s
    rw [sumEqRange_9 hb finiteIndexInProof_16, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hordImpl : ∑ v, F.padicValIntInProof_3 ℓ v * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b =
      ∑ t ∈ Finset.range (2 * F.intermediateFieldFrame / b),
        ∑ v, F.padicValIntInProof_3 ℓ v * ZeroFreeHalfPlane.valuationIdentity ℓ (B (2 * F.intermediateFieldFrame - t * b)) (F.node v : ZMod ℓ) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, sumEqRange_9 hb finiteIndexInProof_16]
  have hy : ∀ t ∈ Finset.range (2 * F.intermediateFieldFrame / b),
      0 ≤ ∑ v, F.padicValIntInProof_3 ℓ v * ZeroFreeHalfPlane.valuationIdentity ℓ (B (2 * F.intermediateFieldFrame - t * b)) (F.node v : ZMod ℓ) b := by
    intro t _
    refine Finset.sum_nonneg fun v _ => mul_nonneg ?_ (ZeroFreeHalfPlane.vAddIffValuation ℓ (hfin _) _ _)
    unfold padicValIntInProof_3
    positivity
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (1 / 2 * iccImage_2 F.intermediateFieldFrame b B * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ)) ≤
        A.localImageDefectENNReal ℓ F.matrixInProof_40 (F.subInProof_83 b B) +
          ENNReal.ofReal (∑ v, F.padicValIntInProof_3 ℓ v * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b) +
          ((2 * F.intermediateFieldFrame / b : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
    intro ε hε
    rw [hN2, hordImpl, ENNReal.ofReal_sum_of_nonneg hy]
    refine (eNNRealBound_53 _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun t => (A.pl ℓ).T.rel
        ((differentialEqAevalAeval (A.pl ℓ).T (A.realize ℓ ((F.subInProof_83 b B).map (intMatrixCast ℚ F.matrixInProof_40))) (fun s => matrixInProof_332 F b (s * b)) t).map
          (matrixInProof_332 F b (t * b)))
        ((differentialEqAevalAeval (A.pl ℓ).T ((A.realize ℓ (F.subInProof_83 b B)).map F.matrixInProof_40) (fun s => matrixInProof_332 F b (s * b)) t).map
          (matrixInProof_332 F b (t * b))) +
        ENNReal.ofReal (∑ v, F.padicValIntInProof_3 ℓ v * ZeroFreeHalfPlane.valuationIdentity ℓ (B (2 * F.intermediateFieldFrame - t * b)) (F.node v : ZMod ℓ) b) +
        ENNReal.ofReal ε) fun t ht => ?_).trans ?_
    · have ht' := Finset.mem_range.1 ht
      obtain ⟨hR, -⟩ := addLeMul_56 F hb finiteIndexInProof_16 ht'
      have hbiImpl : b ≤ 2 * F.intermediateFieldFrame - t * b := by
        generalize t * b = u at hR ⊢
        omega
      obtain ⟨e, he⟩ := F.eNNRealLeRel_6 ℓ (hfin (2 * F.intermediateFieldFrame - t * b)) hb hbiImpl (Nat.sub_le _ _) hε
      refine he.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      exact (InfEqRightPadicValIntTheory.relBound_3 _ (grpOverBound_22 F ℓ hb finiteIndexInProof_16 B ht' e)).trans
        (InfEqRightPadicValIntTheory.relBound _ (grpOverLeMul_3 F ℓ hb finiteIndexInProof_16 hB hfin ht'))
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      exact add_le_add (add_le_add hsplit le_rfl) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hn : (0 : ℝ) ≤ ((2 * F.intermediateFieldFrame / b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε : (0 : ℝ) < δ / ((2 * F.intermediateFieldFrame / b : ℕ) + 1) :=
    div_pos (by exact_mod_cast hδ) (by positivity)
  refine (key _ hε).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [δ.2]

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
