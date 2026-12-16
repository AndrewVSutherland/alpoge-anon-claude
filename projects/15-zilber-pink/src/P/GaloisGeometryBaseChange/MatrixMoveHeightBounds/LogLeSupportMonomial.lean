module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.PadicValIntBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.MultisetNatDegreeLinearLe
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MDvdMul
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms
namespace LeConsSelfAddConsTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem matrixSmulApplyEq_2 {D : Type} [Fintype D] (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type} (u : ℤ)
    (t : Matrix m n (𝓞 L)) : idealMemAdjoin ω ((u : 𝓞 L) • t) = u • idealMemAdjoin ω t := by
  ext p q
  simp only [idealMemAdjoin, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

omit [NumberField L] [IsGalois ℚ L] in
theorem toFEqSupportMonomial_2 (Q : ℕ) (n : ℕ) :
    toF (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) n) = BinaryForms.monomialRow ((Q : L), (1 : L)) n := by
  ext u i
  simp [toF, BinaryForms.monomialRow]

omit [NumberField L] [IsGalois ℚ L] in
theorem toFEqSupportMonomial_4 (α β : 𝓞 L) (n : ℕ) :
    toF (BinaryForms.linearMulMatrix α β n) = BinaryForms.linearMulMatrix (algebraMap (𝓞 L) L α) (algebraMap (𝓞 L) L β) n := by
  ext i j
  simp only [toF, BinaryForms.linearMulMatrix, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem supportMonomialIdentity_14 (α β : ℤ) (n : ℕ) :
    (toidealMvPowerSeries (BinaryForms.linearMulMatrix α β n) : Matrix _ _ (𝓞 L)) = BinaryForms.linearMulMatrix (α : 𝓞 L) (β : 𝓞 L) n := by
  ext i j
  simp only [toidealMvPowerSeries, BinaryForms.linearMulMatrix, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem supportMonomialIdentity_12 (Q v : ℕ) (n : ℕ) :
    BinaryForms.linearMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) n =
      BinaryForms.linearMulMatrix (1 : 𝓞 L) (v : 𝓞 L) n + ((-((Q : ℤ) + (v : ℤ)) : ℤ) : 𝓞 L) • BinaryForms.linearMulMatrix (0 : 𝓞 L) 1 n := by
  ext i j
  simp only [BinaryForms.linearMulMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem castToFEq {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) :
    E.toData.g v 0 0 = 1 ∧ E.toData.g v 0 1 = ((v : ℕ) : L) ∧ E.toData.g v 1 0 = 0 ∧ E.toData.g v 1 1 = 1 := by
  rw [E.cast v, hg v]
  simp [toF]

theorem supportMonomialData_9 {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {c : L} (hc : c ≠ 0) : E.toData.subalgebraMvPolynomial (c * Q, c) := by
  refine ⟨fun h0 => hc (congrArg Prod.snd h0), fun v => ?_⟩
  obtain ⟨h00Impl, h01Impl, -, -⟩ := castToFEq E hg v
  simp only [BinaryForms.Data.natDegreeNeEval, h00Impl, h01Impl]
  have hNeInProof : ((Q + (v : ℕ) : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at hNeInProof
  have : 1 * (c * (Q : L)) + ((v : ℕ) : L) * c = c * ((Q : L) + ((v : ℕ) : L)) := by ring
  rw [this]
  exact mul_ne_zero hc hNeInProof

theorem multisetLeIffExistsAddLe {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) (e : ℕ)
    {m m' : Multiset (Fin k)} (hm : m ≤ m') : subInProof_77 D e m e ≤ subInProof_77 D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (submoduleSystemSubLe_2 D (by omega) a)

theorem supportMonomialIdentity_6 {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he : e ≤ 2 * E.sumR + 1) {m : Multiset (Fin k)} (hm : m ≤ multisetInProof E.toData) :
    (subInProof_77 E.toData e m e).map (BinaryForms.monomialRow ((Q : L), (1 : L)) e) =
      (E.sections e).map (BinaryForms.monomialRow ((Q : L), (1 : L)) e) := by
  have hoff : E.toData.subalgebraMvPolynomial ((Q : L), 1) := by simpa using supportMonomialData_9 E hg hQ (one_ne_zero : (1 : L) ≠ 0)
  have htop : (E.toData.saturatedHullFamily e e).map (BinaryForms.monomialRow ((Q : L), (1 : L)) e) =
      (E.sections e).map (BinaryForms.monomialRow ((Q : L), (1 : L)) e) := by
    rw [← E.toData.isSaturatedIdentity e hoff.1, E.toData.isSaturatedIdentity_2 e hoff]
  refine le_antisymm ?_ ?_
  · rw [← htop, ← multisetIdentity E.toData he]
    exact SubmoduleSystem.Sub.monoIdentity _ (multisetLeIffExistsAddLe E.toData e hm)
  · have := multisetLeIffExistsAddLe E.toData e (Multiset.zero_le m)
    rw [multisetMapZeroEq] at this
    exact SubmoduleSystem.Sub.monoIdentity _ this


theorem evalDistinctEqToF {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix κ ι (𝓞 L)) (S : h.W.M.Sub ι) :
    ArithmeticGaussianGeometry.rationalImage (idealMemAdjoin h.ω X) (h.e ι S) = h.e κ (S.map (toF X)) := by
  change SubmoduleSystem.Sub.map (intMatrixCast ℚ (idealMemAdjoin h.ω X)) (h.e ι S) = _
  rw [show intMatrixCast ℚ (idealMemAdjoin h.ω X) = idealMemAdjoin h.b (toF X) from (toFCast h.ω h.b h.b_eq X).symm, h.e_map]

theorem supportMonomialBound_4 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.sumR + 1) (ℓ : Nat.Primes) (v : Fin k)
    (m : Multiset (Fin k)) (hm : v ::ₘ m ≤ multisetInProof E.toData) :
    h.A.localImageDefectENNReal ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))) +
      (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) *
        ENNReal.ofReal (FiniteMassSubmoduleSystem.rank (h.e _ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))) -
          FiniteMassSubmoduleSystem.rank (h.e _ (subInProof_77 E.toData (d + 1) m (d + 1)))) ≤
    h.A.localImageDefectENNReal ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (subInProof_77 E.toData (d + 1) m (d + 1))) := by
  classical
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  obtain ⟨h00Impl, h01Impl, h10Impl, h11Impl⟩ := castToFEq E hg v
  obtain ⟨s0, hs0⟩ := IsCoprimePadicValIntTheory.mulEqOne_21 (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) d
  have hu : (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := by omega
  have hX : idealMemAdjoin h.ω (BinaryForms.linearMulMatrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d) -
      ((Q : ℤ) + ((v : ℕ) : ℤ)) • idealMemAdjoin h.ω (BinaryForms.linearMulMatrix (0 : 𝓞 L) 1 d) =
      idealMemAdjoin h.ω (BinaryForms.linearMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
    rw [supportMonomialIdentity_12 Q v d, dimInProof_7, matrixSmulApplyEq_2, neg_smul, ← sub_eq_add_neg]
  refine TsubLeIffRightOfRealSubTheory.padicValIntBound_5 ℓ _ (idealMemAdjoin h.ω (BinaryForms.linearMulMatrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d))
    (idealMemAdjoin h.ω (BinaryForms.linearMulMatrix (0 : 𝓞 L) 1 d)) _ hu (idealMemAdjoin h.ω (toidealMvPowerSeries s0)) ?_
    (h.e _ (subInProof_77 E.toData (d + 1) (v ::ₘ m) d)) ?_ ?_ ?_ ?_ ?_
  ·
    have hO : BinaryForms.linearMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d = toidealMvPowerSeries (BinaryForms.linearMulMatrix (1 : ℤ) (-(Q : ℤ)) d) := by
      rw [supportMonomialIdentity_14]; simp
    rw [hX, ← polynomialIdentity_5, hO, ← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero _) (map_one _), matrixEqOne_12]
  · exact OrderHomClass.mono (h.e _) (submoduleSystemSubLe_2 E.toData (by omega) v)
  · rw [evalDistinctEqToF, evalDistinctEqToF, toFEqSupportMonomial_2, supportMonomialIdentity_6 E hg hQ hd ((Multiset.le_cons_self m v).trans hm),
      supportMonomialIdentity_6 E hg hQ hd hm]
  · rw [hX, evalDistinctEqToF, toFEqSupportMonomial_4]
    simp only [map_one, map_neg, map_natCast]
    change h.e _ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1)) ⊓
      SubmoduleSystem.Sub.comap (intMatrixCast ℚ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))) ⊥ = _
    rw [show intMatrixCast ℚ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) =
        idealMemAdjoin h.b (toF (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) from (toFCast h.ω h.b h.b_eq _).symm,
      toFEqSupportMonomial_2]
    have hb : SubmoduleSystem.Sub.comap (idealMemAdjoin h.b (BinaryForms.monomialRow ((Q : L), (1 : L)) (d + 1))) (⊥ : h.A.M.Sub (Unit × h.D)) =
        h.e _ (SubmoduleSystem.Sub.comap (BinaryForms.monomialRow ((Q : L), (1 : L)) (d + 1)) ⊥) := by
      rw [h.matrixSub, map_bot]
    rw [hb, ← map_inf]
    congr 1
    have hByIdentity_288 : E.toData.subalgebraMvPolynomial (-(Q : L), -(1 : L)) := by
      simpa using supportMonomialData_9 E hg hQ (neg_ne_zero.2 one_ne_zero : (-1 : L) ≠ 0)
    have hBc := comapSubmoduleIdentity_25 E.toData (α := (1 : L)) (β := -(Q : L)) hByIdentity_288 hcard
    rw [submoduleSystemSub_2 (by simp : ((Q : L), (1 : L)) ≠ 0) d]
    dsimp only
    rw [← hBc, SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_comm]
  · rw [evalDistinctEqToF, toFEqSupportMonomial_4]
    apply OrderHomClass.mono (h.e _)
    simp only [map_one, map_natCast]
    rw [comapSubmoduleIdentity_46 E.toData (d + 1) v m d, h00Impl, h01Impl]
    exact SubmoduleSystem.Sub.comapSubmoduleLeB _ _
  · rw [evalDistinctEqToF, toFEqSupportMonomial_4]
    apply OrderHomClass.mono (h.e _)
    simp only [map_zero, map_one]
    exact matrixLeAdd E.toData hcard 0 1


theorem sumEqPrimes_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.sumR + 1) (m : Multiset (Fin k))
    (hm : m ≤ multisetInProof E.toData) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = FiniteMassSubmoduleSystem.rank (h.e _ (subInProof_77 E.toData (d + 1) m (d + 1))) - FiniteMassSubmoduleSystem.rank (h.e _ (E.sections (d + 1))) ∧
      ∀ ℓ : Nat.Primes, h.A.localImageDefectENNReal ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (subInProof_77 E.toData (d + 1) m (d + 1))) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.localImageDefectENNReal ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.sections (d + 1))) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ => le_rfl, ?_, fun ℓ => ?_⟩
    · simp [multisetMapZeroEq]
    · simp [multisetMapZeroEq]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, hτ⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    have h01Impl := OrderHomClass.mono (h.e (Fin (d + 1)))
      (submoduleSystemSubLe_2 E.toData (e := d + 1) (N := d + 1) (m := m) (by omega) v)
    set Δ : ℝ := FiniteMassSubmoduleSystem.rank (h.e _ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))) -
      FiniteMassSubmoduleSystem.rank (h.e _ (subInProof_77 E.toData (d + 1) m (d + 1))) with hΔ
    have hValueNonneg_26 : 0 ≤ Δ := by rw [hΔ]; linarith [FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h01Impl]
    refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, fun ℓ => ?_⟩
    · show 0 ≤ c w + (if w = v then Δ else 0)
      split_ifs <;> linarith [hc0 w]
    · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v,
        if_pos (Finset.mem_univ v), hΔ]
      ring
    · have hstepImpl := supportMonomialBound_4 h E hg hQ hd ℓ v m hm
      have hsum : ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * (c w + if w = v then Δ else 0) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ +
            ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
          Finset.mem_univ, if_true]
        ring
      rw [hsum]
      have hq : ENNReal.ofReal ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc _ ≤ h.A.localImageDefectENNReal ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))) +
            ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w)) := by
            rw [← hq]; exact add_le_add le_rfl ENNReal.ofReal_add_le
        _ = (h.A.localImageDefectENNReal ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (subInProof_77 E.toData (d + 1) (v ::ₘ m) (d + 1))) +
            (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) := by
            rw [add_assoc]
        _ ≤ h.A.localImageDefectENNReal ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (subInProof_77 E.toData (d + 1) m (d + 1))) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) :=
            add_le_add hstepImpl le_rfl
        _ ≤ _ := hτ ℓ


theorem logLeSupportMonomial {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.sumR) :
    Real.log Q * (FiniteMassSubmoduleSystem.rank (E.toData.saturatedHullFamily e e) - FiniteMassSubmoduleSystem.rank (E.sections e)) ≤
      h.A.globalImageDefect (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.sections e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have hd : d + 1 ≤ 2 * E.sumR + 1 := by omega
  obtain ⟨c, hc0, hcs, hτ⟩ := sumEqPrimes_2 h E hg hQ hd (multisetInProof E.toData) le_rfl
  rw [multisetIdentity E.toData hd, h.hCardIdentity, h.hCardIdentity] at hcs
  rw [multisetIdentity E.toData hd] at hτ
  have hWBound : h.W.IsStepGenerated (E.sections (d + 1)) := by
    unfold BinaryForms.Data.sections
    exact BinaryForms.DetFinTwoValSuccTheory.submoduleSystemSub fun v =>
      SubmoduleSystem.GeneratedBy.map _ (BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => (E.fin v).2 _)
  have hw : h.A.IsStepGenerated (h.e _ (E.sections (d + 1))) := h.submoduleSystemFinrank _ hWBound
  have hE := h.deg.summable (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ hw
  have h1 : ∀ ℓ : Nat.Primes, ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v ≤
      h.A.localImageDefect ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.sections (d + 1))) := fun ℓ => by
    rw [ArithmeticGaussianGeometry.toRealIdentity]
    exact (ENNReal.ofReal_le_iff_le_toReal (ArithmeticGaussianGeometry.matrixDistinct ℓ hE)).1 (le_trans le_add_self (hτ ℓ))
  have hu : ∀ v : Fin k, (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := fun v => by omega
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v : Fin k =>
    (IsCoprimePadicValIntTheory.primesDivisibility (hu v)).toFinset with hs
  have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v : Fin k, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ := by
    intro v
    rw [IsCoprimePadicValIntTheory.logIdentity_5 (s := s) (u := (Q : ℤ) + ((v : ℕ) : ℤ)) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  have h3 : ∑ ℓ ∈ s, Real.log ℓ * h.A.localImageDefect ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.sections (d + 1))) ≤ h.A.globalImageDefect (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.sections (d + 1))) :=
    Summable.sum_le_tsum s (fun ℓ _ => mul_nonneg (differentiableOnEqExp ℓ) (by rw [ArithmeticGaussianGeometry.toRealIdentity]; exact ENNReal.toReal_nonneg))
      (ArithmeticGaussianGeometry.summableGtLog hE)
  have hcard : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.ω.index_nonempty
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard]
  calc Real.log Q * (FiniteMassSubmoduleSystem.rank (E.toData.saturatedHullFamily (d + 1) (d + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (d + 1))) * Fintype.card h.D
      = ∑ v, c v * Real.log Q := by rw [← Finset.sum_mul, hcs]; ring
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * h.A.localImageDefect ℓ (idealMemAdjoin h.ω (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (E.sections (d + 1))) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (differentiableOnEqExp ℓ)
    _ ≤ _ := h3

end LeConsSelfAddConsTheory
end ZeroFreeHalfPlane.Field

