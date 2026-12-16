module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.SupportMonomialMatrixMatrix2
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ELeHeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ELeMul
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ActIdentity
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ExistsAlgebraMapMatrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctIdentity
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddNeTopNeTopOfLeNeTop
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

namespace ToRealSumHousePowTheory

theorem supportMonomialIdentity_5 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (BinaryForms.monomialRow x e).map φ = BinaryForms.monomialRow (φ x.1, φ x.2) e := by
  ext i j
  simp [BinaryForms.monomialRow, map_mul, map_pow]

theorem toFInProof_4 (q : valuationSubringInProof L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.IsStepGenerated X)
    (t : Matrix κ' κ (𝓞 L)) :
    FiniteMassSubmoduleSystem.rank (X.map (toF t)) - FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.detEqFromCols q).rankLeMinpoly t X).toReal := by
  have hle := (h.res q).polynomialIdentityBound t X
  have hc := (h.res q).matrixSub_3 t X
  have hE : h.A.globalImageDefectENNReal (idealMemAdjoin h.ω t) (h.e κ X) ≠ ∞ := ArithmeticGaussianGeometry.summableFinrankNe _ (h.submoduleSystemFinrank _ hX)
  have hNeInProof : (h.detEqFromCols q).rankLeMinpoly t X ≠ ∞ := by
    have h1 := h.matrixIdentity_85 q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at h1
    exact ne_top_of_le_ne_top (ArithmeticGaussianGeometry.matrixDistinct (ℓ := q.1.P) hE) h1
  rw [← (h.res q).finrankBoundPolynomialIdentity (X.map (toF t))]
  have heq : FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M) ((h.res q).red (X.map (toF t))) -
      FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) =
      ((h.A.res q.1.P).M.rel ((h.res q).red (X.map (toF t))) (((h.res q).red X).map (t.map q.1.ι))).toReal := by
    rw [FiniteMassSubmoduleSystem.relIdentity_4, RealValuedLattice.rel, inf_eq_right.2 hle, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
  rw [heq]
  exact ENNReal.toReal_mono hNeInProof hc

theorem toRealLeCard {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.IsStepGenerated X)
    (t : Matrix κ' κ (𝓞 L)) (s : Finset (valuationSubringInProof L)) :
    ∑ q ∈ s, ((h.detEqFromCols q).rankLeMinpoly t X).toReal * h.logCard q ≤
      h.A.globalImageDefect (idealMemAdjoin h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE : h.A.globalImageDefectENNReal (idealMemAdjoin h.ω t) (h.e κ X) ≠ ∞ := ArithmeticGaussianGeometry.summableFinrankNe _ (h.submoduleSystemFinrank _ hX)
  have hSLeUniv : ∀ P : Nat.Primes, ∑ q ∈ s.filter (fun q => q.1.P = P), ((h.detEqFromCols q).rankLeMinpoly t X).toReal ≤
      h.A.localImageDefect P (idealMemAdjoin h.ω t) (h.e κ X) := by
    intro P
    have h1 := h.matrixIdentity_85 P (s.filter (fun q => q.1.P = P)) (fun q hq => (Finset.mem_filter.1 hq).2) t X
    have hNeInProof : h.A.localImageDefectENNReal P (idealMemAdjoin h.ω t) (h.e κ X) ≠ ∞ := ArithmeticGaussianGeometry.matrixDistinct (ℓ := P) hE
    have hfin : ∀ q ∈ s.filter (fun q => q.1.P = P), (h.detEqFromCols q).rankLeMinpoly t X ≠ ∞ := fun q hq =>
      ne_top_of_le_ne_top hNeInProof (le_trans (Finset.single_le_sum (f := fun q => (h.detEqFromCols q).rankLeMinpoly t X)
        (fun _ _ => bot_le) hq) h1)
    rw [ArithmeticGaussianGeometry.toRealIdentity, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono hNeInProof h1
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have htermImpl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.localImageDefect ℓ (idealMemAdjoin h.ω t) (h.e κ X) := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) (by rw [ArithmeticGaussianGeometry.toRealIdentity]; exact ENNReal.toReal_nonneg)
  calc ∑ q ∈ s, ((h.detEqFromCols q).rankLeMinpoly t X).toReal * h.logCard q
      = ∑ P ∈ s.image (fun q => q.1.P), ∑ q ∈ s.filter (fun q => q.1.P = P),
          ((h.detEqFromCols q).rankLeMinpoly t X).toReal * h.logCard q :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm
    _ = ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) *
          (∑ q ∈ s.filter (fun q => q.1.P = P), ((h.detEqFromCols q).rankLeMinpoly t X).toReal) / Fintype.card h.D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hP := (Finset.mem_filter.1 hq).2
        simp only [Ext.logCard, hP]
        ring
    _ ≤ ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.localImageDefect P (idealMemAdjoin h.ω t) (h.e κ X) /
          Fintype.card h.D := by
        refine Finset.sum_le_sum fun P _ => ?_
        gcongr
        exact hSLeUniv P
    _ = (∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.localImageDefect P (idealMemAdjoin h.ω t) (h.e κ X)) /
          Fintype.card h.D := (Finset.sum_div _ _ _).symm
    _ ≤ h.A.globalImageDefect (idealMemAdjoin h.ω t) (h.e κ X) / Fintype.card h.D := by
        gcongr
        exact (ArithmeticGaussianGeometry.summableGtLog hE).sum_le_tsum _ (fun ℓ _ => htermImpl ℓ)

theorem logBound_85 {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have hLe_53 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have hsq2 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have differentiableOnEqExp : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [hsq2]; exact Real.log_le_log (by positivity) hsq
  have hLogNonneg : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) differentiableOnEqExp hLogNonneg (by positivity)

theorem logBound_9 {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have hAlgebraMapNeZero : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have hcnImpl : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg hcnImpl hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hAlgebraMapNeZero hn2) hcnImpl
  have hAddIdentity_41 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right hAddIdentity_41 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have b1Impl : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have b2Impl : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have hnl0 : 0 ≤ n * l := mul_nonneg (by linarith) hAlgebraMapNeZero
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end ToRealSumHousePowTheory

namespace ToRealSumHousePowTheory

theorem existsHspanMax : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.sumR → -h.onePoint (E.saturatedHullFamily e e) ≤ heightLog h c E Hp := by
  obtain ⟨c1, hc1, hcomImpl⟩ := eLeAdd h
  obtain ⟨c2, hc2Impl, hspanImpl⟩ := eLeHeightLog h
  obtain ⟨c3Impl, hc3, hgam⟩ := eLeMul h
  refine ⟨c1 + c2 + 2 * max 1 c3Impl, by linarith [le_max_left (1 : ℝ) c3Impl],
    fun {k} E Hp hHp e he1 he2Impl => ?_⟩
  have a1 := hcomImpl E e he1 he2Impl
  have a2 := hspanImpl E e he1 he2Impl
  have a3 := hgam E e he1 he2Impl
  have hR : (0 : ℝ) ≤ 2 * (E.sumR : ℝ) + 1 := by positivity
  have a4Impl : (2 * (E.sumR : ℝ) + 1) * -h.onePoint (E.sections e) ≤ (2 * (E.sumR : ℝ) + 1) * heightLog_2 h c3Impl E :=
    mul_le_mul_of_nonneg_left a3 hR
  have ackBound_2 := heightLogBound_2 h (c := c3Impl) E hHp
  have b1Impl := heightLogBound h hc1 E hHp
  have b2Impl := heightLogBound h hc2Impl E hHp
  rw [← heightLogIdentity, ← heightLogIdentity]
  linarith

end ToRealSumHousePowTheory

theorem sumMemSupportMonomial : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.sumR → ∀ s : Finset (valuationSubringInProof L),
      ∑ q ∈ s, (FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) -
        FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.saturatedHullFamily e e)).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e))) * h.logCard q ≤
        heightLog h c E Hp := by
  obtain ⟨algebraMapInProof, hAlgebraMapLeT, hreg⟩ := DualBasisDualBasisFlipDualBasisTheory.existsAlgebraMapMatrix h
  obtain ⟨ofNatCond, hc4Impl, hneg⟩ := ToRealSumHousePowTheory.existsHspanMax h
  have hd0Impl : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hAlgebraMapNonneg : 0 ≤ Real.log algebraMapInProof := Real.log_nonneg hAlgebraMapLeT
  refine ⟨2 * Real.log algebraMapInProof + 8 * Real.log (Fintype.card h.D) + 10 + ofNatCond, by linarith,
    fun {k} E p Hp _ hHp h1 h2 e he1 he2Impl s => ?_⟩
  have hw : h.W.IsStepGenerated (E.saturatedHullFamily e e) := (E.toData.submoduleSystem_2 (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := BinaryForms.monomialRow p e
  have htF : (toF t : Matrix Unit (Fin e) L) = BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, BinaryForms.monomialRow]
  have hcol : ∑ q ∈ s, (FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) -
        FiniteMassSubmoduleSystem.rank (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.saturatedHullFamily e e)).map (BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e))) * h.logCard q ≤
      h.A.globalImageDefect (idealMemAdjoin h.ω t) (h.e (Fin e) (E.saturatedHullFamily e e)) / Fintype.card h.D := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (ToRealSumHousePowTheory.toRealLeCard h (E.saturatedHullFamily e e) hw t s)
    have hwt : 0 ≤ h.logCard q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have hCardIdentity_60 : t.map q.1.ι = BinaryForms.monomialRow (q.1.ι p.1, q.1.ι p.2) e := ToRealSumHousePowTheory.supportMonomialIdentity_5 _ p e
    have hq := ToRealSumHousePowTheory.toFInProof_4 h q (E.saturatedHullFamily e e) hw t
    rw [htF, hCardIdentity_60] at hq
    exact mul_le_mul_of_nonneg_right hq hwt
  have hLeMaxRightIdentity_3 : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have logMax_18 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, BinaryForms.monomialRow]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have valuationCondition_92 := hreg t _ logMax_18
  have hNpos : 0 < algebraMapInProof * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have hvImpl := h.toExt.subLeToF (E.saturatedHullFamily e e) hw t hNpos valuationCondition_92
  rw [htF] at hvImpl
  have hk : h.W.IsStepGenerated (E.saturatedHullFamily e e ⊓ (⊥ : h.W.M.Sub Unit).comap (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) :=
    SubmoduleSystem.GeneratedBy.inf hw (SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.bot _))
  have hK := h.toExt.valueNonpos_2 _ hk
  have hI := h.toExt.valueNonpos_2 _ (SubmoduleSystem.GeneratedBy.map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e) hw)
  have hlg : FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ FiniteMassSubmoduleSystem.rank (⊤ : h.W.M.Sub Unit) := FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
      _ = 1 := by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, h.W.mass]; simp
  have hLogBound_38 : Real.log (algebraMapInProof * (Hp : ℝ) ^ (e - 1)) = Real.log algebraMapInProof + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have hLogEqLogNonneg_10 : 0 ≤ Real.log (algebraMapInProof * (Hp : ℝ) ^ (e - 1)) := by
    rw [hLogBound_38]; have := Real.log_nonneg hLeMaxRightIdentity_3; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at hvImpl
  push_cast at hvImpl
  have hR0Impl : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have expInProof_149 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have torsionPoints_2 : (e : ℝ) ≤ 2 * E.sumR := by exact_mod_cast he2Impl
  have hHouse_3 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, hLeTransIdentity_16⟩ := ToRealSumHousePowTheory.logBound_85 torsionPoints_2 hHouse_3 hR0Impl expInProof_149
  have hmgImpl : lamBinEntropy (e + 1) ≤ 2 * ((E.sumR : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1))) := by
    unfold lamBinEntropy; push_cast; exact hLeTransIdentity_16
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.sumR : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have hLogEqLogNonneg_47 : 0 ≤ Real.log Hp := Real.log_nonneg hLeMaxRightIdentity_3
  have hBallMembership_9 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.sumR : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem hLogEqLogNonneg_47
  have hSizeIdentity_2 : FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) *
      Real.log (algebraMapInProof * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (algebraMapInProof * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg hLogEqLogNonneg_10
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.sumR : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) hd0Impl
  have hMulLeMulOfNonnegLeftIdentity_2 : Real.log algebraMapInProof + 2 * ((E.sumR : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.sumR : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)))) +
      4 * ((E.sumR : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      heightLog h (2 * Real.log algebraMapInProof + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [heightLogEqAdd]
    unfold mLeLog
    exact ToRealSumHousePowTheory.logBound_9 (by linarith) hℓ (heightNonneg_2 h E) hAlgebraMapNonneg hd0Impl hLogEqLogNonneg_47
  have hX := hneg E Hp hHp e he1 he2Impl
  rw [← heightLogIdentity]
  linarith [hLogBound_38]

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory
