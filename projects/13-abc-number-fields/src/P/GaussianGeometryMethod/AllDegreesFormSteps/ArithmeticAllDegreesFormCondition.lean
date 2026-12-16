import P.GaussianGeometryMethod.LiftsAndGenerators.Over
import P.GaussianGeometryMethod.LiftsAndGenerators.AffineHeight2
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod

def HeightTransferCondition_16 : Prop := NumberFieldPrimesCondition → NumberFieldCondition_3
def HeightTransferCondition_22 : Prop := NumberFieldExpCondition_2
def HeightTransferCondition : Prop := NumberFieldCondition_3 → HeightTransferImpl
def HeightTransferCondition_23 : Prop := ArithmeticAllDegreesFormCondition_12
def HeightTransferCondition_8 : Prop := TypCondition_2
def HeightTransferCondition_11 : Prop := SubmoduleDecCondition
def HeightTransferCondition_14 : Prop := SubmoduleFamCondition
def HeightTransferCondition_15 : Prop := SubmoduleElimCondition
def HeightTransferCondition_26 : Prop := NumberFieldCondition_3 → HeightTransferImpl → TypCondition_2 → SubmoduleFamCondition_2
def HeightTransferCondition_9 : Prop := NumberFieldCondition_3 → HeightTransferImpl → TypCondition_2 → SubmoduleDecCondition → SubmoduleCardCondition_7
def HeightTransferCondition_12 : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → PminInjectiveCondition
def HeightTransferCondition_13 : Prop := NumberFieldCondition_3 → TypCondition_2 → PminInjectiveCondition → SubmoduleTopCondition
def HeightTransferCondition_10 : Prop := NumberFieldCondition_3 → HeightTransferImpl → TypCondition_2 → SubmoduleLocCondition_2
def HeightTransferCondition_19 : Prop := SubmoduleLocCondition_4
def HeightTransferCondition_27 : Prop := NumberFieldCondition_3 → HeightTransferImpl → SubmoduleLocCondition_4 → SubgroupEquivCardCondition
def HeightTransferCondition_20 : Prop := HeightTransferImpl → SubgroupEquivCardCondition → SubgroupEquivCondition
def HeightTransferCondition_18 : Prop := PlaceMatrixCondition
def HeightTransferCondition_17 : Prop := TypCondition_2 → SubmoduleDecCondition → SubmoduleCondition_15
def TypConditionCardConditionCondition_2 : Prop := MetricSpaceDistCondition
def HeightTransferDepConditionCondition_5 : Prop := CardMembershipCardCondition
def ArithmeticAllDegreesFormCondition_35 : Prop := NumberFieldPrimesCondition → PrimesResCondition

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open scoped NumberField BigOperators
open NumberField Arithmetic.modularFormCard

namespace NumberFieldExpCondition_2

variable {F : Type} [Field F] [NumberField F]

theorem logNonneg_56 (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem maxPos_4 (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem logIffMax (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (maxPos_4 t)

theorem maxBound_14 {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (maxPos_4 a).le)

theorem mulLeAdd_4 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  unfold varLocalHeight
  rw [← Real.log_mul (maxPos_4 _).ne' (maxPos_4 _).ne']
  refine Real.log_le_log (maxPos_4 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (maxBound_14 (house_nonneg _))

theorem addLeMax_9 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ varLocalHeight x + varLocalHeight y + 1 := by
  unfold varLocalHeight
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (maxPos_4 _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (maxPos_4 _) (maxPos_4 _)).ne',
          Real.log_mul (maxPos_4 _).ne' (maxPos_4 _).ne']
    _ ≤ _ := by linarith

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := by
  unfold varLocalHeight
  push_cast
  simp only [house, map_neg, norm_neg]

theorem normHouse (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (logNonneg_56 _) (Nat.cast_nonneg _)

theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold normFinrank Arithmetic.intLogHeight varLocalHeight
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (maxPos_4 _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (normHouse (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem arithmeticLeMax {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : normFinrank x ≤ normFinrank y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold normFinrank Arithmetic.intLogHeight
  refine div_le_div_of_nonneg_right (Real.log_le_log (maxPos_4 _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem mulBoundInProof_99 (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    varLocalHeight (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold varLocalHeight
  rw [logIffMax, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem logFinrankNonneg : 0 ≤ logFinrank_2 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold logFinrank_2 cfInProof
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem sumLeLog {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, varLocalHeight (f i) ≤ X) : varLocalHeight (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((logIffMax _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold varLocalHeight
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (maxPos_4 _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem prodLeCard {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, varLocalHeight (f i) ≤ X) : varLocalHeight (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, varLocalHeight (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := mulBoundInProof_99 (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [mulLeAdd_4 (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end NumberFieldExpCondition_2

open NumberFieldExpCondition_2 in
theorem logNonnegMulBound : HeightTransferCondition_22 := by
  intro F _ _ x y
  exact ⟨logNonneg_3 x, finrankFinrankPosLe x, mulLeAdd_4 x y, addLeMax_9 x y, houseCanonicalEmbeddingEq x,
    fun hy hxy => arithmeticLeMax hy hxy, fun N X hX hN => mulBoundInProof_99 N hX hN,
    logFinrankNonneg, fun f X hX hf => ⟨sumLeLog f hX hf, prodLeCard f hf⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

section

open scoped NNReal BigOperators
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem mulGt_38 {g : Nat.Primes → ℝ} {X : ℝ} (h : PrimePadicValNatCondition g X) {k : ℝ}
    (hk : 0 ≤ k) : PrimePadicValNatCondition (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem arithmeticAllDegreesForm_51 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : PrimePadicValNatCondition g X) (hX : X ≤ X') :
    PrimePadicValNatCondition g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem oneBoundBoundedDegree : HeightTransferCondition := by
  intro mk A n S y y' hy hy'
  obtain ⟨xEqZero, ly, algebraMapIdentity_8⟩ := hy
  obtain ⟨closeInProof, hHy_3, hHy_2⟩ := hy'
  have hc := S.bGt.nonneg
  have hR : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
  have hη := S.hValuePos_2
  obtain ⟨hcol, hdist, hip⟩ := S.bGt.box.box y y' S.ratFuncSubmodule S.one_le xEqZero closeInProof ly hHy_3
  have D0Impl := A.valueNonneg_4 xEqZero
  have hSubtypeDistinct_4 := A.valueNonneg_4 closeInProof
  have hBoxIdentity_7 := A.valueNonneg_4 (xEqZero.box closeInProof)
  have differentiableOnEqExp : Real.log (2 * S.ratFuncSubmodule) ≤ 2 * S.ratFuncSubmodule :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hmgImpl : S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.lamBinEntropy := by
    calc S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.c₀ * S.ratFuncSubmodule * (2 * S.ratFuncSubmodule) := by gcongr
      _ = S.lamBinEntropy := by rw [SubReadSurjReadData.lamBinEntropy]; ring
  have hLeTransIdentity_16 : 0 ≤ S.lamBinEntropy := by rw [SubReadSurjReadData.lamBinEntropy]; positivity
  have hX : PrimePadicValNatCondition (fun ℓ => A.B.scalarColumnImage ℓ y y') (2 * S.TrdegOverCondition + S.lamBinEntropy) := arithmeticAllDegreesForm_51 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h8Impl : 0 < 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).hMulGt hdist (mulGt_38 hX (k := 8 * S.ratFuncSubmodule) (by positivity)) h8Impl
  have m₃ := (mk S).hMulGt hip (mulGt_38 hX (k := 4 * S.ratFuncSubmodule) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEntropy)) / (8 * S.ratFuncSubmodule * S.η) =
        2 * (2 * S.TrdegOverCondition + S.lamBinEntropy) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEntropy)) / (4 * S.ratFuncSubmodule * S.η) =
        2 * (2 * S.TrdegOverCondition + S.lamBinEntropy) / S.η := by
      field_simp
    rw [e₈, e₄, SubReadSurjReadData.lamBinEntropy_2, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have htrImpl : S.algebraicIndependentEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt h8Impl.le
    have hTraceIntermediateField : 0 ≤ S.algebraicIndependentEqZero := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.resInProof P y) (y := A.resInProof P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [RadialMetricAction.conePairing, SubmoduleMaskElimMaskData.resIdentity_3] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.resInProof P y) (A.resInProof P y') ^ 2 + S.algebraicIndependentEqZero ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ hTraceIntermediateField]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma sumIdentity_358 (S : SubReadSurjReadData A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma sumBound_26 (S : SubReadSurjReadData A n) (c : σ × Fin n → ℝ) :
    singleIdentityLeD S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  have step : singleIdentityLeD S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold singleIdentityLeD
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold cardEqT
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgleImpl : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgleImpl ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgleImpl hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sumIdentity_358 S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma powLeSum_4 (S : SubReadSurjReadData A n) (a b : σ × Fin n → ℝ≥0) :
    valuationLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := sumBound_26 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valuationLtOne
  by_cases h0 : 0 ≤ singleIdentityLeD S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma sumBound_107 (S : SubReadSurjReadData A n) (a : σ × Fin n → ℝ≥0) :
    valuationLtOne S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.hValueNonneg_3
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : valuationLtOne S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (powLeSum_4 S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma valueEqZero_808 (S : SubReadSurjReadData A n) (a : σ × Fin n → ℝ≥0) : valuationLtOne S a a = 0 := by
  simp [valuationLtOne, singleIdentityLeD]

theorem sumBound_35 : HeightTransferCondition_23 := fun S _ _ _ a b =>
  ⟨powLeSum_4 S a b, sumBound_107 S a, valueEqZero_808 S a⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework RadialMetricAction

theorem hyHR : HeightTransferCondition_26 := by
  intro parInProof_21 hTr hEvalGtElim A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := parInProof_21 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.cardInProof_4 (L.and (L.and hR hR') (hTr S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.resInProof P y) (S.mvPolynomialEqAeval w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.resInProof P y') (S.mvPolynomialEqAeval w b P E) ≤ e' := h2.2 E hE
  have heImpl : 0 ≤ e' := dist_nonneg.trans d2
  have hL := hEvalGtElim S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, charZeroSubEqZero, hgam⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.finrankBound P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have hENNRealGt : ArithmeticProofFramework.totalRank ((A.finrankBound P).M.Sub Unit) = 1 := (A.finrankBound P).mass
  have sqrtLog_7 : |radius y - valuationLtOne S a 0| ≤ e := by
    rw [← A.resIdentity_3 P y, ← hna]
    exact (key _ _).trans d1
  have spanUniv_33 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.mvPolynomialEqAeval w u P E).firstMoment = 0 →
      dist (A.resInProof P x) (S.mvPolynomialEqAeval w u P E) ≤ c → |x.firstMoment| ≤ c := fun x c u hu hx => by
    have t := L2Filtration.subLeDist_2 hENNRealGt (A.resInProof P x) (S.mvPolynomialEqAeval w u P E)
    rw [A.resIdentity_2, hu, sub_zero] at t
    exact t.trans hx
  have hymImpl := spanUniv_33 y e a charZeroSubEqZero d1
  have hMIdentity_2 := spanUniv_33 y' e' b hmb d2
  have evalBoundInProof : dist (A.resInProof P y) (A.resInProof P y') ≤ dist y y' := by
    simpa using (A.distBound_3 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, sqrtLog_7, hymImpl⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.resInProof P y) (A.resInProof P y') (S.mvPolynomialEqAeval w a P E) (S.mvPolynomialEqAeval w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have hMatrixBoundIdentity_2 := A.matrixBound_4 P y y'
    rw [L2Filtration.matrixIdentity_23 (show ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric), ← hgam]
    have i1Impl := matrixLeDist_2 (A.resInProof P y) (A.resInProof P y') (S.mvPolynomialEqAeval w b P E)
    have i2Impl := matrixLeDist_2 (S.mvPolynomialEqAeval w b P E) (A.resInProof P y) (S.mvPolynomialEqAeval w a P E)
    rw [matrixIdentity (S.mvPolynomialEqAeval w b P E) (A.resInProof P y), matrixIdentity (S.mvPolynomialEqAeval w b P E) (S.mvPolynomialEqAeval w a P E), hnb] at i2Impl
    rw [A.resIdentity_3] at i1Impl
    have hg : 0 ≤ valuationLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.resInProof P y') (S.mvPolynomialEqAeval w b P E) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valueNonneg _)
    have prodEqMul : valuationLtOne S b 0 * dist (A.resInProof P y) (S.mvPolynomialEqAeval w a P E) ≤ e * valuationLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have maxLeMaxRightMap : e' * radius y ≤ e' * (valuationLtOne S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 sqrtLog_7).2]) heImpl
    have hprodImpl : |y.firstMoment * y'.firstMoment| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul hymImpl hMIdentity_2 (abs_nonneg _) ((abs_nonneg _).trans hymImpl)
    have j1Impl := abs_le.1 i1Impl
    have j2Impl := abs_le.1 i2Impl
    have hValuationSubringGtPowerSeries := abs_le.1 hprodImpl
    rw [abs_le]
    constructor <;> nlinarith [j1Impl.1, j1Impl.2, j2Impl.1, j2Impl.2, hValuationSubringGtPowerSeries.1, hValuationSubringGtPowerSeries.2]
  · have hc : A.resInProof P y.shiftByNegFirstMoment = (A.resInProof P y).shiftByNegFirstMoment := by
      rw [show y.shiftByNegFirstMoment = y.shift (-y.firstMoment) from rfl, A.resIdentity_9, ← A.resIdentity_2 P y]
      rfl
    have hz : (S.mvPolynomialEqAeval w a P E).shiftByNegFirstMoment = S.mvPolynomialEqAeval w a P E := by
      rw [show (S.mvPolynomialEqAeval w a P E).shiftByNegFirstMoment = (S.mvPolynomialEqAeval w a P E).shift (-(S.mvPolynomialEqAeval w a P E).firstMoment) from rfl, charZeroSubEqZero,
        neg_zero]
      simp
    rw [← A.resIdentity_3 P y.shiftByNegFirstMoment, hc, ← hna, ← hz]
    exact (key _ _).trans ((L2Filtration.distBound_2 hENNRealGt _ _).trans d1)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

theorem triDistTriangle : TypConditionCardConditionCondition_2 := by
  intro X _ _ _ y z r e hr hd tendstoGtAtTop he
  have triImpl : radius y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [integrableOnEqIoi, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - radius y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - radius y), sq_nonneg (e ^ 2 / r)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
