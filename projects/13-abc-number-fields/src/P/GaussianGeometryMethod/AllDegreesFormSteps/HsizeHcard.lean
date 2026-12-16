import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}

private theorem completionIdentityPos (hU : L.FieldIdentitySubmatrixCondition) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  linarith [hU.size.2.2.2]

private theorem oneLeLam_4 (hU : L.FieldIdentitySubmatrixCondition) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.arithmeticAllDegreesFormLe.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := completionIdentityPos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem logNonneg_7 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.logInProof := by
  unfold LiftData.logInProof
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [oneLeLam_4 hU])) (Nat.cast_nonneg _)

private theorem logInProof_31 (hU : L.FieldIdentitySubmatrixCondition) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.SubringLamCondition z a (L.S.κ * D + k' * L.logInProof) k := by
  refine ⟨hcard, hbig, ha, ?_, hk⟩
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hJImpl := oneLeLam_4 hU
  have hValueNonneg_22 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have hLeRflIdentity : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hValueNonneg_22 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.logInProof ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold LiftData.logInProof
    have hInfinitePlaceIdentity_2 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hLeRflIdentity hInfinitePlaceIdentity_2.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold LiftData.top
  nlinarith [mul_le_mul_of_nonneg_left hSigma hl]

private theorem cardLePow_24 (order : RankInjOnCondition) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (cardIffValuationIdentity (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem unfoldLinearIndependentUniqueIffGt (P : A.PrImpl) : MatrixCondition_2 P (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) := by
  unfold MatrixCondition_2 OrthonormalCondition
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem singleInProof_25 (j : Fin n) :
    cardIffValuationIdentity (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [cardIffValuationIdentity]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [cardIffValuationIdentity, h', h]

private theorem mulGt_69 (basic : BaseLiftCondition) (basicInProof_2 : MatrixConditionCondition_2) (hU : L.FieldIdentitySubmatrixCondition)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.CosSinDistCondition (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (basicInProof_2 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) (fun _ => 0) 0 0).1
        unfoldLinearIndependentUniqueIffGt
    exact ((basicInProof_2 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := completionIdentityPos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← singleInProof_25] at hl
    unfold LiftData.CosSinDistCondition
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := logNonneg_7 hU
    push_cast
    linarith

private theorem mulGt_47 (basic : BaseLiftCondition) (basicInProof_2 : MatrixConditionCondition_2) (hU : L.FieldIdentitySubmatrixCondition)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.idealMvPowerSeries) (hδ : δ ≠ 0)
    (differentiableOnEqExp : normFinrank δ ≤ L.J) :
    L.CosSinDistCondition (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := mulGt_69 basic basicInProof_2 hU hB m hm
  have hx := completionIdentityPos hU
  have hdetImpl : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((basicInProof_2 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [hdetImpl]; exact hδ) (by rw [hdetImpl]; exact differentiableOnEqExp)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.idealMvPowerSeries)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem houseBasic : CardConditionCondition_13 := by
  intro house basic differentiableIdentity order atTopAlgebraMap mvPolynomialInProof_4 basicInProof_2 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh hHahnSeriesIdentity hOneIdentity_12 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := completionIdentityPos hU
  have hJImpl := oneLeLam_4 hU
  have hY0Impl : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) hHahnSeriesIdentity
  have differentiableOnEqExp : normFinrank δ ≤ L.J := (house δ δ).2.1.trans hlh
  have hcnt := hR.logLeFinrank
  have hW := mulGt_47 basic basicInProof_2 hU hB (by omega) m hmn δ hδ differentiableOnEqExp
  have hbig : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.factorialBound l
    · change L.x ≤ 3 * L.x
      linarith
  have hCardEqFinrank : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hLeTransIdentity_29 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have hInfinitePlaceEqFinrank : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hok : L.SubringLamCondition (Sum.elim z fun _ : Unit => 3 * L.x) (cardIffValuationIdentity (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.logInProof) (c + 2) :=
    logInProof_31 hU _ _ _ _ _ (by omega) hbig (cardLePow_24 order _ hLeTransIdentity_29 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have hFinitePlaceEqLog := ((basicInProof_2 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 hok hW
  have algebraMapInProof_147 : L.MatrixAlgCondition (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine atTopAlgebraMap L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, hF1Impl, hMap_2⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact hF1Impl l
    · rw [hMap_2 β]
      simp
  have hAddLeFoldl : L.ParWidthFactorialBoundTestData (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨hCardEqFinrank, hbig, hLeTransIdentity_29, hInfinitePlaceEqFinrank, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := mvPolynomialInProof_4 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) hAddLeFoldl hm1 algebraMapInProof_147
    hHahnSeriesIdentity hOneIdentity_12 hFinitePlaceEqLog
  have hrows : (inlInr_4 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold LiftData.CosSinDistCondition at hg
  rw [hrows] at hg
  have hdetImpl : (Matrix.of fun b b' : Unit => natDegreeIdentity (fun b => inlInr_4 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, natDegreeIdentity, Fintype.sum_sum_type, inlInr_4]
  have hMulMemAdjoin :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have hLogIdentity_166 := logInProof_31 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (cardIffValuationIdentity (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) hbig
    (cardLePow_24 order _ (fun β => hLeTransIdentity_29 _) hMulMemAdjoin) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := differentiableIdentity L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b))
    (cardIffValuationIdentity (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ hLogIdentity_166 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_4])
    (by rw [hdetImpl]; exact hδ)
    (by rw [hdetImpl]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      cardIffValuationIdentity (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = cardIffValuationIdentity (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [cardIffValuationIdentity]
    · simp [cardIffValuationIdentity, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.CosSinDistCondition (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold LiftData.CosSinDistCondition
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := logNonneg_7 hU
    push_cast
    linarith
  have hupd : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have hUpdateEqBy : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((basicInProof_2 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_4]) hbig (by omega) hupd
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

private theorem arithmeticAllDegreesForm_14 {𝒜 : Type} (Z : 𝒜 → submoduleInProof_16) : subalgebraMvPolynomial Z Z 0 := by
  simp [subalgebraMvPolynomial, ResidueGeometry.eventProbability]

private theorem rowGt_2 {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) :
    TopBotCondition (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (IntMetricSpaceMulActionDepClass.int α))
      (fun _ : Unit => K.mvPolynomialIffEval σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [natDegreeIdentity, RealDepData.mvPolynomialIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem pderivEqAeval_3 (typCondition_2 : TypCondition_2) (lamInProof_85 : SubmoduleDecCondition) (lamInProof_84 : DepMatrixDepCondition) {A : SubmoduleMaskElimMaskData}
    {n : ℕ} {K : RealDepData A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]
    (Z : σ × K.C → submoduleInProof_16) (z : σ → ℝ) (elimInProof_171 : LocMeasureCondition Z (K.filterInProof_4 z) 0)
    (hsize : ∀ α, K.CardNatAbsCondition (IntMetricSpaceMulActionDepClass.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.FamIsClosedIInterData (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.erImpl 90 * K.lam * K.J)) y ∧
      K.S.EvalGtNcardCondition (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.MatrixConditionZModCondition P Z (K.mvPolynomialIffEval σ) (Pi.single i t) y ((t : ℝ) * K.erImpl 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : LocMeasureCondition (fun I => Z (α, I)) (fun I => z α + cardInProof_18 K.x I) 0 :=
    Arithmetic.E.elimInr.unfoldMeasure Z (K.filterInProof_4 z) 0 elimInProof_171 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, hlab, hD⟩, B, hB, hrep⟩ := hK.one (IntMetricSpaceMulActionDepClass.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, hRangeEqBy_5, hHdist_2, hyDImpl, hdist⟩ := A.supportMonomialLeDist hfin hlab.existsComputableEffectiveCase t
  refine ⟨y, ⟨hRangeEqBy_5, hHdist_2, hyDImpl.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP logHeightInProof_8 => ?_⟩
  have hframe : MatrixCondition_2 P (K.mvPolynomialIffEval σ) := ((lamInProof_84 K).1 σ).frame P
  have h1 : K.S.MatrixConditionZModCondition P Z (fun _ : Unit => K.mvPolynomialIffEval σ α) (Pi.single ((), j) 1) y₁ (K.erImpl 90)
      (100 * K.π) := by
    have := (lamInProof_85 K.S P _ _ _ _ _ _ hP (hrep P hP logHeightInProof_8)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (arithmeticAllDegreesForm_14 _) (rowGt_2 K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (lamInProof_85 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (lamInProof_85 K.S P _ _ _ _ _ _ hP h2).isOpenMemTarget y ((t : ℝ) * K.erImpl 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (typCondition_2 K.S P (K.mvPolynomialIffEval σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE

private theorem smallBound {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hN : K.LamLowDepData) {b : Bool} {z : ℝ}
    (h : K.CardNatAbsCondition b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, hValueNonneg_30, hLogLeAbcStatement, hW, hW2Impl, hx⟩ := hN.logDetEqMax
  have hJImpl := hN.valuePos_3
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.powBoundInProof_20 hJImpl.le (by norm_num)
  have relIndexInProof_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self hJImpl.le (hN.oneLeLam 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.realInProof_2 := by simpa [RealDepData.CardNatAbsCondition] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.realInProof_5 + i * K.L := by
      simpa [RealDepData.CardNatAbsCondition] using h
    have hL := hN.valuePos_8
    have hSMembership_4 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have hiL : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right hSMembership_4 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.powIdentity_14, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left hJImpl.le (hN.powStrictBound_2 12) (hN.relLe (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have hPowEqDivNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJImpl.le (hN.powStrictBound_2 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem affineHeightEqSum {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.affineHeightImpl z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [RealDepData.affineHeightImpl, Ultralimits.eNNRealLeMetric, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem hsizeHcard_2 : HeightTransferCondition_7 := by
  intro parInProof_21 typCondition_2 lamInProof_85 hclosedInProof lamInProof_84 A n K hK σ _ _ _ Z z a elimInProof_171 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    pderivEqAeval_3 typCondition_2 lamInProof_85 lamInProof_84 hK Z z elimInProof_171 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with hXIdentity_2
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with hSubmoduleConditionEqMaxSubmodule
  have idealAbsNorm_17 : N ≤ K.Q ^ 16 := by
    rw [hXIdentity_2, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.addBound_6
  have hPowIdentity_183 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast idealAbsNorm_17
  have hSizeLePow : 1 ≤ K.ρ₁ := hN.cardGt_2.2.1
  have hk : 1 ≤ K.k := (hN.oneLePow 122).trans hN.nodes.1
  have hLeMulOfPosLeftIdentity_2 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have realInProof_33 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ idealAbsNorm_17
      _ = K.Q ^ 45 * K.ρ₁ := by rw [hSubmoduleConditionEqMaxSubmodule]; ring
      _ ≤ K.ρ₀ := hN.cardGt_2.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.oneLePow 28) hSizeLePow
    have hQ := hN.hLe_4
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [hSubmoduleConditionEqMaxSubmodule, this]
    nlinarith
  have hJImpl := hN.valuePos_3
  have hL := hN.lamStrictBound
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.erImpl 90 * K.lam * K.J
    with hCEqAdd
  have hMulIdentity_73 : ∀ i, A.FamIsClosedIInterData R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have hSLeMul_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEntropy) =
      K.affineHeightImpl z a + (∑ i, (a i : ℝ)) * (K.erImpl 90 * K.lam * K.J) + N * K.S.lamBinEntropy := by
    rw [affineHeightEqSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [hCEqAdd, mul_add]
    rfl
  have hmgImpl : (N : ℝ) * K.S.lamBinEntropy ≤ K.J := by
    calc (N : ℝ) * K.S.lamBinEntropy ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.lamBinEntropy (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (hPowIdentity_183.trans (hN.relLe (by norm_num)))
            (div_nonneg hJImpl.le (hN.powStrictBound_2 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.powStrictBound_2 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have hLamEqBy_18 : (∑ i, (a i : ℝ)) * (K.erImpl 90 * K.lam * K.J) ≤ K.erImpl 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.erImpl 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.erImpl 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.valuePos_4 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.erImpl 90) * K.lam * K.J := by ring
      _ = K.erImpl 62 * K.lam * K.J := by rw [hN.powIdentity_4 (by norm_num : 90 = 62 + 28)]
  have hLogIdentity_14 : 100 * K.erImpl 62 ≤ K.erImpl 60 := hN.mulBoundInProof_6 (by norm_num)
  have hmarkedImpl : (100 : ℝ) ≤ K.lam := by
    have := hN.powLeF (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.powBoundInProof_15
  have hLeRflIdentity_3 : 1 ≤ K.erImpl 60 := hN.oneBound_7 le_rfl
  have formalMultilinearSeries_3 : 100 * K.J ≤ K.erImpl 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.erImpl 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this hJImpl.le
  have hDEqRange : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEntropy) ≤ K.affineHeightImpl z a + K.erImpl 60 * K.lam * K.J := by
    have h1 : 100 * (K.erImpl 62 * K.lam * K.J) ≤ K.erImpl 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right hLogIdentity_14 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [hSLeMul_2]
    linarith
  have htermImpl : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.addBoundPowPosLe
    obtain ⟨hz0Impl, hz2⟩ := smallBound hN (hsize i.1)
    have hκ := K.S.hValueNonneg_3
    exact mul_le_mul (mul_le_mul hj hN.zilberPinkHeightsIdentity.2 hκ hN.starPos.le) hz2 hz0Impl (by positivity)
  have affineHeightFinsupp : K.affineHeightImpl z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [affineHeightEqSum]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htermImpl i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.starPos; positivity)
  have hPowBound_73 : K.affineHeightImpl z a + K.erImpl 60 * K.lam * K.J ≤ K.D₁ := by
    have hOneIdentity_13 : K.erImpl 60 ≤ K.lam := (hN.powLePowOfLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have pointsInProof_17 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.powLeF (by norm_num)
    have h1 := hN.oneLeLam 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.erImpl 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right hOneIdentity_13 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.cardGt_2.2.2.1
    nlinarith
  have hByIdentity_95 : K.D₁ ≤ K.D₀ := by
    have hLeTransIdentity_24 : 0 ≤ K.D₁ := le_trans (by positivity) hN.cardGt_2.2.2.1
    have hValueEqZero_15 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left hLeTransIdentity_24 hValueEqZero_15).trans hN.nodes.2.2.1
  have hMaxBound_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEntropy) ≤ K.S.TrdegOverCondition := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.oneLeLam 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.valuePos_12.le h1
    linarith [hN.low.2.1]
  have isLtInProof_6 : N * R ≤ K.S.ratFuncSubmodule :=
    (realInProof_33.trans hLeMulOfPosLeftIdentity_2).trans ((Nat.le_mul_of_pos_left _ (hN.oneLePow 200)).trans hN.low.1)
  have hDepGtIdentity : K.S.EvalGtNcardCondition (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => MatrixCondition_2 P (K.mvPolynomialIffEval σ) ∧
      ∀ i, K.S.MatrixConditionZModCondition P Z (K.mvPolynomialIffEval σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.erImpl 90 + 2)
        (100 * K.π) := by
    have := (parInProof_21 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (parInProof_21 K.S).mono this le_rfl fun P _ hP =>
      ⟨((lamInProof_84 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨hSingle_5, hSingle_6, hxD⟩, hSingle_7⟩ := hclosedInProof K.S Z (K.mvPolynomialIffEval σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.erImpl 90 + 2) (100 * K.π) _ hMulIdentity_73 isLtInProof_6 hMaxBound_2 hDepGtIdentity
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at hSingle_7
  have hErrBound : ∑ i, ((a i : ℝ) * K.erImpl 90 + 2 + K.S.algebraicIndependentEqZero) ≤ K.erImpl 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.erImpl 90 + 2 + K.S.algebraicIndependentEqZero) =
        (∑ i, (a i : ℝ)) * K.erImpl 90 + N * (2 + K.S.algebraicIndependentEqZero) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← hXIdentity_2]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.erImpl 90 ≤ K.erImpl 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.valuePos_4 90).le).trans_eq
        (hN.powIdentity_4 (by norm_num : 90 = 62 + 28))
    have hOneBound_25 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ hSizeLePow)).trans hN.cardGt_2.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast hOneBound_25)
    have h6Impl := hN.cardGt_2.2.2.2
    have hPowIdentity_130 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.relLe (by norm_num)
    have htrImpl : 0 ≤ K.S.algebraicIndependentEqZero := Real.sqrt_nonneg _
    have hPowBound_4 : (N : ℝ) * (2 + K.S.algebraicIndependentEqZero) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul hPowIdentity_183 (by linarith [hN.oneBound_26]) (by positivity) (hN.powStrictBound_2 16).le
    have := hN.valuePos_4 62
    linarith
  have hByIdentity_2 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.lamBinEntropy_2 ≤ K.μ := by
    have hμ := hN.valueNonneg_10
    have hAlgebraMapNeZero := hN.lamBinEntropy_2.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right hPowIdentity_183 (div_nonneg hμ (hN.powStrictBound_2 20).le)).trans_eq
        (hN.powIdentity_15 K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.powBoundInProof_20 hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 16 * K.S.lamBinEntropy_2 := mul_le_mul_of_nonneg_right hPowIdentity_183 hAlgebraMapNeZero
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.powLeF (by norm_num)
    have h5 := hN.lamBinEntropy_2.2.1
    have h6Impl : 100 * ((K.Q : ℝ) ^ 16 * K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 := by
      have := mul_le_mul_of_nonneg_right h4 hAlgebraMapNeZero
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := hSingle_7
  refine ⟨x, ⟨hSingle_5, hSingle_6.mono realInProof_33, hxD.trans (hDEqRange.trans hPowBound_73)⟩,
    ⟨⟨hSingle_5, hSingle_6.mono (by rw [one_mul]; exact realInProof_33.trans hLeMulOfPosLeftIdentity_2), ?_⟩, B, ?_, fun P hP logHeightInProof_8 => ?_⟩,
    hxD.trans hDEqRange⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (hDEqRange.trans hPowBound_73)).trans hByIdentity_95
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right hByIdentity_2 (zero_le_one.trans A.one_le_dim))
  · obtain ⟨hfr, hd⟩ := hq P hP logHeightInProof_8
    refine ⟨hfr, fun E hE => (hd E ?_).trans hErrBound⟩
    simpa using hE

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
