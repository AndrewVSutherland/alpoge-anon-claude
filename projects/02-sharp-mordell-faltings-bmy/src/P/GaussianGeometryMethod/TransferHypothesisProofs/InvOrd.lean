import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open NumberField modularFormCard

private theorem univLePow_2 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact univLePow_2 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem cardLePow_22 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2 r m

private theorem updateEqSum_2 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sumBound_71 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

set_option maxHeartbeats 1000000 in
theorem sizeInProof_8 : CardConditionHeightTransferCondition_2 := by
  intro dualCondition_7 cardFinset_2 cardFinset_3 A n L hL H T G c₀ hF j hj
  have hSigma : 100 ≤ L.U := hL.arithmeticAllDegreesFormLe.1
  have hn : 0 < n := hL.arithmeticAllDegreesFormLe.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have logDiscr_22 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hJU : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hHJ : 4 * H ≤ L.J := hF.size.1
  have hValueNonneg_25 : 0 ≤ G.ℓ := G.weight.1
  have hMulBound_27 : G.ℓ * G.r ≤ H := G.weight.2
  have hcnt : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hj1 : j + 1 ≤ n := hj
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hSigma
  have extInProof : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)) hMulBound_27
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have asIdealInProof_4 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hValuationEqBy_3 : (G.r + 1) ^ (j + 1) ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj1
  have hK : Fintype.card (CardCarrier_2 (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (cardLePow_22 (j + 1) G.r).trans hValuationEqBy_3
  have hrUImpl_2 : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := asIdealInProof_4
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := hcnt
  have hrUImpl : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hrUImpl_2
  have hnPImpl : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ hcnt
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have hPowEqLeMulOfPosRight_4 : 24 * (n * (G.r + 1) ^ n) ≤ L.U := by rw [← mul_assoc]; exact hnPImpl
  have hnn : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  have hPowEqBy_27 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ extInProof (by norm_num)
  have hPowEqBy_125 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ extInProof (by norm_num)
  have hPowEqBy_104 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ extInProof (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have hMulIdentity_447 : L.x ≤ L.U * L.x := by nlinarith
  have realInProof_118 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_27 hx0; linarith
  have hPowEqPowNonneg_5 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_125 hx0; linarith
  have hPowEqBy_110 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_104 hx0; linarith
  have hJ0Impl : 0 ≤ L.J := by nlinarith
  have isPreconnectedInProof_12 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := dualCondition_7 L hL G c₀ hF Finset.univ 0 (j + 1) (by rw [isPreconnectedInProof_12]; omega) hj1
  rw [isPreconnectedInProof_12] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let mvPolynomialIffEval : Unit ⊕ CardCarrier_2 (j + 1) G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective mvPolynomialIffEval := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [mvPolynomialIffEval, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [mvPolynomialIffEval, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have hzeroImpl : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range mvPolynomialIffEval →
      j + 1 - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [mvPolynomialIffEval, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have mulLeAdd := ((cardFinset_3 L hL _ _ _ _ _).2 tree).2.2.2.1 mvPolynomialIffEval hrows hzeroImpl
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let w2Impl : Unit ⊕ CardCarrier_2 (j + 1) G.r → Finset (Fin G.r) → A.idealMvPowerSeries :=
    fun β J => phaseInProof G.s (mvPolynomialIffEval β).1 J
  let S₀ : ℕ := ∑ I : CardCarrier_2 (j + 1) G.r, (j + 1 - I.1.card)
  have hCardIdentity_4 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : CardCarrier_2 (j + 1) G.r, (j + 1) := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (CardCarrier_2 (j + 1) G.r) * (j + 1) := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj1
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have hAddIdentity_369 : j + 1 + S₀ + 2 * n ≤ L.U := by omega
  have hsum2 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ mvPolynomialIffEval) β
      = j + 1 + S₀ := by
    simp [Fintype.sum_sum_type, mvPolynomialIffEval, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have hSubmoduleIdentityEqBy_2 : ∀ I : Finset (Fin G.r), L.J - H - 4 * (L.U * L.x) ≤ submoduleIdentity L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hValueNonneg_25) hMulBound_27
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold submoduleIdentity
    nlinarith
  have hSubmoduleIdentityEqBy_3 : ∀ I : Finset (Fin G.r), submoduleIdentity L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have : 0 ≤ (G.ℓ + 4 * L.x) * (I.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    unfold submoduleIdentity
    linarith
  have hbig : ∀ I : Finset (Fin G.r), L.x ≤ submoduleIdentity L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have := hSubmoduleIdentityEqBy_2 I
    linarith
  have hvar := ((cardFinset_3 L hL _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 vars w2Impl
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold natDegreeIdentity
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => hbig I.1) hcard (fun β => (Nat.sub_le _ _).trans hj1)
    (by rw [hsum2]; omega)

  let fl := G.flag j hj
  let subalgebraInProof_8 : Matrix (Unit ⊕ CardCarrier_2 (j + 1) G.r) (Unit ⊕ CardCarrier_2 (j + 1) G.r) A.idealMvPowerSeries :=
    Matrix.fromBlocks 1 0 0 fl.g
  have hdetImpl : subalgebraInProof_8.det = fl.g.det := by
    simp [subalgebraInProof_8, Matrix.det_fromBlocks_zero₂₁]
  have hdet0 : subalgebraInProof_8.det ≠ 0 := by rw [hdetImpl]; exact fl.unit.ne_zero
  have hDetIdentity_7 : normFinrank subalgebraInProof_8.det ≤ L.J := by
    rw [hdetImpl]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : intLogHeight (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [intLogHeight, h]
    simp only [normFinrank, h1, zero_div]
    exact hJ0Impl
  have hSubalgebraDistinct : ∀ β β', subalgebraInProof_8 β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ mvPolynomialIffEval) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ mvPolynomialIffEval) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [subalgebraInProof_8] at h
    · simp [subalgebraInProof_8] at h
    · have := fl.adapted I I' (by simpa [subalgebraInProof_8] using h)
      simp only [Function.comp, mvPolynomialIffEval, Sum.elim_inr]
      omega
  have hSubmoduleIdentity_9 := ((cardFinset_3 L hL _ _ _ _ _).2 hvar).2.2.1 subalgebraInProof_8 (fun β => (Nat.sub_le _ _).trans hj1)
    hdet0 hDetIdentity_7 hSubalgebraDistinct hbig (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := subalgebraInProof_8 * Matrix.of w2Impl
  let zzImpl : Finset (Fin G.r) → ℝ := submoduleIdentity L.J (G.ℓ + 4 * L.x)
  have hPolynomialGtAlgebraMap : ∀ J, W (Sum.inl ()) J = phaseInProof G.s ∅ J := by
    intro J
    simp [W, subalgebraInProof_8, w2Impl, mvPolynomialIffEval, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, natDegreeIdentity W (Sum.inl ()) v = valueImpl G.s v := by
    intro v
    simp only [natDegreeIdentity, valueImpl, hPolynomialGtAlgebraMap]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, natDegreeIdentity W (Sum.inr I) v = phaseInProof_6 G.s fl.g I v := by
    intro I v
    simp only [natDegreeIdentity, phaseInProof_6, W, subalgebraInProof_8, w2Impl, mvPolynomialIffEval, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hIsUnitEqBy : ∀ (I : NumberFieldFinrankCondition_17 fl) J, W (Sum.inr I.1) J = matrixInProof_292 fl I J := by
    intro I J
    simp [W, subalgebraInProof_8, w2Impl, mvPolynomialIffEval, matrixInProof_292, Matrix.mul_apply, Fintype.sum_sum_type]

  let rk : Unit ⊕ CardCarrier_2 (j + 1) G.r → ℕ := Sum.elim (fun _ => fl.cut) fl.rank
  let ord : (CardCarrier_2 (j + 1) G.r → ℕ) → Unit ⊕ CardCarrier_2 (j + 1) G.r → ℕ :=
    fun o => Sum.elim (fun _ => j + 1) o
  let cardCarrier_3 : (CardCarrier_2 (j + 1) G.r → ℕ) → ℝ := fun o => (j + 1) * L.J + ∑ I, (o I : ℝ) * zzImpl I.1
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ (j + 1) - 3 + 1 + 1
  let padicAlgCl_3 : (CardCarrier_2 (j + 1) G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hPowEqBy_216 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast hPowEqLeMulOfPosRight_4
  have hPowIdentity_496 : (j : ℝ) + 1 ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hj1.trans hnn
  have hMulEqBy_51 : ∀ o : CardCarrier_2 (j + 1) G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |cardCarrier_3 o| ≤ L.U * L.J := by
    intro o ho
    have hAevalGtElim : 0 ≤ ∑ I, (o I : ℝ) * zzImpl I.1 := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (hx0.trans (hbig _))
    have hQ1Impl : ∑ I, (o I : ℝ) * zzImpl I.1 ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := by
      calc ∑ I, (o I : ℝ) * zzImpl I.1 ≤ ∑ I, (o I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hSubmoduleIdentityEqBy_3 _) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := by
            gcongr
            exact_mod_cast ho.trans hCardIdentity_4
    have hD0 : 0 ≤ cardCarrier_3 o := by
      simp only [cardCarrier_3]
      have : 0 ≤ ((j : ℝ) + 1) * L.J := mul_nonneg (by positivity) hJ0Impl
      linarith
    have hk1Impl : ((j : ℝ) + 1) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right hPowIdentity_496 hJ0Impl
    have hk3 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right hPowEqBy_216 hJ0Impl
    have hupImpl : cardCarrier_3 o ≤ 2 * (((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J) := by simp only [cardCarrier_3]; linarith
    rw [abs_of_nonneg hD0]
    linarith
  have hFieldEqPow : ∀ (a : ℕ) (o : CardCarrier_2 (j + 1) G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + 1 + S₀ := by
    intro a o ho
    refine (sumBound_71 (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have hq1Impl : (c₀ + 3) * (G.r + 1) ^ (j + 1) ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) :=
    calc (c₀ + 3) * (G.r + 1) ^ (j + 1) ≤ (c₀ + 3) * (G.r + 1) ^ n := Nat.mul_le_mul_left _ hValuationEqBy_3
      _ ≤ (3 * (c₀ + 1)) * (G.r + 1) ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by ring
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have hPowEqLeSelfPow_4 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hPowIdentity_29 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
    refine le_trans (le_of_eq ?_) hcnt; ring
  have hLeOrGtIdentity : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
    Nat.le_mul_of_pos_left _ hn
  have hc₁ : c₁ ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by simp only [c₁]; omega
  have hAddEqBy_85 : c₁ + 8 * S₀ + 10 ≤ L.U := by omega
  have hAddLeFoldl : ∀ (a : ℕ) (o : CardCarrier_2 (j + 1) G.r → ℕ), (∀ I, o I ≤ j + 1) → ∑ I, o I ≤ S₀ →
      L.ParWidthFactorialBoundTestData zzImpl (fun β : {β // a ≤ rk β} => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) := by
    intro a o hle ho
    refine ⟨?_, hbig, ?_, ?_, hMulEqBy_51 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj1
      · exact (hle I).trans hj1
    · have := hFieldEqPow a o ho
      omega
    · have : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
      omega
  have hlh : varLocalHeight (1 : A.idealMvPowerSeries) ≤ L.J := by
    have h : house (1 : A.F) = 1 := by simpa using house_pow (1 : A.F) 0
    have h1 : varLocalHeight (1 : A.idealMvPowerSeries) = 0 := by simp [modularFormCard.varLocalHeight, h]
    rw [h1]
    exact hJ0Impl
  have hMulEqBy_78 : 5 * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by linarith

  have hstepImpl : ∀ (a : ℕ) (I : CardCarrier_2 (j + 1) G.r) (o : CardCarrier_2 (j + 1) G.r → ℕ), a < fl.cut →
      fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j + 1) → ∑ I', o I' ≤ S₀ →
      L.CosSinDistCondition zzImpl (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) →
      L.CosSinDistCondition zzImpl (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (cardCarrier_3 (Function.update o I (o I - 1))) (padicAlgCl_3 (Function.update o I (o I - 1))) := by
    intro a I o invInProof hIntegrableGt hI0 hlowImpl hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hHahnSeriesIdentity : (L.U : ℝ) ^ 15 * L.x ≤ zzImpl I.1 - 5 * L.x := by
      have := hSubmoduleIdentityEqBy_2 I.1
      simp only [zzImpl]
      linarith
    have hOneIdentity_12 : zzImpl I.1 - 5 * L.x ≤ 2 * L.J := by
      have := hSubmoduleIdentityEqBy_3 I.1
      simp only [zzImpl]
      linarith
    have dirInProof_11 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (zzImpl I.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzImpl l)) ∧
          ∀ β : {β // a ≤ rk β}, natDegreeIdentity (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.idealMvPowerSeries) * 1 else 0 := by
      intro N hN
      obtain ⟨c, hvalImpl, hform, hAddBound_17, hc⟩ := fl.shift I
      have hInvInProof_2 : ∀ β : {β // a ≤ rk β}, natDegreeIdentity (fun β : {β // a ≤ rk β} => W β.1) β
          (fun l => N * c l) = (N : A.idealMvPowerSeries) * natDegreeIdentity W β.1 c := by
        intro β
        simp only [natDegreeIdentity, Int.cast_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      refine ⟨fun l => N * c l, fun l => ?_, fun β => ?_⟩
      · show |((N * c l : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzImpl l)
        by_cases hl : l.card = I.1.card
        · have hclImpl : |c l| ≤ 1 := by simpa [hl] using hc l
          have hcl' : |(c l : ℝ)| ≤ 1  := by exact_mod_cast hclImpl
          have hzlImpl : zzImpl l = zzImpl I.1 := by simp only [zzImpl, submoduleIdentity, hl]
          calc |((N * c l : ℤ) : ℝ)| *    Real.exp (5 * L.x)
              = |(N : ℝ)| * |(c l : ℝ)|   * Real.exp (5 * L.x) := by push_cast; rw [abs_mul]
            _ ≤ Real.exp (zzImpl I.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
            _ = Real.exp (zzImpl l) := by rw [hzlImpl, mul_one, ← Real.exp_add, sub_add_cancel]
        · have hclImpl : c l = 0 := by simpa [hl] using hc l
          simp only [hclImpl, mul_zero, Int.cast_zero, abs_zero, zero_mul]
          positivity
      · rw [hInvInProof_2]
        rcases β with ⟨⟨⟩ | I', hβ⟩
        · have hNeInProof : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [hNeInProof, ↓reduceIte]
          change (N : A.idealMvPowerSeries) * natDegreeIdentity W (Sum.inl ()) c = 0
          rw [hWl, hvalImpl (by omega), mul_zero]
        · change (N : A.idealMvPowerSeries) * natDegreeIdentity W (Sum.inr I') c = _
          rw [hWr]
          by_cases hIooIdentity : I' = I
          · subst hIooIdentity
            simp [α, hform]
          · have hNeInProof : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact hIooIdentity this.symm
            simp only [hNeInProof, ↓reduceIte]
            rw [hAddBound_17 I' (lt_of_le_of_ne ?_ fun h => hIooIdentity (fl.rank_inj h).symm), mul_zero]
            have : a ≤ fl.rank I' := hβ
            omega
    have hBaseIdentity_5 := cardFinset_2 L hL hF.base.1 zzImpl (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α 1 (zzImpl I.1 - 5 * L.x) (cardCarrier_3 o) (padicAlgCl_3 o)
      (hAddLeFoldl a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := hFieldEqPow a o hsum; omega) hI0 one_ne_zero hlh hHahnSeriesIdentity hOneIdentity_12 dirInProof_11 hS
    have hsh := ((cardFinset_3 L hL _ _ _ _ _).2 hBaseIdentity_5).2.1
    have hordImpl : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have hNeInProof : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hNeInProof]
        rfl
      · by_cases hIooIdentity : I' = I
        · subst hIooIdentity
          simp [α, ord]
        · have hNeInProof : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact hIooIdentity this
          rw [Function.update_of_ne hNeInProof]
          simp [ord, Function.update_of_ne hIooIdentity]
    rw [hordImpl] at hsh
    have hs1 := updateEqSum_2 o I (o I - 1) (fun k _ => k)
    have hs2Impl := updateEqSum_2 o I (o I - 1) (fun k I' => (k : ℝ) * zzImpl I'.1)
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hs2Impl
    refine ((cardFinset_3 L hL _ _ _ _ _).2 hsh).1 _ _ ?_ ?_
    · simp only [cardCarrier_3]
      linarith
    · simp only [padicAlgCl_3]
      omega
  let Inv : ℕ → (CardCarrier_2 (j + 1) G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j + 1) ∧ ∑ I', o I' ≤ S₀ ∧
      L.CosSinDistCondition zzImpl (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o)
  have hCutRank : ∀ a I o, a < fl.cut → fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o invInProof hIntegrableGt hI0 ⟨hlowImpl, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hstepImpl a I o invInProof hIntegrableGt hI0 hlowImpl hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact hlowImpl I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := updateEqSum_2 o I (o I - 1) (fun k _ => k)
      omega
  have hiterImpl : ∀ a I (k : ℕ) o, a < fl.cut → fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o invInProof hIntegrableGt hk h
      have h1 := hCutRank a I o invInProof hIntegrableGt (by omega) h
      have h2 := ih _ invInProof hIntegrableGt (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let cardInProof_144 : CardCarrier_2 (j + 1) G.r → ℕ := fun I => j + 1 - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j + 1 - x.1.card : ℕ) : ℝ) * submoduleIdentity L.J (G.ℓ + 4 * L.x) x.1 ≤ cardCarrier_3 cardInProof_144 := by
    rw [← Fintype.sum_of_injective mvPolynomialIffEval hrows
      (fun β => ((j + 1 - (mvPolynomialIffEval β).1.card : ℕ) : ℝ) * submoduleIdentity L.J (G.ℓ + 4 * L.x) (mvPolynomialIffEval β).1) _
      (fun x hx => by simp [hzeroImpl x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j + 1 - (mvPolynomialIffEval (Sum.inl u)).1.card : ℕ) : ℝ) *
        submoduleIdentity L.J (G.ℓ + 4 * L.x) (mvPolynomialIffEval (Sum.inl u)).1 = (j + 1) * L.J := by
      simp [mvPolynomialIffEval, submoduleIdentity]
    rw [Fintype.sum_sum_type, hinl]
    exact le_rfl
  have init : Inv 0 cardInProof_144 := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((cardFinset_3 L hL _ _ _ _ _).2 hSubmoduleIdentity_9).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hordImpl : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ mvPolynomialIffEval) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord cardInProof_144 β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [mvPolynomialIffEval, ord, cardInProof_144]
    rw [hordImpl] at h0
    refine ((cardFinset_3 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ fl.cut → ∃ o, Inv a o ∧ ∀ I', a ≤ fl.rank I' → o I' = cardInProof_144 I' := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨cardInProof_144, init, fun _ _ => rfl⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho, hupImpl⟩ := ih (by omega)
      obtain ⟨o', ho', hzero', hNormIdentity⟩ : ∃ o', Inv a o' ∧ (∀ I, fl.rank I = a → o' I = 0) ∧
          ∀ I', a + 1 ≤ fl.rank I' → o' I' = cardInProof_144 I' := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hiterImpl a I _ o (by omega) hI rfl ho, fun I' hI' => ?_, fun I' hI' => ?_⟩
          · have : I' = I := fl.rank_inj (hI'.trans hI.symm)
            subst this
            simp
          · have hNeInProof : I' ≠ I := fun h => by subst h; omega
            rw [Function.update_of_ne hNeInProof]
            exact hupImpl I' (by omega)
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex, fun I' hI' => hupImpl I' (by omega)⟩
      obtain ⟨hlowImpl, hle, hsum, hS⟩ := ho'
      refine ⟨o', ⟨fun I hI => ?_, hle, hsum, ?_⟩, hNormIdentity⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hlowImpl I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ fl.cut by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, ⟨hlowImpl, hle, hsum, hS⟩, hupImpl⟩ := hout fl.cut le_rfl
  let e : Unit ⊕ NumberFieldFinrankCondition_17 fl → {β // fl.cut ≤ rk β} :=
    Sum.elim (fun _ => ⟨Sum.inl (), le_rfl⟩) fun I => ⟨Sum.inr I.1, I.2⟩
  have he : Function.Injective e := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · rfl
    · have := congrArg Subtype.val h
      simp [e] at this
    · have := congrArg Subtype.val h
      simp [e] at this
    · have h' : I.1 = I'.1 := by
        have := congrArg Subtype.val h
        simpa [e] using this
      exact congrArg Sum.inr (Subtype.ext h')
  have hfin := ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 e he (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨Sum.inl (), rfl⟩ hn
    · exact absurd ⟨Sum.inr ⟨I, hβ⟩, rfl⟩ hn)
  have hwe : (fun β : {β // fl.cut ≤ rk β} => W β.1) ∘ e =
      Sum.elim (fun _ : Unit => phaseInProof G.s ∅) (matrixInProof_292 fl) := by
    funext β J
    rcases β with ⟨⟩ | I
    · exact hPolynomialGtAlgebraMap J
    · exact hIsUnitEqBy I J
  have hoe : (fun β : {β // fl.cut ≤ rk β} => ord o β.1) ∘ e =
      Sum.elim (fun _ => j + 1) (cardFlag fl) := by
    funext β
    rcases β with ⟨⟩ | I
    · rfl
    · exact hupImpl I.1 I.2
  rw [hwe, hoe] at hfin
  have hH : ∑ I, (o I : ℝ) * zzImpl I.1 = cardFlagFlag fl zzImpl := by
    calc ∑ I, (o I : ℝ) * zzImpl I.1
        = ∑ I ∈ Finset.univ.filter (fun I => fl.cut ≤ fl.rank I),
            ((j + 1 - I.1.card : ℕ) : ℝ) * zzImpl I.1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun I _ => ?_
          split_ifs with h
          · rw [hupImpl I h]
          · rw [hlowImpl I (by omega)]
            simp
      _ = cardFlagFlag fl zzImpl := Finset.sum_subtype _ (fun I => by simp) _
  refine ((cardFinset_3 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · show (j + 1) * L.J + ∑ I, (o I : ℝ) * zzImpl I.1 ≤ _
    rw [hH]
  · have h1 : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    omega

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
