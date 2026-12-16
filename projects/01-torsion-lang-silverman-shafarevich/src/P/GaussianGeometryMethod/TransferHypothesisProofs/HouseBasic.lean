import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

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
