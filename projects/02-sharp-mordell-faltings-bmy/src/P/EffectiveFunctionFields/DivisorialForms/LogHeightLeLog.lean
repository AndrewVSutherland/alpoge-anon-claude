module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.FilterRangeGtFieldIdentity
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.SpecialisesLeLogHeight
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FIffLeArithmetic
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomial3
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.FramesCondition_2.MvPolynomialDenCondition
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.PairForm.PosMatrixSubData

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : MvPolynomialDenCondition r p γ K)

theorem indexIdentity_4 (hX : X.OrderReductionHypotheses g) (a : X.U ⊕ X.T) : X.imLmEqReLm (X.index a) = X.v a := by
  have hvImpl : X.v a ≠ 0 := hX.indep.ne_zero a
  rcases a with j | t
  · have hv' : X.W (.inl j) ≠ 0 := hvImpl
    simp [imLmEqReLm, index, GPointConditionCondition.cardInProof_20, GPointConditionCondition.corollariesLogCotangent_2, v, hv']
  · have hv' : X.W (.inr t) ≠ 0 := hvImpl
    simp [imLmEqReLm, index, GPointConditionCondition.cardInProof_20, GPointConditionCondition.corollariesLogCotangent_2, v, hv']

private theorem algOfSize_8 {τ C : Type} [CommRing C] {e e' : ℕ} {u : τ → C} {t : C} (he : e ≤ e')
    (ht : AlgOfSize e u t) : AlgOfSize e' u t := by
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := ht
  exact ⟨H, hH0, (Arithmetic.V.EffectiveForm.boundedDegree_2 _ τ e e' H H).1 he boundedDegree_138, hHt⟩

private theorem exceptionalInProof {σ C : Type} [CommRing C] {e e' : ℕ} {t : σ → C} (he : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := ht
  exact ⟨H, hH0, (Arithmetic.V.EffectiveForm.boundedDegree_2 _ σ e e' H H).1 he boundedDegree_138, hHt⟩

private theorem quotOfSize {τ C : Type} [CommRing C] {e e' : ℕ} {w : τ → C} {t : C} (he : e ≤ e')
    (ht : QuotOfSize e w t) : QuotOfSize e' w t := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := ht
  exact ⟨a, b, (Arithmetic.V.EffectiveForm.boundedDegree_2 _ τ e e' a a).1 he ha, (Arithmetic.V.EffectiveForm.boundedDegree_2 _ τ e e' b b).1 he hb, hb0Impl, hab⟩

private theorem boundedDegree_9 {P : AbcStatement.Pair} {T : Fin P.n → Fin (P.M + 1)} {e e' : ℕ} (he : e ≤ e')
    (h : AlgebraicIndependentAlgOfSize e P T) : AlgebraicIndependentAlgOfSize e' P T :=
  ⟨h.1.trans he, h.2.1, fun b => algOfSize_8 he (h.2.2.1 b),
    fun j => (Arithmetic.V.EffectiveForm.boundedDegree_2 _ ℤ e e' (P.g j) (P.g j)).1 he (h.2.2.2 j)⟩

private theorem algOfSize_101 {τ τ' C : Type} [CommRing C] {e : ℕ} (y : τ → C) (σ : τ' ≃ τ) {t : C}
    (ht : AlgOfSize e (y ∘ σ) t) : AlgOfSize e y t := by
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := ht
  refine ⟨rename (Option.map σ) H, fun h0 => hH0 ?_, (Arithmetic.V.EffectiveForm.boundedDegree_2 _ (Option τ) e e H H).2.2.2.2.2.2.2.2.2.1 boundedDegree_138 _, ?_⟩
  · exact rename_injective _ (Option.map_injective σ.injective) (h0.trans (map_zero _).symm)
  · have he : ((fun o : Option τ => o.elim t y) ∘ Option.map σ) = fun o => o.elim t (y ∘ σ) := by
      funext o
      rcases o with _ | i <;> rfl
    rw [aeval_rename, he, hHt]

private theorem logHeightBound_32 {F : Type} [Field F] [NumberField F] {ι ι' : Type} [Finite ι] [Finite ι']
    (x : ι → F) (y : ι' → F) (σ : ι → ι') (h : ∀ i, x i ≠ 0 → x i = y (σ i)) : logHeight x ≤ logHeight y := by
  rw [logHeight_eq_logHeight_restrict_support x]
  have hx : (fun i : Function.support x => x i.val) = y ∘ (σ ∘ Subtype.val) := funext fun i => h i.1 i.2
  rw [hx]
  exact logHeight_comp_le _ _

private theorem logBound_15 {Y Φ x₀ A t a₁ S₁ S₂ d Hc VsImpl L : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (finsuppSingle_53 : A * t * a₁ ≤ 1 / 2)
    (hY0Impl : 0 ≤ Y) (hY : Y ≤ A * (d + Hc + t * Φ)) (hΦ : Φ ≤ a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + VsImpl)
    (hx : x₀ ≤ Y) : x₀ ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + VsImpl)) := by
  have e1 := mul_le_mul_of_nonneg_left hΦ (mul_nonneg hA ht)
  have e2 : A * (d + Hc + t * Φ) = A * (d + Hc) + A * t * Φ := by ring
  have e3Impl : A * t * (a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + VsImpl) =
      A * t * a₁ * Y + A * t * (S₁ * L + S₂ * d + S₂ * Hc + VsImpl) := by ring
  have key : A * t * a₁ * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right finsuppSingle_53 hY0Impl
  have e4 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + VsImpl)) =
      2 * (A * (d + Hc) + A * t * (S₁ * L + S₂ * d + S₂ * Hc + VsImpl)) := by ring
  rw [e4]
  linarith


private theorem constantsImpl {G : ℕ → ℕ} (hG : ValuationCondition G) (g d t : ℕ) (ht : t ≤ g) :
    2 * G (G^[40] g) + 2 * G (G^[40] g) * t * (g + 3) ^ 3 ≤ G^[60] g ∧
      2 * G (G^[40] g) * d + 2 * G (G^[40] g) * t * G (G^[3] (G^[40] g) + d) +
        2 * G (G^[40] g) * t * (g + 3) ^ 3 * d ≤ G^[60] (g + d) := by
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, hbig, -⟩ := Arithmetic.V.EffectiveForm.iterateSuccPos G hG
  have haddImpl := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (hHmonoArithmetic i b x y hx hy).1
  have hmul := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (hHmonoArithmetic i b x y hx hy).2.1
  have hpowImpl := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (hHmonoArithmetic i b x y hx hy).2.2.1
  have hEvalNeZero := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (hHmonoArithmetic i b x y hx hy).2.2.2.2.2
  have up : ∀ {x b : ℕ} (i j : ℕ), i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b := fun i j hij hx =>
    hx.trans (hmono i j _ _ hij le_rfl)
  have hA : G (G^[40] g) = G^[41] g := (Function.iterate_succ_apply' G 40 g).symm
  have h3 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  rw [hA, h3]
  have small : ∀ (b : ℕ) (k : ℕ), k ≤ 3 → k ≤ G^[41] b := fun b k hk =>
    le_trans (by omega : k ≤ 10 ^ 9) ((hbig b).trans (hmono 3 41 b b (by norm_num) le_rfl))
  constructor
  · have hb : g ≤ G^[41] g := hmono 0 41 g g (by norm_num) le_rfl
    have hExpIdentity_9 : 2 * G^[41] g ≤ G^[42] g := hmul 41 g _ _ (small g 2 (by norm_num)) le_rfl
    have hg3 : g + 3 ≤ G^[42] g := haddImpl 41 g _ _ hb (small g 3 le_rfl)
    have hPowEqSmall : (g + 3) ^ 3 ≤ G^[43] g := hpowImpl 42 g _ _ hg3 (up 41 42 (by norm_num) (small g 3 le_rfl))
    have hMulEqMulNonneg_58 : 2 * G^[41] g * t ≤ G^[44] g :=
      hmul 43 g _ _ (up 42 43 (by norm_num) hExpIdentity_9) (up 41 43 (by norm_num) (ht.trans hb))
    have h4 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[45] g := hmul 44 g _ _ hMulEqMulNonneg_58 (up 43 44 (by norm_num) hPowEqSmall)
    have h5 : 2 * G^[41] g + 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[46] g :=
      haddImpl 45 g _ _ (up 42 45 (by norm_num) hExpIdentity_9) h4
    exact up 46 60 (by norm_num) h5
  · set b := g + d
    have hgb : g ≤ b := Nat.le_add_right g d
    have hdb : d ≤ b := Nat.le_add_left d g
    have hb : b ≤ G^[41] b := hmono 0 41 b b (by norm_num) le_rfl
    have hAb : G^[41] g ≤ G^[41] b := hmono 41 41 g b le_rfl hgb
    have hExpIdentity_9 : 2 * G^[41] g ≤ G^[42] b := hmul 41 b _ _ (small b 2 (by norm_num)) hAb
    have hPowIdentity_420 : 2 * G^[41] g * d ≤ G^[43] b := hmul 42 b _ _ hExpIdentity_9 (up 41 42 (by norm_num) (hdb.trans hb))
    have hMulEqMulNonneg_58 : 2 * G^[41] g * t ≤ G^[43] b := hmul 42 b _ _ hExpIdentity_9 (up 41 42 (by norm_num) ((ht.trans hgb).trans hb))
    have idealInProof_69 : G^[43] g + d ≤ G^[44] b :=
      haddImpl 43 b _ _ (hmono 43 43 g b le_rfl hgb) (up 41 43 (by norm_num) (hdb.trans hb))
    have hPowEqPowLePowRight_60 : G (G^[43] g + d) ≤ G^[45] b := hEvalNeZero 44 b _ _ idealInProof_69 idealInProof_69
    have hT2Impl : 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[46] b := hmul 45 b _ _ (up 43 45 (by norm_num) hMulEqMulNonneg_58) hPowEqPowLePowRight_60
    have hg3 : g + 3 ≤ G^[42] b := haddImpl 41 b _ _ (hgb.trans hb) (small b 3 le_rfl)
    have hPowEqSmall : (g + 3) ^ 3 ≤ G^[43] b := hpowImpl 42 b _ _ hg3 (up 41 42 (by norm_num) (small b 3 le_rfl))
    have coefficientNormMvPolynomial_3 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[44] b := hmul 43 b _ _ hMulEqMulNonneg_58 hPowEqSmall
    have coefficientNormMvPolynomial : 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤ G^[45] b :=
      hmul 44 b _ _ coefficientNormMvPolynomial_3 (up 41 44 (by norm_num) (hdb.trans hb))
    have hPowEqOneLePow_17 : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[47] b :=
      haddImpl 46 b _ _ (up 43 46 (by norm_num) hPowIdentity_420) hT2Impl
    have hS : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) + 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤
        G^[48] b := haddImpl 47 b _ _ hPowEqOneLePow_17 (up 45 47 (by norm_num) coefficientNormMvPolynomial)
    exact up 48 60 (by norm_num) hS

private theorem powBoundInProof_1517 {G : ℕ → ℕ} (hG : ValuationCondition G) (g n c : ℕ) (hn : n ≤ g) (hc : c ≤ g) :
    G (G^[2] (G (G^[3] (G^[40] g)))) + G^[3] (G (G^[3] (G^[40] g)) + n) + c * 1 ≤ G^[60] g := by
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, -⟩ := Arithmetic.V.EffectiveForm.iterateSuccPos G hG
  have idealInProof_69 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  have hLogIdentity_13 : G (G^[43] g) = G^[44] g := (Function.iterate_succ_apply' G 43 g).symm
  have hLe_16 : G^[2] (G^[44] g) = G^[46] g := (Function.iterate_add_apply G 2 44 g).symm
  have hPowEqIterateSuccApply_2 : G (G^[46] g) = G^[47] g := (Function.iterate_succ_apply' G 46 g).symm
  rw [idealInProof_69, hLogIdentity_13, hLe_16, hPowEqIterateSuccApply_2]
  have hn' : G^[44] g + n ≤ G^[45] g :=
    (hHmonoArithmetic 44 g _ _ le_rfl (hn.trans (hmono 0 44 g g (by norm_num) le_rfl))).1
  have zMod_269 : G^[3] (G^[45] g) = G^[48] g := (Function.iterate_add_apply G 3 45 g).symm
  have hT2Impl : G^[3] (G^[44] g + n) ≤ G^[48] g := zMod_269 ▸ hmono 3 3 _ _ le_rfl hn'
  have coefficientNormInProof : G^[47] g ≤ G^[48] g := hmono 47 48 g g (by norm_num) le_rfl
  have hScEqLeTrans_2 : G^[47] g + G^[3] (G^[44] g + n) ≤ G^[49] g := (hHmonoArithmetic 48 g _ _ coefficientNormInProof hT2Impl).1
  have coefficientNormMvPolynomial : c * 1 ≤ G^[49] g := by rw [mul_one]; exact hc.trans (hmono 0 49 g g (by norm_num) le_rfl)
  exact ((hHmonoArithmetic 49 g _ _ hScEqLeTrans_2 coefficientNormMvPolynomial).1).trans (hmono 50 60 g g (by norm_num) le_rfl)

set_option maxHeartbeats 800000 in
theorem logHeightLeLog_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hX : X.OrderReductionHypotheses g) :
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded (G^[60] g) h ∧ aeval X.W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), Specialises X.W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, GCondition_3 X.Λ u x) →
          logHeight x ≤ G^[60] g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) +
            ∑ j, logHeight₁ (c j)) + G^[60] (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hL, -, hPW, -, -, -, -, hdropHyp, logHeightInProof_9⟩ := hT
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, -⟩ := Arithmetic.V.EffectiveForm.iterateSuccPos G hG
  obtain ⟨aevalEqPolynomial, hderImpl⟩ := X.derivationEqSum hX
  set e := Fintype.equivFin (X.U ⊕ X.T) with he
  set P := X.evalEqZero hX aevalEqPolynomial with hP
  set submoduleSize := X.cardInProof_19 hX aevalEqPolynomial with adicAbvInProof
  set m := cardInProof G g with hm
  set g₁ := G^[3] m with hg₁
  have hHmonoIdentity_7 : m ≤ g₁ := hmono 0 3 m m (by norm_num) le_rfl
  have hPx : ∀ i, P.x (submoduleSize i) = X.v (e.symm i) := fun i => X.indexIdentity_4 hX _
  let B := {β : X.CorollariesLogCotangentCarrier_3 // Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity β.1 β.2.1 β.2.2) ≠ 0}
  let u : B → Fin P.n → P.K := fun β => X.botTop hX aevalEqPolynomial β.1.1 β.1.2.1 β.1.2.2
  have hcardB : Fintype.card B ≤ g₁ :=
    (Fintype.card_subtype_le _).trans ((X.cardBound_147 hG hL hX hderImpl).trans hHmonoIdentity_7)
  obtain ⟨comapBound_17, hHframesSubmoduleSize, hframes⟩ := logHeightInProof_9 g₁ P submoduleSize B u (boundedDegree_9 hHmonoIdentity_7 (X.indexInProof hG hL hX hderImpl))
    (X.derivationInProof_14 hX hderImpl) hcardB (fun β i => quotOfSize hHmonoIdentity_7 (X.quotOfSizeCard_8 hG hL hX hderImpl _ _ _ i))
    (fun β => by simp only [u, P]; rw [X.matrixDetEqArithmetic]; exact β.2)
  have hHmono_15 : X.specialisesLeLogHeight hX aevalEqPolynomial 0 = 1 := rfl
  have hSuccIdentity_8 : ∀ i : Fin P.n, X.specialisesLeLogHeight hX aevalEqPolynomial i.succ =
      Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) (e.symm i) := fun i => rfl
  have hind : AlgebraicIndependent ℚ fun i : Fin P.n => X.specialisesLeLogHeight hX aevalEqPolynomial i.succ / X.specialisesLeLogHeight hX aevalEqPolynomial 0 := by
    have h := (X.algebraicIndependentGt_4 hX).comp e.symm e.symm.injective
    have hfunImpl : (fun i : Fin P.n => X.specialisesLeLogHeight hX aevalEqPolynomial i.succ / X.specialisesLeLogHeight hX aevalEqPolynomial 0) =
        Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) ∘ e.symm := by
      funext i
      rw [hHmono_15, div_one, hSuccIdentity_8]
      rfl
    rw [hfunImpl]
    exact h
  obtain ⟨psImpl, qs, hps, hsecImpl⟩ := hdropHyp m P submoduleSize (X.specialisesLeLogHeight hX aevalEqPolynomial) (X.indexInProof hG hL hX hderImpl) hind
    (X.quotOfSizeCard_9 hG hL hX hderImpl)
  obtain ⟨Q, hQb, hHmono_17, hExpIdentityIdentity_3⟩ := GPointConditionCondition.aevalNeZero_18 hG (G g₁) (Fin P.n)
  let ι : Fin P.n → γ ⊕ Fin (r + 1) := fun i => Sum.map Subtype.val Subtype.val (e.symm i)
  have hHomOfLEIdentity : X.W ∘ ι = X.v ∘ e.symm := by
    funext i
    show X.W (Sum.map Subtype.val Subtype.val (e.symm i)) = X.v (e.symm i)
    generalize e.symm i = a
    rcases a with j | t <;> rfl
  let E : FieldCharZeroCharZeroQuotData := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩
  set g₂ := G^[2] (G g₁) with hg₂
  have hgm : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
  have hHmonoIdentity : g₁ ≤ G g₁ := hmono 0 1 g₁ g₁ (by norm_num) le_rfl
  have hHmonoIdentity_4 : G g₁ ≤ g₂ := hmono 0 2 (G g₁) (G g₁) (by norm_num) le_rfl
  have hAddEqBy_12 : g ≤ g₂ := hgm.trans (hHmonoIdentity_7.trans (hHmonoIdentity.trans hHmonoIdentity_4))
  have hCardEqBy_29 : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
    have := hX.card_le; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hCardEqBy_144 : Fintype.card (X.U ⊕ X.T) ≤ g := by
    have h1 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
    have h2 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_coe]; omega
  have hfam : E.FamImpl g₂ X.W :=
    ⟨hCardEqBy_144.trans hAddEqBy_12, hCardEqBy_29.trans hAddEqBy_12, fun l => algOfSize_8 hAddEqBy_12 (hX.size l)⟩
  have valuationCondition_94 : Field.FormsNcardCondition g₂ E.y (X.aevalMatrixDependent aevalEqPolynomial ∪ comapBound_17) := by
    obtain ⟨hCard_11, hCard_16⟩ := X.cardInProof_87 hG hL hX hderImpl
    refine ⟨(Finset.card_union_le _ _).trans ?_, fun f hf => ?_⟩
    · have h1 : m + G g₁ ≤ G^[0 + 1] (G g₁) :=
        (hHmonoArithmetic 0 (G g₁) _ _ (hHmonoIdentity_7.trans hHmonoIdentity) le_rfl).1
      exact (Nat.add_le_add hCard_11 hHframesSubmoduleSize.1).trans (h1.trans (hmono 1 2 _ _ (by norm_num) le_rfl))
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact algOfSize_8 ((hHmonoIdentity_7.trans hHmonoIdentity).trans hHmonoIdentity_4) (hCard_16 f hf)
      · have h1 := hHframesSubmoduleSize.2 f hf
        have hx : P.x ∘ submoduleSize = X.v ∘ e.symm := funext hPx
        rw [hx] at h1
        exact algOfSize_8 hHmonoIdentity_4 (algOfSize_101 X.v e.symm h1)
  obtain ⟨h₀, hHmono_24, hContinuousApplyApply_2, hptImpl⟩ := hPW E g₂ (γ ⊕ Fin (r + 1)) X.W (X.aevalMatrixDependent aevalEqPolynomial ∪ comapBound_17) hfam hX.genEqAdjoin valuationCondition_94
  let N : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := ∏ i ∈ Finset.univ.filter (fun i => X.W i ≠ 0), MvPolynomial.X i
  refine ⟨h₀ * rename ι Q * N, ?_, ?_, ?_⟩
  · have negYInProof := (Arithmetic.V.EffectiveForm.boundedDegree_2 _ (γ ⊕ Fin (r + 1)) _ 0 Q Q).2.2.2.2.2.2.2.2.2.1 hQb ι
    have hMulIdentityEqSqrt := ((Arithmetic.V.EffectiveForm.boundedDegree_2 (γ ⊕ Fin (r + 1)) (γ ⊕ Fin (r + 1)) 1 0 N N).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter fun i => X.W i ≠ 0) (fun i => MvPolynomial.X i)
      fun i _ => (Arithmetic.V.EffectiveForm.boundedDegree_2 (γ ⊕ Fin (r + 1)) ℤ 1 0 N N).2.2.1 i).2
    have h1 := (Arithmetic.V.EffectiveForm.boundedDegree_2 (γ ⊕ Fin (r + 1)) ℤ _ _ h₀ (rename ι Q)).2.2.2.2.2.2.1 hHmono_24 negYInProof
    have h2 := (Arithmetic.V.EffectiveForm.boundedDegree_2 (γ ⊕ Fin (r + 1)) ℤ _ _ (h₀ * rename ι Q) N).2.2.2.2.2.2.1 h1 hMulIdentityEqSqrt
    refine (Arithmetic.V.EffectiveForm.boundedDegree_2 (γ ⊕ Fin (r + 1)) ℤ _ _ _ N).1 ?_ h2
    have hc : (Finset.univ.filter fun i => X.W i ≠ 0).card ≤ g :=
      (Finset.card_le_univ _).trans hCardEqBy_29
    have hn : Fintype.card (Fin P.n) ≤ g := by rw [Fintype.card_fin]; exact hCardEqBy_144
    exact powBoundInProof_1517 hG g _ _ hn hc
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero hContinuousApplyApply_2 ?_) ?_
    · rw [aeval_rename, hHomOfLEIdentity]
      exact hExpIdentityIdentity_3 _ (hX.indep.comp e.symm e.symm.injective)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  intro F _ _ c x hspec hh V hV
  rw [map_mul, map_mul] at hh
  have hh₀ : aeval (Sum.elim c x) h₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hQ : aeval (Sum.elim c x) (rename ι Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hN : aeval (Sum.elim c x) N ≠ 0 := right_ne_zero_of_mul hh
  have hnz : ∀ i, X.W i ≠ 0 → Sum.elim c x i ≠ 0 := fun i hi => by
    rw [map_prod] at hN
    simpa using Finset.prod_ne_zero_iff.1 hN i (by simp [hi])
  obtain ⟨z, hHbmax, hzWImpl⟩ := hptImpl F (Sum.elim c x) hspec hh₀
  have hA : ∀ i, X.W i ∈ z.A := fun i => (hzWImpl i).1
  have hvalImpl : ∀ i, z.val (X.W i) = Sum.elim c x i := fun i => (hzWImpl i).2
  have hIntermediateFieldIdentity : ∀ f ∈ X.aevalMatrixDependent aevalEqPolynomial, f ∈ z.A := fun f hf => hHbmax f (Finset.mem_union_left _ hf)
  have coeffInProof_62 : ∀ i, (X.W i)⁻¹ ∈ z.A := fun i => hIntermediateFieldIdentity _ (by simp [aevalMatrixDependent])
  have hJA : ∀ β : X.CorollariesLogCotangentCarrier_3, Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity β.1 β.2.1 β.2.2) ∈ z.A :=
    fun β => hIntermediateFieldIdentity _ (by simp only [aevalMatrixDependent, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; tauto)
  have hfA : ∀ s, X.f s ∈ z.A := fun s => hIntermediateFieldIdentity _ (by simp [aevalMatrixDependent])
  have hHmono_2 : (X.f none)⁻¹ ∈ z.A := hIntermediateFieldIdentity _ (by simp [aevalMatrixDependent])
  set fs : Option X.T → F := fun s => z.val (X.f s) with hmonoInProof_4
  set fIff : X.CorollariesLogCotangentCarrier_3 → F := fun β => z.val (Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity β.1 β.2.1 β.2.2))
    with hmonoInProof_6
  have hxo : x X.o = 1 := by rw [← X.inrEq z hA coeffInProof_62 hvalImpl, hX.hOneIdentity_10, valuationEqOne]
  have hCharPIdentity : ∀ l, x l ≠ 0 → X.submonoidEndRes l ≠ 0 := fun l hl h => hl (by rw [← X.inrEq z hA coeffInProof_62 hvalImpl, h, valueEqZero_2])
  have hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0 := fun b hb l hl => by
    simpa using hnz (.inr l) ((hX.chartImpl b (hCharPIdentity b hb)).1 l hl)
  have hc : ∀ j : X.U, c j ≠ 0 := fun j => by simpa using hnz (.inl j) (hX.indep.ne_zero (.inl j))
  have hfsImpl : fs none ≠ 0 := (eqOrNeInvZeroEq z (hfA none) hHmono_2 hX.hValueNeZero_12).2
  obtain ⟨a, logMax_2, hjaImpl, hjb, hOverBound⟩ := X.fIffLeArithmetic hX.card_le hX.bounded c x hxo hΛ hc fs hfsImpl fIff
    (fun b hb ε s => X.filterRangeGtFieldIdentity z hA coeffInProof_62 hvalImpl hX hderImpl hJA b hb ε s) V hV
  have hxA : ∀ i, P.x i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      show GPointConditionCondition.corollariesLogCotangent_2 X.W _ ∈ z.A
      unfold GPointConditionCondition.corollariesLogCotangent_2
      split_ifs
      · exact one_mem _
      · exact hA _
  have hSubmoduleSizeEqElim : (fun i => z.val (P.x (submoduleSize i))) = fun i => Sum.elim c x (ι i) := by
    funext i
    rw [hPx i, ← hvalImpl]
    congr 1
    exact (congrFun hHomOfLEIdentity i).symm
  have hAevalDistinct_7 : ¬ Exceptional (G g₁) (fun i => z.val (P.x (submoduleSize i))) := by
    rw [hSubmoduleSizeEqElim]
    exact hHmono_17 _ (by rwa [aeval_rename] at hQ)
  have hframe := ((hframes F z fun f hf => hHbmax f (Finset.mem_union_right _ hf)).resolve_left hAevalDistinct_7)
  let a' : InfinitePlace F → B := fun v => ⟨a v, fun h0 => hjaImpl v (by simp only [fIff, h0, valueEqZero_2])⟩
  let b' : FinitePlace F → B := fun w => ⟨logMax_2 w, fun h0 => hjb w (by simp only [fIff, h0, valueEqZero_2])⟩
  have hSupportIdentity : Arithmetic.V.infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a' b' =
      Arithmetic.V.infinitePlaceMult fIff (fun β => X.frameInProof_43 c x β.1 β.2.1 β.2.2) a logMax_2 := by
    have hj : ∀ β : B, z.val (P.matrixDet (u β)) = fIff β.1 := fun β => by
      simp only [u, P, fIff]
      rw [X.matrixDetEqArithmetic]
    have hex : ∀ (w : FinitePlace F) (β : B), (∃ i, w (z.val (u β i)) ≠ 1) ↔
        ∃ a, w (X.frameInProof_43 c x β.1.1 β.1.2.1 β.1.2.2 a) ≠ 1 := fun w β => by
      have hu : ∀ i, z.val (u β i) = X.frameInProof_43 c x β.1.1 β.1.2.1 β.1.2.2 (e.symm i) := fun i =>
        X.fieldIdentityIdentity_4 z hA coeffInProof_62 hvalImpl _ _ _ _
      simp only [hu]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, hi⟩
      · rintro ⟨a, ha⟩
        exact ⟨e a, by rw [Equiv.symm_apply_apply]; exact ha⟩
    unfold Arithmetic.V.infinitePlaceMult
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by beta_reduce; rw [hj]
    · refine finsum_congr fun w => ?_
      beta_reduce
      rw [hj]
      by_cases hw : ∃ i, w (z.val (u (b' w) i)) ≠ 1
      · rw [if_pos hw, if_pos ((hex w (b' w)).1 hw)]
      · rw [if_neg hw, if_neg fun h => hw ((hex w (b' w)).2 h)]
  have h1 : Arithmetic.V.infinitePlaceMult fIff (fun β => X.frameInProof_43 c x β.1 β.2.1 β.2.2) a logMax_2 ≤
      1 / ((g₁ : ℝ) + 1) * logHeight (fun i => z.val (P.x i)) +
        G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
    hSupportIdentity.symm.trans_le (hframe a' b')
  have hSpecialisesIdentity_4 : Specialises P.x (fun i => z.val (P.x i)) := fun f hf => by
    exact (mvPolynomialIdentity_3 z P.x hxA f).2.symm.trans ((congrArg z.val hf).trans (valueEqZero_2 z))
  have hExceptionalIdentity_4 : ¬ Exceptional (G m) ((fun i => z.val (P.x i)) ∘ submoduleSize) := fun hex =>
    hAevalDistinct_7 (exceptionalInProof (hG.1 hHmonoIdentity_7) hex)
  have h2 := (hsecImpl F (fun i => z.val (P.x i)) hSpecialisesIdentity_4).resolve_left hExceptionalIdentity_4
  have hHmono_7 : ∀ i, X.specialisesLeLogHeight hX aevalEqPolynomial i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      rw [hSuccIdentity_8]
      generalize e.symm k = a
      rcases a with j | t
      · exact hA _
      · show X.f (some t) / X.f none ∈ z.A
        rw [div_eq_mul_inv]
        exact mul_mem (hfA _) hHmono_2
  have hqs : qs ∈ z.A := by
    have h : qs = aeval P.x (psImpl 0) := (mul_one qs).symm.trans (hps 0).2
    rw [h]
    exact (mvPolynomialIdentity_3 z P.x hxA _).1
  have hAevalIdentity_223 : (fun i => aeval (fun i => z.val (P.x i)) (psImpl i)) = z.val qs • fun i => z.val (X.specialisesLeLogHeight hX aevalEqPolynomial i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← algebraMapInProof_2 z hqs (hHmono_7 i)]
    exact (mvPolynomialIdentity_3 z P.x hxA _).2.symm.trans (congrArg z.val (hps i).2.symm)
  have hLogHeightBound_2 : logHeight (fun i => aeval (fun i => z.val (P.x i)) (psImpl i)) ≤
      logHeight fun i => z.val (X.specialisesLeLogHeight hX aevalEqPolynomial i) := by
    rw [hAevalIdentity_223]
    by_cases hq0Impl : z.val qs = 0
    · rw [hq0Impl, zero_smul, logHeight_zero]
      exact logHeight_nonneg _
    · rw [logHeight_smul_eq_logHeight _ hq0Impl]
  have hk : ∀ k : Fin P.n, logHeight₁ (z.val (X.specialisesLeLogHeight hX aevalEqPolynomial k.succ)) =
      Sum.elim (fun j : X.U => logHeight₁ (c j)) (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) := by
    intro k
    rw [hSuccIdentity_8]
    generalize e.symm k = a
    rcases a with j | t
    · exact congrArg logHeight₁ (hvalImpl (.inl j))
    · show logHeight₁ (z.val (X.f (some t) / X.f none)) = logHeight₁ (fs (some t) / fs none)
      rw [div_eq_mul_inv, algebraMapInProof_2 z (hfA _) hHmono_2, (eqOrNeInvZeroEq z (hfA none) hHmono_2 hX.hValueNeZero_12).1, ← div_eq_mul_inv]
  have hsum : logHeight (fun i => z.val (X.specialisesLeLogHeight hX aevalEqPolynomial i)) ≤
      ∑ j, logHeight₁ (c j) + (X.T.card : ℝ) * logHeight fs := by
    refine (Arithmetic.V.LastSumUnivCastSuccTheory.heightBound_2 _).trans ?_
    have hscImpl : ∑ k : Fin P.n, Sum.elim (fun j : X.U => logHeight₁ (c j))
        (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) =
        ∑ a : X.U ⊕ X.T, Sum.elim (fun j : X.U => logHeight₁ (c j))
          (fun t : X.T => logHeight₁ (fs (some t) / fs none)) a := e.symm.sum_comp _
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ => hk k, hscImpl, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h0 : logHeight₁ (z.val (X.specialisesLeLogHeight hX aevalEqPolynomial 0)) = 0 :=
      (congrArg logHeight₁ (valuationEqOne z)).trans logHeight₁_one
    rw [h0, zero_add]
    gcongr
    · rw [Finset.sum_coe_sort X.U fun j => logHeight₁ (c j)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => zero_le_logHeight₁ _
    · have hle : ∀ t : X.T, logHeight₁ (fs (some t) / fs none) ≤ logHeight fs := fun t => by
        rw [logHeight₁_div_eq_logHeight]
        have hc2Impl : (![fs (some t), fs none] : Fin 2 → F) = fs ∘ ![some t, none] := by
          funext i
          fin_cases i <;> rfl
        rw [hc2Impl]
        exact logHeight_comp_le _ _
      refine (Finset.sum_le_sum fun t _ => hle t).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hxy : logHeight x ≤ logHeight fun i => z.val (P.x i) := by
    refine logHeightBound_32 x _ (fun l => (Fintype.equivFin (γ ⊕ Fin (r + 1)) (.inr l)).succ) fun l hl => ?_
    have hW : X.W (.inr l) ≠ 0 := hCharPIdentity l hl
    show x l = z.val (X.imLmEqReLm ((Fintype.equivFin (γ ⊕ Fin (r + 1))) (Sum.inr l)).succ)
    simp only [imLmEqReLm, GPointConditionCondition.cardInProof_20, Fin.cons_succ, Equiv.symm_apply_apply,
      GPointConditionCondition.corollariesLogCotangent_2, if_neg hW]
    rw [hvalImpl]
    rfl
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := 1 + Real.log |(discr F : ℝ)| with hLdef
  set Hc : ℝ := ∑ j, logHeight₁ (c j) with hHc
  set VsImpl : ℝ := ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) with hVs
  set Y : ℝ := logHeight fun i => z.val (P.x i) with hAlgebraMapEqAeval
  set Φ : ℝ := logHeight fs with depInProof_147
  set A : ℝ := (G m : ℝ) with hAEqAdd
  set t : ℝ := (X.T.card : ℝ) with htdef
  set S₁ : ℝ := (G (g₁ + finrank ℚ F) : ℝ) with hS₁
  set S₂ : ℝ := ((g : ℝ) + 3) ^ 3 with hS₂
  have hd0Impl : 0 ≤ d := Nat.cast_nonneg _
  have hL1Impl : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hHcNonneg : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hSumNonnegIdentity_23 : 0 ≤ VsImpl := Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _
  have hA0Impl : 0 ≤ A := Nat.cast_nonneg _
  have ht0Impl : 0 ≤ t := Nat.cast_nonneg _
  have hOneLePowIdentity_2 : 1 ≤ S₂ := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hY : Y ≤ A * (d + Hc + t * Φ) := by
    have h3 := hLogHeightBound_2.trans hsum
    calc Y ≤ A * (d + logHeight (fun i => aeval (fun i => z.val (P.x i)) (psImpl i))) := h2
      _ ≤ A * (d + (Hc + t * Φ)) := by gcongr
      _ = A * (d + Hc + t * Φ) := by ring
  have hΦ : Φ ≤ 1 / ((g₁ : ℝ) + 1) * Y + S₁ * L + S₂ * d + S₂ * Hc + VsImpl := by
    have hsq : ((g : ℝ) + 3) ^ 2 * Hc ≤ S₂ * Hc :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
        (by norm_num)) hHcNonneg
    linarith [hOverBound, h1]
  have hExpIdentity_3 : X.T.card ≤ G m := by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have h2' : r + 1 ≤ g := by have := hX.card_le; omega
    have h3 : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
    have h4 : m ≤ G m := hmono 0 1 m m (by norm_num) le_rfl
    omega
  have hnatImpl : 2 * G m * X.T.card ≤ g₁ := by
    have monicInProof_33 : G m ≤ G^[1] m := le_rfl
    have hMulLtN := (hHmonoArithmetic 1 m _ _ monicInProof_33 monicInProof_33).1
    have memComplSingletonIff_2 : G m ≤ G^[2] m := hmono 1 2 m m (by norm_num) le_rfl
    have h3 := (hHmonoArithmetic 2 m _ _ hMulLtN memComplSingletonIff_2).2.1
    calc 2 * G m * X.T.card ≤ (G m + G m) * G m := by rw [two_mul]; exact Nat.mul_le_mul_left _ hExpIdentity_3
      _ ≤ G^[2 + 1] m := h3
  have finsuppSingle_53 : A * t * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / 2 := by
    have hc : (2 : ℝ) * A * t ≤ (g₁ : ℝ) + 1 := by
      have : ((2 * G m * X.T.card : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hnatImpl
      push_cast at this
      linarith
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hab := logBound_15 hA0Impl ht0Impl finsuppSingle_53 (logHeight_nonneg _) hY hΦ hxy
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := constantsImpl hG g (finrank ℚ F) X.T.card (by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le; omega)
  have hPowEqPowLePowLeft_23 : 2 * A + 2 * A * t * S₂ ≤ (G^[60] g : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hcomapImpl
    push_cast at this
    simpa [hAEqAdd, htdef, hS₂, hm, cardInProof] using this
  have hFinrankEqBy_38 : 2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d ≤ (G^[60] (g + finrank ℚ F) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 submoduleMatrix_8
    push_cast at this
    simpa [hAEqAdd, htdef, hS₂, hS₁, hd, hm, hg₁, cardInProof] using this
  have e1 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + VsImpl)) =
      (2 * A + 2 * A * t * S₂) * Hc + 2 * A * t * VsImpl + (2 * A * d + 2 * A * t * S₂ * d) + 2 * A * t * S₁ * L := by
    ring
  have k1Impl : 2 * A * t * VsImpl ≤ (2 * A + 2 * A * t * S₂) * VsImpl := by
    have hMulEqMulNonneg_58 : 0 ≤ 2 * A * t := mul_nonneg (mul_nonneg (by norm_num) hA0Impl) ht0Impl
    have hle : 2 * A * t * 1 ≤ 2 * A * t * S₂ := mul_le_mul_of_nonneg_left hOneLePowIdentity_2 hMulEqMulNonneg_58
    have : 2 * A * t ≤ 2 * A + 2 * A * t * S₂ := by linarith
    exact mul_le_mul_of_nonneg_right this hSumNonnegIdentity_23
  have k2Impl : 2 * A * d + 2 * A * t * S₂ * d ≤ (2 * A * d + 2 * A * t * S₂ * d) * L :=
    le_mul_of_one_le_right (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA0Impl) hd0Impl)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA0Impl) ht0Impl) (by linarith)) hd0Impl)) hL1Impl
  have k3 : (2 * A + 2 * A * t * S₂) * (VsImpl + Hc) ≤ (G^[60] g : ℝ) * (VsImpl + Hc) :=
    mul_le_mul_of_nonneg_right hPowEqPowLePowLeft_23 (add_nonneg hSumNonnegIdentity_23 hHcNonneg)
  have k4 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L ≤ (G^[60] (g + finrank ℚ F) : ℝ) * L :=
    mul_le_mul_of_nonneg_right hFinrankEqBy_38 (by linarith)
  calc logHeight x ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + VsImpl)) := hab
    _ ≤ (G^[60] g : ℝ) * (VsImpl + Hc) + (G^[60] (g + finrank ℚ F) : ℝ) * L := by
      have e2 : (2 * A + 2 * A * t * S₂) * (VsImpl + Hc) = (2 * A + 2 * A * t * S₂) * Hc + (2 * A + 2 * A * t * S₂) * VsImpl := by
        ring
      have e3Impl : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L =
          (2 * A * d + 2 * A * t * S₂ * d) * L + 2 * A * t * S₁ * L := by
        ring
      rw [e1]
      linarith [k1Impl, k2Impl, k3, k4, e2, e3Impl]

end Corollaries.LogCotangent.FramesCondition_2.MvPolynomialDenCondition
