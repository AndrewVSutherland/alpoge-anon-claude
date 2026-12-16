import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.NumberFieldAbc.DenominatorBounds.MvPolynomial
import P.NumberFieldAbc.DenominatorBounds.WittVector

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps
  Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize XIdentityGetCondition LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open AbcStatement (ht)
open Fintype (card)

private theorem valueNonneg_18 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem arithmeticFinrankLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : normFinrank x ≤
    varLocalHeight x := by
  have h := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank
  rw [div_le_iff₀ hd]
  linarith

private theorem derivationIdentity_48 {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ)
    (P : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    derivationInProof_2 c x (rename (algebraMapIdentity_9 j) P) = derivationInProof_2 c
        (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [derivationInProof_2, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl

theorem numberFieldInfinitePlace (logInProof : NumberFieldLogFinrankCondition) (denominator : NumberFieldAbcStatementCondition)
    (bGt : EffectiveForm.MvPolynomialBoundedDegreeCondition)
    {matrixSubmoduleZMod SubringMvPolynomialCondition subalgebraInProof_8 : ℕ → ℕ} (input : LenDenCondition matrixSubmoduleZMod) (formula : DenMvPolynomialCondition_4 SubringMvPolynomialCondition)
    (merge : ExplicitInequalitiesImpl.CardNumberFieldCondition subalgebraInProof_8)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
        [Fintype κ]
    [Nonempty μ] (𝒜 : MvPolynomialLenData γ ι ζ φ μ κ) (n k len infinitePlaceInProof_43 g₀ continuousLinearMapProj_3 periodPairDerivWeierstrassP B B' H : ℕ) (P : ℝ) (evalEqZero_3 : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (num : μ → InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.SubfieldWittVectorCondition_2 p n k len evalEqZero_3 c)
    (hpres : ∀ j, XIdentityGetCondition (𝒜.valuationIdentity_6 j) (n * k) 0 (den j) (cof j) (num j))
    (hLamBound_4 : ∀ (R : Type) [CommRing R] (c' : Option γ → R)
        (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
          (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, derivationInProof_2 c' x (ρ' i) = (c' none * x (.inl none)) ^ infinitePlaceInProof_43 * derivationInProof_2 c t (𝒜.ρ i))
    (hgIImpl : n + k + card φ + card μ ≤ infinitePlaceInProof_43) (hBB_2 : 𝒜.CardNatAbsCondition infinitePlaceInProof_43)
    (boundedDegreeDen_2 : ∀ j, Bounded infinitePlaceInProof_43 (den j) ∧ Bounded infinitePlaceInProof_43 (cof j) ∧ ∀ l, Bounded infinitePlaceInProof_43 (num j l))
    (hLe_48 : matrixSubmoduleZMod infinitePlaceInProof_43 ≤ continuousLinearMapProj_3)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card
        (μ × InrInlCarrier ζ φ) + card κ ≤ periodPairDerivWeierstrassP)
    (hyg : periodPairDerivWeierstrassP ≤ continuousLinearMapProj_3) (hden : Bounded continuousLinearMapProj_3 (∏ j, rename (algebraMapIdentity_9 j) (den j)))
    (hnum : ∀ l : μ × InrInlCarrier ζ φ, Bounded continuousLinearMapProj_3
      (rename (algebraMapIdentity_9 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (algebraMapIdentity_9 j) (den j)))
    (boundedDegree_142 : ∀ i, Bounded continuousLinearMapProj_3 (ρ' i)) (hB : SubringMvPolynomialCondition periodPairDerivWeierstrassP = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * subalgebraInProof_8 g₀ + 4 ≤ continuousLinearMapProj_3)
    (hKStrictBound : k < continuousLinearMapProj_3) (eNNRealOfReal_13 : card γ + 2 ≤ continuousLinearMapProj_3) (eNNRealOfReal_9 : card ι * k + 2 ≤ continuousLinearMapProj_3) (hBB' : B ≤ B')
    (hP : 3 * ((continuousLinearMapProj_3 : ℝ) + 2) ^ B ≤ P)
    (carrierInProof_15 : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → derivationInProof_2 c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (derivationInProof_2 c t (𝒜.z j f i) / derivationInProof_2 c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (derivationInProof_2 c t (𝒜.β j f) / derivationInProof_2 c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
        (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (RelativeForm.heightImpl c + logFinrank B' F) ≤ J →
          (∀ l, ht (t l) ≤ k * J) →
      derivationInProof_2 c t 𝒜.D ≠ 0 → (∀ j f, derivationInProof_2 c t (𝒜.β j f) ≠ 0) → (∀ i, derivationInProof_2 c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (derivationInProof_2 c t (𝒜.z j (a j w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (derivationInProof_2 c t (𝒜.z j (b j w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        infinitePlaceMult_2 (fun f => derivationInProof_2 c t (𝒜.β (evalEqZero_3 i) f) / derivationInProof_2 c t 𝒜.D) (a (evalEqZero_3 i))
            (b (evalEqZero_3 i)) := by
  classical
  subst hB
  obtain ⟨N, hMulBound_25, hCardEqBy_15⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b hJImpl httImpl hD hβ hρ hinf hfin horder
  have house := Arithmetic.V.DegreeOneTransfer.finrankFinrankPos
  have hHouseIdentity : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have hNeInProof : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ logFinrank B' F := ((logInProof F).2 B').1
  have hfE : cfInProof_2 F ≤ logFinrank B' F := by
    rw [← (logInProof F).1]; exact ((logInProof F).2 1).2.2 _ (hB1.trans hBB')
  have hRels_3 : 1 ≤ cfInProof_2 F := by rw [← (logInProof F).1]; exact ((logInProof F).2 1).1
  have hsB : logFinrank (SubringMvPolynomialCondition periodPairDerivWeierstrassP) F ≤ logFinrank B' F := ((logInProof F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((continuousLinearMapProj_3 : ℝ) + 2) ^ SubringMvPolynomialCondition periodPairDerivWeierstrassP := ⟨_, rfl⟩
  have hCastNonnegIdentity_5 : (0 : ℝ) ≤ continuousLinearMapProj_3 := Nat.cast_nonneg continuousLinearMapProj_3
  have hMvPolynomialIdentity_14 : (continuousLinearMapProj_3 : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have hAevalGtElim : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ continuousLinearMapProj_3 := by
    have : 4 * N + 4 ≤ continuousLinearMapProj_3 := by omega
    exact_mod_cast this
  have hRangeEqSumNonneg : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => valueNonneg_18 _
  have hContDiffOnIdentity : RelativeForm.heightImpl c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (RelativeForm.heightImpl c + logFinrank B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) hJImpl
  have hQs : 2 * logFinrank B' F ≤ Q * logFinrank B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have multinomialInProof_2 : 2 * RelativeForm.heightImpl c ≤ Q * RelativeForm.heightImpl c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have hJ0Impl : 0 < J := by linarith
  have hRels_2 : cfInProof_2 F ≤ J := by linarith
  have hSpanIdentity_3 : Q * (∑ x, ht (c x) + 2 * cfInProof_2 F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * RelativeForm.heightImpl c :=
      mul_le_mul_of_nonneg_left (by linarith) hAevalGtElim.le
    have h2 : Q * cfInProof_2 F ≤ Q * logFinrank B' F := mul_le_mul_of_nonneg_left hfE hAevalGtElim.le
    linarith
  have hLogFinrankEqBy : Q * logFinrank (SubringMvPolynomialCondition periodPairDerivWeierstrassP) F ≤ J := by
    have h1 : Q * logFinrank (SubringMvPolynomialCondition periodPairDerivWeierstrassP) F ≤ Q * logFinrank B' F := mul_le_mul_of_nonneg_left hsB hAevalGtElim.le
    linarith
  have hdivImpl : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' hAevalGtElim]; exact h
  have hCBound_4 : ∑ x, ht (c x) + 2 * cfInProof_2 F ≤ 1 / Q * J := hdivImpl _ hSpanIdentity_3
  have hcJ : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => valueNonneg_18 (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * cfInProof_2 F ≤ continuousLinearMapProj_3 * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ hAevalGtElim]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) hJ0Impl.le
      linarith
    have h2 : 1 * J ≤ continuousLinearMapProj_3 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0Impl.le
    linarith
  have h12 : 12 * (N * cfInProof_2 F) ≤ J := by
    have h1 : 4 * (N : ℝ) * cfInProof_2 F ≤ Q * cfInProof_2 F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * cfInProof_2 F ≤ Q * logFinrank B' F := mul_le_mul_of_nonneg_left hfE hAevalGtElim.le
    linarith
  have hNLeJ : (N : ℝ) * J ≤ continuousLinearMapProj_3 * J := mul_le_mul_of_nonneg_right (by linarith) hJ0Impl.le
  have hgJ : 1 / (continuousLinearMapProj_3 : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) hJ0Impl.le
  obtain ⟨matrixInProof_8, pointSubmodule_2, hMatrixPointSubmodule_2, hMatrixPointSubmodule, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, isSymmOneUnivIdentity, hSubNeNormPosIff, hDenominatorUniv, hytImpl⟩ := denominator F ι Finset.univ t
  have htBImpl : ∑ l ∈ Finset.univ, ht (t l) + 2 * cfInProof_2 F ≤ continuousLinearMapProj_3 * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => httImpl l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hCardIdentity_77 : (card ι : ℝ) * k + 2 ≤ continuousLinearMapProj_3 := by exact_mod_cast eNNRealOfReal_9
    have h1 := mul_le_mul_of_nonneg_right hCardIdentity_77 hJ0Impl.le
    linarith
  obtain ⟨hz, formHeightInProof_10⟩ := carrierInProof_15 F J c t hJ1 hcJ httImpl hD
  have hm := fun j : μ => hCardEqBy_15 F J (fun f i => derivationInProof_2 c t (𝒜.z j f i) / derivationInProof_2 c t 𝒜.D)
    (fun f => derivationInProof_2 c t (𝒜.β j f) / derivationInProof_2 c t 𝒜.D) (a j) (b j) hRels_2 (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, formHeightInProof_10 j f⟩) (hfin j) (hinf j)
  choose nn ww matrixInProof_43 gg matrixInProof_45 subalgebraInProof_6 matrixSubalgebra_2 matrixSubalgebra_4 matrixSubalgebra_3 hmjImpl using hm
  have realInProof_32 : ∀ j, 0 ≤ matrixSubalgebra_4 j ∧ 0 ≤ matrixSubalgebra_3 j := fun j => by
    obtain ⟨hLe_49, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := hmjImpl j
    obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(hHouseIdentity _).trans (hLe_49 pairIdentity true).2.1, (hHouseIdentity _).trans (hyg pairIdentity).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim matrixInProof_8 pointSubmodule_2
  let zzImpl : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt isSymmOneUnivIdentity)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then matrixInProof_43 q.1 r.1 else if r.2 =
            3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then matrixInProof_45 q.1 else subalgebraInProof_6 q.1) q.2))
    (fun l => l.2.elim (matrixSubalgebra_2 l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (continuousLinearMapProj_3 : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then matrixSubalgebra_3 q.1 / J else if r.2 = 3 then (continuousLinearMapProj_3 : ℝ) else matrixSubalgebra_4 q.1 / J)
        (fun r => if r = 0 then (continuousLinearMapProj_3 : ℝ) else varLocalHeight (subalgebraInProof_6 q.1) / J) q.2))
    (fun l => l.2.elim (continuousLinearMapProj_3 : ℝ) fun _ => matrixSubalgebra_4 l.1 / J)
  let xj : μ → LeadInlCarrier ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => zzImpl (.inl (.inl o))) fun v => zzImpl (.inl (.inr (j, v)))
  have hkeyImpl : ∀ j P, derivationInProof_2 cs (zzImpl ∘ Sum.inl) (rename (algebraMapIdentity_9 j) P) = derivationInProof_2 cs (xj j) P :=
    fun j P => derivationIdentity_48 cs _ j P
  have hfam : ∀ j, derivationInProof_2 cs (xj j) (den j) ≠ 0 ∧
      ∀ o, derivationInProof_2 cs (xj j) (den j) * zzImpl (.inr (j, o)) = derivationInProof_2 cs (xj j) (num j o) := by
    intro j
    obtain ⟨hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Impl, hMem_28, hM0Impl, hValuePos_36, formHeightInProof_9, hS0, hidImpl, hnorm⟩ := hmjImpl j
    have hxd : ∀ f s, xj j (LeadInlCarrier.polynomialMvPolynomial_5 f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = matrixInProof_43 j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hytImpl l (Finset.mem_univ _)).1)
      (by simp [evalDerivation, MvPolynomialLenData.valuationIdentity_6])
    simp only [MvPolynomialLenData.valuationIdentity_6, evalDerivation, Polynomial.eval₂_C] at hP
    obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
    have hBallMembership_2 := fun r s => Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCondition.inrInlEqInr (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (derivationInProof_2 c t 𝒜.D) (fun f => derivationInProof_2 c t (𝒜.β j f)) hD
          (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ (n * k) /
          (derivationInProof_2 c t (𝒜.β j f) / derivationInProof_2 c t 𝒜.D) =
        ∑ f, (matrixInProof_43 j f : F) * nn j f true ^ (n * k) / (derivationInProof_2 c t (𝒜.β j f) / derivationInProof_2 c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have frameInProof_2 : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (LeadInlCarrier.polynomialMvPolynomial_5 f false)) ^ (n * k) /
          (derivationInProof_2 c t (𝒜.β j f) / derivationInProof_2 c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (derivationInProof_2 c t (𝒜.β j f) / derivationInProof_2 c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have hprodImpl : ∏ f, derivationInProof_2 c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (derivationInProof_2 (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f =>
          isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (hNeInProof hMatrixPointSubmodule_2)
      · exact isUnit_iff_ne_zero.mpr (hNeInProof hSubNeNormPosIff)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (hNeInProof (hLe_49 f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (hNeInProof hU0Impl)
        · exact isUnit_iff_ne_zero.mpr (hNeInProof hM0Impl)
      · rw [hBallMembership_2, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodImpl hS0)
    have hden : algebraMap (𝓞 F) F (derivationInProof_2 cs (xj j) (den j)) =
        derivationInProof_2 (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))
            (den j) :=
      Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCondition.algebraMapEqDerivation _ _ _
    have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (zzImpl (.inr (j, l))))).mpr
        ⟨fun f s i => by
        change derivationInProof_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (derivationInProof_2 c t (𝒜.z j f i) / derivationInProof_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [hBallMembership_2, hBallMembership_2, hS, frameInProof_2]
        change algebraMap (𝓞 F) F (subalgebraInProof_6 j) * _ =
          algebraMap (𝓞 F) F (matrixInProof_45 j) * (_ + algebraMap (𝓞 F) F (matrixSubalgebra_2 j) * _)
        linear_combination (∏ f, derivationInProof_2 c t (𝒜.β j f)) * hidImpl⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCondition.algebraMapEqDerivation]
    exact hrel o
  have hptImpl : NumberFieldDenMvPolynomialMonData (∏ j, rename (algebraMapIdentity_9 j) (den j))
      (fun l : μ × InrInlCarrier ζ φ => rename (algebraMapIdentity_9 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (algebraMapIdentity_9 j) (den j)) continuousLinearMapProj_3 (SubringMvPolynomialCondition periodPairDerivWeierstrassP) (1 / ((continuousLinearMapProj_3 : ℝ) + 2) ^ SubringMvPolynomialCondition periodPairDerivWeierstrassP) J cs zzImpl τ matrixInProof_8 := by
    rw [← hQ]
    refine ⟨hdivImpl _ hLogFinrankEqBy, ?_, ?_, ?_, ?_, ⟨hMatrixPointSubmodule_2, (arithmeticFinrankLe matrixInProof_8).trans (hMatrixPointSubmodule.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact hMatrixPointSubmodule.trans hCBound_4
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hCBound_4
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨hDenominatorUniv.trans htBImpl, le_rfl⟩
        | some l => exact ⟨(hytImpl l (Finset.mem_univ _)).2.trans htBImpl, le_rfl⟩
      · obtain ⟨hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, -⟩ := hmjImpl j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn j f false) ≤ matrixSubalgebra_4 j / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f false).2.1
          · change matrixSubalgebra_4 j / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hNLeJ
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn j f true) ≤ matrixSubalgebra_4 j / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f true).2.1
          · change matrixSubalgebra_4 j / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hNLeJ
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (matrixInProof_43 j f) ≤ matrixSubalgebra_3 j / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hyg f).1
          · change matrixSubalgebra_3 j / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Impl]; exact hMatrixHnorm.trans hNLeJ
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (gg j f) ≤ continuousLinearMapProj_3 * J
          exact (hyg f).2.trans hNLeJ
      · obtain ⟨-, -, -, -, -, hMem_28, -, hValuePos_36, -⟩ := hmjImpl j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (matrixInProof_45 j) ≤ continuousLinearMapProj_3 * J
          exact hMem_28.trans hNLeJ
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (subalgebraInProof_6 j) ≤ varLocalHeight (subalgebraInProof_6 j) / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']
          · change varLocalHeight (subalgebraInProof_6 j) / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Impl]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hRels_2 (Nat.cast_nonneg N))).trans hNLeJ
      · obtain ⟨hLe_49, -, hNormEqLtOfLeOfLt_4, -, -, -, -, -, formHeightInProof_9, -⟩ := hmjImpl j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight (matrixSubalgebra_2 j) ≤ continuousLinearMapProj_3 * J
          exact formHeightInProof_9.trans hNLeJ
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change varLocalHeight (ww j f s i) ≤ matrixSubalgebra_4 j / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact ((hLe_49 f s).2.2 i).2
          · change matrixSubalgebra_4 j / J ≤ continuousLinearMapProj_3
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hNLeJ
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [hkeyImpl]; exact (hfam j).1
    · rintro ⟨j, o⟩
      change derivationInProof_2 cs (zzImpl ∘ Sum.inl) (∏ j, rename (algebraMapIdentity_9 j) (den j)) * zzImpl (.inr (j, o)) =
        derivationInProof_2 cs (zzImpl ∘ Sum.inl) (rename (algebraMapIdentity_9 j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (algebraMapIdentity_9 j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [hkeyImpl]
      rw [mul_right_comm, (hfam j).2 o]
  have hDenBound : ∀ i, derivationInProof_2 cs (zzImpl ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := hLamBound_4 F (fun g => algebraMap (𝓞 F) F (cs g))
        (fun l => algebraMap (𝓞 F) F ((zzImpl ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hytImpl l (Finset.mem_univ _)).1) i
    rw [Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCondition.algebraMapEqDerivation, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ varLocalHeight (subalgebraInProof_6 (evalEqZero_3 i)) / J + matrixSubalgebra_3 (evalEqZero_3 i) / J + ((n * k : ℕ) : ℝ) *
      (matrixSubalgebra_4 (evalEqZero_3 i) / J) ∧
      (varLocalHeight (subalgebraInProof_6 (evalEqZero_3 i)) / J + matrixSubalgebra_3 (evalEqZero_3 i) / J + ((n * k : ℕ) : ℝ) * (matrixSubalgebra_4 (evalEqZero_3 i) / J) + 1 / continuousLinearMapProj_3) * J ≤
        normFinrank (zzImpl (.inl (.inr (evalEqZero_3 i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, hValuePos_36, -, -, -, hnorm⟩ := hmjImpl (evalEqZero_3 i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (hHouseIdentity _) hJ0Impl.le) (div_nonneg (realInProof_32 _).2 hJ0Impl.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (realInProof_32 _).1 hJ0Impl.le)), ?_⟩
    change _ ≤ normFinrank (matrixInProof_45 (evalEqZero_3 i))
    have subgroupZMod_3 : J ≤ infinitePlaceMult_2 (fun f => derivationInProof_2 c t (𝒜.β (evalEqZero_3 i) f) / derivationInProof_2 c t 𝒜.D) (a (evalEqZero_3 i))
        (b (evalEqZero_3 i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ hd0Impl]; linarith only [horder i hi]
    have expand : (varLocalHeight (subalgebraInProof_6 (evalEqZero_3 i)) / J + matrixSubalgebra_3 (evalEqZero_3 i) / J + ((n * k : ℕ) : ℝ) *
        (matrixSubalgebra_4 (evalEqZero_3 i) / J) + 1 / continuousLinearMapProj_3) * J =
        varLocalHeight (subalgebraInProof_6 (evalEqZero_3 i)) + matrixSubalgebra_3 (evalEqZero_3 i) + ((n * k : ℕ) : ℝ) * matrixSubalgebra_4 (evalEqZero_3 i) + 1 / continuousLinearMapProj_3 * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ hJ0Impl.ne', div_mul_cancel₀ _ hJ0Impl.ne',
          mul_assoc,
        div_mul_cancel₀ _ hJ0Impl.ne']
    refine expand.trans_le ?_
    have h1 : matrixSubalgebra_3 (evalEqZero_3 i) + ((n * k : ℕ) : ℝ) * matrixSubalgebra_4 (evalEqZero_3 i) + J - N * cfInProof_2 F ≤
        normFinrank (matrixInProof_45 (evalEqZero_3 i)) := by
      linarith only [hnorm, subgroupZMod_3]
    linarith only [h1, hValuePos_36, h12, hgJ, hJ0Impl]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × InrInlCarrier ζ φ) κ _ _ ρ'
    (fun a => .inr (evalEqZero_3 a, .inr 0)) n len periodPairDerivWeierstrassP continuousLinearMapProj_3 hn hyL hyg hden hnum boundedDegree_142 F J
    (fun a => varLocalHeight (subalgebraInProof_6 (evalEqZero_3 a)) / J + matrixSubalgebra_3 (evalEqZero_3 a) / J + ((n * k : ℕ) : ℝ) * (matrixSubalgebra_4 (evalEqZero_3 a) / J)) cs zzImpl
        τ matrixInProof_8 hptImpl
    hDenBound hγ ?_
  intro p _ s hp hsN
  have hu : s matrixInProof_8 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have hcWImpl : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g)) := fun g => by
    change s (pointSubmodule_2 g) = s matrixInProof_8 * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len infinitePlaceInProof_43 evalEqZero_3 den cof num ρ' hn hpres hgIImpl hBB_2 boundedDegreeDen_2 hLamBound_4 p
      (s ∘ cs) _ hcWImpl
    (hchain p (hKStrictBound.trans hp) _) τ (fun j => matrixSubalgebra_4 j / J) (fun j => matrixSubalgebra_3 j / J)
    (fun j => ⟨div_nonneg (realInProof_32 j).1 hJ0Impl.le, fun f =>
        ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    continuousLinearMapProj_3 hLe_48

end Arithmetic.FixedDegree
