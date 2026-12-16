import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.EffectiveVojtaInequality.DegreeOneCharPStep.DenInlGt
import P.AbcPolynomialMethod.NumberFieldAbcTriples.DerivIdealSheafIteratePowLe

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory Arithmetic.V.DegreeOneTransfer.IntegersIsHomogeneousMonomialTheory
open Arithmetic.V.EffectiveForm
open Fintype (card)

private theorem arithmeticInProof_161 {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : AbcToolkit.AlgOfSizeQuotOfSizeCondition.MvPolynomialIsHomogeneousCondition_24 κ R y) (hR : R ≤ R') :
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.MvPolynomialIsHomogeneousCondition_24 κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem wittVectorDivisibility (finrankCastPos : AbcToolkit.AlgOfSizeQuotOfSizeCondition.NumberFieldIdealCondition_4) {G : ℕ → ℕ}
    (hG : ∀ b, b < G b) (wide : CardNumberFieldCondition_2 G) (algebra : EffectiveFormSteps.PrimeDenCondition G)
    (short : EffectiveFormSteps.CardNumberFieldCondition_8 G)
    (bound : EffectiveFormSteps.MvPolynomialBoundedDegreeCondition_2 G) {γ α β σ : Type} [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {n k d a a' κ E g addSubgroupLam W₀ PullBindCondition T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g)
    (haE : a + E ≤ g) (hκ : κ ≤ g)
    (hden : Bounded g den) (hnum : ∀ l, Bounded g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrrImpl : r ≤ r₁) (shortInProof_3 : (short d (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)).choose ≤ addSubgroupLam)
    (monicInProof_36 : W₀ = κ * k + addSubgroupLam + 2)
    (hSumMemRange : PullBindCondition = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * PullBindCondition + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * PullBindCondition + W₀ +
      Fintype.card (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) * W₀ +
      (Fintype.card (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (hValuePos_46 : 0 < k')
    (kInProof : 0 < ρ) (algebraMapInProof_148 : ρ ≤ 1) (algebraMapInProof_170 : ρ ≤ r / (4 * (addSubgroupLam + 1)))
    (hEqInProof_46 : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (hWideBound : ρ ≤ (wide d
      (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ))
      (β ⊕ Bool ⊕ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) ×
          (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * Arithmetic.intLogHeight (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
        SharpInequalityReduction.aevalIdentityInl_4 p _ n (β := β) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c) den) ≠ 0 →
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.SubmoduleDenCondition p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c) den)
            (fun l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.MvPolynomialIsHomogeneousCondition_24 κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M hptImpl hγ' hu hK
  have := Fintype.ofFinite σ
  have bGt := AbcToolkit.AlgOfSizeQuotOfSizeCondition.finrankFinrankPos
  obtain ⟨hBoundDen, hN₀⟩ := bound γ α den g hden
  have hbq :=
      fun q => bound γ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β
          (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ))
    (mvPolynomialInProof_71 den num e u a E Subtype.val q) (g + 1)
    (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.boundedDegreeDen den num e u Subtype.val hg1 haE hκ
        (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)).choose_spec
  generalize (short d (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)).choose = CsImpl at shortInProof_3 hC
  obtain ⟨hWideIdentity, hCardEqBy_6⟩ :=
    (wide d (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ))
      (β ⊕ Bool ⊕ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) ×
          (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose_spec
  generalize (wide d (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ))
    (β ⊕ Bool ⊕ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) ×
        (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose = ρ'
    at hWideBound hWideIdentity hCardEqBy_6
  classical
  have hValuePos_38 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le hWideIdentity) (by positivity)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' hWideBound
  have hgk : g + 1 ≤ k' := by have := hG (g + 1); omega
  set m := Fintype.card (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) with hm
  by_contra hContradiction_3
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have hAckBoundEqMulLeOfLeOneLeft : 1 ≤ ρ * J := hOneLeLogDiscr.trans hptImpl.discr
  have hJ0Impl : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h kInProof.le
    linarith
  have hMulEqMulLeOfLeOneLeft_5 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Impl.le algebraMapInProof_148
  have hJ1 : 1 ≤ J := hAckBoundEqMulLeOfLeOneLeft.trans hMulEqMulLeOfLeOneLeft_5
  have hMulLeOfLeOneLeftIdentity_2 : logDiscr F ≤ J := hptImpl.discr.trans hMulEqMulLeOfLeOneLeft_5
  have hform : ¬ AbcToolkit.AlgOfSizeQuotOfSizeCondition.MvPolynomialIsHomogeneousCondition_24 κ (r * J) fun i => z (.inl (e i)) := fun h =>
    hContradiction_3 (arithmeticInProof_161 h (mul_le_mul_of_nonneg_right hrrImpl hJ0Impl.le))
  have hd1Impl : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hMulEqMulEqOneComm : k ≤ k' := by omega
  have hPowBound_99 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have hzkImpl : ∀ l, varLocalHeight (z l) ≤ k * J := fun l =>
    (hptImpl.size l).1.trans (mul_le_mul_of_nonneg_right (hptImpl.size l).2 hJ0Impl.le)
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (valueNonneg_7 bGt (z l)).trans (hptImpl.size l).1) hJ0Impl
  set D : 𝓞 F := mvPolynomialInProof_13 c (z ∘ Sum.inl) den with hD
  have hEvalEqDen : eval (z ∘ Sum.inl) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c den) = D := evalEqDerivation_3 c _ den
  have hD0 : D ≠ 0 := hptImpl.denNeZero
  have hAddIdentity_73 : varLocalHeight D ≤ G g * ((k + 1) * J) :=
    have hKLeJ : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := hptImpl.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := hzkImpl (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, hValueNonneg_2, hBGt_2, hBGt⟩ := EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.uNeIdeal finrankCastPos D hD0
  rw [hd] at hBGt_2 hBGt
  set SubringSubtypeCondition : 𝓞 F := ζ * D with hEqInProof_36
  have hMulNeZeroDistinct_4 : SubringSubtypeCondition ≠ 0 := mul_ne_zero hValueNonneg_2 hD0
  set U : 𝓞 F := z (.inl u) ^ a * SubringSubtypeCondition ^ E with hU
  set y : (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have hMulIdentity_51 : ∀ b, varLocalHeight (y b) ≤ κ * k * J := fun b => by
    have := evalLeDegree bGt b.1 (fun s => z (.inl (e s))) (k * J) (fun s => hzkImpl _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, hLogDiscr, hLogDiscr_2⟩ := EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.oneLeLog_12
      (r * J + κ * k * J + addSubgroupLam * logDiscr F) (by positivity)
  have hClosureMembership : (addSubgroupLam : ℝ) * logDiscr F ≤ r * J / 4 := by
    have h1 : (addSubgroupLam : ℝ) * logDiscr F ≤ addSubgroupLam * (ρ * J) :=
      mul_le_mul_of_nonneg_left hptImpl.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (addSubgroupLam + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp algebraMapInProof_170
    have h3 := mul_le_mul_of_nonneg_right h2 hJ0Impl.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) → 𝓞 F, (∀ i, varLocalHeight (cc i) ≤ r * J)
      →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => cEqZero_6 bGt κ (r * J) (by positivity) _ hform cc hc hs
  obtain ⟨t, v, hdetImpl, heightLeFinrank⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) hMulIdentity_51
    (by linarith [mul_le_mul_of_nonneg_right shortInProof_3 (by linarith : (0 : ℝ) ≤ logDiscr F)]) hind
  set mm : (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) →
      (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with wideInProof_2
  have hLogIdentity_76 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have := arithmeticEqLog bGt (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, Arithmetic.intLogHeight]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, varLocalHeight (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (heightLeFinrank b i).1
    have h2 : CsImpl * logDiscr F ≤ addSubgroupLam * logDiscr F := mul_le_mul_of_nonneg_right shortInProof_3 (by linarith)
    change varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have hAddIdentity_78 : (W₀ : ℝ) = κ * k + addSubgroupLam + 2 := by rw [monicInProof_36]; push_cast; ring
  have hAddEqBy_38 : r * J + κ * k * J + addSubgroupLam * J + J ≤ W₀ * J := by
    rw [hAddIdentity_78]
    have := mul_le_of_le_one_left hJ0Impl.le hr1
    linarith
  have hMulEqMulLeMulOfNonnegRight : (addSubgroupLam : ℝ) * logDiscr F ≤ addSubgroupLam * J := mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 (Nat.cast_nonneg _)
  have hLogEqBy_18 : Real.log w ≤ W₀ * J := by linarith
  have hLogEqBy_68 : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + addSubgroupLam * logDiscr F := by positivity
    linarith
  have hAddIdentity_94 : (PullBindCondition : ℝ) = G g * (k + 1) + 2 * d := by rw [hSumMemRange]; push_cast; ring
  have polynomialInProof_117 : varLocalHeight D ≤ PullBindCondition * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [hAddIdentity_94]
    linarith
  have hMulEqBy_44 : varLocalHeight SubringSubtypeCondition ≤ PullBindCondition * J := by
    have : varLocalHeight D + 2 * d * logDiscr F ≤ PullBindCondition * J := by
      rw [hAddIdentity_94]
      linarith [mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have hAevalIdentity_48 : varLocalHeight ζ ≤ d * PullBindCondition * J := by
    have h1 := finrankBound_18 bGt ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * varLocalHeight D ≤ ((d : ℝ) - 1) * (PullBindCondition * J) :=
      mul_le_mul_of_nonneg_left polynomialInProof_117 (by linarith)
    linarith
  have hUBound_4 : varLocalHeight U ≤ a * k * J + E * PullBindCondition * J := by
    have h1 := mulLeAdd_3 bGt (z (.inl u) ^ a) (SubringSubtypeCondition ^ E)
    have h2 := powLeMul bGt (z (.inl u)) a
    have h3 := powLeMul bGt SubringSubtypeCondition E
    have h4 : (a : ℝ) * varLocalHeight (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (hzkImpl _) (by positivity)
    have h5 : (E : ℝ) * varLocalHeight SubringSubtypeCondition ≤ E * (PullBindCondition * J) := mul_le_mul_of_nonneg_left hMulEqBy_44 (by positivity)
    linarith
  have hAddIdentity_22 : ∀ b i, varLocalHeight (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le hJ0Impl.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * PullBindCondition + 2 * W₀ := by rw [hT]; push_cast; ring
  have hIdealIdentity : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * PullBindCondition * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ PullBindCondition * J ∧ 0 ≤ d * PullBindCondition * J ∧ 0 ≤ E * PullBindCondition * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set inlEqPow := inlInr_47 z ζ SubringSubtypeCondition U (w : 𝓞 F) t v y with hzx
  have hInrEqBy : ∀ x, varLocalHeight (inlEqPow (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change varLocalHeight ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight SubringSubtypeCondition ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change varLocalHeight (w : 𝓞 F) ≤ T * J
        rw [hLogIdentity_76]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change varLocalHeight (t b) ≤ T * J
      have := (heightLeFinrank b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change varLocalHeight (v b i) ≤ T * J
      have := (heightLeFinrank b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change varLocalHeight (mm b i) ≤ T * J
      have := hAddIdentity_22 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set realInProof_74 : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) → ℝ :=
    Sum.elim τ (fun x => varLocalHeight (inlEqPow (.inr x)) / J) with hInlEqBy
  have hInrEqLog : realInProof_74 (.inr (.inl 3)) = Real.log w / J := by
    change varLocalHeight (w : 𝓞 F) / J = _
    rw [hLogIdentity_76]
  have hInrIdentity_15 : realInProof_74 (.inr (.inl 1)) = varLocalHeight SubringSubtypeCondition / J := rfl
  have hkT : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have hByIdentity_135 : ∀ l, 0 ≤ realInProof_74 l ∧ realInProof_74 l ≤ T := by
    rintro (l | x)
    · exact ⟨inlInProof_57 l, (hptImpl.size l).2.trans hkT⟩
    · exact ⟨div_nonneg (valueNonneg_7 bGt _) hJ0Impl.le, (div_le_iff₀ hJ0Impl).mpr (hInrEqBy x)⟩
  set rr :=
      fun q : β ⊕ Bool ⊕ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) ×
          (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) =>
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (mvPolynomialInProof_71 den num e u a E Subtype.val q) with hrrImpl
  have hEvalIdentity_2 : ∀ l, eval (z ∘ Sum.inl) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (num l)) :=
    fun l => by rw [evalEqDerivation_3, evalEqDerivation_3]; exact hptImpl.rel l
  have hDenBound : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, varLocalHeight ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval inlEqPow (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) hAckBoundEqMulLeOfLeOneLeft (fun j => hptImpl.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp hWideBound
      have h3 := mul_le_mul_of_nonneg_right h2 hJ0Impl.le
      linarith
    · have := evalEqZero_37 (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c den)
        (fun l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v hEvalIdentity_2 q
      rw [hEvalEqDen] at this
      change eval inlEqPow (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (mvPolynomialInProof_71 den num e u a E Subtype.val q)) = 0
      rw [mvPolynomialIdentity_36]
      exact this
  set P : 𝓞 F := SubringSubtypeCondition * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have complexInProof_7 : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := complexInProof_7
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hMulNeZeroDistinct_4 hD0) hw0) hdetImpl
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have hValueNonneg_63 : M' ≠ 0 := mul_ne_zero hptImpl.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have hNormEqBy_4 : Arithmetic.intLogHeight M' ≤ k' * J := by
    have h1 := arithmeticBound M (Algebra.norm ℤ P)
    have h2 := normLeFinrank bGt P
    rw [hd] at h2
    have h3 := mulLeAdd_3 bGt (SubringSubtypeCondition * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := mulLeAdd_3 bGt (SubringSubtypeCondition * D) (w : 𝓞 F)
    have h5 := mulLeAdd_3 bGt SubringSubtypeCondition D
    have h6Impl := detLeCard_3 bGt (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => hAddIdentity_22 b i)
    rw [← hm] at h6Impl
    have h7 : varLocalHeight P ≤ 2 * PullBindCondition * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [hLogIdentity_76] at h4
      simp only [hP]
      linarith
    have h8Impl : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h9Impl : (d : ℝ) * varLocalHeight P ≤ d * (2 * PullBindCondition * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10Impl : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) hJ0Impl.le
    have h11Impl : (K₁ : ℝ) * J =
        k * J + d * (2 * PullBindCondition * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := hptImpl.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have hLogEqDivLeIff : Real.log w / J ≤ W₀ := (div_le_iff₀ hJ0Impl).mpr hLogEqBy_18
  have hLogEqLeDivIff : r ≤ Real.log w / J := (le_div_iff₀ hJ0Impl).mpr hLogEqBy_68
  set inrInl_57 : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * realInProof_74 (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * realInProof_74 (.inr (.inl 3)))
    with hMulEqMulLeOfLeOneLeft
  have htermImpl : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * realInProof_74 (.inr (.inl 3)) := fun i => by
    rw [hInrEqLog]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have hSumBound_3 : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ inrInl_57 j ∧
      inrInl_57 j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (Arithmetic.intLogHeight (Algebra.norm ℤ (inlEqPow ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ))) j))) /
              J) := by
    intro j hj
    rcases j with _ | j
    · have hG0Impl : 0 ≤ varLocalHeight SubringSubtypeCondition / J := div_nonneg (valueNonneg_7 bGt _) hJ0Impl.le
      have hInrIdentity_26 : inlEqPow (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (varLocalHeight SubringSubtypeCondition / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (varLocalHeight SubringSubtypeCondition / J)) + 1 / k' ≤ Arithmetic.intLogHeight (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [hMulEqMulLeOfLeOneLeft, hInrIdentity_15] using hB, by simpa [hMulEqMulLeOfLeOneLeft, hInrIdentity_15, hInrIdentity_26] using hA'⟩
      have hNormDistinct_2 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [Arithmetic.intLogHeight, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have hNormNeNormNeZeroIff_2 : Algebra.norm ℤ SubringSubtypeCondition ≠ 0 := Algebra.norm_ne_zero_iff.mpr hMulNeZeroDistinct_4
      have hNUImpl : Arithmetic.intLogHeight (Algebra.norm ℤ U) =
          a * Arithmetic.intLogHeight (Algebra.norm ℤ (z (.inl u))) + E * Arithmetic.intLogHeight (Algebra.norm ℤ SubringSubtypeCondition) := by
        rw [hU, map_mul, map_pow, map_pow, mulEqAdd_12 (pow_ne_zero _ hNormDistinct_2) (pow_ne_zero _ hNormNeNormNeZeroIff_2),
          powEqMul_7 hNormDistinct_2, powEqMul_7 hNormNeNormNeZeroIff_2]
      rw [hNUImpl, le_div_iff₀ hJ0Impl]
      have hkeyImpl : ((d : ℝ) * (γ' + E * (varLocalHeight SubringSubtypeCondition / J)) + 1 / k') * J =
          d * γ' * J + d * E * varLocalHeight SubringSubtypeCondition + J / k' := by
        field_simp
      rw [hkeyImpl]
      have h1 : (d : ℝ) * E * varLocalHeight SubringSubtypeCondition ≤ d * E * (varLocalHeight D + 2 * d * logDiscr F) :=
        mul_le_mul_of_nonneg_left hBGt_2 (by positivity)
      have h2 : (E : ℝ) * (d * (varLocalHeight D - 2 * d * logDiscr F)) ≤ E * Arithmetic.intLogHeight (Algebra.norm ℤ SubringSubtypeCondition) :=
        mul_le_mul_of_nonneg_left hBGt (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * logDiscr F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left hptImpl.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hEqInProof_46
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 hJ0Impl.le
        linarith [mul_nonneg kInProof.le hJ0Impl.le]
      have h6Impl : J / k' ≤ J / 2 := div_le_div_of_nonneg_left hJ0Impl.le (by norm_num) hPowBound_99
      linarith
    · have hjd : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hMulEqMulLeOfLeOneLeft]
      have hGj : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjd)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => htermImpl i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (Arithmetic.intLogHeight (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have hNormEqLog : Arithmetic.intLogHeight (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [complexInProof_7, powEqMul_7 (by exact_mod_cast (by omega : w ≠ 0)), Arithmetic.intLogHeight]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [hNormEqLog, Finset.sum_range_succ, hInrEqLog]
      simp only [hInrEqLog] at htermImpl
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left hLogEqDivLeIff (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have supportCoeff_37 : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [supportCoeff_37] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjd.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hMulEqLog_3 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have h6Impl : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, hMulEqLog_3, h6Impl]
  obtain ⟨p, hp, adjoinRootRingEquiv, hPDvdM, hkp, hnorm, hvan⟩ := hCardEqBy_6 F hd J inlEqPow rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) realInProof_74
    inrInl_57 M' (hptImpl.discr.trans (mul_le_mul_of_nonneg_right (hWideBound.trans (div_le_self hValuePos_38.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) hJ0Impl.le))
    (by
      rintro (l | x)
      · exact ⟨(hptImpl.size l).1, (hptImpl.size l).2.trans (by exact_mod_cast hMulEqMulEqOneComm)⟩
      · refine ⟨le_of_eq (by simp only [hInlEqBy, Sum.elim_inr]; field_simp), ?_⟩
        exact (hByIdentity_135 (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    hDenBound hSumBound_3 hValueNonneg_63 hNormEqBy_4
  have := hp
  have wittVector_115 : ∀ i, WittVector.constantCoeff (adjoinRootRingEquiv i P) ≠ 0 := by
    intro i h
    apply hPDvdM
    have h1 : WittVector.constantCoeff (∏ j, adjoinRootRingEquiv j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (adjoinRootRingEquiv i D) ≠ 0 := fun i => by
    have := wittVector_115 i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval
      (fun l => adjoinRootRingEquiv i (z (.inl l))) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv i ∘ c) den) = adjoinRootRingEquiv i D :=
    fun i => by
      rw [evalEqDerivation_3, hD, wittVectorEqDerivation]
      rfl
  have hProdEqDerivation : ∀ i, SharpInequalityReduction.aevalIdentityInl_4 p (ResidueGeometry.PrimeFieldClosure p) n (β := β)
      (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := denInlGt (K := ResidueGeometry.PrimeFieldClosure p) (S := ResidueGeometry.PrimeFieldClosure p) hn
      (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv i ∘ c) den) (fun l => adjoinRootRingEquiv i (z l))
    rw [h0, map_zero] at h1
    have h2 : SharpInequalityReduction.mvPolynomialWittVector p (ResidueGeometry.PrimeFieldClosure p) ((fun l => adjoinRootRingEquiv i (z l)) ∘ Sum.inl)
        (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv i ∘ c) den) = adjoinRootRingEquiv i D := by
      rw [← heval i]
      simp only [SharpInequalityReduction.mvPolynomialWittVector, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have hAevalIdentity_25 := hvan
  have hfunImpl : (fun q : (β ⊕ Bool ⊕ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) ×
      (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (adjoinRootRingEquiv q.2))
        (fun l => aevalIdentity p (fun _ : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β
            (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) × Fin d => n)
          (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => aevalIdentity p (fun _ : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β
            (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) × Fin d => n)
          (ResidueGeometry.PrimeFieldClosure p) (l, q.2))
        (AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28 (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv q.2 ∘ c) den)
            (fun l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, hrrImpl, mvPolynomialInductionOnEq, mvPolynomialIdentity_36]
  rw [hfunImpl] at hAevalIdentity_25
  obtain ⟨i, hi⟩ := hc₀ Γ k'
      (by omega) p (ResidueGeometry.PrimeFieldClosure p) α β σ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)
    (fun i => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv i ∘ c) den)
        (fun i l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv i ∘ c) (num l)) e u
    Subtype.val realInProof_74 γ' T s inrInl_57 (fun i => hBoundDen _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hByIdentity_135
    (fun b i => by
      change varLocalHeight (mm b i) / J ≤ s
      rw [div_le_iff₀ hJ0Impl, hs, sub_mul, div_mul_cancel₀ _ hJ0Impl.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => hPDvdM (dvd_mul_of_dvd_left h _)) (adjoinRootRingEquiv i) (hProdEqDerivation i))
    (le_of_eq (by rw [hMulEqMulLeOfLeOneLeft]; simp))
    (fun j hj => le_of_eq (by rw [hMulEqMulLeOfLeOneLeft]; simp))
    (fun q => adjoinRootRingEquiv q.2 (inlEqPow q.1)) hAevalIdentity_25
  have hdet' : (Matrix.of fun b j => adjoinRootRingEquiv i (inlEqPow (.inr (.inr (.inr (b, j, true)))))).det =
      adjoinRootRingEquiv i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hprodImpl : adjoinRootRingEquiv i SubringSubtypeCondition * eval
      (fun l => adjoinRootRingEquiv i (z (.inl l))) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (adjoinRootRingEquiv i ∘ c) den) *
      adjoinRootRingEquiv i (w : 𝓞 F) * (Matrix.of fun b j => adjoinRootRingEquiv i (inlEqPow (.inr (.inr (.inr (b, j, true)))))).det =
      adjoinRootRingEquiv i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact wittVector_115 i (by rw [← hprodImpl]; exact hi)

end ExplicitBounds.NumberFieldAbc.GrowthSteps
