module
public import P.FixedDegreeWittMethod.LocalValuationBounds.BoundedDegree
public import P.FixedDegreeWittMethod.LocalValuationBounds.EpPsum
public import P.FixedDegreeWittMethod.LocalValuationBounds.StarRingEndCondition
public import P.FixedDegreeWittMethod.LocalValuationBounds.InlCoeff
public import P.FixedDegreeWittMethod.LocalValuationBounds.OneLtLog

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial NumberField Arithmetic.WittVectorMethod.Core

def NumberFieldIsGaloisCondition_53 (δ k₁ k₂ cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : MvPolynomialSubringCondition ℚ η ζ)
    (S : 𝒞.InjInjectivePadicValNatData (algebraMap ℚ L) A E) (a₀ : A) (multiplicityLeMul : Bool) (Ps : Finset ℕ) (w : ℕ → PrImpl L) (rulesImpl : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ BoundedDegreeImpl S.Θ (w q) q (rulesImpl q) ∧ (∀ i, BoundedDegreeImpl (S.ρ i) (w q) q (rulesImpl q)) ∧
      (∀ a, WithTopCondition (w q) q (-rulesImpl q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, WithTopCondition (w q) q (-rulesImpl q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, WithTopCondition (w q) q (-rulesImpl q) (v (𝒞.zzImpl i) (S.ρ i σ))) ∧
      (∀ j, WithTopCondition (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, WithTopCondition (w q) q 0 (v (𝒞.zzImpl i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ rulesImpl q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (multiplicityLeMul = false → δ < q ∧ ∀ i, ValuationSubringIdealCondition (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, MatrixDerivationCondition δ (cN * (1 + ∑ q ∈ Ps, (rulesImpl q + 1) * Real.log q)) θ e' e vp β ∧
      (S.inlMemCone θ e' e vp β).GeneralPositionImpl k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.inlMemCone θ e' e vp β).SignIdentityWittVectorCondition T → T.SubringLamCondition k₁ k₂ → ∀ t ∈ T.formsImpl, WithTopCondition (w q) q 0 t) ∧
        pMemIdeal (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - ofRealIdentity_2 δ multiplicityLeMul * (k₁ + 1) ≤ padicValRat q β

def NumberFieldIsGaloisCondition_52 (δ k₁ k₂ c cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : MvPolynomialSubringCondition ℚ η ζ)
    (S : 𝒞.InjInjectivePadicValNatData (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.zzImpl i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.zzImpl i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, MatrixDerivationCondition δ (cN * (B + 1)) θ e' e vp β ∧ (S.inlMemCone θ e' e vp β).GeneralPositionImpl k₂ ∧
      (∀ T, (S.inlMemCone θ e' e vp β).SignIdentityWittVectorCondition T → T.SubringLamCondition k₁ k₂ → ∀ t ∈ T.formsImpl, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

open EqFalseOrEqTrueEpTheory in
theorem cardPosIffTransLe (psumInProof : DepLamCondition) (iSupConstZero : NumberFieldIsGaloisCondition_19) (psumInProof_3 : NumberFieldIsGaloisCondition_24) (psumInProof_2 : NumberFieldOverCondition) (δ k₁ : ℕ) {k₂ : ℕ}
    (hk₂ : 0 < k₂) : NumberFieldIsGaloisCondition_53 δ k₁ k₂ (arithmeticSubmoduleMatrix_26 δ k₁) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ multiplicityLeMul Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ multiplicityLeMul = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ ofRealIdentity_2 δ multiplicityLeMul := by
    cases multiplicityLeMul
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [ofRealIdentity_2, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ ofRealIdentity_2 δ multiplicityLeMul ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true multiplicityLeMul with hc | hc
    · exact Or.inl (by rw [ofRealIdentity_2, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ arithmeticSubmoduleMatrix_46 δ (B q) := fun i q => by
    have := hE i
    rw [arithmeticSubmoduleMatrix_46]
    gcongr
  choose θ hDifferentiableAtEqDifferentiable logHeightInProof_14 _ hIsIntegralEqPolynomial_2 hθ using fun i => cardNeValuation iSupConstZero psumInProof psumInProof_2 (S.injInProof_3 i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed formHeightInProof_11 he0 heImpl using fun i => valuationIdentity_61 psumInProof_3 psumInProof_2 (S.injInProof_3 i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => valuationCondition_31 (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.injInProof a₀).CondSuccCondition (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := arithmeticSubmoduleMatrix_43 δ (B q)) hA
    (by rw [arithmeticSubmoduleMatrix_43]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, hNeInProof, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ arithmeticSubmoduleMatrix_26 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, WithTopCondition (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.injInProof a₀).CondSuccCondition (w q) a → WithTopCondition (w q) q (arithmeticSubmoduleMatrix_43 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.injInProof a₀).CondSuccCondition (w q) a → WithTopCondition (w q) q (arithmeticSubmoduleMatrix_43 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := existsDegreeCard psumInProof_3 psumInProof_2 (S.injInProof a₀) Ps w B (fun q => arithmeticSubmoduleMatrix_43 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), logHeightLeNatDegree k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).lamNeZero (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊pMemIdeal (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, WithTopCondition (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : ValuationCondition_34 (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [ValuationCondition_34, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := valuationBound_61 (h q hq).1 (h1.lamNeZero (h q hq).1)
    refine ⟨valuationIff_3.2 h2, nBound_14 (h q hq).1 (h1.lamNeZero (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (powStrictBound_10 (valuationNeZero_2 (h q hq).1) (valuationLtOne_27 (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (ofRealIdentity_2 δ multiplicityLeMul : ℤ) * (k₁ + 1) + 1 ≤ arithmeticSubmoduleMatrix_26 δ k₁ := by exact_mod_cast addBound_263 δ k₁ multiplicityLeMul
  have ha0 : (0 : ℤ) ≤ ofRealIdentity_2 δ multiplicityLeMul := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ ofRealIdentity_2 δ multiplicityLeMul * k₁ := by positivity
  have depInProof_135 : ∀ q, (B q : ℤ) ≤ arithmeticSubmoduleMatrix_26 δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (idealNeZero_4 (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, idealInProof_20 Ps fun _ => ofRealIdentity_2 δ multiplicityLeMul, idealInProof_20 Ps fun q => m q - ofRealIdentity_2 δ multiplicityLeMul * (k₁ + 1),
    ⟨?_, heightLeLog_2 hs fun q _ => ?_, heightLeLog_2 hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, hIsIntegralEqPolynomial_2, he0, hNeInProof⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(hDifferentiableAtEqDifferentiable i).trans_le (by exact_mod_cast hE i), logHeightLeNatDegree k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (arithmeticSubmoduleMatrix_46 δ (B q)) hδ
        rw [arithmeticSubmoduleMatrix_43]
        omega)) (logHeightInProof_14 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), logHeightLeNatDegree k₁ (hE i) (fun q => by
        rw [arithmeticSubmoduleMatrix_43]
        omega) (formHeightInProof_11 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [depInProof_135 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [depInProof_135 q]
  · obtain ⟨hq', -, -, hb, hzzImpl, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have hAevalIdentity_67 : ∀ i σ, T.polynomialMvPolynomial i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have hEpEqAeval : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have ez : ∀ i σ, T.z i σ = v (𝒞.zzImpl i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have hAevalIdentity_95 : ∀ a, T.epImpl a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have hDivIdentity : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have eyImpl : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have evalIdentity_62 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (ofRealIdentity_2 δ multiplicityLeMul : ℤ) :=
      f₂ ▸ valuationIdentity_97 hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - ofRealIdentity_2 δ multiplicityLeMul * (k₁ + 1)) :=
      f₃ ▸ valuationIdentity_97 hs _ hq' hq
    refine valuationLeOne_25 T hq' hT (a := ofRealIdentity_2 δ multiplicityLeMul) (B := B q) (G := δ * arithmeticSubmoduleMatrix_46 δ (B q))
      (N := arithmeticSubmoduleMatrix_43 δ (B q)) (m := m q) ((S.injInProof a₀).CondSuccCondition (w q)) (fun i => (S.injInProof_3 i (S.s i a₀)).CondSuccCondition (w q))
      (fun i a ha => by rw [f₁]; exact S.injInProof_2 ha i) (by rw [arithmeticSubmoduleMatrix_43]; omega) (hm q hq).2.2
      (fun i σ => hAevalIdentity_67 i σ ▸ (hθ i q hq).1 σ) (fun i σ => hEpEqAeval i σ ▸ heImpl i q hq σ)
      (fun i σ => ez i σ ▸ ⟨fun hn => aevalInProof_22 _ hn _ _ (hz₀ i), hzzImpl i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => hAevalIdentity_95 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => eyImpl j a ▸ ⟨fun hn => aevalInProof_22 _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => hDivIdentity a ▸ ⟨fun hn => aevalInProof_22 _ hn _ _ (hm q hq).1, (hb a).1⟩) (valuationIff_3.2 evalIdentity_62.le) ?_ ?_
    · refine valuationConditionMemUniv hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [hAevalIdentity_67, hAevalIdentity_67]
      exact valuationConditionAeval _ hn hj _ (hθ i q hq).2.2
    · refine valuationConditionMemUniv hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [hAevalIdentity_67, hAevalIdentity_67]
      exact (not_le.1 (mt valuationIff_3.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [ValuationCondition_34, map_mul, map_pow, evalIdentity_62, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (valuationNeZero_2 hq')]
      exact valuationBound_66 hq' (by push_cast; omega)
    · simp only [hAevalIdentity_95]
      exact psum e q hq (he q hq)
  · rw [padicValRatIdentity hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (pMemIdeal (w q) q (v 𝒞.be (S.Θ a₀)))]

variable {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] {𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ} {δ k k₁ k₂ M N : ℕ}
  {D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ} {b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ}

theorem uniformPointsSize {mvPolynomialSubring cN : ℕ} (uniformPoints : NumberFieldIsGaloisCondition_42 𝒜 δ k 𝒜.inf mvPolynomialSubring) (cardInProof_126 : NumberFieldIsGaloisCondition_52 δ k₁ k₂ (Fintype.card η + Fintype.card ζ) cN)
    (mvPolynomialInProof_1030 : IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ none) k₁ k₂ D' N b) : NumberFieldIsGaloisCondition_37 𝒜 δ k N D' b (cN * (mvPolynomialSubring + 1)) := by
  intro J c t L _ _ _ ϑ τ h hptImpl hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := uniformPoints J c t L ϑ hptImpl
  obtain ⟨hPsum_3, hOfComplex, hPsum_2⟩ := hτ τ
  have hJImpl : 1 ≤ J := hptImpl.size.1
  have hD : (ptsIdentity 𝒜 𝒜.inf c t).D ≠ 0 := hptImpl.theoremProved.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.nodeInProof c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.polynomialMvPolynomial i a₀, hΘ]
    exact evalIdentity_91 c t _ ϑ
  have hvalImpl : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (polynomialAlgebraicNumbers c t)) / (((ptsIdentity 𝒜 𝒜.inf c t).D : ℚ) : L) =
        subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) x P / polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact evalIdentity_91 c t P x) (ringHomCompApplyGt c t 𝒜.D)
  have submoduleSubfield_4 : ∀ j, ‖τ (aeval (S.Θ a₀) ((ptsIdentity 𝒜 𝒜.inf c t).y j) / (((ptsIdentity 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (hvalImpl _ ϑ)).le.trans (hy j)
  have onePointSubfield : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((ptsIdentity 𝒜 𝒜.inf c t).zzImpl i) /
      (((ptsIdentity 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (hvalImpl _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (ptsIdentity 𝒜 𝒜.inf c t).be / (((ptsIdentity 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.toSubmoduleAlg c t ϑ 𝒜.inf := by
    rw [hΘ]; exact hvalImpl _ ϑ
  obtain ⟨θ, e', e, vp, β, argumentInProof_2, leMaxRight, hRootInProof_4, hβ⟩ :=
    cardInProof_126 L η ζ A E (ptsIdentity 𝒜 𝒜.inf c t) S a₀ τ (mvPolynomialSubring * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh hPsum_3 hOfComplex hPsum_2 submoduleSubfield_4 onePointSubfield
  have hdegImpl : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (argumentInProof_2.1 p hp).1
  have key : (cN : ℝ) * (mvPolynomialSubring * J + 1) ≤ ((cN * (mvPolynomialSubring + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg mvPolynomialSubring : (0 : ℝ) ≤ mvPolynomialSubring)]
  have filterInProof_54 : β ≠ 0 := fun h0 => leMaxRight.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨inlCoeff θ e' e vp β, fun v => ?_, by simpa [inlCoeff] using filterInProof_54, ?_, fun t' elimPos infInProof_4 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [inlCoeff]
      split_ifs
      · exact ((argumentInProof_2.1 (θ i) (by simp)).2 l).trans key
      · exact ((argumentInProof_2.1 (e' i) (by simp)).2 l).trans key
    · exact ((argumentInProof_2.1 e (by simp)).2 l).trans key
    · simp only [inlCoeff]
      split_ifs
      · exact argumentInProof_2.2.1.trans key
      · exact argumentInProof_2.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [inlCoeff] using this
  · have hagImpl := mvPolynomialGtPtsIdentity (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => hdegImpl _ (by simp)) (fun i => hdegImpl _ (by simp)) (hdegImpl _ (by simp)) t' elimPos infInProof_4
    obtain ⟨-, hCS⟩ := mvPolynomialInProof_1030 L (polynomialAlgebraicNumbers c fun l => (t' l : L))
    obtain ⟨hHunit, hunit⟩ := hCS A E (hagImpl.oneLtLog (S.inlMemCone θ e' e vp β))
    have hPsum : polynomialAlgebraicNumbers c (fun l => (t' l : L)) D' ≠ 0 := hHunit ((hagImpl.gEqZero _ k₂).2 leMaxRight)
    refine ⟨fun h0 => hPsum (by rw [← ringHomCompApplyGt, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, elimSym_2, hok, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 hPsum)
    have realInProof_70 : r a ∈ T.formsImpl := hrange ▸ Set.mem_range_self a
    have hb := hRootInProof_4 T ((hagImpl.iffInf _ T).1 elimSym_2) hok (r a) realInProof_70
    have hra : ((polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, ringHomCompApplyGt, ringHomCompApplyGt, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hPsum)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg mvPolynomialSubring : (0 : ℝ) ≤ mvPolynomialSubring)]

namespace SizedImpl

theorem algebraMapIdentity_100 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (polynomialAlgebraicNumbers c t) = polynomialAlgebraicNumbers c (fun l => (t l : L)) := by
  rw [mvPolynomialRingHomExtEq_2]; congr 1

theorem evalIdentity_91 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (polynomialAlgebraicNumbers c t)).eval₂ (algebraMap ℚ L) x = subInProof_4 c (fun l => (t l : L)) x P := by
  rw [eval₂_map, algebraMapIdentity_100]; rfl

theorem mvPolynomialGt_14 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ) (ht : t' ∘ toLexIdentity = t) :
    (polynomialAlgebraicNumbers c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (toLexIdentity (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (polynomialAlgebraicNumbers c t) := by
  subst ht
  rw [algebraMapIdentity_100]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [polynomialAlgebraicNumbers]
  · rcases i with g | l <;> simp [polynomialAlgebraicNumbers, toLexIdentity]

theorem hwPrimes_2 (psumInProof_5 : PrimePadicValNatCondition) (psumInProof_4 : NumberFieldOverCondition_4) {g : φ} {eSImpl cN : ℕ} (hS : NumberFieldIsGaloisCondition_42 𝒜 δ k g eSImpl)
    (hN : NumberFieldIsGaloisCondition_53 δ k₁ k₂ cN) (mvPolynomialInProof_1030 : IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ (some g)) k₁ k₂ D' N b) :
    NumberFieldIsGaloisCondition_36 𝒜 δ k k₁ N g D' b (cN * (1 + eSImpl + k)) := by
  intro J c t L _ _ _ ϑ Ps w hptImpl hAevalIdentity_9 hPs
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, hVJ, hfin, -⟩ := hS J c t L ϑ hptImpl
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → PrImpl L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.nodeInProof c t ϑ g i := fun i => by
    rw [← S.polynomialMvPolynomial i a₀, hΘ]; exact evalIdentity_91 c t (𝒜.polynomialMvPolynomial g i) ϑ
  obtain ⟨θ, e', e, vp, β, hValuationIdentity_2, leMaxRight, hq⟩ := hN L η ζ A E (ptsIdentity 𝒜 g c t) S a₀ (𝒜.multiplicityLeMul g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) hptImpl.field.1 hA hE
    hptImpl.theoremProved.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨aevalSubalgebraCoe_2, hyv, hzvImpl, hcrImpl⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p aevalSubalgebraCoe_2
      rw [hw' p]
      refine ⟨aevalSubalgebraCoe_2, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(hcrImpl hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (polynomialAlgebraicNumbers c t)) / ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, aevalIdentity_366, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.zzImpl g i).map (polynomialAlgebraicNumbers c t)) /
          ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, aevalIdentity_366, zpow_zero, map_one]; exact hzvImpl i
      · rw [hx i]; exact (hcrImpl hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + eSImpl + k) : ℕ) : ℝ) * J := by
    have hBallMembership := psumInProof_5 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact hAevalIdentity_9
    rw [← sub_nonneg]
    have hJImpl := hptImpl.size.1
    have cardInProof_126 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hBallMembership.trans hVJ) hsum) cardInProof_126,
      mul_le_mul_of_nonneg_left hJImpl cardInProof_126]
  refine ⟨inlCoeff_5 δ θ e' e vp β, fun v => ?_,
    fun h0 => leMaxRight.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((hValuationIdentity_2.1 (θ i) (by simp)).2 k).trans hH
      · exact ((hValuationIdentity_2.1 (e' i) (by simp)).2 k).trans hH
    · exact ((hValuationIdentity_2.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact hValuationIdentity_2.2.1.trans hH
      · exact hValuationIdentity_2.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (polynomialAlgebraicNumbers c t)) / ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L) = 𝒜.toSubmoduleAlg c t ϑ g := by
      rw [hΘ]; exact aevalIdentity_366 c t (𝒜.be g) 𝒜.D ϑ
    have hov := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at hov
    rw [← hbv]; exact hov
  · have hdegImpl : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (hValuationIdentity_2.1 a ha).1
    have hSI : (mvPolynomialInProof_151 𝒜 δ (some g)).PadicValNatData_2 (polynomialAlgebraicNumbers c fun l => (t' l : L))
        ((ptsIdentity 𝒜 g c t).inlMemCone θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (mvPolynomialGt_14 c t t' ht) 𝒜.D
        vp := (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := mvPolynomialRename_8 c t t' ht 𝒜.W
        be := mvPolynomialRename_8 c t t' ht (𝒜.be g)
        e := sumIdentity_292 _ _ (fun k => MvPolynomial.X (Sum.inr (evalEqUniv (σ := σ) (some g) (.inr (.inl k)))))
          e (hdegImpl e (by simp)) fun k => (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => mvPolynomialRename_8 c t t' ht (𝒜.y g j)
        polynomialMvPolynomial := fun i => mvPolynomialRename_8 c t t' ht (𝒜.polynomialMvPolynomial g i)
        idealMvPolynomial := fun i => mvPolynomialRename_8 c t t' ht (𝒜.idealMvPolynomial g i)
        zzImpl := fun i => mvPolynomialRename_8 c t t' ht (𝒜.zzImpl g i)
        θ := fun i => sumIdentity_292 _ _
          (fun k => MvPolynomial.X (Sum.inr (evalEqUniv (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (hdegImpl _ (by simp))
          fun k => (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => sumIdentity_292 _ _
          (fun k => MvPolynomial.X (Sum.inr (evalEqUniv (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (hdegImpl _ (by simp))
          fun k => (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := mvPolynomialInProof_1030 L (polynomialAlgebraicNumbers c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.inlMemCone θ e' e vp β).injEvalIdentity hSI)
    have hOrder_3 := hgen (MvPolynomialSubringCondition.InjInjectivePadicValNatData.generalPosition_8 hSI _ leMaxRight)
    have hχ : ∀ P, polynomialAlgebraicNumbers c (fun l => (t' l : L)) P = ((polynomialAlgebraicNumbers c t' P : ℚ) : L) := fun P => by
      rw [← algebraMapIdentity_237, eq_ratCast]
    have hValueNonneg_52 : polynomialAlgebraicNumbers c t' D' ≠ 0 := fun h => hOrder_3 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, hSubalgebraIdentity_5, epInProof_3, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr hOrder_3)
    refine ⟨hValueNonneg_52, fun p hp a => ?_⟩
    have logSc := (hq p (Finset.mem_image_of_mem _ hp)).1 T (MvPolynomialSubringCondition.InjInjectivePadicValNatData.evalIdentity_233 hSI _ hSubalgebraIdentity_5) epInProof_3 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at logSc
    have hra : r a = ((polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast hValueNonneg_52)), mul_comm]
      exact h1
    rw [hra] at logSc
    by_cases hx0 : polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N = 0
    · simp [hx0]
    · exact (psumInProof_4 L (w p) p 0 _ (hPs p hp).1 hx0).mp logSc

def sizedInProof_11 (e : ℕ → ℕ) (G : ℕ) : ℕ := arithmeticSubmoduleMatrix_26 G G * (1 + e G + G)
def sizedInProof_8 (e : ℕ → ℕ) (G : ℕ) : ℕ := epInProof G G G * (e G + 1)

theorem hwPrimes (psumInProof_5 : PrimePadicValNatCondition) (psumInProof_4 : NumberFieldOverCondition_4) (psumInProof : DepLamCondition) (iSupConstZero : NumberFieldIsGaloisCondition_19) (psumInProof_3 : NumberFieldIsGaloisCondition_24)
    (psumInProof_2 : NumberFieldOverCondition) {e : ℕ → ℕ} (hS : AlgCardCondition e) : AlgMvPolynomialCondition_2 (sizedInProof_11 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G g D' b hA hG hk₂ mvPolynomialInProof_1030 J c t L _ _ _ ϑ Ps w hptImpl hsum hPs
  obtain ⟨Y, h₁, h₂⟩ := hwPrimes_2 psumInProof_5 psumInProof_4 (hS γ σ ν η ζ φ 𝒜 δ k G g hA (by omega))
    (cardPosIffTransLe psumInProof iSupConstZero psumInProof_3 psumInProof_2 δ k₁ hk₂) mvPolynomialInProof_1030 J c t L ϑ Ps w hptImpl hsum hPs
  refine ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans hptImpl.size.1)), h₂⟩
  unfold sizedInProof_11 arithmeticSubmoduleMatrix_26
  gcongr <;> omega

theorem cardInProof_91 (supportCoeff_37 : NumberFieldStarRingEndCondition) {e : ℕ → ℕ} (hS : AlgCardCondition e) : AlgMvPolynomialCondition_4 (sizedInProof_8 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G D' b hA hG hk₂ mvPolynomialInProof_1030 J c t L _ _ _ ϑ τ h hptImpl hh hy hz
  obtain ⟨Y, h₁, h₂, h₃, h₄⟩ := uniformPointsSize (hS γ σ ν η ζ φ 𝒜 δ k G _ hA (by omega)) (numberFieldIsGalois_2 supportCoeff_37 δ k₁ k₂ _ hk₂) mvPolynomialInProof_1030
    J c t L ϑ τ h hptImpl hh hy hz
  have le : ((epInProof δ k₂ (Fintype.card η + Fintype.card ζ) * (e G + 1) : ℕ) : ℝ) ≤ sizedInProof_8 e G := by
    refine Nat.cast_le.2 ?_
    unfold sizedInProof_8 epInProof
    gcongr <;> omega
  exact ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans hptImpl.size.1)), h₂, h₃, fun t' a a' =>
    ⟨(h₄ t' a a').1, fun i => ((h₄ t' a a').2 i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le (by positivity)))⟩⟩

end SizedImpl
end Arithmetic.WittVectorMethod.Loc
