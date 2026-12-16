import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.IsUnitDet
import P.SiegelSubdomainBounds.SiegelReductionTheory.MvPolynomial
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcMin
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRConditionCoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.LieSubmodule

set_option autoImplicit false
namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toRCast (M : matrixSymplecticGroup g ℤ) : toR (derivationInProof M) = matrixInProof_33 M := by
  ext i j; simp [toR, derivationInProof, matrixInProof_33]

private lemma mulIdentity_21 (A B : matrixSymplecticGroup g ℤ) : matrixInProof_33 (A * B) = matrixInProof_33 A * matrixInProof_33 B := by
  ext i j; simp [matrixInProof_33, Matrix.mul_apply]

private lemma mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := by
  ext i j; simp [derivationInProof, Matrix.mul_apply]

private lemma toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma matrixEqOne_63 : matrixInProof_33 (1 : matrixSymplecticGroup g ℤ) = 1 := by
  ext i j; simp [matrixInProof_33, Matrix.one_apply]

private lemma oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 := by
  ext i j; simp [derivationInProof, Matrix.one_apply]

private lemma matrixIdentity_1105 (A : matrixSymplecticGroup g ℤ) : matrixInProof_33 Aᵀ = (matrixInProof_33 A)ᵀ := by
  ext i j; simp [matrixInProof_33]

private lemma matrixOneApplyEq_3 : matrixInProof_33 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [matrixInProof_33, Matrix.J, Matrix.one_apply]

private lemma mulEqOne_16 (γ : submoduleAddSubmonoid g) : γ.1 * (γ⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel γ)

private lemma mulEqOne_26 (γ : submoduleAddSubmonoid g) : (γ⁻¹).1 * γ.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel γ)

private lemma derivationIdentity_47 (q : matrixSymplecticGroup g ℚ) : ∃ (d : ℕ) (z : matrixSymplecticGroup g ℤ), 0 < d ∧ derivationInProof z = (d : ℚ) • q := by
  classical
  let d : ℕ := ∏ p, ∏ r, (q p r).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun r _ => (q p r).den_pos
  refine ⟨d, Matrix.of fun p r => ((d / (q p r).den : ℕ) : ℤ) * (q p r).num, hd, ?_⟩
  ext p r
  have hdvd : (q p r).den ∣ d := dvd_trans (Finset.dvd_prod_of_mem (fun r => (q p r).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun p => ∏ r, (q p r).den) (Finset.mem_univ p))
  have hden : ((q p r).den : ℚ) ≠ 0 := by exact_mod_cast (q p r).den_ne_zero
  have hk : ((d / (q p r).den : ℕ) : ℚ) = (d : ℚ) / (q p r).den := Nat.cast_div hdvd hden
  simp only [derivationInProof, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hk]
  rw [← Rat.mul_den_eq_num]
  field_simp

private lemma subEqSubmoduleSystem_3 (𝔷 : Lie g) : ∃ F₀ : Finset (matrixSymplecticGroup g ℤ), (∀ z ∈ F₀, matrixInProof_33 z ∈ submoduleInProof_2 𝔷) ∧
    submoduleInProof_2 𝔷 ≤ Submodule.span ℝ (matrixInProof_33 '' (F₀ : Set (matrixSymplecticGroup g ℤ))) := by
  classical
  let S : Set (matrixSymplecticGroup g ℤ) := {z | derivationInProof z ∈ 𝔷}
  have hle : submoduleInProof_2 𝔷 ≤ Submodule.span ℝ (matrixInProof_33 '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, z, hd, hz⟩ := derivationIdentity_47 q
    have hCoeffMemS : z ∈ S := by
      show derivationInProof z ∈ 𝔷
      rw [hz]; exact 𝔷.smul_mem _ hq
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have : matrixInProof_33 z = (d : ℝ) • toR q := by
      rw [← toRCast, hz]; ext i j; simp [toR]
    have h2 : toR q = (d : ℝ)⁻¹ • matrixInProof_33 z := by rw [this, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    show toR q ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hCoeffMemS, rfl⟩)
  have hfg : (Submodule.span ℝ (matrixInProof_33 '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', hComplEmbPreimageEqMemComplEmb, hIteratedPreimageEqAlgebraMap⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F₀, hSubsetSetImageIff, hSubsetSetImageIff_2⟩ := Finset.subset_set_image_iff.1 hComplEmbPreimageEqMemComplEmb
  refine ⟨F₀, fun z hz => ?_, ?_⟩
  · rw [← toRCast]; exact Submodule.subset_span ⟨derivationInProof z, hSubsetSetImageIff hz, rfl⟩
  · rw [← Finset.coe_image, hSubsetSetImageIff_2, ← hIteratedPreimageEqAlgebraMap]; exact hle


private lemma mulIdentity_1289 (γ : submoduleAddSubmonoid g) :
    J (Fin g) ℝ * matrixInProof_33 γ.1 = (matrixInProof_33 (γ⁻¹).1)ᵀ * J (Fin g) ℝ := by
  have hT : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := by
    exact SymplecticGroup.mem_iff'.1 γ.2
  have hR : (matrixInProof_33 γ.1)ᵀ * J (Fin g) ℝ * matrixInProof_33 γ.1 = J (Fin g) ℝ := by
    have := congrArg matrixInProof_33 hT
    simpa only [mulIdentity_21, matrixIdentity_1105, matrixOneApplyEq_3] using this
  have hGH : matrixInProof_33 γ.1 * matrixInProof_33 (γ⁻¹).1 = 1 := by rw [← mulIdentity_21, mulEqOne_16, matrixEqOne_63]
  calc J (Fin g) ℝ * matrixInProof_33 γ.1 = (matrixInProof_33 γ.1 * matrixInProof_33 (γ⁻¹).1)ᵀ * J (Fin g) ℝ * matrixInProof_33 γ.1 := by
        rw [hGH, transpose_one, Matrix.one_mul]
    _ = (matrixInProof_33 (γ⁻¹).1)ᵀ * ((matrixInProof_33 γ.1)ᵀ * J (Fin g) ℝ * matrixInProof_33 γ.1) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]

private lemma arithmeticActionEqMatrix_5 (γ : submoduleAddSubmonoid g) (τ : Pt g) (hτ : τ ∈ pNeEval g) :
    ofRealIdentity (arithmeticActionImpl γ.1 τ) = matrixInProof_33 γ.1 * ofRealIdentity τ * matrixInProof_33 (γ⁻¹).1 ∧
      matrixInProof_17 (arithmeticActionImpl γ.1 τ) = (matrixInProof_33 (γ⁻¹).1)ᵀ * matrixInProof_17 τ * matrixInProof_33 (γ⁻¹).1 := by
  obtain ⟨hact, hspImpl, -, hQ⟩ := zmultiplesInProof g
  have hα := (hspImpl γ).1
  have hcx : ofRealIdentity (arithmeticActionImpl γ.1 τ) = matrixInProof_33 γ.1 * ofRealIdentity τ * matrixInProof_33 (γ⁻¹).1 := by
    rw [hact, ((hQ _ hα).2 τ hτ).2.1, toRCast,
      Matrix.inv_eq_right_inv (by rw [← mulIdentity_21, mulEqOne_16, matrixEqOne_63])]
  refine ⟨hcx, ?_⟩
  rw [matrixInProof_17, matrixInProof_17, hcx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mulIdentity_1289]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

private lemma toREqMatrix (G H Q Z : matrixSymplecticGroup g ℝ) (hHG : H * G = 1) :
    ((G * Z * H)ᵀ * (Hᵀ * Q * H) * (G * Z * H) * (G * Q⁻¹ * Gᵀ)).trace =
      (Z * (Q⁻¹ * Zᵀ * Q)).trace := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : matrixSymplecticGroup g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have hPowBound_114 : ∀ X : matrixSymplecticGroup g ℝ, H * (G * X) = X := fun X => by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT', hPowBound_114]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
  rw [show Zᵀ * (Q * (Z * Q⁻¹)) = (Zᵀ * Q) * (Z * Q⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma mulIdentity_957 (G H Q Z : matrixSymplecticGroup g ℝ) (hHG : H * G = 1) :
    G * Q⁻¹ * Gᵀ * (G * Z * H)ᵀ * (Hᵀ * Q * H) = G * (Q⁻¹ * Zᵀ * Q) * H := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : matrixSymplecticGroup g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT']

theorem hcommSubmodule : RelBoundSubmoduleSubmoduleCondition := by
  intro g c 𝔩 τ₀ hc hN
  classical
  have isSymmInProof_32 : τ₀ ∈ pNeEval g := hN.1
  obtain ⟨-, -, ⟨N, existsMemOfMeasureNeZeroOfAe⟩, -, ⟨A₀, hA₀, hcomm⟩, -⟩ := submoduleInProof_102 g 𝔩 τ₀ hN
  obtain ⟨-, -, -, hLogIdentity_13, -⟩ := submoduleIdentityLie g
  obtain ⟨𝔷, -, hFromBlocks⟩ := hLogIdentity_13 (𝔩 : Set (matrixSymplecticGroup g ℚ))
  obtain ⟨F₀, hToR_8, hToR_7⟩ := subEqSubmoduleSystem_3 𝔷
  have hToREqSubmodule : ∀ B ∈ 𝔩, toR B ∈ submoduleInProof_2 𝔩 := fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩
  have hcent : ∀ Y : matrixSymplecticGroup g ℝ, (∀ B ∈ 𝔩, Y * toR B = toR B * Y) →
      ∃ b : (↑(F₀ : Set (matrixSymplecticGroup g ℤ))) → ℝ, ∑ i, b i • matrixInProof_33 i.1 = Y := fun Y hY =>
    (Fintype.mem_span_image_iff_exists_fun ℝ).1 (hToR_7 ((hFromBlocks Y).2 hY))
  have hToRIdentity_3 : ∀ z ∈ F₀, ∀ B ∈ 𝔩, matrixInProof_33 z * toR B = toR B * matrixInProof_33 z := fun z hz =>
    (hFromBlocks _).1 (hToR_8 z hz)
  obtain ⟨a, ha⟩ := hcent (ofRealIdentity τ₀ - A₀) fun B hB => (hcomm _ (hToREqSubmodule B hB)).1
  let adj : matrixSymplecticGroup g ℤ → matrixSymplecticGroup g ℝ := fun z => (matrixInProof_17 τ₀)⁻¹ * (matrixInProof_33 z)ᵀ * matrixInProof_17 τ₀
  let ν : ℝ := 1 + ∑ z ∈ F₀, |(matrixInProof_33 z * adj z).trace|
  have hν : 0 < ν := by positivity
  have hAdjIdentity : ∀ z ∈ F₀, (matrixInProof_33 z * adj z).trace ≤ ν := fun z hz =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |(matrixInProof_33 z * adj z).trace|)
      (fun _ _ => abs_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨c', hc', mvPolynomialInProof_11⟩ := mvPolynomialInProof_101 g c hc
  obtain ⟨C, hC⟩ := hcMin (idealMvPowerSeries_2 g) c' hc'
  let K : ℤ := ⌈C * ν⌉
  let E : Set ((↑(F₀ : Set (matrixSymplecticGroup g ℤ))) → matrixSymplecticGroup g ℤ) :=
    Set.pi Set.univ fun _ => {M | ∀ p q, M p q ∈ Set.Icc (-K) K}
  have hE : E.Finite := by
    refine Set.Finite.pi fun _ => ?_
    exact (Set.Finite.pi (t := fun _ : idealMvPowerSeries_2 g => Set.pi Set.univ fun _ : idealMvPowerSeries_2 g => Set.Icc (-K) K)
      fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset fun M hM p _ q _ => hM p q
  let Wf : ((↑(F₀ : Set (matrixSymplecticGroup g ℤ))) → matrixSymplecticGroup g ℤ) → matrixSymplecticGroup g ℝ := fun e => ∑ i, a i • matrixInProof_33 (e i)
  let colIdentity_3 : Lie g × matrixSymplecticGroup g ℝ → Set (Pt g) := fun p => {σ ∈ pNeEval g | ofRealIdentity σ - p.2 ∈ submoduleInProof_2 p.1}
  refine (((lieSubmodule g c N hc).prod (hE.image Wf)).image colIdentity_3).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, _, ⟨τ, hXMembership_2, rfl⟩, hσ⟩
  have hτ : τ ∈ pNeEval g := hXMembership_2.1
  obtain ⟨hact, hspImpl, -, -⟩ := zmultiplesInProof g
  have hα : derivationInProof γ.1 ∈ symplecticGroup (Fin g) ℚ := (hspImpl γ).1
  have hGH : matrixInProof_33 γ.1 * matrixInProof_33 (γ⁻¹).1 = 1 := by rw [← mulIdentity_21, mulEqOne_16, matrixEqOne_63]
  have hHG : matrixInProof_33 (γ⁻¹).1 * matrixInProof_33 γ.1 = 1 := by rw [← mulIdentity_21, mulEqOne_26, matrixEqOne_63]
  have hHouseEqBy_6 : (derivationInProof γ.1)⁻¹ = derivationInProof (γ⁻¹).1 :=
    Matrix.inv_eq_right_inv (by rw [← mulIdentity_12, mulEqOne_16, oneIdentity_5])
  obtain ⟨isWeightedHomogeneous_38, -, hDerivation_17⟩ := isUnitDet_5 g (derivationInProof γ.1) hα
  obtain ⟨lieInProof_138, hSubsetAdjoinIdentity⟩ := isWeightedHomogeneous_38 𝔩
  obtain ⟨-, hFrame_84, hToR_9⟩ := hDerivation_17 𝔩 lieInProof_138 hSubsetAdjoinIdentity
  have hconj : ∀ Y ∈ submoduleInProof_2 𝔩, matrixInProof_33 γ.1 * Y * matrixInProof_33 (γ⁻¹).1 ∈ submoduleInProof_2 lieInProof_138 := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : derivationInProof γ.1 * B * (derivationInProof γ.1)⁻¹ ∈ lieInProof_138 := (hSubsetAdjoinIdentity B).1 hB
      have h2 : toR (derivationInProof γ.1 * B * (derivationInProof γ.1)⁻¹) = matrixInProof_33 γ.1 * toR B * matrixInProof_33 (γ⁻¹).1 := by
        rw [toRIdentity_2, toRIdentity_2, hHouseEqBy_6, toRCast, toRCast]
      show matrixInProof_33 γ.1 * toR B * matrixInProof_33 (γ⁻¹).1 ∈ submoduleInProof_2 lieInProof_138
      rw [← h2]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ r hx
  have hHselfUnfoldIdentity : SubSubmoduleCondition 𝔩 τ := ((hselfUnfold g 𝔩 τ₀ hN).2.1 τ hXMembership_2).1
  obtain ⟨-, hToR_10⟩ := arithmeticActionEqMatrix_5 γ τ hτ
  have hdetImpl : (matrixInProof_17 τ).det = 1 := ((coefficientNormInProof_2 g).1 τ hτ).2.2.2.1
  have hMatrixIdentity_24 : (matrixInProof_17 τ)⁻¹ * matrixInProof_17 τ = 1 := Matrix.nonsing_inv_mul _ (by rw [hdetImpl]; exact isUnit_one)
  have hMatrixIdentity_128 : (matrixInProof_17 (arithmeticActionImpl γ.1 τ))⁻¹ = matrixInProof_33 γ.1 * (matrixInProof_17 τ)⁻¹ * (matrixInProof_33 γ.1)ᵀ := by
    rw [hToR_10]
    refine Matrix.inv_eq_left_inv ?_
    have hT : (matrixInProof_33 γ.1)ᵀ * (matrixInProof_33 (γ⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matrixInProof_33 γ.1)ᵀ, hT, Matrix.one_mul, ← Matrix.mul_assoc (matrixInProof_17 τ)⁻¹, hMatrixIdentity_24,
      Matrix.one_mul, hGH]
  have frameInProof_11 : ∀ i : (↑(F₀ : Set (matrixSymplecticGroup g ℤ))),
      (∀ B ∈ 𝔩, adj i.1 * toR B = toR B * adj i.1) ∧ (matrixInProof_17 τ)⁻¹ * (matrixInProof_33 i.1)ᵀ * matrixInProof_17 τ = adj i.1 :=
    fun i => by
      obtain ⟨h1, h2⟩ := toRConditionCoefficientNorm g 𝔩 τ₀ (matrixInProof_33 i.1) hN (hToRIdentity_3 i.1 i.2)
      exact ⟨h1, h2 τ hXMembership_2⟩
  let 𝒜 : Set (matrixSymplecticGroup g ℤ) := Set.range fun i : (↑(F₀ : Set (matrixSymplecticGroup g ℤ))) => γ.1 * i.1 * (γ⁻¹).1
  have hMatrixIdentity_180 : ∀ z : matrixSymplecticGroup g ℤ, matrixInProof_33 (γ.1 * z * (γ⁻¹).1) = matrixInProof_33 γ.1 * matrixInProof_33 z * matrixInProof_33 (γ⁻¹).1 :=
    fun z => by rw [mulIdentity_21, mulIdentity_21]
  have htrImpl : ∀ A ∈ 𝒜, ((matrixInProof_33 A)ᵀ * matrixInProof_17 (arithmeticActionImpl γ.1 τ) * matrixInProof_33 A * (matrixInProof_17 (arithmeticActionImpl γ.1 τ))⁻¹).trace ≤ ν := by
    rintro _ ⟨i, rfl⟩
    rw [hMatrixIdentity_128, hToR_10, hMatrixIdentity_180, toREqMatrix _ _ _ _ hHG, (frameInProof_11 i).2]
    exact hAdjIdentity i.1 i.2
  have hadj : ∀ A ∈ 𝒜, (matrixInProof_17 (arithmeticActionImpl γ.1 τ))⁻¹ * (matrixInProof_33 A)ᵀ * matrixInProof_17 (arithmeticActionImpl γ.1 τ) ∈
      Submodule.span ℝ (matrixInProof_33 '' 𝒜) := by
    rintro _ ⟨i, rfl⟩
    rw [hMatrixIdentity_128, hToR_10, hMatrixIdentity_180, mulIdentity_957 _ _ _ _ hHG, (frameInProof_11 i).2]
    obtain ⟨b, hb⟩ := hcent (adj i.1) (frameInProof_11 i).1
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hMatrixIdentity_180]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨(lieInProof_138, Wf fun i => γ.1 * i.1 * (γ⁻¹).1), ⟨⟨hFrame_84 γ rfl N existsMemOfMeasureNeZeroOfAe, arithmeticActionImpl γ.1 τ, hσ, ?_⟩,
    _, ?_, rfl⟩, ?_⟩
  · rw [hact]; exact (hToR_9 τ hτ).1 hHselfUnfoldIdentity
  · intro i _ p q
    have hbdImpl := hC (matrixInProof_17 (arithmeticActionImpl γ.1 τ)) _ ν 𝒜 (mvPolynomialInProof_11 _ hσ).1 hν htrImpl _ ⟨i, rfl⟩ (hadj _ ⟨i, rfl⟩) p q
    have h := abs_le.1 (hbdImpl.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hW : Wf (fun i => γ.1 * i.1 * (γ⁻¹).1) = matrixInProof_33 γ.1 * (ofRealIdentity τ₀ - A₀) * matrixInProof_33 (γ⁻¹).1 := by
      simp only [Wf, ← ha, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hMatrixIdentity_180]
    have himgImpl : arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ = submoduleSubmodule lieInProof_138 (castToBlocks (derivationInProof γ.1) τ₀) := by
      rw [← (hToR_9 τ₀ isSymmInProof_32).2.2.2.1]
      exact Set.image_congr fun x _ => hact _ _
    obtain ⟨hToR_5, -⟩ := arithmeticActionEqMatrix_5 γ τ₀ isSymmInProof_32
    have hDerivationEqMul : ofRealIdentity (castToBlocks (derivationInProof γ.1) τ₀) = matrixInProof_33 γ.1 * ofRealIdentity τ₀ * matrixInProof_33 (γ⁻¹).1 := by
      rw [← hact]; exact hToR_5
    have hA' := hconj A₀ hA₀
    rw [himgImpl]
    ext σ'
    simp only [colIdentity_3, submoduleSubmodule, Set.mem_ofPred_eq, hW, hDerivationEqMul]
    have hsplit : ofRealIdentity σ' - matrixInProof_33 γ.1 * (ofRealIdentity τ₀ - A₀) * matrixInProof_33 (γ⁻¹).1 =
        (ofRealIdentity σ' - matrixInProof_33 γ.1 * ofRealIdentity τ₀ * matrixInProof_33 (γ⁻¹).1) + matrixInProof_33 γ.1 * A₀ * matrixInProof_33 (γ⁻¹).1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (submoduleInProof_2 lieInProof_138).sub_mem h2 hA'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (submoduleInProof_2 lieInProof_138).add_mem h2 hA'⟩

end SiegelModularVarieties
