import P.AbcPolynomialMethod.SubspaceTheoremEstimates.NumberFieldMatrixCondition
import P.EffectiveHeightBounds.KappaConstants.Kappa2
import P.AbcPolynomialMethod.BinaryFormValueBounds.LinearIndependentIdentity
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial _root_.NumberField Arithmetic

def kappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * kappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

theorem addGt_189 {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → NumberFieldFinrankCondition_11 d (InrCarrierCarrier N q d (kappa5 N t)) (InrCarrierCarrier_2 N q d (kappa5 N t))
      (kappa10 N q t + 1) (d + 1) (5 * kappa22 N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : ArithmeticRothCondition_11) (hP : CardCondition_23) (hD : NumberFieldMatrixCondition_10) (hF : NumberFieldFinrankCondition_46 cF) (hA : PrimeWittVectorCondition_12) :
    NumberFieldFinrankCondition_148 fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd matrixInProof_20 hB T infinitePlaceInProof_42 submoduleZMod_2 y hy c a J hc hclImpl mulLeAdd ha2Impl differentiableOnEqExp matrixSubmoduleZMod_4 heightLeFinrank hordImpl hvol hJImpl
      ξ hξ hMonoIdentity_5
  by_contra hcon
  push_neg at hcon
  have hd1Impl : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨hAlgebraMapLeT, hcR, hdk, hmkImpl, hgk, hdegImpl⟩ := hP N q d t u hN hd1Impl
  obtain ⟨hD0, hD1⟩ := hD F q N matrixInProof_20
  have hk0Impl : 0 < kappa22 N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * logDiscr_3 matrixInProof_20 := ⟨_, rfl⟩
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have hh1Impl : (1 : ℝ) ≤ logDiscr_3 matrixInProof_20 := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * logDiscr_3 matrixInProof_20 ≤ J := by
    simp only [← hQ] at hJImpl
    push_cast at hJImpl
    exact hJImpl
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * logDiscr_3 matrixInProof_20 =
      Q * o + Q * logDiscr_3 matrixInProof_20 + o + logDiscr_3 matrixInProof_20 := by rw [ho]; ring
  have hONonneg_2 : 0 ≤ o := by rw [ho]; positivity
  have multinomialInProof_2 : (Q : ℝ) ≤ Q * logDiscr_3 matrixInProof_20 := le_mul_of_one_le_right hAevalGtElim hh1Impl
  have conjInProof_4 : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * logDiscr_3 matrixInProof_20 := mul_le_mul_of_nonneg_left
      hD1 hAevalGtElim
  have hsum : (Q : ℝ) * o + Q * logDiscr_3 matrixInProof_20 + o + logDiscr_3 matrixInProof_20 ≤ J := e1 ▸ hJ'
  have hPolynomialEqMinpoly_2 : 0 ≤ (Q : ℝ) * logDiscr_3 matrixInProof_20 := mul_nonneg hAevalGtElim (by linarith only [hh1Impl])
  have hMulEqMulNonneg_13 : 0 ≤ (Q : ℝ) * o := mul_nonneg hAevalGtElim hONonneg_2
  have hIsOpenEqErase : (Q : ℝ) * o ≤ J := by linarith only [hsum, hPolynomialEqMinpoly_2, hONonneg_2, hh1Impl]
  have isCoprimeIdeal_4 : (Q : ℝ) ≤ J := by linarith only [hsum, multinomialInProof_2, hMulEqMulNonneg_13, hONonneg_2, hh1Impl]
  have hValuationEqValuationLeOneIff : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
      linarith only [hsum, conjInProof_4, hMulEqMulNonneg_13, hONonneg_2, hh1Impl]
  have hAnalyticOrderAtIdentity : o ≤ J := by linarith only [hsum, hMulEqMulNonneg_13, hPolynomialEqMinpoly_2, hh1Impl]
  obtain ⟨z, finiteIndexInProof_15, M, M₀, jjImpl, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd matrixInProof_20 hB T infinitePlaceInProof_42 submoduleZMod_2 y hy c a J hc hclImpl mulLeAdd ha2Impl differentiableOnEqExp matrixSubmoduleZMod_4 heightLeFinrank hordImpl hvol (ho ▸
        hAnalyticOrderAtIdentity) ξ hξ hMonoIdentity_5 hcon
  rw [← ho] at fd
  have torsionPoints_3 := hO N q d t u hN hd1Impl
  rw [← hQ] at torsionPoints_3
  obtain ⟨p, hp, σ, hPDvdM, hkp, hσ, hkill⟩ := hW d (InrCarrierCarrier N q d (kappa5 N t)) (InrCarrierCarrier_2 N q d (kappa5 N
      t)) (kappa10 N q t + 1) (d + 1) (kappa22 N q d t u) Q Q
    hk0Impl torsionPoints_3 F hd J z (mvPolynomialInProof_40 N q d t (𝓞 F) matrixInProof_20 finiteIndexInProof_15 M M₀ jjImpl j₁ j₂) comapIdentity_9 (arithmeticRoth_6 N q d t u)
    (inlInr_10 N q d t c' h') (arithmeticRoth_5 N q d t u h') (normComapIdentity z matrixInProof_20 M M₀) isCoprimeIdeal_4 hValuationEqValuationLeOneIff (fun l => ⟨fd.size l,
        fd.weight l⟩)
    (fun i => ⟨hdegImpl _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) hAevalGtElim).trans hIsOpenEqErase, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.mvPolynomialIffValuation j (by omega)).1, (fd.mvPolynomialIffValuation j (by omega)).2.1,
      (fd.mvPolynomialIffValuation j (by omega)).2.2⟩) fd.ne fd.small
  have matrixInProof_35 : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ normComapIdentity z matrixInProof_20 M M₀) → False := fun h1 h2 => hPDvdM (h1.trans h2)
  have hMatrixIdentity_60 : ¬ (p : ℤ) ∣ M := fun h => matrixInProof_35 h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have hMatrixIdentity_51 : ¬ (p : ℤ) ∣ M₀ := fun h => matrixInProof_35 h ((dvd_mul_left _ _).mul_right _)
  have hdetImpl : ∀ i f, (σ i (matrixInProof_20 f).det).coeff 0 ≠ 0 := fun i f =>
    modularFormCard.aevalNeZero_5 (hσ (matrixInProof_20 f).det) (fun h => matrixInProof_35 h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN hd1Impl p hkp (𝓞 F) σ matrixInProof_20 finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ fd.valuationNeZeroIffLe fd.valueNeZero_11 hMatrixIdentity_60
      hMatrixIdentity_51 hdetImpl
    c' h' fd.cbImpl fd.hb
  have hz := hkill _ hmem
  have up := modularFormCard.aevalNeZero_5 (hσ (z InrCarrierCarrier.maxLeRange)) (fun h => matrixInProof_35 h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have inlInrSubmodule := modularFormCard.aevalNeZero_5 (hσ (z InrCarrierCarrier.g)) (fun h => matrixInProof_35 h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have submoduleInProof_54 := modularFormCard.aevalNeZero_5 (hσ (z InrCarrierCarrier.comapIdentity)) (fun h => matrixInProof_35 h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, modularFormCard.coeffIdentity_8] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _
      (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (inlInrSubmodule i)))) (pow_ne_zero _ (pow_ne_zero _ (submoduleInProof_54 i)))) hz

theorem matrixPushNeg {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : CardCondition_16 B)
    (hW : ArithmeticRothCondition_11) (hP : CardCondition_23) (hD : NumberFieldMatrixCondition_10) (hF : NumberFieldFinrankCondition_46 cF) (hA : PrimeWittVectorCondition_12) :
    NumberFieldFinrankCondition_148 (kappa29 B cF) := by
  refine addGt_189 (fun N q d t u hN hd => ?_) hW hP hD hF hA
  obtain ⟨hL, hR, hd, hm, -⟩ := hP N q d t u hN hd
  have h : kappa22 N q d t u ≤ 5 * kappa22 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hO d _ _ _ _ _ (hL.trans h) (hR.trans h) (by omega) (Nat.succ_pos _) (hm.trans h)
    (hd.trans h)

theorem arithmeticRoth_82 {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : CardCondition_16 B) (hW : ArithmeticRothCondition_11)
    (hP : CardCondition_23) (hD : NumberFieldMatrixCondition_10) (hF : NumberFieldFinrankCondition_46 cF) (hA : PrimeWittVectorCondition_12) (hR : ArithmeticRothCondition_13) :
    NumberFieldFinrankCondition_25 (kappa30 (kappa29 B cF)) :=
  hR _ (matrixPushNeg hO hW hP hD hF hA)

theorem blockSizeInProof_3 {B blockSizeImpl : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : CardCondition_5 B) (hO :
    BlockSizeCardCondition blockSizeImpl)
    (torsionPoints_3 : BlockSizeCardConditionCondition) (hW : ArithmeticRothCondition_11) (hP : CardCondition_23) (hD : NumberFieldMatrixCondition_10) (hF : NumberFieldFinrankCondition_46 cF)
    (hA : PrimeWittVectorCondition_12) (hR : ArithmeticRothCondition_13) : NumberFieldFinrankCondition_25 (kappa30 (kappa29 (kappa31 B blockSizeImpl) cF)) :=
  arithmeticRoth_82 (torsionPoints_3 B blockSizeImpl hB hO) hW hP hD hF hA hR

end ExplicitBounds.SubspaceTheorem
