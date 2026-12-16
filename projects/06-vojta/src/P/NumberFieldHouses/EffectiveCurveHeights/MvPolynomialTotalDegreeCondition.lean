import P.NumberFieldHouses.EffectiveCurveHeights.WittVectorLam
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

theorem leAddLeftLe (a N : ℕ) : 5 ≤ primeWittVector_2 a N := Nat.le_add_left 5 _

theorem addBound_85 (a N : ℕ) : algebraMapNeZero a N + 1 ≤ primeWittVector_2 a N := by
  unfold primeWittVector_2
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem unfoldZeroLeLe (a N d : ℕ) : primeWittVector_2 a N ≤ primeWittVector a N d := by
  unfold primeWittVector
  nlinarith [Nat.zero_le (primeWittVector_2 a N)]

theorem mulBoundInProof_61 (a N d : ℕ) : 2 * d * primeWittVector_2 a N ≤ primeWittVector a N d := by
  unfold primeWittVector
  nlinarith [Nat.zero_le (primeWittVector_2 a N)]

theorem mulBoundInProof_32 (a N d : ℕ) : 5 * d ≤ primeWittVector a N d := by
  have := leAddLeftLe a N
  unfold primeWittVector
  nlinarith

theorem leTransLe_2 (a N d : ℕ) : 5 ≤ primeWittVector a N d := le_trans (leAddLeftLe a N) (unfoldZeroLeLe a N d)

theorem formMonic {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hF : NumberFieldFinrankCondition_56 continuousGtFderiv) (hA : PrimeMvPolynomialCondition_2) (hP : PrimeWittVectorCondition_17) {a N d J₀ Q : ℕ}
    (hO : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 (primeWittVector a N d) J₀ Q) :
    NumberFieldFinrankCondition_14 a N d ((continuousGtFderiv a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, matrixSubmoduleZMod, m0, z, realInProof_74, M, hJ0Impl, isCoprimeIdeal_4, inlInProof_57, hz, hρ, hnx, hγ, hM0Impl, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, hPDvdM, hkp, -, hvImpl⟩ := hO F hd J z (matrixZMod matrixSubmoduleZMod m0) (fun _ => 0) (fun _ => algebraMapNeZero a N + 1)
    (fun l => realInProof_74 * wt a l) (fun _ => d * algebraMapNeZero a N * realInProof_74) M hJ0Impl isCoprimeIdeal_4 hz hρ
    (fun j _ => ⟨le_trans (addBound_85 a N) (unfoldZeroLeLe a N d), hnx, by positivity, hγ⟩)
    hM0Impl hMk
  have hk : primeWittVector_2 a N < p := lt_of_le_of_lt (unfoldZeroLeLe a N d) hkp
  obtain ⟨TwoFamGenSymData, differentiableAtInProof_33, hNeInProof⟩ := hP a N d (primeWittVector a N d) p σ matrixSubmoduleZMod m0 z realInProof_74 inlInProof_57 (mulBoundInProof_61 a N d) fun i => by
    obtain ⟨α', β', mvPolynomialInProof_1020, hSubMemIdeal, algebraMapInProof_152, h01Impl, hxz, hx, hm, logHeightLeFinrank⟩ := hp p (σ i) hPDvdM hkp
    exact hA a N p hk (matrixSubmoduleZMod.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' mvPolynomialInProof_1020 hSubMemIdeal algebraMapInProof_152 h01Impl hxz hx hm logHeightLeFinrank
  exact hNeInProof (hvImpl TwoFamGenSymData differentiableAtInProof_33)

theorem constantSizeCBound {constantSizeCImpl blockSizeImpl : ℕ → ℕ} (hC : CardConstantSizeCCondition constantSizeCImpl) (hO : BlockSizeCardCondition blockSizeImpl) (d k : ℕ) (hk : 5 * d ≤ k) (hk2Impl : 5 ≤ k) :
    ∃ 𝒯 : List FinDecDepRulesData, (∀ T ∈ 𝒯, T.ArithmeticBoundConditionCondition ∧ T.k ≤ constantSizeCImpl (blockSizeImpl k)) ∧ ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValuationConditionConjCondition J₀ Q) →
      NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 k ((J₀ + Q + 1) * constantSizeCImpl (blockSizeImpl k)) (((Q + 1) * constantSizeCImpl (blockSizeImpl k) + 1) * blockSizeImpl k) := by
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSizeImpl k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (blockSizeImpl k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  refine ⟨𝒯, hT, fun J₀ Q hH => ?_⟩
  exact hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) (h J₀ Q hH)

theorem mulBoundHT {constantSizeCImpl blockSizeImpl : ℕ → ℕ} {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (hO : BlockSizeCardCondition blockSizeImpl)
    (hF : NumberFieldFinrankCondition_56 continuousGtFderiv) (hA : PrimeMvPolynomialCondition_2) (hP : PrimeWittVectorCondition_17) : ArithmeticCondition_12 := by
  intro a N d
  obtain ⟨𝒯, hT, h⟩ := constantSizeCBound hC hO d (primeWittVector a N d) (mulBoundInProof_32 a N d) (leTransLe_2 a N d)
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, formMonic hF hA hP (h J₀ Q hH)⟩

end Arithmetic.D

namespace Arithmetic.D

def MvPolynomialTotalDegreeCondition_5 (B blockSizeImpl : ℕ → ℕ) (continuousGtFderiv : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  continuousGtFderiv a N d * (B (blockSizeImpl (primeWittVector a N d)) + (B (blockSizeImpl (primeWittVector a N d)) + 1) * blockSizeImpl (primeWittVector a N d) + 1)

theorem blockSizeInProof_2 {B blockSizeImpl : ℕ → ℕ} {continuousGtFderiv : ℕ → ℕ → ℕ → ℕ} (hB : CardCondition_5 B) (hO : BlockSizeCardCondition blockSizeImpl)
    (hF : NumberFieldFinrankCondition_56 continuousGtFderiv) (hA : PrimeMvPolynomialCondition_2) (hP : PrimeWittVectorCondition_17) : ArithmeticCondition_5 (MvPolynomialTotalDegreeCondition_5 B blockSizeImpl continuousGtFderiv) := by
  intro a N d
  have h5 := leTransLe_2 a N d
  have lamInProof_92 := mulBoundInProof_32 a N d
  generalize hk : primeWittVector a N d = k at h5 lamInProof_92
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSizeImpl k := le_trans (by nlinarith) hs
  have hc : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 k (B (blockSizeImpl k)) ((B (blockSizeImpl k) + 1) * blockSizeImpl k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact formMonic hF hA hP hc

end Arithmetic.D
