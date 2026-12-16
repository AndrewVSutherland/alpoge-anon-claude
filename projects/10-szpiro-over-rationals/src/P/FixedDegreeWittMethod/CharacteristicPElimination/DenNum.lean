module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

theorem primeCharP_10 (hE : PrimeCharPCondition_48) (hD : PrimeCharPCondition_51) (hR : PrimeCharPCondition_16) (hW : PrimeCharPCondition_77)
    (hC : ArithmeticSubmoduleMatrixCondition_20) (hT : ArithmeticSubmoduleMatrixCondition_10) (hP : PrimeCharPCondition_79) (h1 : PrimeCharPCondition_84)
    (hRD : ArithmeticSubmoduleMatrixCondition_6) (hRT : ArithmeticSubmoduleMatrixCondition_13) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), CharZeroIsAlgClosedCondition_16 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEqInProof_34
  exact ⟨posBound p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hRD hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hEqInProof_34 b A hb hA hV⟩

theorem denNum
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), CharZeroIsAlgClosedCondition_16 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolynomialWittVectorCondition p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolynomialWittVectorCondition_2 p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), InjectiveSubmoduleDepCondition p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), AvoidsCenters p K n) : BallEtaleSizedIteratesData :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem denNum_14 (hRE : DerivationCoordCondition) (numInProof_5 : PrimeCharPCondition_87) (hSLImpl : PrimeCharPCondition_91)
    (hSC : PrimeCharPCondition_107) (numInProof_6 : PrimeCharPCondition_100) (arithmeticSubmoduleMatrix_87 : Arithmetic.WittVectorMethod.IntegerPointTransfer.PrimeCharPCondition_35) (hT : BallEtaleSizedIteratesData)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : PrimeCharPCondition_46 (s * (n - 1)) ((a + arithmeticSubmoduleMatrix_29 s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : MatrixCoeffCarrier K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (hEqInProof_34 : aevalIdentityInl p K n (β := β) den ≠ 0)
    (hIn : DegSubmoduleDepLocDenData p K n den num e u k P) :
    ∃ 𝒳, SubmoduleDegSubmoduleDepDenData p K n den num e u a ((2 * k + n * k + 1) * arithmeticSubmoduleMatrix_29 s n) κ (arithmeticSubmoduleMatrix_14 n k (arithmeticSubmoduleMatrix_29 s n) a + arithmeticSubmoduleMatrix_17 n k (arithmeticSubmoduleMatrix_29 s n) a)
      (arithmeticSubmoduleMatrix_6 n k (arithmeticSubmoduleMatrix_29 s n) a + arithmeticSubmoduleMatrix_16 n k (arithmeticSubmoduleMatrix_29 s n) a + arithmeticSubmoduleMatrix_13 n k (arithmeticSubmoduleMatrix_29 s n) a + k * (arithmeticSubmoduleMatrix_14 n k (arithmeticSubmoduleMatrix_29 s n) a + arithmeticSubmoduleMatrix_17 n k (arithmeticSubmoduleMatrix_29 s n) a) + κ) P 𝒳 := by
  have hθ : 0 < arithmeticSubmoduleMatrix_29 s n := Nat.succ_pos _
  obtain ⟨T, hPowEqPolynomial, coefficientNormInProof, argumentInProof, tendstoFilter_6⟩ := (hT p K n).1 α β den num k (arithmeticSubmoduleMatrix_29 s n) hn hθ hden hnum hEqInProof_34
  have hspec : PullInlDenDepData p K n den num T k (arithmeticSubmoduleMatrix_29 s n) := ⟨hPowEqPolynomial, coefficientNormInProof, argumentInProof, tendstoFilter_6⟩
  obtain ⟨hdegImpl, hUnfoldIdentity⟩ := numInProof_5 p K n α β den num T k (arithmeticSubmoduleMatrix_29 s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, hAevalGtElim, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨submoduleInProof_193 p K n T (arithmeticSubmoduleMatrix_29 s n) a P, ⟨hdegImpl _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => hUnfoldIdentity τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, hDetIdentity⟩ := hIn.loc f
    exact hSLImpl n k (arithmeticSubmoduleMatrix_29 s n) a p K α β den num T P R (u f) hRE hT arithmeticSubmoduleMatrix_87 hn hθ hden hnum hEqInProof_34 hspec hIn.deg hR hDetIdentity _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact numInProof_6 s n k (arithmeticSubmoduleMatrix_29 s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 hAevalGtElim hQ hγ
      le_rfl fun I hI => hSC n k (arithmeticSubmoduleMatrix_29 s n) a p K α β den num σ e T P Q γ A j hRE hT arithmeticSubmoduleMatrix_87 hn hθ he hden hnum hEqInProof_34 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem denNum_16 (hRE : DerivationCoordCondition) (numInProof_5 : PrimeCharPCondition_87) (hSLImpl : PrimeCharPCondition_91)
    (hSC : PrimeCharPCondition_107) (numInProof_6 : PrimeCharPCondition_100) (arithmeticSubmoduleMatrix_87 : Arithmetic.WittVectorMethod.IntegerPointTransfer.PrimeCharPCondition_35) : CardConditionSubmoduleSubmodule := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * arithmeticSubmoduleMatrix_29 s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := mvPolynomialNeIsHomogeneous_2 (s * (n - 1)) ((a + arithmeticSubmoduleMatrix_29 s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum hEqInProof_34 hIn =>
    denNum_14 hRE numInProof_5 hSLImpl hSC numInProof_6 arithmeticSubmoduleMatrix_87 hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum hEqInProof_34 hIn⟩

end Arithmetic.WittVectorMethod.CharPElimination
