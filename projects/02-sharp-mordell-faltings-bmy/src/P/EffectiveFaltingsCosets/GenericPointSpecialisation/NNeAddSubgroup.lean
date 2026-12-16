module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ArithmeticAction
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.MvPolynomial
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HomogeneousEqConst
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.LamIffSubmodule
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
open NumberField MvPolynomial
variable (S : UltrafilterTendstoTendstoCharZero) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

instance : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
instance : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective

theorem realEqCell {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.Point K × S.G.Point L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.SrcCompatAevalIffTgtData (fun l => i (z l)) ∧ p.SrcCompatAevalIffTgtData fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  exact OfSubEqualizerTheory.realEqCell S i hi φ

theorem specialisesInProof_6 {P : S.G.Point K} {p : S.G.Point L} (h : P.Specialises S.E p) (n : ℤ) :
    (n • P).Specialises S.E (n • p) := by
  exact OfSubEqualizerTheory.specialisesInProof_6 S h n

theorem supportMatrixIffSpecialises (P : S.G.Point K) (δ : S.G.Point L) :
    S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix P) δ ↔ P.Specialises S.E δ := by
  exact OfSubEqualizerTheory.supportMatrixIffSpecialises S P δ

theorem generatesEqP (P : S.G.Point K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.Point K₀),
    S.GeneratesInProof P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  exact OfSubEqualizerTheory.generatesEqP S P

theorem GeneratesInProof.intermediateFieldEqTop {P : S.G.Point K} (h : S.GeneratesInProof P) {ξ b} (hξ : P.SrcCompatAevalIffTgtData ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  exact OfSubEqualizerTheory.GeneratesInProof.intermediateFieldEqTop S h hξ

theorem supportMatrixIdentity (f : K →ₐ[S.E] L) (P : S.G.Point K) :
    S.supportMatrix (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.supportMatrix P := by
  exact OfSubEqualizerTheory.supportMatrixIdentity S f P

theorem GeneratesInProof.subsetAdjoinIdentity {P : S.G.Point K} (h : S.GeneratesInProof P) {Q : S.G.Point L} (hPQ : P.Specialises S.E Q)
    (hQP : Q.Specialises S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  exact OfSubEqualizerTheory.GeneratesInProof.subsetAdjoinIdentity S h hPQ hQP

theorem supportMatrixIff (P : S.G.Point K) (b : S.G.Point S.E) :
    b ∈ S.addSubgroupPoint P ↔ ∀ p ∈ S.supportMatrix P, p + b ∈ S.supportMatrix P := by
  exact MemVaddSetIffNegVaddMemVaddMemVaddTheory.supportMatrixIff S P b

theorem GeneratesInProof.homogeneousEqConst {P : S.G.Point K} (h : S.GeneratesInProof P) :
    ∃ τ : Multiplicative (S.addSubgroupPoint P) →* (K ≃ₐ[S.E] K), ∀ b : S.addSubgroupPoint P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  exact MemVaddSetIffNegVaddMemVaddMemVaddTheory.GeneratesInProof.homogeneousEqConst S h

theorem _root_.Corollaries.LogCotangent.NumberFieldCondition.withZeroMulIntIdentity {A M X : Type} [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : NumberFieldCondition H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  exact AevalAlgEquivToAddPowTheory.xIdentity_99 hH τ hx b

theorem constEqZero_4 (D : Derivation S.E K K) (c : S.G.Point S.E) : S.homogeneousRestrictScalars D (S.const K c) = 0 := by
  exact MatroidECompAlgebraMapApplyTheory.constEqZero_4 S D c

theorem derivationIffSubmodule (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.Point K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.homogeneousRestrictScalars D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.homogeneousRestrictScalars D (P i) a)) := by
  exact MatroidECompAlgebraMapApplyTheory.derivationIffSubmodule S f P v

theorem derivationIff (f : K →ₐ[S.E] L) (P : S.G.Point K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.homogeneousRestrictScalars D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a) := by
  exact MatroidECompAlgebraMapApplyTheory.derivationIff S f P v

theorem lamIffSubmodule (P : S.G.Point K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  exact MatroidECompAlgebraMapApplyTheory.lamIffSubmodule S P

theorem arithmeticActionIdentity (σ τ : S.E ≃ₐ[S.k] S.E) : S.arithmeticActionImpl (σ * τ) = S.arithmeticActionImpl σ * S.arithmeticActionImpl τ := by
  exact AevalAlgEquivToAddPowTheory.arithmeticActionIdentity S σ τ

theorem arithmeticActionEqEval : S.arithmeticActionImpl 1 = 1 := by
  exact AevalAlgEquivToAddPowTheory.arithmeticActionEqEval S

theorem jNeArithmeticAction (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.Point S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.arithmeticActionImpl σ ^ j) p = p := by
  exact AevalAlgEquivToAddPowTheory.jNeArithmeticAction S σ p

theorem isIntegralIffMonic (O : ValuationSubring S.E) {p : S.G.Point S.E} {x} (h : p.SrcCompatAevalIffTgtData x) :
    S.Integral O p ↔ IntegralAtImpl S.ω.Λ O x := by
  exact AevalAlgEquivToAddPowTheory.isIntegralIffMonic S O h

theorem AddSubgroupOfFiniteIndexCondition.nNeAddSubgroup {H₀ H : AddSubgroup (S.G.Point S.E)} (h : S.AddSubgroupOfFiniteIndexCondition H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  exact AevalAlgEquivToAddPowTheory.AddSubgroupOfFiniteIndexCondition.nNeAddSubgroup S h

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
