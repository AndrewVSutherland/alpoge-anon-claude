module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.QExpansionPrinciple.AlgebraMapJInv
public import P.EllipticGaloisImages.LargeImageFrames.NatDegreeDvdCoeff
public import P.EllipticGaloisImages.LargeImageFrames.Subring
public import P.EllipticGaloisImages.LargeImageFrames.AlgebraMapEqIsPrimitiveRoot
public import P.EllipticGaloisImages.LargeImageFrames.AlgebraMapEqRange
import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition
import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma mapRingHomIdentity_28 {R K E : Type*} [CommRing R] [Field K] [Field E] (f : R →+* K)
    (σ : K →+* E) (Q : Polynomial (MvPolynomial (Fin 2) R)) (a : K) :
    (mvPolynomialEval_9 f Q a).map (mapRingHom σ) = mvPolynomialEval_9 (σ.comp f) Q (σ a) := by
  unfold mvPolynomialEval_9
  rw [Polynomial.map_map, MvPolynomial.comp_eval₂Hom]
  congr 2
  · ext x
    simp
  · funext i
    fin_cases i <;> simp

private lemma isAlgebraicZMod_4 (p : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
  refine (IsIntegral.of_pow (Fact.out : p.Prime).pos ?_).isAlgebraic
  rw [← AddChar.map_nsmul_eq_pow, show p • (1 : ZMod p) = 0 by simp, AddChar.map_zero_eq_one]
  exact isIntegral_one

private lemma isAlgebraicInProof_22 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (x : L) :
    IsAlgebraic ℚ (ι x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map ι.toRatAlgHom).isAlgebraic

private lemma isAlgebraicInProof_111 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : modularFormDiscriminant τ₁ ≠ 0)
    (h1728 : modularFormDiscriminant τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (nhdsInProof : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₁) ^ e * H z)
    (ha₀ : IsAlgebraic ℚ (modularFormDiscriminant τ₀)) (ha₁ : IsAlgebraic ℚ (modularFormDiscriminant τ₁)) :
    IsAlgebraic ℚ (H τ₁) := by
  obtain ⟨Q, hQ, -, hσ⟩ := RedAlgebraMapMapAlgebraMapOnFunData.mvPolynomialIdentity_99 hR
  obtain ⟨φ, -, hidImpl, hfac⟩ := hσ (RingEquiv.refl _)
  have hMvPolynomialEval_2 : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (subringInProof_6 p).subtype
      ![modularFormDiscriminant z₁, modularFormDiscriminant z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    simpa [hidImpl rfl] using hfac z₁ z₂
  set K := algebraicClosure ℚ ℂ
  have hcyc : ∀ x ∈ subringInProof_6 p, x ∈ K := fun x hx =>
    (Subring.closure_le (t := K.toSubalgebra.toSubring)).2
      (by simpa [K, mem_algebraicClosure_iff] using isAlgebraicZMod_4 p) hx
  let submoduleZMod_8 : subringInProof_6 p →+* K := RingHom.codRestrict (subringInProof_6 p).subtype K
    fun x => hcyc x.1 x.2
  let σ : K →+* (⊤ : Subfield ℂ) := RingHom.codRestrict K.val.toRingHom ⊤
    fun _ => Subfield.mem_top _
  have hE : ∀ x ∈ subringInProof_6 p, x ∈ (⊤ : Subfield ℂ) := fun _ _ => Subfield.mem_top _
  let a₀ : K := ⟨modularFormDiscriminant τ₀, mem_algebraicClosure_iff.2 ha₀⟩
  let a₁ : K := ⟨modularFormDiscriminant τ₁, mem_algebraicClosure_iff.2 ha₁⟩
  have oneLeExpExp := (natDegreeDvdCoeff hR Q hQ hMvPolynomialEval_2 ψ hψ τ₀ τ₁ h0 h1728 e hle H hH nhdsInProof ⊤ hE
    (σ a₀) (σ a₁) rfl rfl (Subfield.mem_top _)).2
  have sliceInProof_18 : mvPolynomialEval_9 (subringInProof_121 p ⊤ hE) Q (σ a₀) = (mvPolynomialEval_9 submoduleZMod_8 Q a₀).map (mapRingHom σ) := by
    rw [mapRingHomIdentity_28]
    rfl
  rw [sliceInProof_18, ← mapRingHomIdentity_7, IsRoot.def, eval_map] at oneLeExpExp
  have hmonImpl : (rangeNatDegree_5 (mvPolynomialEval_9 submoduleZMod_8 Q a₀) a₁ e).Monic :=
    monicInProof_22 (hQ.map _) a₁ e
  have hvalImpl := congrArg (fun y : (⊤ : Subfield ℂ) => (y : ℂ)) oneLeExpExp
  simp only [Subfield.coe_zero] at hvalImpl
  refine (IsIntegral.isAlgebraic ⟨_, hmonImpl, ?_⟩).restrictScalars ℚ
  rw [← hvalImpl]
  change _ = (⊤ : Subfield ℂ).subtype (eval₂ σ _ _)
  rw [hom_eval₂]
  rfl

theorem fieldRangeEqAnalyticAt {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) {p : ℕ}
    [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modularFormDiscriminant (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = periodPair_2 k p v (τ i))
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (coeEvalRingHom : DetAnalyticOrderAtCondition t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (hmo : NullConditionSupportedCondition ψ (τ 0) (τ 1)) :
    ∃ (e : ℕ) (H : ℂ → ℂ) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M)
      (_ : FiniteDimensional L M) (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M)
      (W : WeierstrassCurve L) (P : NumberFieldMvPolynomialCondition L M W p κ ζ) (γ₀ : SL(2, ℤ)) (M' : Type)
      (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (κ' : M' →+* ℂ) (ρ : M'),
      IsPrimitiveRoot ζ p ∧ κ.comp (algebraMap L M) = ι ∧ W.Δ ≠ 0 ∧ jInv W = j 0 ∧
      P.τ = γ₀ • τ 0 ∧ κ'.comp (algebraMap M M') = κ ∧
      (∀ c : ℕ, c = 0 ∨ c = 1728 → ZModPeriodPairCondition κ'.fieldRange p c) ∧
      κ' ρ = H (τ 1) ∧ ρ ≠ 0 ∧ AnalyticAt ℂ H (τ 1) ∧
      (∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
        R ψ (τ 0) (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant (τ 1)) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1)) ∧
      e ≤ A / p := by
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h0 : modularFormDiscriminant (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h1728 : modularFormDiscriminant (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1, ← map_ofNat ι 1728]
    exact ι.injective.ne (hτ 1).2.2.1
  obtain ⟨e, H, hAnalyticOnNhdEqIsOpenBall, hH0, nhdsInProof, hle, he⟩ :=
    analyticAtNeNhds hR coeEvalRingHom ψ hψ (τ 0) (τ 1) hmo h0 h1728
  obtain ⟨M, _, _, _, _, _, κ, ζ, W, P, γ₀, hκ, hζ, hΔ, hj, hP⟩ :=
    algebraMapEqIsPrimitiveRoot ι p hp' (τ 0) (j 0) (hτ 0).1 (hτ 0).2.1 (hτ 0).2.2.1
  have hLogHeightEqBy_5 : IsAlgebraic ℚ (H (τ 1)) := by
    refine isAlgebraicInProof_111 hR ψ hψ (τ 0) (τ 1) h0 h1728 e hle H hAnalyticOnNhdEqIsOpenBall.continuousAt nhdsInProof
      ?_ ?_
    · rw [← (hτ 0).1]
      exact isAlgebraicInProof_22 ι (j 0)
    · rw [← (hτ 1).1]
      exact isAlgebraicInProof_22 ι (j 1)
  have hW := cardCondition_4
  obtain ⟨S₀, hOfComplex_10, hInteger_2, hCardIdentity_4⟩ := zModMembership_2 hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 univFilterModularForm modularFormInProof_4 powNeZeroMulNeZero p
    (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hOfComplex_7, hInteger_3, hS₁⟩ := zModMembership_2 hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 univFilterModularForm modularFormInProof_4 powNeZeroMulNeZero p
    (c := 1728) (Or.inr rfl)
  obtain ⟨M', _, _, _, κ', hκ', hS⟩ := algebraMapEqRange κ
    (insert (H (τ 1)) (S₀ ∪ S₁)) ((hOfComplex_10.union hOfComplex_7).insert _)
    (by
      rintro s (rfl | hs | hs)
      · exact hLogHeightEqBy_5
      · exact hInteger_2 s hs
      · exact hInteger_3 s hs)
  obtain ⟨ρ, hρ⟩ := hS (Set.mem_insert _ _)
  have hmem : ∀ s ∈ S₀ ∪ S₁, s ∈ κ'.fieldRange := fun s hs =>
    RingHom.mem_fieldRange.2 (hS (Set.mem_insert_of_mem _ hs))
  refine ⟨e, H, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ, ζ,
    W, P, γ₀, M', inferInstance, inferInstance, inferInstance, κ', ρ, hζ, hκ, hΔ, hj, hP, hκ',
    ?_, hρ, ?_, hAnalyticOnNhdEqIsOpenBall, nhdsInProof, hle, he⟩
  · rintro c (rfl | rfl) γ k a b
    · exact ⟨hmem _ (Or.inl (hCardIdentity_4 γ k a b).1), hmem _ (Or.inl (hCardIdentity_4 γ k a b).2)⟩
    · exact ⟨hmem _ (Or.inr (hS₁ γ k a b).1), hmem _ (Or.inr (hS₁ γ k a b).2)⟩
  · rintro rfl
    exact hH0 (by rw [← hρ, map_zero])

end Corollaries.LargeModPImage
