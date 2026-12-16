import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveCells.SurjectiveAeval
import P.PointedCurveHeights.PointedCurveCells.PowStrictBound
import P.PointedCurveHeights.PointedCurveCells.CoeffConditionLeRfl
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveCells.CardBound
import P.PointedCurveHeights.PointedCurveCells.PowBound

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
open NormalForms
open HahnSeries (single)
open SupportMulXAddRightEmbeddingApplyTheory NthLtOfLtCountMapMulLeMulTheory

variable {g : ℕ}


section Maps

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

private theorem arithmeticGenusEq_2 (C : MvPolynomialPolynomialConstBallData A g) (ρ : A →+* A') (ρ' : A' →+* A'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem hahnSeriesCoeffSumEq_2 (C : MvPolynomialPolynomialConstBallData A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).instMulIdentityCard (ρ ∘ b) = (C.instMulIdentityCard b).map ρ := by
  ext n
  simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, MvPolynomialPolynomialConstBallData.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem arithmeticGenusEq_4 {N : ℕ} (C : MvPolynomialPolynomialConstBallData A g) (ρ : A →+* A') (co : Fin N → ℕ × ℤ) (p : Fin N) :
    (C.map ρ).imLmEqReLm co p = ρ (C.imLmEqReLm co p) := rfl

private theorem minpolyMembership (rootIff : NormedAddCommGroupInnerProduct_4) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : CoeffCondition_2 a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : CoeffCondition_4 1 Φ)
    (hSingleIdentity : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : CoeffCondition_4 1 Ψ)
    (hahnSeries_9 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((rootIff.genusInProof_2 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at latticeInProof_18
  have hmonImpl : CoeffCondition_2 a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, hSingleIdentity, BaseChange.singleIdentity_28, map_one]
  have := (rootIff.root A' a (y.map ρ) ha hu' hmonImpl).unique ⟨hΨ, hahnSeries_9⟩ ⟨latticeInProof_18, h1⟩
  intro z
  rw [this, hcomm]

private theorem matrixNthIdentity (C : MvPolynomialPolynomialConstBallData A g) (ρ : A →+* A') {Φ : A⸨X⸩ → A⸨X⸩} {Ψ : A'⸨X⸩ → A'⸨X⸩}
    (h : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ) (S : Finset ℕ) :
    (C.map ρ).matrixNth Ψ S = ρ (C.matrixNth Φ S) := by
  unfold MvPolynomialPolynomialConstBallData.matrixNth
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [MvPolynomialPolynomialConstBallData.map, h, RingHom.mapMatrix_apply, HahnSeries.map_coeff]

private theorem aevalIdentity_351 {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

private theorem aEqB_63 {a x y : A} (hx : a * x = 1) (hy : a * y = 1) : x = y := by
  calc x = x * (a * y) := by rw [hy, mul_one]
    _ = (a * x) * y := by ring
    _ = y := by rw [hx, one_mul]

private theorem isUnitInProof_16 (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem supLtMul (hg : 0 < g) {S : Finset ℕ} (hS : CardCondition_8 g S) : S.sup id < 2 * g :=
  (Finset.sup_lt_iff (by simp; omega)).2 fun i hi => (hS.2 i hi).2

private theorem surjectiveGtElim {σ V L : Type} [CommRing L] [Algebra A L] {δ : σ → A} (m : A)
    [IsLocalization.Away m L] (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ → A)) (γ : V → L) (e : σ → V)
    (i : V) (he : ∀ k, γ (e k) = algebraMap A L (δ k)) (hi : γ i = IsLocalization.Away.invSelf m) :
    Function.Surjective (aeval γ : MvPolynomial V ℤ → L) := by
  have key : ∀ q : MvPolynomial σ ℤ, aeval (γ ∘ e) q = algebraMap A L (aeval δ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, he]
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj m z
  obtain ⟨q, rfl⟩ := h a
  refine ⟨rename e q * X i ^ n, ?_⟩
  rw [map_mul, map_pow, aeval_rename, aeval_X, hi, key, ← hz]
  try simp only [map_pow]
  rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end Maps

theorem cellsHrange : ArithmeticGenusCondition_37 := by
  intro cells cellsInProof_7 searchInProof_2 cellsInProof_9 cellsInProof_10 cellsInProof_8 g N S₀ co hg hCardIdentity_4 hcoImpl hrange S hS
  obtain ⟨U, _, t, LinearIndependentEvalCondition, ht, hCuImpl, hHsurjHuniv, hsurj, huniv, hbdImpl⟩ := cellsInProof_9 g N S₀ co hg hCardIdentity_4 hrange
  have rootIff := cells.rootIff
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let CardBoxCondition := LinearIndependentEvalCondition.map ιB
  have hCB : CardBoxCondition.IsAdmissibleImpl := BaseChange.isAdmissibleInProof_2 ιB hCuImpl
  have htBImpl : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have hMvPolynomialIdentity_61 : CoeffCondition_2 (2 * g) (CardBoxCondition.instMulIdentityCard (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    CoprimeMulRightAddRightCoprimeOneTheory.coeffCondition_8 hCB le_rfl _
  obtain ⟨hRootIffRoot_2, ⟨hGraphMorphismToAffineSpaceDistinct, hRootIffRoot⟩, -⟩ := rootIff.root _ (2 * g) (CardBoxCondition.instMulIdentityCard X) (by omega) (isUnitInProof_16 hg htBImpl) hMvPolynomialIdentity_61
  obtain ⟨m0, hm0⟩ : ∃ m, m = CardBoxCondition.matrixNth hRootIffRoot_2 S := ⟨_, rfl⟩
  let lam : MvPolynomial (Fin (2 * g)) U →+* Localization.Away m0 := algebraMap _ _
  let IsDomainHenselianLocalRingCondition := CardBoxCondition.map lam
  have extInProof_5 : IsDomainHenselianLocalRingCondition.IsAdmissibleImpl := BaseChange.isAdmissibleInProof_2 lam hCB
  have eNNRealOfReal_9 : (small g : Localization.Away m0) * lam (ιB t) = 1 := by
    rw [← map_natCast lam, ← map_mul, htBImpl, map_one]
  have hLamIdentity_65 : IsDomainHenselianLocalRingCondition.instMulIdentityCard (lam ∘ X) = (CardBoxCondition.instMulIdentityCard X).map lam := hahnSeriesCoeffSumEq_2 CardBoxCondition lam X
  obtain ⟨hGenus_4, ⟨hCoeffMemL_2, hRootIffRoot_3⟩, -⟩ := rootIff.root _ (2 * g) (IsDomainHenselianLocalRingCondition.instMulIdentityCard (lam ∘ X)) (by omega)
    (isUnitInProof_16 hg eNNRealOfReal_9) (CoprimeMulRightAddRightCoprimeOneTheory.coeffCondition_8 extInProof_5 le_rfl _)
  have hLamIdentity_55 : ∀ z, hGenus_4 (z.map lam) = (hRootIffRoot_2 z).map lam :=
    minpolyMembership rootIff lam (by omega) (isUnitInProof_16 hg htBImpl) hMvPolynomialIdentity_61 hGraphMorphismToAffineSpaceDistinct hRootIffRoot hCoeffMemL_2 (by rw [← hLamIdentity_65]; exact hRootIffRoot_3)
  have hDetIdentity_6 : IsDomainHenselianLocalRingCondition.matrixNth hGenus_4 S = lam m0 := by
    rw [matrixNthIdentity CardBoxCondition lam hLamIdentity_55 S]
    congr 1
    exact hm0.symm
  obtain ⟨C', hC', hHCRootIff, hHCRootIff_2⟩ := (rootIff.move _ g IsDomainHenselianLocalRingCondition 1 hGenus_4 S extInProof_5 hCoeffMemL_2 hS).1
    (by rw [hDetIdentity_6]; exact IsLocalization.Away.algebraMap_isUnit m0)
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (LinearIndependentEvalCondition.imLmEqReLm co p)) (Sum.elim X fun _ => ιB t)
  have hMvPolynomialEqBy_18 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine InvSelfMulInvSelfTheory.surjectiveAeval γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (InvSelfMulInvSelfTheory.surjectiveAeval_2 (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  let γ₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Localization.Away m0 :=
    Sum.elim (fun p => lam (ιB (LinearIndependentEvalCondition.imLmEqReLm co p)))
      (Sum.elim (fun h => lam (X h)) ![lam (ιB t), IsLocalization.Away.invSelf (S := Localization.Away m0) m0])
  have hLocalizationIdentity := surjectiveGtElim (L := Localization.Away m0) m0 hMvPolynomialEqBy_18 γ₁
    (Sum.elim Sum.inl (Sum.elim (fun h => Sum.inr (Sum.inl h)) fun _ => Sum.inr (Sum.inr 0)) :
      Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin (2 * g) ⊕ Fin 2) (Sum.inr (Sum.inr 1))
    (fun k => by
      rcases k with p | h | i
      · rfl
      · rfl
      · rw [Fin.fin_one_eq_zero i]; rfl) rfl
  obtain ⟨measureInProof_22, hDivPosIdentity_3, linkInProof_2, hCoreNorm⟩ := cellsInProof_7.1 _ _ γ₀ hMvPolynomialEqBy_18
  obtain ⟨ν₁, hν₁, hSymplecticGroupMembership, hHopen_2⟩ := cellsInProof_7.1 _ _ γ₁ hLocalizationIdentity
  have hfB := hbdImpl _ ιB measureInProof_22 hDivPosIdentity_3 (linkInProof_2 (Sum.inr (Sum.inr 0))) (fun p => linkInProof_2 (Sum.inl p))
  have hFLNePolynomial : ∀ j, Bd ν₁ (ex^[20 * (g + j + 1)] g) (IsDomainHenselianLocalRingCondition.f j) :=
    hbdImpl _ (lam.comp ιB) ν₁ hν₁ (hSymplecticGroupMembership (Sum.inr (Sum.inr 0))) (fun p => hSymplecticGroupMembership (Sum.inl p))
  obtain ⟨matrixInProof_958, hPowBoundSearch, isMaximalInProof_12⟩ := hCoreNorm m0 _ (hm0 ▸ powBoundInProof_805 searchInProof_2 cellsInProof_10 measureInProof_22 hDivPosIdentity_3 hg hCB htBImpl
    (linkInProof_2 (Sum.inr (Sum.inr 0))) X (fun h => linkInProof_2 (Sum.inr (Sum.inl h))) hfB hGraphMorphismToAffineSpaceDistinct hRootIffRoot S)
  have hw : IsDomainHenselianLocalRingCondition.matrixNth hGenus_4 C'.cardLeDistBound * IsLocalization.Away.invSelf (S := Localization.Away m0) m0 = 1 := by
    rw [hHCRootIff, hDetIdentity_6, IsLocalization.Away.mul_invSelf]
  obtain ⟨hjacImpl, hcoeff⟩ := coeffBound_14 searchInProof_2 cellsInProof_10 cellsInProof_8 ν₁ hν₁ hg extInProof_5 hC' eNNRealOfReal_9
    (hSymplecticGroupMembership (Sum.inr (Sum.inr 0))) (lam ∘ X) (fun h => hSymplecticGroupMembership (Sum.inr (Sum.inl h))) hFLNePolynomial hCoeffMemL_2 hRootIffRoot_3 hHCRootIff_2 hw
    (hSymplecticGroupMembership (Sum.inr (Sum.inr 1)))
  obtain ⟨diagonalFMembershipMvPolynomial, hBaseChange_16, hQj⟩ := hHopen_2 _ _ hjacImpl
  have htop : C'.top < 2 * g := by
    simpa [MvPolynomialPolynomialConstBallData.top, hHCRootIff] using supLtMul hg hS
  choose hMulIdentity_41 baseChangeInProof_9 hQe using fun h : Fin (2 * g) =>
    hHopen_2 ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) _ (hcoeff _ (by omega) _ (by
      have : (0 : ℤ) ≤ ((4 * g + 2) ^ 2 : ℤ) := by positivity
      omega))
  have prodMulDistribHprod : ∀ p, co p ∈ rangeIccInProof g := fun p => by
    have : co p ∈ Set.range co := ⟨p, rfl⟩
    rw [hrange] at this
    exact this
  choose subringInProof_60 subringInProof_523 hQz using fun p : Fin N =>
    hHopen_2 (C'.imLmEqReLm co p) _ (by
      have hp := prodMulDistribHprod p
      simp only [rangeIccInProof, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      exact hcoeff _ (by omega) _ (by omega))
  let hIntegralClosureEqAddMem : Fin 3 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun k => Sum.inr (Sum.inr (Fin.natAdd (2 * g) k))
  let idealValuationSubring_2 : Fin (2 * g) → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))
  let e₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim idealValuationSubring_2 fun _ => hIntegralClosureEqAddMem 0)
  let e₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim idealValuationSubring_2 fun i => hIntegralClosureEqAddMem (Fin.castSucc i))
  have he₀ : Function.Injective e₀ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₀, idealValuationSubring_2, hIntegralClosureEqAddMem, Fin.ext_iff] at hh ⊢ <;> omega
  have he₁ : Function.Injective e₁ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₁, idealValuationSubring_2, hIntegralClosureEqAddMem, Fin.ext_iff] at hh ⊢ <;> omega
  let E : Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ :=
    Sum.elim ![((small g : ℕ) : MvPolynomial _ ℤ) * X (hIntegralClosureEqAddMem 0) - 1, rename e₀ matrixInProof_958 * X (hIntegralClosureEqAddMem 1) - 1,
        rename e₁ diagonalFMembershipMvPolynomial * X (hIntegralClosureEqAddMem 2) - 1]
      (Sum.elim (fun h => if h.1 ∈ S₀ then X (idealValuationSubring_2 h) else 0)
        (Sum.elim (fun h => if h.1 ∉ S then rename e₁ (hMulIdentity_41 h) else 0)
          fun p => X (Sum.inr (Sum.inl p)) - rename e₁ (subringInProof_60 p)))
  have hL2 : 2 ≤ ex^[109 * g + 68] g :=
    le_trans (by omega) (StrictMonoNatOfLtSuccIterateZeroTheory.powBoundInProof_331 g (k := 109 * g + 68) (by omega))
  have finsuppSingle_53 : small g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := by
    have h1 := StrictMonoNatOfLtSuccIterateZeroTheory.smallLePow_2 g (k := 2) le_rfl
    have h2 : ex^[2] g ≤ ex^[109 * g + 68] g := StrictMonoNatOfLtSuccIterateZeroTheory.monotoneGtPow_4 g (by omega)
    have h3 : 2 ^ ex^[2] g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hEb : ∀ j, Bounded (ex^[109 * g + 68] g + 3) (E j) := by
    rintro (k | h | h | p)
    · fin_cases k
      · exact boundedDegreeMvPolynomial_57 finsuppSingle_53 _
      · exact boundedDegree_59 (boundedDegreeRename he₀ hPowBoundSearch) _
      · exact boundedDegree_59 (boundedDegreeRename he₁ hBaseChange_16) _
    · show Bounded _ (if h.1 ∈ S₀ then X (idealValuationSubring_2 h) else 0)
      split_ifs
      · exact boundedDegreeMvPolynomial (by omega) _
      · exact boundedDegreeMvPolynomial_3 _
    · show Bounded _ (if h.1 ∉ S then rename e₁ (hMulIdentity_41 h) else 0)
      split_ifs
      all_goals first
        | exact boundedDegreeMvPolynomial_3 _
        | exact boundedDegree (s := ex^[109 * g + 68] g + 1) (by omega) (boundedDegreeRename he₁ (baseChangeInProof_9 h))
    · exact boundedDegree (by omega) (boundedDegree_52 (boundedDegreeRename he₁ (subringInProof_523 p)) _)
  have hfinalImpl : ex^[109 * g + 68] g + 3 ≤ powLeAck_2 g := by
    have h1 := StrictMonoNatOfLtSuccIterateZeroTheory.addBound_78 (ex^[109 * g + 68] g)
    have h2 : ex (ex^[109 * g + 68] g) = ex^[109 * g + 69] g := (Function.iterate_succ_apply' ex _ g).symm
    have h3 := StrictMonoNatOfLtSuccIterateZeroTheory.powStrictBound_8 (g := g) (k := 109 * g + 69) (by omega)
    omega
  obtain ⟨P, hPb, hP⟩ := aevalIff_38 (cardBound_153 co hcoImpl hrange) E hEb
  refine ⟨P, fun i => boundedDegree hfinalImpl (hPb i), ?_⟩
  intro L R _ _ _ ρ C hC z b
  have hvu : ∀ (u : Fin 3 → R) (k : Fin 3), Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (hIntegralClosureEqAddMem k) = u k :=
    fun u k => by simp [hIntegralClosureEqAddMem]
  have hvb : ∀ (u : Fin 3 → R) (h : Fin (2 * g)),
      Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (idealValuationSubring_2 h) = b h := fun u h => by simp [idealValuationSubring_2]
  have hE : ∀ u : Fin 3 → R, (∀ j, aeval (Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u))) (E j) = 0) ↔
      ((small g : R) * u 0 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u))) (rename e₀ matrixInProof_958) * u 1 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u))) (rename e₁ diagonalFMembershipMvPolynomial) * u 2 = 1) ∧
      (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) ∧
      (∀ h : Fin (2 * g), h.1 ∉ S →
        aeval (Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u))) (rename e₁ (hMulIdentity_41 h)) = 0) ∧
      ∀ p, z p = aeval (Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u))) (rename e₁ (subringInProof_60 p)) := by
    intro u
    constructor
    · intro H
      refine ⟨⟨?_, ?_, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun p => ?_⟩
      · have := H (Sum.inl 0)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 1)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 2)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inr (Sum.inl h))
        simpa [E, hh, hvb] using this
      · have := H (Sum.inr (Sum.inr (Sum.inl h)))
        simpa [E, hh] using this
      · have := H (Sum.inr (Sum.inr (Sum.inr p)))
        simpa [E, sub_eq_zero] using this
    · rintro ⟨⟨h0, h1, h2⟩, hb0Impl, heq, hz⟩ (k | h | h | p)
      · fin_cases k
        · simp [E, hvu, h0]
        · simp [E, hvu, h1]
        · simp [E, hvu, h2]
      · by_cases hh : h.1 ∈ S₀
        · simp [E, hh, hvb, hb0Impl h hh]
        · simp [E, hh]
      · by_cases hh : h.1 ∈ S
        · simp [E, hh]
        · simp [E, hh, heq h hh]
      · simp [E, ← hz p]
  obtain ⟨σ, hσ⟩ := huniv L C (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hC.1 hC.2.2.1 hC.2.2.2
  let subtypeCodRestrict_2 : MvPolynomial (Fin (2 * g)) U →+* R := MvPolynomial.eval₂Hom (ρ.comp σ) b
  have hPolynomialEqEval : ∀ a, subtypeCodRestrict_2 (ιB a) = ρ (σ a) := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have hMvPolynomialEqMkQ : ∀ h, subtypeCodRestrict_2 (X h) = b h := fun h => MvPolynomial.eval₂Hom_X' _ _ _
  have hSmallIdentity_9 : (small g : R) * ρ (σ t) = 1 := by
    rw [← map_natCast ρ, ← map_mul, ← map_natCast σ, ← map_mul, ht, map_one, map_one]
  have hIsUnitEqMulComm : IsUnit (small g : R) := ⟨⟨_, _, hSmallIdentity_9, by rw [mul_comm]; exact hSmallIdentity_9⟩, rfl⟩
  have subfieldInvFun : C.map ρ = CardBoxCondition.map subtypeCodRestrict_2 := by
    rw [← hσ, arithmeticGenusEq_2, arithmeticGenusEq_2]
    congr 1
    exact RingHom.ext fun a => (hPolynomialEqEval a).symm
  have hIsAdmissibleEqBaseChange : (C.map ρ).IsAdmissibleImpl := BaseChange.isAdmissibleInProof_2 ρ hC.1
  have hBaseChange_6 : (C.map ρ).cardLeDistBound = S₀ := hC.2.2.2
  have hBaseChange_4 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) →
      ∀ k, subtypeCodRestrict_2 (γ₀ k) = Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (e₀ k) := by
    intro u hu
    rintro (p | h | i)
    · show subtypeCodRestrict_2 (ιB _) = ρ (C.imLmEqReLm co p)
      rw [hPolynomialEqEval, ← hσ, arithmeticGenusEq_4]
    · show subtypeCodRestrict_2 (X h) = Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (idealValuationSubring_2 h)
      rw [hMvPolynomialEqMkQ, hvb]
    · show subtypeCodRestrict_2 (ιB t) = Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (hIntegralClosureEqAddMem 0)
      rw [hPolynomialEqEval, hvu, hu]
  have hMulIdentity_493 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) → ∀ hm : IsUnit (subtypeCodRestrict_2 m0), subtypeCodRestrict_2 m0 * u 1 = 1 →
      ∀ k, IsLocalization.Away.lift m0 hm (γ₁ k) =
        Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (e₁ k) := by
    intro u hu hm h1
    have hψ : ∀ a, IsLocalization.Away.lift m0 hm (lam a) = subtypeCodRestrict_2 a := IsLocalization.Away.lift_eq m0 hm
    rintro (p | h | i)
    · show IsLocalization.Away.lift m0 hm (lam (ιB _)) = ρ (C.imLmEqReLm co p)
      rw [hψ, hPolynomialEqEval, ← hσ, arithmeticGenusEq_4]
    · show IsLocalization.Away.lift m0 hm (lam (X h)) =
        Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (idealValuationSubring_2 h)
      rw [hψ, hMvPolynomialEqMkQ, hvb]
    · fin_cases i
      · show IsLocalization.Away.lift m0 hm (lam (ιB t)) =
          Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (hIntegralClosureEqAddMem 0)
        rw [hψ, hPolynomialEqEval, hvu, hu]
      · show IsLocalization.Away.lift m0 hm (IsLocalization.Away.invSelf (S := Localization.Away m0) m0) =
          Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u)) (hIntegralClosureEqAddMem 1)
        rw [hvu]
        refine aEqB_63 (a := subtypeCodRestrict_2 m0) ?_ (by simpa using h1)
        rw [← hψ m0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hIsUnit : ∀ hm : IsUnit (subtypeCodRestrict_2 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (C.map ρ).IsAdmissibleSubsemiringDepCondition_2 S b (C'.map (IsLocalization.Away.lift m0 hm)) := by
    intro hm hb0Impl
    have hIsLocalizationIdentity_5 : C.map ρ = IsDomainHenselianLocalRingCondition.map (IsLocalization.Away.lift m0 hm) := by
      rw [subfieldInvFun, arithmeticGenusEq_2]
      exact congrArg CardBoxCondition.map (IsLocalization.Away.lift_comp (S := Localization.Away m0) m0 hm).symm
    have hBEqIsLocalization : b = IsLocalization.Away.lift m0 hm ∘ (lam ∘ X) := funext fun h => by
      simp only [Function.comp_apply]
      rw [IsLocalization.Away.lift_eq, hMvPolynomialEqMkQ]
    obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((rootIff.genusInProof_2 _).2 1).2 hGenus_4 hCoeffMemL_2).2.2.1 R (IsLocalization.Away.lift m0 hm)
    have hiso := BaseChange.existsSubsemiringDepUnits (IsLocalization.Away.lift m0 hm) hHCRootIff_2 latticeInProof_18 hcomm
    rw [map_one] at latticeInProof_18 hiso
    refine ⟨fun h hh => hb0Impl h (hBaseChange_6 ▸ hh), BaseChange.isAdmissibleInProof_2 _ hC', hHCRootIff, Φ', by rw [hIsLocalizationIdentity_5]; exact hiso, ?_⟩
    rw [hIsLocalizationIdentity_5, hBEqIsLocalization, hahnSeriesCoeffSumEq_2, hcomm, hRootIffRoot_3, BaseChange.singleIdentity_28, map_one]
  have normal : ∀ hm : IsUnit (subtypeCodRestrict_2 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (∀ h : Fin (2 * g), h.1 ∉ S →
        IsLocalization.Away.lift m0 hm ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) = 0) →
      (C'.map (IsLocalization.Away.lift m0 hm)).SubMatrixLowRelEqCases := by
    intro hm hb0Impl heq
    refine ⟨((cells.extensionsInProof_2 R g (C.map ρ) hg hIsUnitEqMulComm hIsAdmissibleEqBaseChange).1 S b _ (hIsUnit hm hb0Impl)).1, fun h hh hnot => ?_⟩
    exact heq ⟨h, hh⟩ (by simpa [MvPolynomialPolynomialConstBallData.map, hHCRootIff] using hnot)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨D, hD, hDz⟩
    have hb0Impl : ∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0 := fun h hh => hD.1.1 h (hBaseChange_6.symm ▸ hh)
    obtain ⟨-, hDv, hCastSuccIdentity, hHahnSeries_31, hCells_12, hBaseChange_14⟩ := hD.1
    obtain ⟨hGt_14, hHrHv, hRootIffGenus⟩ := (((rootIff.genusInProof_2 _).2 1).2 hRootIffRoot_2 hGraphMorphismToAffineSpaceDistinct).2.2.1 R subtypeCodRestrict_2
    rw [map_one] at hHrHv
    have hBaseChange_5 : (C.map ρ).instMulIdentityCard b = (CardBoxCondition.instMulIdentityCard X).map subtypeCodRestrict_2 := by
      rw [subfieldInvFun, ← hahnSeriesCoeffSumEq_2]
      congr 1
      exact funext fun h => (hMvPolynomialEqMkQ h).symm
    have hMonomialIdentity_3 : CoeffCondition_2 (2 * g) ((C.map ρ).instMulIdentityCard b) := CoprimeMulRightAddRightCoprimeOneTheory.coeffCondition_8 hIsAdmissibleEqBaseChange le_rfl b
    have hRootIffIdentity : hHahnSeries_31 = hGt_14 := (rootIff.root R (2 * g) _ (by omega) (isUnitInProof_16 hg hSmallIdentity_9) hMonomialIdentity_3).unique
      ⟨hCells_12.1, hBaseChange_14⟩ ⟨hHrHv, by rw [hBaseChange_5, hRootIffGenus, hRootIffRoot, BaseChange.singleIdentity_28, map_one]⟩
    have hm : IsUnit (subtypeCodRestrict_2 m0) := by
      have hu := (rootIff.move R g (C.map ρ) 1 hHahnSeries_31 S hIsAdmissibleEqBaseChange hCells_12.1 hS).2 ⟨D, hDv, hCastSuccIdentity, hCells_12⟩
      rw [hRootIffIdentity, subfieldInvFun, matrixNthIdentity CardBoxCondition subtypeCodRestrict_2 hRootIffGenus S, ← hm0] at hu
      exact hu
    have hDeq : D = C'.map (IsLocalization.Away.lift m0 hm) :=
      ((cells.extensionsInProof_2 R g (C.map ρ) hg hIsUnitEqMulComm hIsAdmissibleEqBaseChange).1 S b _ (hIsUnit hm hb0Impl)).2.1 D hD.1
    let u : Fin 3 → R := ![ρ (σ t), ↑hm.unit⁻¹, ↑hD.2.2.unit⁻¹]
    have hu0 : u 0 = ρ (σ t) := rfl
    have h1 : subtypeCodRestrict_2 m0 * u 1 = 1 := hm.mul_val_inv
    refine ⟨u, fun i => ?_⟩
    revert i
    rw [hP R]
    refine (hE u).2 ⟨⟨hSmallIdentity_9, ?_, ?_⟩, hb0Impl, fun h hh => ?_, fun p => ?_⟩
    · rw [aevalIdentity_351 γ₀ e₀ _ subtypeCodRestrict_2 (hBaseChange_4 u hu0) matrixInProof_958, isMaximalInProof_12]
      exact h1
    · rw [aevalIdentity_351 γ₁ e₁ _ _ (hMulIdentity_493 u hu0 hm h1) diagonalFMembershipMvPolynomial, hQj, ← BaseChange.evalIdentity_70, ← hDeq]
      exact hD.2.2.mul_val_inv
    · rw [aevalIdentity_351 γ₁ e₁ _ _ (hMulIdentity_493 u hu0 hm h1) (hMulIdentity_41 h), hQe h]
      have := hD.2.1.2 h.1 h.2 (by rw [hCastSuccIdentity]; exact hh)
      rw [hDeq] at this
      exact this
    · rw [aevalIdentity_351 γ₁ e₁ _ _ (hMulIdentity_493 u hu0 hm h1) (subringInProof_60 p), hQz p, ← arithmeticGenusEq_4, ← hDeq, hDz]
  · rintro ⟨u, hu⟩
    rw [hP R] at hu
    obtain ⟨⟨h0, h1, h2⟩, hb0Impl, heq, hz⟩ := (hE u).1 hu
    have hu0 : u 0 = ρ (σ t) := aEqB_63 h0 hSmallIdentity_9
    rw [aevalIdentity_351 γ₀ e₀ _ subtypeCodRestrict_2 (hBaseChange_4 u hu0) matrixInProof_958, isMaximalInProof_12] at h1
    have hm : IsUnit (subtypeCodRestrict_2 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aevalIdentity_351 γ₁ e₁ _ _ (hMulIdentity_493 u hu0 hm h1) diagonalFMembershipMvPolynomial, hQj] at h2
    refine ⟨C'.map (IsLocalization.Away.lift m0 hm), ⟨hIsUnit hm hb0Impl, normal hm hb0Impl fun h hh => ?_, ?_⟩, ?_⟩
    · have := heq h hh
      rwa [aevalIdentity_351 γ₁ e₁ _ _ (hMulIdentity_493 u hu0 hm h1) (hMulIdentity_41 h), hQe h] at this
    · rw [BaseChange.evalIdentity_70]
      exact ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    · funext p
      rw [arithmeticGenusEq_4, ← hQz p, ← aevalIdentity_351 γ₁ e₁ _ _ (hMulIdentity_493 u hu0 hm h1) (subringInProof_60 p), ← hz p]
  · intro u hu u' hu'
    simp only [Set.mem_ofPred_eq] at hu hu'
    rw [hP R] at hu hu'
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := (hE u).1 hu
    obtain ⟨⟨h0Impl, h1Impl, h2'⟩, -⟩ := (hE u').1 hu'
    have hu0 : u 0 = ρ (σ t) := aEqB_63 h0 hSmallIdentity_9
    have hValueEqZero_27 : u' 0 = ρ (σ t) := aEqB_63 h0Impl hSmallIdentity_9
    rw [aevalIdentity_351 γ₀ e₀ _ subtypeCodRestrict_2 (hBaseChange_4 u hu0) matrixInProof_958, isMaximalInProof_12] at h1
    rw [aevalIdentity_351 γ₀ e₀ _ subtypeCodRestrict_2 (hBaseChange_4 u' hValueEqZero_27) matrixInProof_958, isMaximalInProof_12] at h1Impl
    have hm : IsUnit (subtypeCodRestrict_2 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aevalIdentity_351 γ₁ e₁ _ _ (hMulIdentity_493 u hu0 hm h1) diagonalFMembershipMvPolynomial, hQj] at h2
    rw [aevalIdentity_351 γ₁ e₁ _ _ (hMulIdentity_493 u' hValueEqZero_27 hm h1Impl) diagonalFMembershipMvPolynomial, hQj] at h2'
    funext k
    fin_cases k
    · exact hu0.trans hValueEqZero_27.symm
    · exact aEqB_63 h1 h1Impl
    · exact aEqB_63 h2 h2'

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
