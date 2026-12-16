module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SpecialisesHomogeneous
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomial
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.LamIdentity
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.Point
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeGtAlgebraMap
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.SizeBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial Arithmetic.V.EffectiveForm

namespace GCondition

private theorem hqPowLePowRight {S : UltrafilterTendstoTendstoCharZero} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.GenCardCondition g θ) :
    S.GenCardCondition g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60.mono h, hHbasis_15⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem monoInProof_28 {S : UltrafilterTendstoTendstoCharZero} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.Point L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.AlgebraicIndependentAlgOfSize_2 g δ o b T) : S.AlgebraicIndependentAlgOfSize_2 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩



theorem homogeneousEqP_3 {S : UltrafilterTendstoTendstoCharZero} {L : Type} [Field L] [Algebra S.k L] (σ : L ≃ₐ[S.k] L) (a : S.G.Point L) :
    S.G.map S.homogeneous (σ.symm : L →ₐ[S.k] L) (S.G.map S.homogeneous (σ : L →ₐ[S.k] L) a) = a := by
  rw [S.G.hIdentity S.homogeneous]
  refine LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ (LogForms.Point.repInProof a)) ?_
  convert LogForms.Point.repInProof a using 1
  funext l
  simp

theorem homogeneousEqConst_4 {S : UltrafilterTendstoTendstoCharZero} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.Point Ω} {ξ : Fin (S.r + 1) → Ω} (hP : P.SrcCompatAevalIffTgtData ξ) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (s : S.G.Point S.E) (τ : S.E ≃ₐ[S.k] S.E) :
    S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (P - S.const Ω (S.arithmeticActionImpl τ s)) =
      P - S.const Ω (S.arithmeticActionImpl (σ.restrictNormal S.E * τ) s) := by
  have hP' : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    refine LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ hP) ?_
    convert hP using 1
    funext l
    exact hσ l
  have hc : (σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
      (IsScalarTower.toAlgHom S.k S.E Ω).comp (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) :=
    AlgHom.ext fun e => (σ.restrictNormal_commutes S.E e).symm
  rw [map_sub, hP', S.arithmeticActionIdentity, Module.End.mul_apply]
  congr 1
  change S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
    S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) (S.G.map S.homogeneous
      (σ.restrictNormal S.E : S.E →ₐ[S.k] S.E) _)
  rw [S.G.hIdentity S.homogeneous, S.G.hIdentity S.homogeneous, hc]


theorem xEqY_59 {S : UltrafilterTendstoTendstoCharZero} {L : Type} [Field L] [Algebra S.k L] {a : S.G.Point L}
    {x y : Fin (S.r + 1) → L} {o : Fin (S.r + 1)} (hx : a.SrcCompatAevalIffTgtData x) (hy : a.SrcCompatAevalIffTgtData y) (hxo : x o = 1) (hyo : y o = 1) :
    x = y := by
  obtain ⟨u, -, rfl⟩ := hx.existsAlgebraMapRange hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

private theorem subIdentity_132 {S : UltrafilterTendstoTendstoCharZero} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (A B : S.G.Point K) :
    S.homogeneousRestrictScalars D (A - B) = S.homogeneousRestrictScalars D A - S.homogeneousRestrictScalars D B := by
  funext a
  simp [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_sub]

private theorem constEqZero_4 {S : UltrafilterTendstoTendstoCharZero} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (D : Derivation S.E K K) (p : S.G.Point S.E) : S.homogeneousRestrictScalars D (S.const K p) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := LogForms.Point.existsPointSmul S.homogeneous p
  have hm := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  have hfo : S.ω.AevalCondition o fun l => (IsScalarTower.toAlgHom S.k S.E K) (x l) :=
    ⟨ho.1, show (IsScalarTower.toAlgHom S.k S.E K) (x o) = 1 by rw [ho.2.1, map_one],
      fun j => by rw [CharZeroMvPolynomialCondition.aevalIdentity_21, ho.2.2 j, map_zero]⟩
  funext b
  change S.G.natDegreeIdentity S.homogeneous b (D.restrictScalars S.k) (S.G.map S.homogeneous _ p) = 0
  rw [S.G.evalIdentity_11 S.homogeneous b _ hm hfo]
  simp [LogForms.value]

private theorem gCondition_12 (hAC : PointGeneratesCondition) {S : UltrafilterTendstoTendstoCharZero} {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P δ ε : S.G.Point Ω} {H : AddSubgroup (S.G.Point S.E)}
    (hH : S.supportMatrix δ = H) (hdropHyp : H ≤ S.addSubgroupPoint P) (hε : δ.Specialises S.E ε) : S.StepSubmoduleSystemCondition P ε := by
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.generatesEqP P
  have hst : S.addSubgroupPoint P = S.addSubgroupPoint P₀ := by
    rw [← hP₀, UltrafilterTendstoTendstoCharZero.addSubgroupPoint, UltrafilterTendstoTendstoCharZero.addSubgroupPoint, S.supportMatrixIdentity]
  have hclImpl : S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint P₀) ε := by
    have h1 := (S.supportMatrixIffSpecialises δ ε).2 hε
    rw [hH] at h1
    intro q e hq hvan
    exact h1 q e hq fun p hp => hvan p (hst ▸ hdropHyp hp)
  have key : S.StepSubmoduleSystemCondition (S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀) ε := by
    simpa only [UltrafilterTendstoTendstoCharZero.StepSubmoduleSystemCondition, S.derivationIff] using hAC S K₀ Ω P₀ ε hgen hclImpl
  rwa [hP₀] at key

private theorem algOfSize_14 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} {m : ℕ} {x : C}
    (h : AlgOfSize m (fun i => algebraMap C Ω (u i)) (algebraMap C Ω x)) : AlgOfSize m u x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  rw [map_zero, ← hz, aevalEqEval_3]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x u)) =
      fun o => o.elim (algebraMap C Ω x) fun i => algebraMap C Ω (u i) := by
    funext o
    cases o <;> rfl
  rw [e]

private theorem algOfSize_59 {C Ω α : Type} [Field C] [Field Ω] [Algebra C Ω] (f : Ω →+* Ω) {u : α → C}
    {m : ℕ} {x x' : C} (h : AlgOfSize m u x) (hx : algebraMap C Ω x' = f (algebraMap C Ω x))
    (hu : ∀ i, f (algebraMap C Ω (u i)) = algebraMap C Ω (u i)) : AlgOfSize m u x' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap C Ω).injective ?_⟩
  have h1 := aevalEqEval_3 (f.comp (algebraMap C Ω)) (fun o => o.elim x u) H
  rw [hz, map_zero] at h1
  rw [map_zero, aevalEqEval_3]
  have e : (fun i : Option α => algebraMap C Ω (i.elim x' u)) =
      fun i => (f.comp (algebraMap C Ω)) (i.elim x u) := by
    funext o
    cases o with
    | none => exact hx
    | some i => exact (hu i).symm
  rw [e]
  exact h1.symm


private theorem boundedDegreeLeadingCoeff_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {g r : ℕ} (hr : r + 1 ≤ g)
    (R : Fin (r + 1) → Polynomial (MvPolynomial (Fin (r + 1)) ℤ)) (hR : ∀ l, NatDegreeBoundedDegreeCondition (G^[2] g) (R l)) :
    Bounded (G^[3] g) (∏ l, (R l).leadingCoeff) := by
  have h := Bounded.inlMemInr Finset.univ (fun l => (R l).leadingCoeff) fun l _ => (hR l).2 (R l).natDegree
  refine h.mono ?_
  rw [Finset.card_univ, Fintype.card_fin, Function.iterate_succ_apply' G 2 g]
  have hm : g ≤ G^[2] g := hG.bLePow 2 g
  calc (r + 1) * G^[2] g ≤ G^[2] g * G^[2] g := Nat.mul_le_mul_right _ (hr.trans hm)
    _ ≤ (G^[2] g + 2) ^ 2 := by nlinarith
    _ ≤ (G^[2] g + 2) ^ (G^[2] g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G^[2] g) := hG.2 _

theorem existsMvPolynomialBoundedDegree {G : ℕ → ℕ} (hAC : PointGeneratesCondition) (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hRS : PolynomialCardCondition G)
    (hFPImpl : CharZeroIsAlgClosedCondition_30 G) (hSW : PointSupportMatrixCondition_3 G)
    (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k) (hS : S.GenCardCondition g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZImpl : S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀) (hZu : S.supportMatrix Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.Point Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.CharZeroPointLamGData g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.Point S.E) (spanUniv_3 : Fin (S.r + 1) → S.E), s.SrcCompatAevalIffTgtData spanUniv_3 →
        (∀ l, Exceptional (G^[4] g) fun _ : Unit => spanUniv_3 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticActionImpl τ s)).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0) →
        ∃ A : Finset (S.G.Point Ω), A.Nonempty ∧ A.card ≤ G^[20] g ∧
          (∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ A, S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ A) ∧
          (∀ a ∈ A, ∃ (a' : S.G.Point C) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C),
            a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.AevalCondition o' y ∧ a'.SrcCompatAevalIffTgtData y ∧
              ∀ l, AlgOfSize (G^[20] g) Γ.u (y l)) ∧
          (∀ a ∈ A, ∀ (D : Derivation S.E Ω Ω) i,
            ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D a b = ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticActionImpl τ s)).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            ∀ a ∈ A, ∃ x, a.SrcCompatAevalIffTgtData x ∧ IntegralAtImpl S.ω.Λ O x := by
  classical
  obtain ⟨Q, η, H, δ, o', b, T, -, -, -, -, hδ, hH, hdropHyp, hTotalDegreeLeS⟩ := hFPImpl S g θ hS Ω C P o ξ Γ
  have hDerivativeIdentity_2 : g ≤ G g := (hG.valuationStrictBound_2 g).le
  obtain ⟨R, K₁, _, _, _, κ, hR, hslImpl⟩ :=
    hSW S (G g) θ (hqPowLePowRight hDerivativeIdentity_2 hS) K₀ Z finiteIndexInProof_14 ζ T₀ (monoInProof_28 hDerivativeIdentity_2 hZImpl) hZu Ω δ o' b T hTotalDegreeLeS
  have hR2Impl : ∀ l, NatDegreeBoundedDegreeCondition (G^[2] g) (R l) := fun l => (hR l).1
  have hrgImpl : S.r + 1 ≤ g := by have := Γ.card; omega
  refine ⟨∏ l, (R l).leadingCoeff, boundedDegreeLeadingCoeff_2 hG hrgImpl R hR2Impl, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => (hR l).2
  intro s spanUniv_3 hs hysImpl htrImpl
  have hlc : ∀ x : Fin (S.r + 1) → Ω, aeval x (∏ l, (R l).leadingCoeff) ≠ 0 → ∀ l, aeval x (R l).leadingCoeff ≠ 0 :=
    fun x hx l => by
      rw [map_prod] at hx
      exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ _)
  set X : (S.E ≃ₐ[S.k] S.E) → S.G.Point Ω := fun τ => P - S.const Ω (S.arithmeticActionImpl τ s) with hX
  set submoduleInProof_25 : (S.E ≃ₐ[S.k] S.E) → Set (S.G.Point Ω) := fun τ =>
    {a | κ.Specialises S.E a ∧ δ.Specialises S.E (X τ - a) ∧ ∃ y, a.SrcCompatAevalIffTgtData y ∧ y finiteIndexInProof_14 = 1}
  set SubmoduleMatrixCondition : Set (S.G.Point Ω) := {a | ∃ τ y, a.SrcCompatAevalIffTgtData y ∧ y finiteIndexInProof_14 = 1 ∧ ∀ x, (X τ).SrcCompatAevalIffTgtData x → x finiteIndexInProof_14 = 1 →
    ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0}
  set A' : Set (S.G.Point Ω) := {a | ∃ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) ∧ ∃ τ, ∃ a₀ ∈ submoduleInProof_25 τ,
    a = S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a₀}
  have hSubmoduleEqBy_49 : ∀ τ, submoduleInProof_25 τ ⊆ SubmoduleMatrixCondition := by
    rintro τ a ⟨hLtInProof_12, hAddStrictBound_2, y, hay, hyo⟩
    exact ⟨τ, y, hay, hyo, fun x hx hxo l => (hslImpl Ω (X τ) x hx hxo).1 a y hLtInProof_12 hAddStrictBound_2 hay hyo l⟩
  have hHomogeneous_10 : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ a ∈ SubmoduleMatrixCondition,
      S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a ∈ SubmoduleMatrixCondition := by
    rintro σ hσ a ⟨τ, y, hay, hyo, oneLeExpExp⟩
    have hHomogeneous_2 := homogeneousEqConst_4 Γ.hasImpl σ hσ s
    have hHomogeneous_7 : ∀ τ', S.G.map S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω)
        (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (X τ')) = X τ' := fun τ' => homogeneousEqP_3 σ _
    refine ⟨σ.restrictNormal S.E * τ, fun l => σ (y l), S.G.pointGtHIdentityGt S.homogeneous (σ : Ω →ₐ[S.k] Ω) hay,
      by simp [hyo],
      fun x hx hxo l => ?_⟩
    have hx' : (X τ).SrcCompatAevalIffTgtData fun l => σ.symm (x l) := by
      rw [← hHomogeneous_7 τ, hHomogeneous_2 τ]
      exact S.G.pointGtHIdentityGt S.homogeneous (σ.symm : Ω →ₐ[S.k] Ω) hx
    have e : (σ : Ω →+* Ω).comp
        (aeval (fun l => σ.symm (x l)) : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom =
          (aeval x : MvPolynomial (Fin (S.r + 1)) ℤ →ₐ[ℤ] Ω).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n
        simp
      · intro i
        simp
    have h0 := congrArg (σ : Ω →+* Ω) (oneLeExpExp _ hx' (by simp [hxo]) l)
    rw [map_zero, Polynomial.hom_eval₂, e] at h0
    exact h0
  have hByIdentity_792 : A' ⊆ SubmoduleMatrixCondition := by
    rintro _ ⟨σ, hσ, τ, a₀, ha₀, rfl⟩
    exact hHomogeneous_10 σ hσ a₀ (hSubmoduleEqBy_49 τ ha₀)
  obtain ⟨hNcardInProof_5, hNcardInProof_6⟩ : SubmoduleMatrixCondition.Finite ∧ SubmoduleMatrixCondition.ncard ≤ G^[20] g := by
    obtain ⟨U, hUc, hU⟩ := evalIdentity_266 P hs hysImpl finiteIndexInProof_14 R (fun l => (hR2Impl l).1) fun τ => by
      obtain ⟨x, hx, hxo, hq⟩ := htrImpl τ
      exact ⟨x, hx, hxo, hlc x hq⟩
    let f : S.G.Point Ω → Fin (S.r + 1) → Ω := fun a =>
      if h : ∃ y, a.SrcCompatAevalIffTgtData y ∧ y ∈ U then Classical.choose h else 0
    have hf : ∀ a ∈ SubmoduleMatrixCondition, a.SrcCompatAevalIffTgtData (f a) ∧ f a ∈ U := by
      rintro a ⟨τ, y, hay, -, oneLeExpExp⟩
      have h : ∃ y, a.SrcCompatAevalIffTgtData y ∧ y ∈ U := ⟨y, hay, hU τ y oneLeExpExp⟩
      simp only [f, dif_pos h]
      exact Classical.choose_spec h
    have hmaps : Set.MapsTo f SubmoduleMatrixCondition U := fun a ha => (hf a ha).2
    have hinj : Set.InjOn f SubmoduleMatrixCondition := fun a ha a' ha' e =>
      LogForms.Point.SrcCompatAevalIffTgtData.ext (hf a ha).1 (e ▸ (hf a' ha').1)
    refine ⟨Set.Finite.of_injOn hmaps hinj U.finite_toSet,
      (Set.ncard_le_ncard_of_injOn f hmaps hinj U.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact hUc.trans (sizeBound_6 hG hrgImpl)
  have hSubsetIdentity_5 : A'.Finite := hNcardInProof_5.subset hByIdentity_792
  have hLeSelfPowIdentity_5 : (submoduleInProof_25 1).Nonempty := by
    obtain ⟨x, hx, hxo, hq⟩ := htrImpl 1
    obtain ⟨a, y, hLtInProof_12, hAddStrictBound_2, hay, hyo⟩ := (hslImpl Ω (X 1) x hx hxo).2 inferInstance (hlc x hq)
    exact ⟨a, hLtInProof_12, hAddStrictBound_2, y, hay, hyo⟩
  have hSubmoduleEqSubset : ∀ τ, (submoduleInProof_25 τ).Finite := fun τ => hNcardInProof_5.subset (hSubmoduleEqBy_49 τ)
  have hPQ : P = δ + S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by rw [hδ]; abel
  have hPointEqBy : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) δ := by
    have h1 := (S.supportMatrixIffSpecialises δ δ).2 fun _ _ _ h => h
    rwa [hH] at h1
  have hRestrictDegreeIdentity : ∀ h ∈ H, h ∈ S.addSubgroupPoint δ := fun h hh => (S.supportMatrixIff δ h).2 fun p hp => by
    rw [hH] at hp ⊢
    exact H.add_mem hp hh
  have hstab : ∀ τ (φ : Ω ≃ₐ[C] Ω), ∀ a ∈ submoduleInProof_25 τ,
      S.G.map S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) a ∈ submoduleInProof_25 τ := by
    rintro τ φ a ⟨hLtInProof_12, hAddStrictBound_2, y, hay, hyo⟩
    set isFractionRingLift : Ω →ₐ[S.E] Ω := (φ : Ω →ₐ[C] Ω).restrictScalars S.E with hEvalIdentity_8
    refine ⟨hLtInProof_12.trans (LogForms.Point.specialisesInProof (AlgHom.id S.E Ω) Function.injective_id isFractionRingLift a.1.rep
      (LogForms.Point.repInProof a) (S.G.pointGtHIdentityGt S.homogeneous (isFractionRingLift.restrictScalars S.k) (LogForms.Point.repInProof a))),
      ?_, fun l => φ (y l), S.G.pointGtHIdentityGt S.homogeneous (isFractionRingLift.restrictScalars S.k) hay, by simp [hyo]⟩
    have hε : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (X τ - a) := by
      have h1 := (S.supportMatrixIffSpecialises δ _).2 hAddStrictBound_2
      rwa [hH] at h1
    have hclImpl : S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint δ) (X τ - a - δ) := by
      intro q e hq hvan
      exact OfIdApplyChooseBasisIndexTheory.pointInProof_2 S H hε hPointEqBy q e hq fun p hp => hvan p (hRestrictDegreeIdentity p hp)
    have key := PointGeneratesCondition.specialisesHomogeneous S δ (X τ - a - δ) hclImpl (AlgHom.id S.E Ω) isFractionRingLift
    have hidImpl : S.G.map S.homogeneous ((AlgHom.id S.E Ω).restrictScalars S.k) δ = δ :=
      LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ (LogForms.Point.repInProof δ)) (LogForms.Point.repInProof δ)
    have hHomogeneousRestrictScalars : S.G.map S.homogeneous (isFractionRingLift.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q := by
      have e : (isFractionRingLift.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k C Ω) = IsScalarTower.toAlgHom S.k C Ω :=
        AlgHom.ext fun c => φ.commutes c
      rw [S.G.hIdentity S.homogeneous, e]
    have hHomogeneousIdentity_2 : S.G.map S.homogeneous (isFractionRingLift.restrictScalars S.k) (S.const Ω (S.arithmeticActionImpl τ s)) =
        S.const Ω (S.arithmeticActionImpl τ s) := by
      change S.G.map S.homogeneous (isFractionRingLift.restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) _
      have e : (isFractionRingLift.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E Ω) =
          IsScalarTower.toAlgHom S.k S.E Ω := AlgHom.ext fun e => isFractionRingLift.commutes e
      rw [S.G.hIdentity S.homogeneous, e]
    rw [hidImpl, map_sub, map_sub] at key
    convert key using 1
    simp only [hX]
    rw [map_sub, hHomogeneousIdentity_2, hPQ, map_add, hHomogeneousRestrictScalars]
    abel
  have hoverImpl : ∀ τ, ∀ a ∈ submoduleInProof_25 τ, ∃ (a' : S.G.Point C) (y : Fin (S.r + 1) → C),
      a = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a' ∧ S.ω.AevalCondition finiteIndexInProof_14 y ∧ a'.SrcCompatAevalIffTgtData y ∧
        ∀ l, AlgOfSize (G^[20] g) Γ.u (y l) := by
    intro τ a ha
    obtain ⟨hLtInProof_12, hAddStrictBound_2, y, hay, hyo⟩ := ha
    let c : S.G.Point Ω → Fin (S.r + 1) → Ω := fun a' =>
      if h : ∃ y', a'.SrcCompatAevalIffTgtData y' ∧ y' finiteIndexInProof_14 = 1 then Classical.choose h else 0
    have hc : ∀ a' y', a'.SrcCompatAevalIffTgtData y' → y' finiteIndexInProof_14 = 1 → c a' = y' := fun a' y' h1 h2 => by
      have h : ∃ y', a'.SrcCompatAevalIffTgtData y' ∧ y' finiteIndexInProof_14 = 1 := ⟨y', h1, h2⟩
      simp only [c, dif_pos h]
      exact xEqY_59 (Classical.choose_spec h).1 h1 (Classical.choose_spec h).2 h2
    have hyCImpl : ∀ l, y l ∈ (algebraMap C Ω).range := fun l => by
      refine xMemAlgebraMap Γ.u Γ.closure (y l) (((hSubmoduleEqSubset τ).image fun a' => c a' l).subset ?_)
      rintro _ ⟨φ, rfl⟩
      refine ⟨_, hstab τ φ a ⟨hLtInProof_12, hAddStrictBound_2, y, hay, hyo⟩, ?_⟩
      show c _ l = φ (y l)
      rw [hc _ (fun l => φ (y l))
        (S.G.pointGtHIdentityGt S.homogeneous (((φ : Ω →ₐ[C] Ω).restrictScalars S.E).restrictScalars S.k) hay) (by simp [hyo])]
    choose y' hy' using hyCImpl
    have hι := (algebraMap C Ω).injective
    have hyyImpl : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (y' l) = y l := fun l => hy' l
    have hAevalConditionEqHy : S.ω.AevalCondition finiteIndexInProof_14 y' := ⟨hZImpl.1.1, hι (by rw [hy', hyo, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← CharZeroMvPolynomialCondition.aevalIdentity_21]
      simp only [hyyImpl]
      exact hay.aevalIffEval S.homogeneous i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : S.G.Point C, a'.SrcCompatAevalIffTgtData y' :=
      LogForms.Point.existsPoint S.homogeneous hAevalConditionEqHy.2.2 ⟨finiteIndexInProof_14, hZImpl.1.1, by rw [hAevalConditionEqHy.2.1]; exact one_ne_zero⟩
    have hmapImpl : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a').SrcCompatAevalIffTgtData y := by
      have h1 := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha'
      simp only [hyyImpl] at h1
      exact h1
    obtain ⟨x, hx, hxo, hq⟩ := htrImpl τ
    have hDivMulCancelIdentity : (S.arithmeticActionImpl τ s).SrcCompatAevalIffTgtData fun l => τ (spanUniv_3 l) := S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) hs
    refine ⟨a', y', LogForms.Point.SrcCompatAevalIffTgtData.ext hay hmapImpl, hAevalConditionEqHy, ha', fun l => ?_⟩
    have h := algOfSizeGtAlgebraMap_2 hG hT hRS hS Γ hDivMulCancelIdentity (fun l => exceptionalGtAlgebraMap τ (hysImpl l)) hx hxo (R l) (hR2Impl l)
      (hlc x hq l) ((hslImpl Ω (X τ) x hx hxo).1 a y hLtInProof_12 hAddStrictBound_2 hay hyo l) ((Γ.closure (y l)).1 ⟨y' l, hy' l⟩)
    rw [← hy' l] at h
    exact (algOfSize_14 h).mono (hG.powLeSize (by norm_num) le_rfl)
  have hSubmoduleMembership_7 : ∀ τ, ∀ a ∈ submoduleInProof_25 τ, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D a b = ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b := by
    rintro τ a ⟨-, hAddStrictBound_2, -⟩ D i
    have h1 : ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D (X τ - a) b = 0 :=
      gCondition_12 hAC hH hdropHyp hAddStrictBound_2 (Γ.lam i) (fun v hvImpl => (Γ.constant v).2 hvImpl i) D
    have e : a = P - S.const Ω (S.arithmeticActionImpl τ s) - (X τ - a) := by simp [hX]
    rw [e, subIdentity_132, subIdentity_132, constEqZero_4]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, smul_sub, Finset.sum_sub_distrib, h1]
  have hPoint : ∀ σ : Ω ≃ₐ[S.k] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ (a' : S.G.Point C) (o' : Fin (S.r + 1))
      (y : Fin (S.r + 1) → C), S.ω.AevalCondition o' y → a'.SrcCompatAevalIffTgtData y → (∀ l, AlgOfSize (G^[20] g) Γ.u (y l)) →
      ∃ (a'' : S.G.Point C) (y' : Fin (S.r + 1) → C),
        S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a') =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a'' ∧ S.ω.AevalCondition o' y' ∧ a''.SrcCompatAevalIffTgtData y' ∧
          ∀ l, AlgOfSize (G^[20] g) Γ.u (y' l) := by
    intro σ hσ a' o' y hy homogeneousInProof_8 hysImpl
    have hu : ∀ i, σ (algebraMap C Ω (Γ.u i)) = algebraMap C Ω (Γ.u i) := fun i => by
      obtain ⟨p₁, p₂, -, -, h0, he⟩ := Γ.quot i
      have hw : ∀ f : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
          σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
            aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f := fun f => by
        rw [show σ (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) =
          (σ : Ω →+* Ω) (aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) f) from rfl,
          aevalEqEval_3]
        have e : (fun j : Option (Fin (S.r + 1)) => (σ : Ω →+* Ω) (j.elim (algebraMap S.k Ω θ) ξ)) =
            fun j => j.elim (algebraMap S.k Ω θ) ξ := by
          funext j
          cases j with
          | none => exact σ.commutes θ
          | some l => exact hσ l
        rw [e]
      have h1 := congrArg σ he
      rw [map_mul, hw, hw] at h1
      exact mul_left_cancel₀ h0 (h1.trans he.symm)
    have hfix : ∀ z ∈ gen (fun i => algebraMap C Ω (Γ.u i)), σ z = z := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hu i
      | algebraMap x => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    let σ' : Ω →ₐ[gen (fun i => algebraMap C Ω (Γ.u i))] Ω :=
      { (σ : Ω →+* Ω) with commutes' := fun r => hfix r r.2 }
    have hyCImpl : ∀ l, σ (algebraMap C Ω (y l)) ∈ (algebraMap C Ω).range := fun l =>
      (Γ.closure _).2 (((Γ.closure _).1 ⟨y l, rfl⟩).algHom σ')
    choose z hz using hyCImpl
    have hι := (algebraMap C Ω).injective
    have hzzImpl : ∀ l, (IsScalarTower.toAlgHom S.k C Ω) (z l) =
        ((σ : Ω →ₐ[S.k] Ω).comp (IsScalarTower.toAlgHom S.k C Ω)) (y l) := fun l => hz l
    have hzcImpl : S.ω.AevalCondition o' z := ⟨hy.1, hι (by rw [hz, hy.2.1, map_one, map_one]), fun i => hι (by
      rw [map_zero, ← IsScalarTower.toAlgHom_apply S.k C Ω, ← CharZeroMvPolynomialCondition.aevalIdentity_21]
      simp only [hzzImpl]
      rw [CharZeroMvPolynomialCondition.aevalIdentity_21, hy.2.2 i, map_zero])⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : S.G.Point C, a''.SrcCompatAevalIffTgtData z :=
      LogForms.Point.existsPoint S.homogeneous hzcImpl.2.2 ⟨o', hzcImpl.1, by rw [hzcImpl.2.1]; exact one_ne_zero⟩
    refine ⟨a'', z, ?_, hzcImpl, ha'', fun l => algOfSize_59 (σ : Ω →+* Ω) (hysImpl l) (hz l) hu⟩
    refine LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ (S.G.pointGtHIdentityGt S.homogeneous _ homogeneousInProof_8)) ?_
    have h1 := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) ha''
    simp only [hzzImpl] at h1
    exact h1
  have hint : ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
      (∀ τ, ∃ x, (X τ).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x (∏ l, (R l).leadingCoeff) ≠ 0 ∧ (∀ l, x l ∈ O) ∧
        (aeval x (∏ l, (R l).leadingCoeff))⁻¹ ∈ O) →
      ∀ a ∈ SubmoduleMatrixCondition, ∃ x, a.SrcCompatAevalIffTgtData x ∧ IntegralAtImpl S.ω.Λ O x := by
    rintro O - homogeneousInProof_9 a ⟨τ, y, hay, hyo, oneLeExpExp⟩
    obtain ⟨x, hx, hxo, hq0Impl, hxO, hPolynomialIdentity_4⟩ := homogeneousInProof_9 τ
    have hOneBound_27 : ∀ f : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x f ∈ O := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simpa using O.toSubring.intCast_mem c
      | add f f' hf hf' => rw [map_add]; exact O.add_mem _ _ hf hf'
      | mul_X f i hf => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hf (hxO i)
    have hNeInProof : ∀ j, aeval x (R j).leadingCoeff ≠ 0 := hlc x hq0Impl
    have hAevalIdentity_216 : ∀ l, (aeval x (R l).leadingCoeff)⁻¹ ∈ O := fun l => by
      have hm := Finset.mul_prod_erase Finset.univ (fun j => aeval x (R j).leadingCoeff) (Finset.mem_univ l)
      have hpe : ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => hNeInProof j
      have e : (aeval x (R l).leadingCoeff)⁻¹ = (aeval x (∏ l, (R l).leadingCoeff))⁻¹ *
          ∏ j ∈ Finset.univ.erase l, aeval x (R j).leadingCoeff := by
        rw [map_prod, ← hm, mul_inv, mul_assoc, inv_mul_cancel₀ hpe, mul_one]
      rw [e]
      exact O.mul_mem _ _ hPolynomialIdentity_4 (O.toSubring.prod_mem fun j _ => hOneBound_27 _)
    have hyO : ∀ l, y l ∈ O := fun l => by
      have hlm : ((R l).map (aeval x).toRingHom).leadingCoeff = aeval x (R l).leadingCoeff :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (hNeInProof l)
      refine zMemO_6 O ((R l).map (aeval x).toRingHom) (fun k => ?_) (by rw [hlm]; exact hAevalIdentity_216 l)
        (by rw [hlm]; exact hNeInProof l) ?_
      · rw [Polynomial.coeff_map]
        exact hOneBound_27 _
      · rw [Polynomial.eval_map]
        exact oneLeExpExp x hx hxo l
    exact ⟨y, hay, finiteIndexInProof_14, hZImpl.1.1, by rw [hyo]; exact one_ne_zero, fun l => by rw [hyo, div_one]; exact hyO l⟩
  have hrefl : ∀ a : S.G.Point Ω, S.G.map S.homogeneous ((AlgEquiv.refl : Ω ≃ₐ[S.k] Ω) : Ω →ₐ[S.k] Ω) a = a :=
    fun a => LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ (LogForms.Point.repInProof a))
      (LogForms.Point.repInProof a)
  refine ⟨hSubsetIdentity_5.toFinset, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hLeSelfPowIdentity_5
    exact ⟨a, hSubsetIdentity_5.mem_toFinset.2 ⟨AlgEquiv.refl, fun _ => rfl, 1, a, ha, (hrefl a).symm⟩⟩
  · rw [← Set.ncard_eq_toFinset_card A' hSubsetIdentity_5]
    exact (Set.ncard_le_ncard hByIdentity_792 hNcardInProof_5).trans hNcardInProof_6
  · intro σ hσ a ha
    rw [hSubsetIdentity_5.mem_toFinset] at ha ⊢
    obtain ⟨σ', hσ', τ, a₀, ha₀, rfl⟩ := ha
    refine ⟨σ'.trans σ, fun l => by simp [hσ', hσ], τ, a₀, ha₀, ?_⟩
    rw [S.G.hIdentity S.homogeneous]
    rfl
  · intro a ha
    rw [hSubsetIdentity_5.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    obtain ⟨a', y, rfl, hy, homogeneousInProof_8, hysImpl⟩ := hoverImpl τ a₀ ha₀
    obtain ⟨a'', y', e, hy', hAHy, hIsLocalizationIdentity_4⟩ := hPoint σ hσ a' finiteIndexInProof_14 y hy homogeneousInProof_8 hysImpl
    exact ⟨a'', finiteIndexInProof_14, y', e, hy', hAHy, hIsLocalizationIdentity_4⟩
  · intro a ha D i
    rw [hSubsetIdentity_5.mem_toFinset] at ha
    obtain ⟨σ, hσ, τ, a₀, ha₀, rfl⟩ := ha
    exact lamIdentity_46 Γ σ hσ a₀ (hSubmoduleMembership_7 τ a₀ ha₀) D i
  · intro O hO homogeneousInProof_9 a ha
    exact hint O hO homogeneousInProof_9 a (hByIdentity_792 (hSubsetIdentity_5.mem_toFinset.1 ha))

end GCondition

end Corollaries.LogCotangent
