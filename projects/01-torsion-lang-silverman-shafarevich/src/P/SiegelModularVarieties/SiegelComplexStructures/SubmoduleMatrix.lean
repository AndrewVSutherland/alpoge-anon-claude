import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section

namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma mvPolynomialIdentity_5 {σ : Type} {n : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) P = t ^ n * eval x P := by
  classical
  simp only [eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd]
  ring

private lemma evalEqZero_29 {σ : Type} (C : Set (σ → ℂ))
    (hC : ∀ x ∈ C, ∀ t : ℂ, t ≠ 0 → t • x ∈ C) {P : MvPolynomial σ ℂ}
    (hP : ∀ x ∈ C, eval x P = 0) (k : ℕ) : ∀ x ∈ C, eval x (homogeneousComponent k P) = 0 := by
  classical
  intro x hx
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hp : ∀ t : ℂ, p.eval t = eval (t • x) P := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum,
      mvPolynomialIdentity_5 (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have hzeroImpl : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, hP _ (hC x hx t ht)]
  by_cases hk : k ≤ P.totalDegree
  · have h := congrArg (fun q => q.coeff k) hzeroImpl
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at h
    simpa [Nat.lt_succ_of_le hk] using h
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private lemma mvPolynomialIdentity_310 {n k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    ∃ S : MvPolynomial (Fin n) ℂ, S ≠ 0 ∧
      ∀ y : Fin n → ℂ, eval y S = eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P := by
  have hMvPolynomialIdentity_3 : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ),
      eval y (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) Q) =
        eval (Fin.cons 1 y : Fin (n + 1) → ℂ) Q := by
    intro Q y
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have logHeightLeFinrank := hMvPolynomialIdentity_3 P
  refine ⟨_, fun hS => h0 ?_, logHeightLeFinrank⟩
  have hallImpl : ∀ y : Fin n → ℂ, eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P = 0 := fun y => by
    rw [← logHeightLeFinrank, hS, map_zero]
  have polynomialInProof_119 : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hzs : z = z 0 • (Fin.cons 1 (fun i => z i.succ / z 0) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [mul_div_cancel₀ _ hz]
      rw [map_mul, map_zero, hzs, mvPolynomialIdentity_5 hP, hallImpl, mul_zero, mul_zero]
  rcases mul_eq_zero.mp polynomialInProof_119 with h | h
  · exact absurd h (X_ne_zero _)
  · exact h

private lemma evalDistinct_8 {n : ℕ} {R : MvPolynomial (Fin n) ℂ} (h0 : R ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℂ, H ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ,
      (z 0 ≠ 0 → eval (fun i => z i.succ / z 0) R = 0) → eval z H = 0 := by
  classical
  set D := R.totalDegree
  let H₀ : MvPolynomial (Fin (n + 1)) ℂ := ∑ k ∈ Finset.range (D + 1),
    X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k R)
  have logHeightLeFinrank : ∀ z : Fin (n + 1) → ℂ, z 0 ≠ 0 →
      eval z H₀ = z 0 ^ D * eval (fun i => z i.succ / z 0) R := by
    intro z hz
    have hz' : z ∘ Fin.succ = z 0 • (fun i => z i.succ / z 0) := by
      funext i
      simp [mul_div_cancel₀ _ hz]
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [H₀, map_sum, map_mul, map_pow, eval_X, eval_rename, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz', mvPolynomialIdentity_5 (homogeneousComponent_isHomogeneous k R), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine ⟨X 0 * H₀, fun h => h0 ?_, fun z hz => ?_⟩
  · have hH : H₀ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (X_ne_zero _)
      · exact h1
    apply MvPolynomial.funext
    intro y
    have h1 := logHeightLeFinrank (Fin.cons 1 y) (by simp)
    rw [hH, map_zero] at h1
    simpa using h1.symm
  · by_cases h : z 0 = 0
    · simp [h]
    · rw [map_mul, logHeightLeFinrank z h, hz h]
      simp

variable {g M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}

private lemma arithmeticActionMembership_4 (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma xInclusion_3 (hL2 : TendstoFilterCondition) (Γ : Subgroup (submoduleAddSubmonoid g)) (X : Set (Pt g)) :
    X ⊆ fixedFieldMemIcc Γ X := by
  intro x hx
  refine ⟨1, Γ.one_mem, x, hx, ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have honeImpl : derivationInProof ((1 : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) = 1 := by
    simp [derivationInProof]
  rw [h1, honeImpl, (h3 x).1]

private lemma valueEqZero_1416 (hA2 : submoduleMatrix_4) (hL : MatrixZModCondition g M 𝒯) {X : Set (Pt g)} (hX : X ⊆ pNeEval g)
    {f : Pt g → ℂ} (hf : f ∈ univSubgroup M) (h : ∀ x ∈ X, f x = 0) :
    ∀ x ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) X, f x = 0 := by
  rintro x ⟨γ, hγ, τ', hτ', rfl⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := ((hA2 g M 𝒯 hL).1 γ).1 hγ τ' (hX hτ')
  have h' : eval (spanBound M τ') P = 0 := h τ' hτ'
  change eval (spanBound M (arithmeticActionImpl γ.1 τ')) P = 0
  rw [hs, mvPolynomialIdentity_5 hP, h', mul_zero]

private lemma mulEqZero_55 (hA2 : submoduleMatrix_4) (hA3 : BallEncardCondition) (frameInProof_4 : BallSigCondition) (tailInProof_5 : EtaleCoordinatesDifferentiableOn) (hL : MatrixZModCondition g M 𝒯)
    {𝔩 : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ) :
    ∀ f ∈ univSubgroup M, ∀ f' ∈ univSubgroup M, (∀ x ∈ submoduleSubmodule 𝔩 τ, f x * f' x = 0) →
      (∀ x ∈ submoduleSubmodule 𝔩 τ, f x = 0) ∨ ∀ x ∈ submoduleSubmodule 𝔩 τ, f' x = 0 := by
  intro f hf f' hf' hprodImpl
  obtain ⟨D, Φ, hΦ⟩ := hA3 g 𝔩 τ hN
  have hws : submoduleSubmodule 𝔩 τ ⊆ pNeEval g := fun x hx => hx.1
  have h8Impl := (tailInProof_5 g M 𝒯 hL (submoduleSubmodule 𝔩 τ) τ (minpolyIdentity 𝔩 τ) D Φ hws hΦ).1
  have hdiff : ∀ f ∈ univSubgroup M, DifferentiableOn ℂ (fun w => f (Φ w)) D := by
    rintro f ⟨k, P, hP, -, rfl⟩
    exact h8Impl _ ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 k P hP).differentiableAtGtTop
  have hmem : ∀ w ∈ D, Φ w ∈ submoduleSubmodule 𝔩 τ := fun w hw => hΦ.evalDistinct ▸ Set.mem_image_of_mem Φ hw
  have hallImpl : ∀ (h : Pt g → ℂ), (∀ w ∈ D, h (Φ w) = 0) → ∀ x ∈ submoduleSubmodule 𝔩 τ, h x = 0 := by
    intro h hD x hx
    rw [← hΦ.evalDistinct] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hD w hw
  rcases (frameInProof_4 (minpolyIdentity 𝔩 τ) D (fun w => f (Φ w)) hΦ.op hΦ.conv (hdiff f hf)).2 (fun w => f' (Φ w))
      (hdiff f' hf') (fun w hw => hprodImpl _ (hmem w hw)) with h | h
  · exact Or.inl (hallImpl f h)
  · exact Or.inr (hallImpl f' h)

private lemma closedInProof_28 (hL2 : TendstoFilterCondition) (hA2 : submoduleMatrix_4) (tailInProof_8 : BasisAevalIdentityCondition) (hL : MatrixZModCondition g M 𝒯) {𝔩 : Lie g}
    {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ) : ClosedImpl (univSubgroup M) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)) := by
  have hws : submoduleSubmodule 𝔩 τ ⊆ pNeEval g := fun x hx => hx.1
  have hL' := hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL'
  refine ⟨{f | f ∈ univSubgroup M ∧ ∀ x ∈ submoduleSubmodule 𝔩 τ, f x = 0}, fun f hf => hf.1, ?_⟩
  ext x
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨arithmeticActionMembership_4 hL2 γ (hws hτ'),
      fun f hf => valueEqZero_1416 hA2 hL hws hf.1 hf.2 _ ⟨γ, hγ, τ', hτ', rfl⟩⟩
  · rintro ⟨hx, hxf⟩
    have hC := tailInProof_8 g M 𝒯 hL 𝔩 τ hN Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    simp only at hC
    set A := coneImpl (Sum.elim (fun _ => 1) (fun e : Empty => e.elim))
      (Sum.elim (fun i τ => spanBound M τ i) (fun e : Empty => e.elim)) (submoduleSubmodule 𝔩 τ)
    have hAs : ∀ z ∈ A, ∀ t : ℂ, t ≠ 0 → t • z ∈ A := by
      rintro z ⟨s, hs, τ', hτ', hz⟩ t ht
      refine ⟨t * s, mul_ne_zero ht hs, τ', hτ', fun i => ?_⟩
      cases i with
      | inl i => simp only [Pi.smul_apply, hz, smul_eq_mul, Sum.elim_inl, pow_one]; ring
      | inr e => exact e.elim
    let y : toLexInProof g M ⊕ Empty → ℂ := Sum.elim (spanBound M x) (fun e => e.elim)
    have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
      rw [mem_zeroLocus_iff]
      intro R hR
      rw [mem_vanishingIdeal_iff] at hR
      have hcomp : ∀ k, eval y (homogeneousComponent k R) = 0 := by
        intro k
        set P : MvPolynomial (toLexInProof g M) ℂ :=
          rename (Sum.elim id (fun e : Empty => e.elim)) (homogeneousComponent k R) with hP
        have houseInProof_7 : P.IsHomogeneous k := (homogeneousComponent_isHomogeneous k R).rename_isHomogeneous
        have hTailInProof_2 : ∀ z : toLexInProof g M → ℂ,
            eval z P = eval (Sum.elim z (fun e : Empty => e.elim)) (homogeneousComponent k R) := by
          intro z
          rw [hP, eval_rename]
          have hz : z ∘ Sum.elim id (fun e : Empty => e.elim) = Sum.elim z (fun e : Empty => e.elim) := by
            funext i
            cases i with
            | inl i => rfl
            | inr e => exact e.elim
          rw [hz]
        have hf : (fun τ => eval (spanBound M τ) P) ∈ univSubgroup M := ⟨k, P, houseInProof_7, fun _ => Set.mem_univ _, rfl⟩
        have hvan : ∀ x' ∈ submoduleSubmodule 𝔩 τ, eval (spanBound M x') P = 0 := by
          intro x' hx'
          rw [hTailInProof_2]
          refine evalEqZero_29 A hAs (fun z hz => ?_) k _ ⟨1, one_ne_zero, x', hx', fun i => ?_⟩
          · exact hR z hz
          · cases i with
            | inl i => simp
            | inr e => exact e.elim
        have h := hxf _ ⟨hf, hvan⟩
        rw [hTailInProof_2] at h
        exact h
      show eval y R = 0
      rw [← sum_homogeneousComponent R, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    obtain ⟨T, hT, hTne⟩ := hB.aevalIdentity_3 x hx
    obtain ⟨s, hs, τ', hτ', hyx⟩ := hC y hy ⟨T, hT, by simpa [y] using hTne⟩
    have hparImpl : IdealIndRenameBindData (spanBound M τ') (spanBound M x) := ⟨s, hs, funext fun i => by simpa [y] using hyx (.inl i)⟩
    obtain ⟨γ, hγ, hIntermediateFieldEqBy_3⟩ := hB.sep τ' (hws hτ') x hx hparImpl
    exact ⟨γ, hγ, τ', hτ', hIntermediateFieldEqBy_3⟩

private lemma xInclusionClosed (hL2 : TendstoFilterCondition) (frameInProof_13 : LieSubmoduleSubmoduleCondition) (hA2 : submoduleMatrix_4) (hA3 : BallEncardCondition) (frameInProof_4 : BallSigCondition) (tailInProof_5 : EtaleCoordinatesDifferentiableOn)
    (tailInProof_8 : BasisAevalIdentityCondition) (hL : MatrixZModCondition g M 𝒯) {𝔩 : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ) :
    ClosedCondition (univSubgroup M) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)) := by
  have hws : submoduleSubmodule 𝔩 τ ⊆ pNeEval g := fun x hx => hx.1
  have hsub := xInclusion_3 hL2 (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)
  have hSiegelEqBy_2 : ∀ x ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ), x ∈ pNeEval g := by
    rintro x ⟨γ, -, τ', hτ', rfl⟩
    exact arithmeticActionMembership_4 hL2 γ (hws hτ')
  refine ⟨closedInProof_28 hL2 hA2 tailInProof_8 hL hN, ⟨τ, hsub (frameInProof_13 g 𝔩 τ hN).1⟩, ?_⟩
  rintro Y Z ⟨PointsUniformCondition, hTY, rfl⟩ ⟨EvalMeasurableSetCondition, updateInProof_20, rfl⟩ algebraMapInProof_154
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x₁, hx₁, hWithTopIdentity⟩, ⟨x₂, hx₂, hx₂'⟩⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at hWithTopIdentity hx₂'
  obtain ⟨f, hIdealIdentity_17, hf₁⟩ := hWithTopIdentity (hSiegelEqBy_2 x₁ hx₁)
  obtain ⟨f', hLinearIndependentEqBy_3, hf₂⟩ := hx₂' (hSiegelEqBy_2 x₂ hx₂)
  have hprodImpl : ∀ x ∈ submoduleSubmodule 𝔩 τ, f x * f' x = 0 := by
    intro x hx
    rcases algebraMapInProof_154 (hsub hx) with h | h
    · rw [h.2 f hIdealIdentity_17, zero_mul]
    · rw [h.2 f' hLinearIndependentEqBy_3, mul_zero]
  rcases mulEqZero_55 hA2 hA3 frameInProof_4 tailInProof_5 hL hN f (hTY hIdealIdentity_17) f' (updateInProof_20 hLinearIndependentEqBy_3) hprodImpl with h | h
  · exact hf₁ (valueEqZero_1416 hA2 hL hws (hTY hIdealIdentity_17) h x₁ hx₁)
  · exact hf₂ (valueEqZero_1416 hA2 hL hws (updateInProof_20 hLinearIndependentEqBy_3) h x₂ hx₂)

private lemma notHformIsHomogeneousX (hA2 : submoduleMatrix_4) (tailInProof_6 : LieVanishingIdealCondition) (hL : MatrixZModCondition g M 𝒯) {𝔩 : Lie g} {τ : Pt g}
    (hN : SubSubmoduleCondition 𝔩 τ) (c₀ : toLexInProof g M) (j : Fin (minpolyIdentity 𝔩 τ + 1) → toLexInProof g M) :
    ¬ F.MvPolynomialRenameCondition (F.existsDifferentiableOnMetric (spanBound M) c₀ (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ))) j := by
  intro hind
  have hA := hA2 g M 𝒯 hL
  have hform : ∀ i : toLexInProof g M, SpanBoundBddAevalIdentityData M 1 (fun x => spanBound M x i) := by
    intro i
    have h := hA.2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)
    simpa using h
  obtain ⟨-, hrel⟩ := tailInProof_6 g M 𝒯 hL 𝔩 τ hN (toLexInProof g M) (fun _ => 1) (fun i x => spanBound M x i) hform
  let q : Fin (minpolyIdentity 𝔩 τ + 1 + 1) → MvPolynomial (toLexInProof g M) ℂ := Fin.cons (X c₀) (fun i => X (j i))
  obtain ⟨R, hR0Impl, hR⟩ := hrel q
  let C' : Set (Fin (minpolyIdentity 𝔩 τ + 1 + 1) → ℂ) :=
    (fun x i => eval x (q i)) '' coneImpl (fun _ : toLexInProof g M => 1) (fun i x => spanBound M x i) (submoduleSubmodule 𝔩 τ)
  have hq : ∀ (t : ℂ) (x : toLexInProof g M → ℂ) i, eval (t • x) (q i) = t * eval x (q i) := by
    intro t x i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
  have hsmulImpl : ∀ y ∈ C', ∀ t : ℂ, t ≠ 0 → t • y ∈ C' := by
    rintro _ ⟨x, ⟨s, hs, x', hx', hx⟩, rfl⟩ t ht
    refine ⟨t • x, ⟨t * s, mul_ne_zero ht hs, x', hx', fun i => ?_⟩, ?_⟩
    · simp [hx i, mul_assoc]
    · funext i
      simp [hq]
  have injectiveAlgebraMap_27 : ∀ y ∈ C', eval y R = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (mem_vanishingIdeal_iff.1 hR) x hx
    rw [comp_aeval_apply] at h
    simpa using h
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k R ≠ 0 := by
    by_contra h
    push Not at h
    apply hR0Impl
    rw [← sum_homogeneousComponent R]
    simp [h]
  obtain ⟨S, hS0, hS⟩ := mvPolynomialIdentity_310 (homogeneousComponent_isHomogeneous k R) hk
  apply hS0
  apply hind S
  rw [F.existsDifferentiableOnMetric, mem_vanishingIdeal_iff]
  rintro _ ⟨x, ⟨hxO, hx0⟩, rfl⟩
  rw [aeval_eq_eval, eval_rename, hS]
  apply evalEqZero_29 C' hsmulImpl injectiveAlgebraMap_27 k
  refine ⟨(spanBound M x c₀)⁻¹ • spanBound M x, ?_, ?_⟩
  · obtain ⟨γ, hγ, x', hx', rfl⟩ := hxO
    obtain ⟨s, hs, hs'⟩ := (hA.1 γ).1 hγ x' hx'.1
    refine ⟨(spanBound M (arithmeticActionImpl γ.1 x') c₀)⁻¹ * s, mul_ne_zero (inv_ne_zero hx0) hs, x', hx', fun i => ?_⟩
    simp [hs', mul_assoc]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [q, hx0]
    · simp [q, F.totalDegreeEqAeval, div_eq_inv_mul]

private lemma existsXInclusionMetric (hL2 : TendstoFilterCondition) (hA2 : submoduleMatrix_4) (hA3 : BallEncardCondition) (tailInProof_5 : EtaleCoordinatesDifferentiableOn) (tailInProof_7 : DifferentiableOnMetricCondition)
    (hL : MatrixZModCondition g M 𝒯) {𝔩 : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ) :
    ∃ (c₀ : toLexInProof g M) (j : Fin (minpolyIdentity 𝔩 τ) → toLexInProof g M),
      (∃ x ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ), spanBound M x c₀ ≠ 0) ∧
        F.MvPolynomialRenameCondition (F.existsDifferentiableOnMetric (spanBound M) c₀ (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ))) j := by
  obtain ⟨D, Φ, hch⟩ := hA3 g 𝔩 τ hN
  obtain ⟨t2SpaceInProof_4, zeroLocusInProof⟩ := tailInProof_5 g M 𝒯 hL (submoduleSubmodule 𝔩 τ) τ (minpolyIdentity 𝔩 τ) D Φ (fun x hx => hx.1) hch
  have hsub : submoduleSubmodule 𝔩 τ ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ) := xInclusion_3 hL2 (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)
  obtain ⟨r, hr, hRangeIdentity_4⟩ := Metric.isOpen_iff.1 hch.op 0 hch.zero
  have htail : ∀ w ∈ Metric.ball (0 : Fin (minpolyIdentity 𝔩 τ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hRangeIdentity_4
    rw [mem_ball_zero_iff] at hw ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      fun i => norm_le_pi_norm w i.succ) hw
  have hmem : ∀ w ∈ Metric.ball (0 : Fin (minpolyIdentity 𝔩 τ + 1) → ℂ) r, Φ (Fin.tail w) ∈ submoduleSubmodule 𝔩 τ := fun w hw =>
    hch.evalDistinct ▸ Set.mem_image_of_mem Φ (htail w hw)
  have hDifferentiableOnEqBy : ∀ i : toLexInProof g M, DifferentiableOn ℂ (fun v => spanBound M (Φ v) i) D := by
    intro i
    have h := ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)).differentiableAtGtTop
    have h' : DifferentiableOnMatrixCondition (fun τ' : Pt g => spanBound M τ' i) := by simpa only [eval_X] using h
    exact t2SpaceInProof_4 _ h'
  have hTailIdentity_3 : Differentiable ℂ (fun w : Fin (minpolyIdentity 𝔩 τ + 1) → ℂ => Fin.tail w) :=
    differentiable_pi.2 fun i => differentiable_apply i.succ
  have hdiff : DifferentiableOn ℂ
      (fun w : Fin (minpolyIdentity 𝔩 τ + 1) → ℂ => (1 + w 0) • spanBound M (Φ (Fin.tail w))) (Metric.ball 0 r) := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine DifferentiableOn.mul ((differentiable_apply 0).const_add 1).differentiableOn ?_
    exact (hDifferentiableOnEqBy i).comp hTailIdentity_3.differentiableOn htail
  obtain ⟨j, hj⟩ := tailInProof_7 (minpolyIdentity 𝔩 τ + 1) (toLexInProof g M) _ r hr hdiff (zeroLocusInProof 1 one_ne_zero)
  refine ⟨j 0, fun i => j i.succ, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine X_ne_zero (R := ℂ) (0 : Fin (minpolyIdentity 𝔩 τ + 1)) (hj _ fun w hw => ?_)
    simp only [eval_X, Pi.smul_apply, smul_eq_mul]
    rw [h _ (hsub (hmem w hw)), mul_zero]
  · intro R hR
    by_contra h0
    obtain ⟨H, hH0, hH⟩ := evalDistinct_8 h0
    refine hH0 (hj H fun w hw => hH _ fun hz => ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    have hw0 : 1 + w 0 ≠ 0 := left_ne_zero_of_mul hz
    have hx0 : spanBound M (Φ (Fin.tail w)) (j 0) ≠ 0 := right_ne_zero_of_mul hz
    have hvImpl := (MvPolynomial.mem_vanishingIdeal_iff.1 hR) _
      ⟨Φ (Fin.tail w), ⟨hsub (hmem w hw), hx0⟩, rfl⟩
    have hv' : eval (F.totalDegreeEqAeval (spanBound M) (j 0) (Φ (Fin.tail w)) ∘ fun i => j i.succ) R = 0 := by
      rw [← eval_rename]
      exact hvImpl
    refine Eq.trans (congrArg (fun y => eval y R) (funext fun i => ?_)) hv'
    simp only [Function.comp_apply, F.totalDegreeEqAeval]
    exact mul_div_mul_left _ _ hw0

private lemma dimIdentity_30 (hL2 : TendstoFilterCondition) (frameInProof_13 : LieSubmoduleSubmoduleCondition) (hA2 : submoduleMatrix_4) (hA3 : BallEncardCondition) (frameInProof_4 : BallSigCondition) (tailInProof_6 : LieVanishingIdealCondition)
    (tailInProof_5 : EtaleCoordinatesDifferentiableOn) (tailInProof_7 : DifferentiableOnMetricCondition) (tailInProof_8 : BasisAevalIdentityCondition) (conjInProof_5 : CharZeroCardCondition) (hK1 : F.submoduleMatrix_9) (hK2 : F.ModelClosedConditionCondition_2) (hMulDistinct_2 : F.ModelClosedConditionCondition)
    (hL : MatrixZModCondition g M 𝒯) {𝔩 : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ) :
    dim (univSubgroup M) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)) = minpolyIdentity 𝔩 τ := by
  have hsub := xInclusionClosed hL2 frameInProof_13 hA2 hA3 frameInProof_4 tailInProof_5 tailInProof_8 hL hN
  have hsubImpl : F.Subvariety (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) (fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ)) := hsub
  have hmodImpl := conjInProof_5 g M 𝒯 hL
  obtain ⟨c₀, j, hx, hind⟩ := existsXInclusionMetric hL2 hA2 hA3 tailInProof_5 tailInProof_7 hL hN
  have hdim := (hMulDistinct_2 (Pt g) (toLexInProof g M) (pNeEval g) (spanBound M) 𝒯 hmodImpl).2 _ c₀ hsubImpl hx
  have hprime := (((hK2 (Pt g) (toLexInProof g M) (pNeEval g) (spanBound M) 𝒯 hmodImpl).2 c₀).1 _ hsubImpl hx).1
  have hrank := (hK1 (toLexInProof g M) _ hprime).1
  change F.dim (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) _ = _
  rw [hdim]
  refine le_antisymm ?_ ((hrank _).2 ⟨j, hind⟩)
  by_contra hlt
  obtain ⟨j', hj'⟩ := (hrank (minpolyIdentity 𝔩 τ + 1)).1 (Nat.succ_le_of_lt (not_le.1 hlt))
  exact notHformIsHomogeneousX hA2 tailInProof_6 hL hN c₀ j' hj'

end SiegelModularVarieties

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.submoduleMatrix_82 : SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.BallEncardCondition → SiegelModularVarieties.BallSigCondition → SiegelModularVarieties.LieVanishingIdealCondition → SiegelModularVarieties.EtaleCoordinatesDifferentiableOn → SiegelModularVarieties.DifferentiableOnMetricCondition → SiegelModularVarieties.BasisAevalIdentityCondition → SiegelModularVarieties.CharZeroCardCondition → SiegelModularVarieties.F.submoduleMatrix_9 → SiegelModularVarieties.F.ModelClosedConditionCondition_2 → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_6 := by
  intro hL2 frameInProof_13 hA2 hA3 frameInProof_4 tailInProof_6 tailInProof_5 tailInProof_7 tailInProof_8 conjInProof_5 hK1 hK2 hMulDistinct_2 g M 𝒯 hL
  exact ⟨fun 𝔩 τ hN => ⟨SiegelModularVarieties.xInclusionClosed hL2 frameInProof_13 hA2 hA3 frameInProof_4 tailInProof_5 tailInProof_8 hL hN,
      SiegelModularVarieties.dimIdentity_30 hL2 frameInProof_13 hA2 hA3 frameInProof_4 tailInProof_6 tailInProof_5 tailInProof_7 tailInProof_8 conjInProof_5 hK1 hK2 hMulDistinct_2 hL hN⟩,
    fun 𝔩 τ hN => SiegelModularVarieties.mulEqZero_55 hA2 hA3 frameInProof_4 tailInProof_5 hL hN⟩
