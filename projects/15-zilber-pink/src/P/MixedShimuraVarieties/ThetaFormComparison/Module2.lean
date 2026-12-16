import P.MixedShimuraVarieties.ThetaFormComparison.Module
import P.MixedShimuraVarieties.ThetaFormComparison.ScalarColumnImage2
import P.MixedShimuraVarieties.ThetaFormComparison.MvPolynomialPowBound

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q
open Matrix PureShimura MixedShimura MixedShimura.ProjectiveVarietiesImpl AddSubgroup
def SubringFactorialCondition_2 (F : ℕ → ℕ) : Prop := MvPolynomialSubringCondition_3 fun _ D μ₀ g r B 𝔲 e => ∀ R N, AevalIffMatrixCondition e R → 0 < N → N ≤ R → ∃ e' : RankMatrixCondition D μ₀ r B 𝔲, AevalIffMatrixCondition e' (F R) ∧
  ∀ M Λ, MixedSiegelBounds.subringInProof 9 g M → (F R).factorial ∣ M → e'.SubgroupSubMembershipCondition M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
namespace InvInvZpowNegOneTheory
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup submoduleAddSubmonoid derivationInProof)
open OptimalSubvarieties (e3Impl low baseVarInProof)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
variable {g r : ℕ}

section
variable {β : submoduleAddSubmonoid (g + r)} (p : baseVarInProof β)
include p
theorem inrIdentity_70 (j : Fin r) (a) : β.1 a (e3Impl g r (.inr (.inl j))) = (1 : matrixSymplecticGroup (g + r) ℤ) a (e3Impl g r (.inr (.inl j))) := by
  have q := p j
  rw [low, mulVec_single_one] at q
  exact (congrFun q a).trans ((Pi.single_apply _ _ _).trans Matrix.one_apply.symm)
theorem inrIdentity_63 (j : Fin r) (b) : β.1 (e3Impl g r (.inr (.inr j))) b = (1 : matrixSymplecticGroup (g + r) ℤ) (e3Impl g r (.inr (.inr j))) b := by
  have q := congrArg (low ℤ g j ᵥ* ·) (SymplecticGroup.mem_iff'.1 β.2)
  have u : low ℤ g j ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g j)) 1 := by
    rw [low, single_one_vecMul]
    ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [← vecMul_vecMul, vecMul_transpose] at q
  rw [p j, u, neg_vecMul, neg_inj, single_one_vecMul] at q
  exact (congrFun q b).trans ((Pi.single_apply _ _ _).trans ((if_congr eq_comm rfl rfl).trans Matrix.one_apply.symm))
theorem continuousAtGt {c : ℕ} (h : (c : ℚ) ≠ 0) {ε : ℤ} (o : Fin r → ε = 1) (u : ∀ i j, (c : ℤ) ∣ (OptimalSubvarieties.coeffMembership β.1 - ε • (1 : matrixSymplecticGroup g ℤ)) i j) :
    subalgebraInProof c (cjImpl (c : ℚ) (derivationInProof β.1) - (ε : ℚ) • (1 : matrixSymplecticGroup (g + r) ℚ)) := fun a b => by
  rw [Matrix.sub_apply, powIdentity_202 h, Matrix.smul_apply, smul_eq_mul, derivationInProof, map_apply]
  have : (ε = 1 ∧ β.1 a b = (1 : matrixSymplecticGroup (g + r) ℤ) a b) ∨ (∃ k : ℕ, ω g r a - ω g r b = (k + 1 : ℕ)) ∨
      ∃ i j, a = e3Impl g r (.inl i) ∧ b = e3Impl g r (.inl j) := by
    obtain ⟨a | a | a, rfl⟩ := (e3Impl g r).surjective a <;> obtain ⟨b | b | b, rfl⟩ := (e3Impl g r).surjective b
    exacts [.inr (.inr ⟨a, b, rfl, rfl⟩), .inl ⟨o b, inrIdentity_70 p b _⟩, .inr (.inl ⟨0, by rw [inlEqZero, inrIdentity_14]; rfl⟩),
      .inr (.inl ⟨0, by rw [inrEqOne, inlEqZero]; rfl⟩), .inl ⟨o b, inrIdentity_70 p b _⟩, .inr (.inl ⟨1, by rw [inrEqOne, inrIdentity_14]; rfl⟩),
      .inl ⟨o a, inrIdentity_63 p a _⟩, .inl ⟨o a, inrIdentity_63 p a _⟩, .inl ⟨o a, inrIdentity_63 p a _⟩]
  obtain ⟨e, q⟩ | ⟨k, q⟩ | ⟨i, j, rfl, rfl⟩ := this
  · rw [e, q]
    by_cases i : a = b
    · subst i
      rw [sub_self, zpow_zero, one_apply_eq, one_apply_eq, Int.cast_one, sub_self]
      exact zero_mem _
    · rw [one_apply_ne i, one_apply_ne i, Int.cast_zero, mul_zero, mul_zero, sub_self]
      exact zero_mem _
  · rw [q, zpow_natCast, one_apply_ne fun i => by rw [i, sub_self] at q; omega]
    exact ⟨c ^ k * β.1 a b, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨k, q⟩ := u i j
    have f : ∀ i, Sum.map (Fin.castAdd r) (Fin.castAdd r) i = e3Impl g r (.inl i) := by rintro (i | i) <;> rfl
    rw [Matrix.sub_apply, OptimalSubvarieties.coeffMembership, submatrix_apply, f, f, Matrix.smul_apply, smul_eq_mul] at q
    refine ⟨k, ?_⟩
    rw [inlEqZero, inlEqZero, sub_eq_iff_eq_add.1 q]
    by_cases e : i = j <;> simp [Matrix.one_apply, e, mul_comm]
end
theorem den {b : ℕ} {q : ℚ} (h : PureShimuraBounds.matrixInProof_38 b q) : q ∈ zmultiples (b.factorial : ℚ)⁻¹ := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos h.2
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ b.factorial_ne_zero))
  refine ⟨q.num * k, ?_⟩
  simp only [zsmul_eq_mul, e]
  push_cast
  rw [← Rat.mul_den_eq_num]
  field_simp
theorem aevalIdentity_26 {b : ℕ} {q : ℚ} (h : PureShimuraBounds.matrixInProof_38 b q) (a) : PureShimuraBounds.matrixInProof_38 b (q ^ ω g r a) := by
  obtain ⟨a | a | a, rfl⟩ := (e3Impl g r).surjective a
  · rw [inlEqZero, zpow_zero]
    exact PureShimuraBounds.B.logHeightBound_2 (B := 1) ⟨by simp, by simp⟩ (q.den_pos.trans_le h.2)
  · rwa [inrEqOne, zpow_one]
  · rw [inrIdentity_14, _root_.zpow_neg_one]
    exact PureShimuraBounds.B.TopHidingTheory.unfoldLogHeightEq h

variable {n : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
def Φ : Matrix (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) (Fin n) ℚ := fromRows (of fun p k => e.ρ (Pi.single k 1) p.1 p.2) e.α
theorem primrecGtUnpair_2 (X : FlipCondition n ℚ) (k a b) : (Φ e * X) (.inl (a, b)) k = e.ρ (X *ᵥ Pi.single k 1) a b := by
  rw [mulVec_single_one, pi_eq_sum_univ' (X.col k), map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm _ _
theorem linearIndependentAdjoin {C : Matrix (Fin n) (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) ℚ} (h : Φ e * C * Φ e = Φ e) : C * Φ e = 1 := by
  rw [Matrix.mul_assoc] at h
  replace h := h.trans (Matrix.mul_one _).symm
  ext i k
  have := ProjectiveVarietiesImpl.inj e (x := (C * Φ e) *ᵥ Pi.single k 1) (y := (1 : FlipCondition n ℚ) *ᵥ Pi.single k 1) (Matrix.ext fun a b => by rw [← primrecGtUnpair_2, ← primrecGtUnpair_2, h]) (by
    rw [mulVec_mulVec, mulVec_mulVec, show e.α * (C * Φ e) = e.α * (1 : FlipCondition n ℚ) from Matrix.ext fun a => congrFun (congrFun h (.inr a))])
  rw [mulVec_single_one, mulVec_single_one] at this
  exact congrFun this i
theorem sMemEval {c d : ℚ} {G : FlipCondition n ℚ} {β : matrixSymplecticGroup (g + r) ℚ} {δ : FlipCondition B.D.n ℚ} {ε : ℤ} (s : subalgebraInProof d (Φ e)) (i : subalgebraInProof 1 G) (u : (ε : ℚ) * ε = 1)
    (y : subalgebraInProof c (β - (ε : ℚ) • (1 : matrixSymplecticGroup (g + r) ℚ)))
    (z : subalgebraInProof c (δ - 1)) (h : ProjectiveVarietiesImpl.ValuationSubmonoidCondition e β δ G) : subalgebraInProof (c * d) (Φ e * (G - 1)) := by
  rintro (⟨a, b⟩ | a) k
  · have v : ∀ X : FlipCondition n ℚ, subalgebraInProof 1 X → subalgebraInProof d (e.ρ (X *ᵥ Pi.single k 1)) := fun X x a b => by rw [← primrecGtUnpair_2]; exact s.matrixInProof_6 x _ _
    have := zsmul_mem ((y.mul (v 1 submoduleEqElim)).intermediateFieldGt (((v G i).mul y).mono 1 (by rw [Int.cast_one,       one_mul, mul_comm])) a b) ε
    rw [one_mulVec, sub_mul, mul_sub, h.2, sub_sub_sub_cancel_left, mul_smul_comm, smul_mul_assoc,       mul_one, one_mul, ← smul_sub,
      Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, u, one_mul] at this
    rwa [primrecGtUnpair_2, sub_mulVec, one_mulVec, map_sub]
  · have := z.mul (show subalgebraInProof d e.α from fun a => s (.inr a)) a k
    rwa [show (δ - 1) * e.α = e.α * (G - 1) by rw [Matrix.sub_mul, Matrix.mul_sub, h.1, Matrix.one_mul, Matrix.mul_one]] at this

theorem valuationBound_44 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (go : OptimalSubvarieties.InfinitePlaceValuationCondition 9) (F : ℕ → ℕ) (f : PureShimuraBounds.submoduleCompletion F) : SubringFactorialCondition_2 F := by
  intro n D μ₀ _ g r B 𝔲 e R N s inlInr_2 subringInProof_45
  obtain ⟨⟨nR, -⟩, matrixGeneralLinearGroup_2, ⟨⟨b, ⟨valuationSubringInProof_125, -⟩, -⟩, -⟩, sα, subalgebraInProof_270, -⟩ := id s
  have l : E 4 (E 1 R) ≤ F R := (SiegelOptimalBounds.addIdentity_3 4 1 R).trans_le (ackBoundPowBound (m := 0) f b le_rfl)
  replace b : ContainsSpecialLinearImpl R := b
  have factorialBoundIdentity := Fact.mk (b.E 1)
  have : ProjectiveVarietiesImpl.N.subalgebraInProof_5 (E 1 R) (Fin n) := ⟨(Fintype.card_fin n).trans_le (nR.trans (SiegelOptimalBounds.rBound 1 R))⟩
  have : ProjectiveVarietiesImpl.N.subalgebraInProof_5 (E 1 R) (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) := ⟨by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact SiegelOptimalBounds.integralBoundEqMin b (.add (.mul (.add (.subInProof_2 matrixGeneralLinearGroup_2) (.subInProof_2 matrixGeneralLinearGroup_2)) (.add (.subInProof_2 matrixGeneralLinearGroup_2) (.subInProof_2 matrixGeneralLinearGroup_2))) (.subInProof_2 valuationSubringInProof_125))⟩
  have hMvPolynomialAeval : ∀ ν, ProjectiveVarietiesImpl.N.TotalDegreeCondition ν (E 1 R) (Φ e) := fun ν => .mvPolynomialIffEval (fun p k => VecInjInvEqSymplecticInvTheory.castHomToIntAlgHom denIsIntegral (subalgebraInProof_270 k) ν p.1 p.2) (VecInjInvEqSymplecticInvTheory.castHomToIntAlgHom denIsIntegral sα ν)
  obtain ⟨C, hC, intermediateFieldSubmatrix⟩ := (hMvPolynomialAeval 0).cardEqA
  have hd : (E 1 (E 1 R)).factorial ≤ E 2 (E 1 R) := SiegelOptimalBounds.polynomialIdentity_2 factorialBoundIdentity.1 (Le.primrecGtFactorial (.subInProof_2 le_rfl))
  have d0 := (E 1 (E 1 R)).factorial_pos
  have hSubalgebraEqDen : subalgebraInProof ((E 1 (E 1 R)).factorial : ℚ)⁻¹ (Φ e) := fun p k => den (hMvPolynomialAeval 1 p k)
  have iC : subalgebraInProof ((E 1 (E 1 R)).factorial : ℚ)⁻¹ C := fun p k => den (intermediateFieldSubmatrix p k)
  generalize (E 1 (E 1 R)).factorial = d at hd d0 hSubalgebraEqDen iC
  have hc : N * d * d ≤ E 3 (E 1 R) := SiegelOptimalBounds.polynomialIdentity_2 factorialBoundIdentity.1 (.mul (.mul (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 2 (subringInProof_45.trans (SiegelOptimalBounds.rBound 1 R)))) (.subInProof_2 hd)) (.subInProof_2 hd))
  have c0 : 0 < N * d * d := by positivity
  have ce : (d : ℚ)⁻¹ * ((N * d * d : ℕ) * (d : ℚ)⁻¹) = N := by
    have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
    push_cast
    field_simp
  generalize N * d * d = c at hc c0 ce
  have h : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
  have h' := inv_ne_zero h
  have t : PureShimuraBounds.matrixInProof_38 c (c : ℚ)⁻¹ := PureShimuraBounds.B.TopHidingTheory.unfoldLogHeightEq ⟨by simp, (Rat.den_natCast c).trans_le c0⟩
  obtain ⟨s1, s2, s3Impl, s4Impl, -, synthInstanceCheckSynthOrder⟩ := MixedShimuraBounds.E.matrixSubmodule_14 s (rStrictBound f R).le
  refine ⟨linearIndependentGtSubmodule e h' (by rw [inv_inv]; exact Rat.den_natCast c), ⟨s1, s2, s3Impl, s4Impl, fun k p q => ?_, synthInstanceCheckSynthOrder⟩, fun M Λ lv natDegreeBound G γ m i j => ?_⟩
  · have := PureShimuraBounds.B.logHeightBound_2 (PureShimuraBounds.B.matrixInProof_264 (PureShimuraBounds.B.matrixInProof_264 (aevalIdentity_26 t p) (VecInjInvEqSymplecticInvTheory.castHomToIntAlgHom denIsIntegral (subalgebraInProof_270 k) 3 p q)) (aevalIdentity_26 (PureShimuraBounds.B.TopHidingTheory.unfoldLogHeightEq t) q))
      ((SiegelOptimalBounds.polynomialIdentity_2 factorialBoundIdentity.1 (.mul (.mul (.subInProof_2 hc) (.subInProof_2 le_rfl)) (.subInProof_2 hc))).trans l)
    change PureShimuraBounds.IsAlgebraicSubringCondition _ (cjImpl (c : ℚ)⁻¹ (e.ρ (Pi.single k 1)) p q)
    rw [ofRealIdentity_8, prodMemF, prodMemF, mul_diagonal, diagonal_mul]
    exact MixedShimuraBounds.E.pNeNatDegree_3 this.1 this.2
  · obtain ⟨β, depInProof_7, δ, mδ, r1, r2⟩ := G.2.1 γ m
    obtain ⟨κ, 𝒯, RelativeInequalityAtElimCondition⟩ := go g M lv
    have submoduleInProof_8 := a.b.extInProof_2 g r M κ 𝒯 RelativeInequalityAtElimCondition
    have countableMvPolynomial : (c : ℤ) ∣ M := Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial c0 ((hc.trans (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by omega) _)).trans l)).trans natDegreeBound)
    have c2 : (c : ℤ) ∣ (2 * M : ℕ) := countableMvPolynomial.trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 2))
    obtain ⟨ε, u, o, w⟩ : ∃ ε : ℤ, (ε : ℚ) * ε = 1 ∧ (Fin r → ε = 1) ∧ ∀ i j, (c : ℤ) ∣ (OptimalSubvarieties.coeffMembership β.1 - ε • (1 : matrixSymplecticGroup g ℤ)) i j := by
      obtain w | ⟨tendstoGtAtTop, w⟩ := (submoduleInProof_8.idealIdentity_2 β depInProof_7).1
      · exact ⟨1, by simp, fun _ => rfl, fun i j => by rw [one_smul]; exact c2.trans (w i j)⟩
      · exact ⟨-1, by simp, fun j => absurd j.2 (by omega), fun i j => by rw [neg_one_smul]; exact c2.trans (w i j)⟩
    obtain ⟨k, q⟩ := iC.mul (sMemEval e hSubalgebraEqDen (subalgebraCast γ.1) u (continuousAtGt ((submoduleInProof_8.mem β).1 depInProof_7).1 h o w)
      (subalgebraCast_2 fun i j => countableMvPolynomial.trans ((((x.lv B.D M).1 δ).1 mδ).2 i j)) ⟨r1, fun y => by
        have : cjImpl (c : ℚ)⁻¹⁻¹ (cjImpl (c : ℚ)⁻¹ (e.ρ (γ.1.map Int.cast *ᵥ y)) * derivationInProof β.1) =
            cjImpl (c : ℚ)⁻¹⁻¹ (derivationInProof β.1 * cjImpl (c : ℚ)⁻¹ (e.ρ y)) := congrArg _ (r2 y)
        rwa [mulIdentity_51 (inv_ne_zero h'), mulIdentity_51 (inv_ne_zero h'), zIdentity_13 h', zIdentity_13 h', inv_inv] at this⟩) i j
    rw [← Matrix.mul_assoc, linearIndependentAdjoin e hC, Matrix.one_mul, ce] at q
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    simp only [zsmul_eq_mul, Matrix.sub_apply, map_apply, Matrix.one_apply] at q ⊢
    push_cast
    rw [← q, mul_comm]
end InvInvZpowNegOneTheory
end MixedShimuraBounds.Q
