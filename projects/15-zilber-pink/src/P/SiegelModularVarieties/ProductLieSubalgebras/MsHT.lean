import P.SiegelModularVarieties.ProductLieSubalgebras.EvalIffAeval
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def AlgebraicNumbersCondition (g r : ℕ) : idealMvPowerSeries_2 (g + r) ⊕ idealMvPowerSeries_2 (g + r) ≃ idealMvPowerSeries_2 ((g + g) + (r + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((elimBoxEq g r g r).sumCongr (elimBoxEq g r g r))
def condInr (s : Bool) (a : idealMvPowerSeries_2 (g + r)) : idealMvPowerSeries_2 ((g + g) + (r + r)) := AlgebraicNumbersCondition g r (cond s (.inr a) (.inl a))
section
variable {R : Type}
def constantCoeffEqAdd (s t : Bool) (Y : matrixSymplecticGroup ((g + g) + (r + r)) R) : matrixSymplecticGroup (g + r) R := Y.submatrix (condInr s) (condInr t)
def b4Impl (Y : Bool → Bool → matrixSymplecticGroup (g + r) R) : matrixSymplecticGroup ((g + g) + (r + r)) R :=
  reindex (AlgebraicNumbersCondition g r) (AlgebraicNumbersCondition g r) (fromBlocks (Y false false) (Y false true) (Y true false) (Y true true))
theorem condInrSurjectiveEq (s t : Bool) (Y : Bool → Bool → matrixSymplecticGroup (g + r) R) : constantCoeffEqAdd s t (b4Impl Y) = Y s t := by
  ext a b; cases s <;> cases t <;> simp [constantCoeffEqAdd, b4Impl, condInr]
theorem yEqZ {Y Z : matrixSymplecticGroup ((g + g) + (r + r)) R} (h : ∀ s t, constantCoeffEqAdd s t Y = constantCoeffEqAdd s t Z) : Y = Z := by
  ext a b
  obtain ⟨a, rfl⟩ := (AlgebraicNumbersCondition g r).surjective a
  obtain ⟨b, rfl⟩ := (AlgebraicNumbersCondition g r).surjective b
  rcases a with a | a <;> rcases b with b | b
  exacts [congrFun (congrFun (h false false) a) b, congrFun (congrFun (h false true) a) b,
    congrFun (congrFun (h true false) a) b, congrFun (congrFun (h true true) a) b]
variable [CommRing R]
def mvPolynomialIdentity_20 (A : Bool → matrixSymplecticGroup (g + r) R) : matrixSymplecticGroup ((g + g) + (r + r)) R := rootMultiplicityEqD (A false) (A true)
theorem mulIdentitySubmatrixApplyEq (s t : Bool) (A : Bool → matrixSymplecticGroup (g + r) R) : constantCoeffEqAdd s t (mvPolynomialIdentity_20 A) = if s = t then A s else 0 :=
  condInrSurjectiveEq s t fun s t => if s = t then A s else 0
theorem mulIdentity_71 (s t : Bool) (Y Z : matrixSymplecticGroup ((g + g) + (r + r)) R) :
    constantCoeffEqAdd s t (Y * Z) = constantCoeffEqAdd s false Y * constantCoeffEqAdd false t Z + constantCoeffEqAdd s true Y * constantCoeffEqAdd true t Z := by
  ext a b
  simp only [constantCoeffEqAdd, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← (AlgebraicNumbersCondition g r).sum_comp, Fintype.sum_sum_type]; rfl
theorem mulIdentity_202 (s t : Bool) (A : Bool → matrixSymplecticGroup (g + r) R) (Y) : constantCoeffEqAdd s t (mvPolynomialIdentity_20 A * Y) = A s * constantCoeffEqAdd s t Y := by
  rw [mulIdentity_71, mulIdentitySubmatrixApplyEq, mulIdentitySubmatrixApplyEq]; cases s <;> simp
theorem mulIdentity_330 (s t : Bool) (A : Bool → matrixSymplecticGroup (g + r) R) (Y) : constantCoeffEqAdd s t (Y * mvPolynomialIdentity_20 A) = constantCoeffEqAdd s t Y * A t := by
  rw [mulIdentity_71, mulIdentitySubmatrixApplyEq, mulIdentitySubmatrixApplyEq]; cases t <;> simp
def msInProof_2 (s t : Bool) : matrixSymplecticGroup ((g + g) + (r + r)) R →ₗ[R] matrixSymplecticGroup (g + r) R := ⟨⟨constantCoeffEqAdd s t, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem subIdentity_42 (s t : Bool) (Y Z : matrixSymplecticGroup ((g + g) + (r + r)) R) : constantCoeffEqAdd s t (Y - Z) = constantCoeffEqAdd s t Y - constantCoeffEqAdd s t Z := rfl
theorem addIdentity_256 (s t : Bool) (Y Z : matrixSymplecticGroup ((g + g) + (r + r)) R) : constantCoeffEqAdd s t (Y + Z) = constantCoeffEqAdd s t Y + constantCoeffEqAdd s t Z := rfl
theorem matrixMapZeroEq (s t : Bool) (c : R) (Y : matrixSymplecticGroup ((g + g) + (r + r)) R) : constantCoeffEqAdd s t (c • Y) = c • constantCoeffEqAdd s t Y := rfl
theorem mulIdentityEq {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A : Bool → matrixSymplecticGroup (g + r) R) :
    (mvPolynomialIdentity_20 A).map f = mvPolynomialIdentity_20 fun j => (A j).map f := yEqZ fun s t => by
  change (constantCoeffEqAdd s t (mvPolynomialIdentity_20 A)).map f = _
  rw [mulIdentitySubmatrixApplyEq, mulIdentitySubmatrixApplyEq]; split_ifs
  · rfl
  · exact Matrix.map_zero f h
theorem addIdentity_790 : J (Fin ((g + g) + (r + r))) R = mvPolynomialIdentity_20 fun _ => J (Fin (g + r)) R := yEqZ fun s t => by
  rw [mulIdentitySubmatrixApplyEq]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [constantCoeffEqAdd, condInr, AlgebraicNumbersCondition, J, one_apply]
theorem addIdentity_1190 : atTopElim (g + g) (r + r) R = mvPolynomialIdentity_20 fun _ => atTopElim g r R := yEqZ fun s t => by
  have h1 : ∀ a, ddImpl (g + g) (r + r) R (elimBoxEq g r g r (.inl a)) = ddImpl g r R a := fun a => by
    induction a using Fin.addCases <;> simp [elimBoxEq, ddImpl]
  have h2 : ∀ a, ddImpl (g + g) (r + r) R (elimBoxEq g r g r (.inr a)) = ddImpl g r R a := fun a => by
    induction a using Fin.addCases <;> simp [elimBoxEq, ddImpl]
  rw [mulIdentitySubmatrixApplyEq]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [constantCoeffEqAdd, condInr, AlgebraicNumbersCondition, atTopElim, diagonal_apply, h1, h2]
theorem coneConditionIffAdd {c : R} {Y : matrixSymplecticGroup ((g + g) + (r + r)) R} : ConeCondition c Y ↔ ∀ s t,
    (constantCoeffEqAdd t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * constantCoeffEqAdd s t Y = 0 ∧
      constantCoeffEqAdd s t Y * atTopElim g r R = c • if s = t then atTopElim g r R else 0 := by
  have e1 : ∀ s t, constantCoeffEqAdd s t (Yᵀ * J _ R + J _ R * Y) = (constantCoeffEqAdd t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * constantCoeffEqAdd s t Y :=
    fun s t => by rw [addIdentity_790, addIdentity_256, mulIdentity_202, mulIdentity_330]; rfl
  have e2 : ∀ s t, constantCoeffEqAdd s t (Y * atTopElim _ _ R) = constantCoeffEqAdd s t Y * atTopElim g r R := fun s t => by rw [addIdentity_1190, mulIdentity_330]
  have e3Impl : ∀ s t, constantCoeffEqAdd s t (c • atTopElim (g + g) (r + r) R) = c • if s = t then atTopElim g r R else 0 := fun s t => by
    rw [addIdentity_1190, matrixMapZeroEq, mulIdentitySubmatrixApplyEq]
  exact ⟨fun h s t => ⟨by rw [← e1, h.1]; rfl, by rw [← e2, h.2, e3Impl]⟩,
    fun h => ⟨yEqZ fun s t => by rw [e1, (h s t).1]; rfl, yEqZ fun s t => by rw [e2, e3Impl, (h s t).2]⟩⟩
theorem coneCondition_3 {c : R} {A : Bool → matrixSymplecticGroup (g + r) R} (h : ∀ j, ConeCondition c (A j)) : ConeCondition c (mvPolynomialIdentity_20 A) := coneConditionIffAdd.2 fun s t => by
  by_cases e : s = t
  · subst e; simp only [mulIdentitySubmatrixApplyEq, if_true]; exact h s
  · simp [mulIdentitySubmatrixApplyEq, e, Ne.symm e]
theorem ConeCondition.constantCoeffEqAdd {c : R} {Y : matrixSymplecticGroup ((g + g) + (r + r)) R} (h : ConeCondition c Y) (s : Bool) : ConeCondition c (constantCoeffEqAdd s s Y) := by
  have := coneConditionIffAdd.1 h s s
  rwa [if_pos rfl] at this
theorem coneCondition_20 : ConeCondition (-1 : R) (pp g r R - atTopElim g r R) :=
  ⟨by rw [SubringIsHomogeneousOneData, transpose_sub, diagonalTransposeOneApplyEq, diagonalTransposeOneApplyEq_2, mul_sub, addIdentity_467, toRIdentity_9]; noncomm_ring, by rw [sub_mul, mulEqZero_26, mulIdentity_408]; simp⟩
end
theorem frameInProof.fromRowsEq (F : frameInProof) {T : Bool → Pt (g + r)} (h : ∀ j, T j ∈ detEqUniv g r) :
    boundedDegreeMembership (T false) (T true) ∈ detEqUniv (g + g) (r + r) ∧ grImpl (boundedDegreeMembership (T false) (T true)) = mvPolynomialIdentity_20 fun j => grImpl (T j) :=
  have k := (F.hCardBound_3 g r g r).1 (T false) (T true)
  ⟨k.1.2 ⟨h _, h _⟩, k.2.2 (k.1.2 ⟨h _, h _⟩)⟩
section
variable {G : Type} [Group G] {ρ : Bool → G →* submoduleAddSubmonoid (g + r)} {π : Bool → G →* submoduleAddSubmonoid g} {𝒯 : Set (Bool → Pt (g + r))}
theorem aEqZero_10 (F : frameInProof) (M : MemBaseVarCoeffMembershipData ρ π 𝒯) {T T'} (h : T ∈ 𝒯) (h' : T' ∈ 𝒯) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G),
    ∀ Y, LowLieCondition Y → ∀ s t, (grImpl (T s) - grImpl (T' s)) * matrixInProof_23 ℂ (constantCoeffEqAdd s t Y) - matrixInProof_23 ℂ (constantCoeffEqAdd s t Y) * (grImpl (T t) - grImpl (T' t)) =
      ∑ i, c i • (castMatrix ℂ (ρ s (γ i)) * matrixInProof_23 ℂ (constantCoeffEqAdd s t Y) * castMatrix ℂ (ρ t (γ i))⁻¹ - matrixInProof_23 ℂ (constantCoeffEqAdd s t Y)) := by
  obtain ⟨n, c, γ, k⟩ := M.mon T h T' h'
  refine ⟨n, c, γ, fun Y hY s t => ?_⟩
  have := congrArg (msInProof_2 s t) (k Y hY)
  rw [map_sum, (F.fromRowsEq (M.mem T h)).2, (F.fromRowsEq (M.mem T' h')).2] at this
  refine .trans ?_ (this.trans (Finset.sum_congr rfl fun i _ => ?_))
  · change _ = constantCoeffEqAdd s t _
    simp only [sub_mul, mul_sub, subIdentity_42, mulIdentity_202, mulIdentity_330]; rfl
  · change c i • matrixInProof_23 ℂ (constantCoeffEqAdd s t ((mvPolynomialIdentity_20 fun j => (ρ j (γ i)).1).map (Int.cast : ℤ → ℚ) * Y *
      (mvPolynomialIdentity_20 fun j => ((ρ j (γ i))⁻¹).1).map (Int.cast : ℤ → ℚ) - Y)) = _
    rw [mulIdentityEq _ Int.cast_zero, mulIdentityEq _ Int.cast_zero, subIdentity_42, mulIdentity_330, mulIdentity_202, matrixIdentity_100, matrixIdentity_79, matrixIdentity_79,
      ← matrixEqCastMatrix (K := ℂ), ← matrixEqCastMatrix (K := ℂ)]
    rfl

theorem existsTop_2 (F : frameInProof) (M : MemBaseVarCoeffMembershipData ρ π 𝒯) {𝔲 : Sub r} (u : IsSymmSubCondition 𝔲) {s} (hs : s ∈ 𝒯) :
    ∀ T ∈ 𝒯, OptimalSubvarieties.SubSubmoduleCondition (lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true))) (T true) := fun T hT => by
  have le : lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)) ≤ closedBallMembership 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, xIdentity_13] at this
  have st : ∀ γ, ∀ A ∈ lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)), castMatrixMatrix ℚ (ρ true γ) A ∈ lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)) :=
    fun γ A h δ => by rw [← mulIdentity_111, ← map_mul]; exact h _
  have k1Impl : ∀ T ∈ 𝒯, ∀ A ∈ lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)), (grImpl (T true) - grImpl (s true)) * matrixInProof_23 ℂ A -
      matrixInProof_23 ℂ A * (grImpl (T true) - grImpl (s true)) ∈ OptimalSubvarieties.integralBound (lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true))) := fun T hT A hA => by
    obtain ⟨n, c, γ, k⟩ := aEqZero_10 F M hT hs
    obtain ⟨d, hd⟩ := aevalIff_7.1 (lieIff.1 (le hA)).2
    have := k (mvPolynomialIdentity_20 fun _ => A) (aevalIff_7.2 ⟨d, coneCondition_3 fun _ => hd⟩) true true
    rw [mulIdentitySubmatrixApplyEq, if_pos rfl] at this
    rw [this]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (toCMemIntegralBound_2 hA))
    have := toCMemIntegralBound_2 (st (γ i) A hA)
    rwa [matrixIdentity_491] at this
  refine ⟨M.mem T hT _, fun A hA => (lieIff.1 (le hA)).2, fun A hA => ?_⟩
  have k2Impl : grImpl (s true) * matrixInProof_23 ℂ A - matrixInProof_23 ℂ A * grImpl (s true) ∈ OptimalSubvarieties.integralBound (lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true))) :=
    algebraMapIff_5.2 fun l γ => by
      rw [← matrixMatrixIdentityEq_3]
      refine algebraMapIff_5.1 ?_ l
      rw [mulIdentity_264, ← matrixIdentity_491, ← (F.arithmeticActionIdentity_24 (M.mem s hs _) (M.baseVarInProof_4 true γ).1).2]
      convert add_mem (integralBoundLeLinearMap le (k1Impl _ (M.adjoinLeSubmodule γ s hs) _ (st γ A hA)))
        ((F.inlEqMvPolynomial (F.lieIffLie (M.mem s hs _) u)).2.2 _ (hA γ)) using 1
      change _ = _ + (_ * matrixInProof_23 ℂ _ - matrixInProof_23 ℂ _ * _)
      noncomm_ring
  convert add_mem (k1Impl T hT A hA) k2Impl using 1
  change _ * matrixInProof_23 ℂ _ - matrixInProof_23 ℂ _ * _ = _
  noncomm_ring
end
theorem arithmeticActionIdentity_3 (F : frameInProof) : SubLieCondition := fun _ _ _ _ ρ _ _ 𝔲 M u s hs => ⟨lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)), fun _ => Iff.rfl,
  existsTop_2 F M u hs, fun _ hT => F.submoduleSubmoduleInclusion_3 (M.mem s hs _) u ⟨hT.1, integralBoundLeLinearMap (fun A h => by
    have := h 1
    rwa [map_one, xIdentity_13] at this) hT.2⟩, fun _ => F.aMembership_17 (M.mem s hs _) u⟩

section
variable {A : Type} [Ring A] [Algebra ℂ A] {p q : A} (pp : p * p = p) (qq : q * q = q) (natDegreeEqEval : p * q = 0) (qp : q * p = 0)
theorem associatedInProof {a b c : A} (h : a * b = c) (z : A) : a * (b * z) = c * z := by rw [← mul_assoc, h]
include pp qq natDegreeEqEval qp
theorem mulEqSum_16 {u D₁ D₂ : A} {c : ℂ} (submoduleEqM : u * q = c • q) (pu : p * u = -(c • p)) (hu : u = u * p + q * u - q * u * p)
    (d₁ : D₁ * q = 0 ∧ p * D₁ = 0) (d₂ : D₂ * q = 0 ∧ p * D₂ = 0) {n : ℕ} (μ : Fin n → ℂ) (a a' b b' : Fin n → A)
    (h : ∀ i, (a i * q = q ∧ p * a i = p) ∧ (a' i * q = q ∧ p * a' i = p) ∧ (b i * q = q ∧ p * b i = p) ∧
      b' i * q = q ∧ p * b' i = p)
    (h11Impl : D₁ * (p - q) - (p - q) * D₁ = ∑ i, μ i • (a i * (p - q) * a' i - (p - q)))
    (memComplSingletonIff_2 : D₂ * (p - q) - (p - q) * D₂ = ∑ i, μ i • (b i * (p - q) * b' i - (p - q)))
    (h21 : D₂ * (1 - p - q) - (1 - p - q) * D₁ = ∑ i, μ i • (b i * (1 - p - q) * a' i - (1 - p - q)))
    (h12 : D₁ * (p + q - 1) - (p + q - 1) * D₂ = ∑ i, μ i • (a i * (p + q - 1) * b' i - (p + q - 1))) :
    (D₂ - D₁) * u - u * (D₂ - D₁) = ∑ i, μ i • (b i * a' i * u * (a i * b' i) - u) := by
  have e1 : (D₂ - D₁) * (u * p + q * u - q * u * p) - (u * p + q * u - q * u * p) * (D₂ - D₁) =
      (D₂ * (1 - p - q) - (1 - p - q) * D₁) * (u * p) - q * u * (D₁ * (p + q - 1) - (p + q - 1) * D₂)
      - c • (D₂ * (p - q) - (p - q) * D₂) - c • (D₁ * (p - q) - (p - q) * D₁)
      + q * u * (D₁ * (p - q) - (p - q) * D₁) - (D₁ * (p - q) - (p - q) * D₁) * (u * p) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, natDegreeEqEval, qp, submoduleEqM, pu, associatedInProof pp, associatedInProof qq,
      associatedInProof natDegreeEqEval, associatedInProof qp, associatedInProof submoduleEqM, associatedInProof pu, d₁.1, d₁.2, d₂.1, d₂.2, associatedInProof d₁.1, associatedInProof d₁.2, associatedInProof d₂.1, associatedInProof d₂.2, mul_zero,
      zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [← hu, h11Impl, memComplSingletonIff_2, h21, h12] at e1
  rw [e1]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4Impl⟩, ⟨ackBound_2, ackBound_3⟩, a7, ackBound_5⟩ := h i
  conv_rhs => rw [hu]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, natDegreeEqEval, qp, submoduleEqM, pu, associatedInProof pp, associatedInProof qq,
    associatedInProof natDegreeEqEval, associatedInProof qp, associatedInProof submoduleEqM, associatedInProof pu, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5, associatedInProof a1, associatedInProof a2, associatedInProof a3, associatedInProof a4Impl, associatedInProof ackBound_2, associatedInProof ackBound_3,
    associatedInProof a7, associatedInProof ackBound_5, mul_zero, zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  module
theorem mulIdentity_938 {y w : A} (hMulEqZero_12 : y * q = 0) (pyImpl : p * y = 0) (hy : y = y * p + q * y - q * y * p) (mvPolynomialEqEval_3 : w * q = -q)
    (finrankEqSubmodule : p * w = p) (hw : w = w * p + q * w - q * w * p) :
    (2 : ℂ) • y = (3 : ℂ) • (y * w - w * y) - ((y * w - w * y) * w - w * (y * w - w * y)) := by
  rw [hy, hw]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pp, qq, natDegreeEqEval, qp, hMulEqZero_12, pyImpl, mvPolynomialEqEval_3, finrankEqSubmodule, associatedInProof pp, associatedInProof qq,
    associatedInProof natDegreeEqEval, associatedInProof qp, associatedInProof hMulEqZero_12, associatedInProof pyImpl, associatedInProof mvPolynomialEqEval_3, associatedInProof finrankEqSubmodule, mul_zero, zero_mul, mul_neg, neg_mul]
  module
end
def toFunCoeffMembership (R : Type) [CommRing R] : matrixSymplecticGroup (g + r) R →ₗ[R] matrixSymplecticGroup g R := ⟨⟨coeffMembership, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem coeffMembership_3 {γ δ : submoduleAddSubmonoid (g + r)} {γ₀ δ₀ : submoduleAddSubmonoid g} (h : baseVarInProof γ) (k : baseVarInProof δ) (e : γ₀.1 = coeffMembership γ.1) (f : δ₀.1 = coeffMembership δ.1) :
    (γ₀ * δ₀).1 = coeffMembership (γ * δ).1 := by
  have z : castMatrix ℤ δ = δ.1 := by ext; simp [castMatrix]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, e, f,
    coeffMembershipIdentity_7 (X := 1) (Y := 1) (by rw [baseVarIffMul.1 h, mul_one]) (by rw [← z, castMatrixIdentity_6 k, one_mul])]
theorem lowMembership {𝔥 : Lie (g + r)} {w : matrixSymplecticGroup (g + r) ℚ} (hw : w ∈ 𝔥) (w1Impl : ConeCondition (-1) w) (w2Impl : coeffMembership w = 0) {y : matrixSymplecticGroup (g + r) ℂ}
    (y1Impl : ConeCondition 0 y) (y2 : coeffMembership y = 0) (k : y * matrixInProof_23 ℂ w - matrixInProof_23 ℂ w * y ∈ OptimalSubvarieties.integralBound 𝔥) : y ∈ OptimalSubvarieties.integralBound 𝔥 := by
  have submoduleExpSym := w1Impl.matrixInProof_23 (K := ℂ)
  refine (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_
  rw [mulIdentity_938 (interIdentity g r ℂ) (mulIdentity_408 g r ℂ) (mulEqZero_26 g r ℂ) (mulEqZero_36 g r ℂ) (by simpa using y1Impl.2) (by simpa using y1Impl.p) (aEqAdd_5 y1Impl y2)
    (by simpa using submoduleExpSym.2) (by simpa using submoduleExpSym.p) (aEqAdd_5 submoduleExpSym (by change matrixInProof_23 ℂ (coeffMembership w) = 0; rw [w2Impl, matrixEqZero_18]))]
  exact sub_mem (Submodule.smul_mem _ _ k) (valueEqZero_49 (fun _ a _ b => wMembership a b) _ k _ (toCMemIntegralBound_2 hw))

theorem aevalDistinct (F : frameInProof) : SubmoduleFinrankCondition_2 := fun g r G _ ρ π 𝒯 𝔲 b M u hb cl s hs cjImpl T hT => by
  have ms' := M.mem s hs true
  have hP := fun j γ => (M.baseVarInProof_4 j γ).1
  have key : ∀ T' ∈ 𝒯, grImpl (T true) - grImpl (T' true) - (grImpl (T false) - grImpl (T' false)) ∈ OptimalSubvarieties.integralBound (closedBallMembership 𝔲 (s true)) := by
    intro T' hT'
    have d : ∀ j, ConeCondition 0 (grImpl (T j) - grImpl (T' j)) := fun j => by
      simpa using (F.coneCondition (M.mem T hT j)).intermediateFieldGt (F.coneCondition (M.mem T' hT' j))
    have x1 : ConeCondition 0 (grImpl (T true) - grImpl (T' true) - (grImpl (T false) - grImpl (T' false))) := by simpa using (d true).intermediateFieldGt (d false)
    have x2Impl : coeffMembership (grImpl (T true) - grImpl (T' true) - (grImpl (T false) - grImpl (T' false))) =
        matrixInProof_12 (ofRealIdentity (rankLeMinpoly (T true)) - ofRealIdentity (rankLeMinpoly (T' true)) - (ofRealIdentity (rankLeMinpoly (T false)) - ofRealIdentity (rankLeMinpoly (T' false)))) := by
      simp only [coeffMembershipIdentity_3, matrixIdentity_98, F.coeffMembershipEqMatrix (M.mem T hT _), F.coeffMembershipEqMatrix (M.mem T' hT' _)]
    have s1 : ∀ y ∈ closedBallMembership 𝔲 (s true), coeffMembership y = 0 → (grImpl (T true) - grImpl (T' true) - (grImpl (T false) - grImpl (T' false))) * matrixInProof_23 ℂ y -
        matrixInProof_23 ℂ y * (grImpl (T true) - grImpl (T' true) - (grImpl (T false) - grImpl (T' false))) ∈ OptimalSubvarieties.integralBound (closedBallMembership 𝔲 (s true)) := by
      intro y hy y0Impl
      obtain ⟨c, hc⟩ := aevalIff_7.1 (lieIff.1 hy).2
      obtain ⟨n, μ, γ, k⟩ := aEqZero_10 F M hT hT'
      have k1Impl := k (mvPolynomialIdentity_20 fun _ => pp g r ℚ - atTopElim g r ℚ) (aevalIff_7.2 ⟨_, coneCondition_3 fun _ => coneCondition_20⟩)
      have k2Impl := k (b4Impl fun s t => cond s (cond t 0 (1 - pp g r ℚ - atTopElim g r ℚ)) (cond t (pp g r ℚ + atTopElim g r ℚ - 1) 0))
        (aevalIff_7.2 ⟨0, coneConditionIffAdd.2 fun s t => by
          cases s <;> cases t <;>
            simp [condInrSurjectiveEq, diagonalTransposeOneApplyEq, diagonalTransposeOneApplyEq_2, sub_mul, add_mul, mul_sub, mul_add, addIdentity_467, toRIdentity_9, mulEqZero_26, mulIdentity_408] <;> abel⟩)
      have h11Impl := k1Impl false false
      have memComplSingletonIff_2 := k1Impl true true
      have h21 := k2Impl true false
      have h12 := k2Impl false true
      simp only [mulIdentitySubmatrixApplyEq, condInrSurjectiveEq, if_true, cond_true, cond_false, matrixIdentity_100, matrixIdentity_179, matrixEqOne_14, matrixIdentity_814, matrixIdentity_751] at h11Impl memComplSingletonIff_2 h21 h12
      have c' := hc.matrixInProof_23 (K := ℂ)
      rw [mulEqSum_16 (interIdentity g r ℂ) (mulIdentity_408 g r ℂ) (mulEqZero_26 g r ℂ) (mulEqZero_36 g r ℂ) c'.2 c'.p
        (aEqAdd_5 c' (by change matrixInProof_23 ℂ (coeffMembership y) = 0; rw [y0Impl, matrixEqZero_18])) ⟨by simpa using (d false).2, by simpa using (d false).p⟩
        ⟨by simpa using (d true).2, by simpa using (d true).p⟩ μ _ _ _ _ (fun i => ⟨⟨castMatrixIdentity_4 (hP _ _), castMatrixIdentity_6 (hP _ _)⟩,
          ⟨castMatrixIdentity_4 (baseVarInProof_3 (hP _ _)), castMatrixIdentity_6 (baseVarInProof_3 (hP _ _))⟩, ⟨castMatrixIdentity_4 (hP _ _), castMatrixIdentity_6 (hP _ _)⟩,
          castMatrixIdentity_4 (baseVarInProof_3 (hP _ _)), castMatrixIdentity_6 (baseVarInProof_3 (hP _ _))⟩) h11Impl memComplSingletonIff_2 h21 h12]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (toCMemIntegralBound_2 hy))
      have := (integralBoundIff_5 (cjImpl (γ i)) _).1 (toCMemIntegralBound_2 hy)
      rwa [castMatrixMatrix, _root_.mul_inv_rev, inv_inv, castMatrixIdentity, castMatrixIdentity] at this
    have mvPolynomialInProof := M.pure.key false true (submonoidClosure (π true) (π false) Set.univ 1)
      (fun γ => mulMemSubmonoidClosure (Submonoid.subset_closure trivial)) _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ _ (spanInsertMemSubmodule yMemSubmonoidClosure)
    rw [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, ← subIdentity_36] at mvPolynomialInProof
    obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := F.expGt_5 ms'
    have hw : w ∈ closedBallMembership 𝔲 (s true) := F.lieLeL ms' u ((le_sup_left : OptimalSubvarieties.subDep _ ≤ lieInProof_2 𝔲 _) finsuppStrictBound)
    generalize grImpl (T true) - grImpl (T' true) - (grImpl (T false) - grImpl (T' false)) = x at *
    generalize ofRealIdentity (rankLeMinpoly (T true)) - ofRealIdentity (rankLeMinpoly (T' true)) - (ofRealIdentity (rankLeMinpoly (T false)) - ofRealIdentity (rankLeMinpoly (T' false))) = x₀ at *
    have s3Impl : ∀ A ∈ closedBallMembership 𝔲 (s true), x * matrixInProof_23 ℂ A - matrixInProof_23 ℂ A * x ∈ OptimalSubvarieties.integralBound (closedBallMembership 𝔲 (s true)) := fun A hA => by
      obtain ⟨c, hc⟩ := aevalIff_7.1 (lieIff.1 hA).2
      have c' := hc.matrixInProof_23 (K := ℂ)
      have s2 : eNNRealIdentity (kroneckerMapCast x₀) (matrixInProof_23 ℝ (coeffMembership A)) ∈ submoduleMatrix_6 ℝ ((closedBallMembership 𝔲 (s true)).toSubmodule.map (toFunCoeffMembership ℚ)) :=
        uMembership_2 ⟨⟨fun y => eNNRealIdentity y (matrixInProof_23 ℝ (coeffMembership A)), fun _ _ => addIdentity_51 _ _ _⟩, fun _ _ => powIdentity_11 _ _ _⟩ _ (by
          rintro _ ⟨γ, -, rfl⟩
          change eNNRealIdentity (Matrix.map (kroneckerMapCast_2 _ * 1 * kroneckerMapCast_2 _) _) _ ∈ _
          rw [mul_one, ← mulIdentity_89, castInProof_16, ← matrixIdentity_491, ← coeffMembershipIdentity_8 hc (baseVarInProof_5 (hP true γ) (baseVarInProof_3 (hP false γ)))
            (coeffMembership_3 (hP _ _) (baseVarInProof_3 (hP _ _)) (M.baseVarInProof_4 _ _).2 (by simpa only [map_inv] using (M.baseVarInProof_4 false γ⁻¹).2))]
          exact submoduleMatrixMembership ⟨_, (iffDerivationCastMatrix (cjImpl γ) A).1 hA, rfl⟩) _ mvPolynomialInProof
      rw [mulIdentity_125, ← matrixIffSubmoduleMatrix, matrixIdentity_98, matrixIdentity_25, matrixIdentity_25, matrixIdentity_488, ← x2Impl] at s2
      obtain ⟨A', a1, a2⟩ : _ ∈ (OptimalSubvarieties.integralBound (closedBallMembership 𝔲 (s true))).map (toFunCoeffMembership ℂ) :=
        vMembership_3 LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, toCMemIntegralBound_2 hB, rfl⟩) _ s2
      obtain ⟨e, he⟩ := existsConeCondition (fun _ h => (lieIff.1 h).2) a1
      have a3 := add_mem a1 (Submodule.smul_mem _ e (toCMemIntegralBound_2 hw))
      have submoduleExpSym := w1Impl.matrixInProof_23 (K := ℂ)
      have := lowMembership hw w1Impl w2Impl (y := x * matrixInProof_23 ℂ A - matrixInProof_23 ℂ A * x - (A' + e • matrixInProof_23 ℂ w))
        (by simpa using (x1.colIdentity c').intermediateFieldGt (he.add (submoduleExpSym.smul e)))
        (by rw [coeffMembershipIdentity_3, coeffMembershipIdentity_3, coeffMembershipIdentity_11, coeffMembershipIdentity_10, coeffMembershipIdentity_4 x1 c', coeffMembershipIdentity_4 c' x1, show coeffMembership A' = _ from a2,
              show coeffMembership (matrixInProof_23 ℂ w) = matrixInProof_23 ℂ (coeffMembership w) from rfl, w2Impl, matrixEqZero_18, smul_zero, add_zero]; exact sub_self _)
        (by
          have b1Impl := s1 _ (wMembership hA hw) (by rw [coeffMembershipIdentity_3, coeffMembershipIdentity_4 hc w1Impl, coeffMembershipIdentity_4 w1Impl hc, w2Impl]; simp)
          have b2Impl := valueEqZero_49 (fun _ a _ b => wMembership a b) _ (s1 w hw w2Impl) _ (toCMemIntegralBound_2 hA)
          have b3Impl := valueEqZero_49 (fun _ a _ b => wMembership a b) _ a3 _ (toCMemIntegralBound_2 hw)
          rw [matrixIdentity_100, matrixIdentity_79, matrixIdentity_79] at b1Impl
          convert sub_mem (add_mem b1Impl b2Impl) b3Impl using 1
          generalize A' + e • matrixInProof_23 ℂ w = B
          noncomm_ring)
      simpa using add_mem this a3
    exact algebraMapIff_5.2 fun l => F.aMembership_17 ms' u (aevalIff_7.2 ⟨_, x1.matrixIdentity_5 l⟩) (normalizerIffMul_2.2 fun A hA => by
      have := algebraMapIff_5.1 (s3Impl A hA) l
      rwa [subIdentity_76, toCEqMul_2, toCEqMul] at this)
  have cc : ∀ j, ContinuousOn (fun τ : Bool → Pt (g + r) => grImpl (τ j)) {τ | ∀ j, τ j ∈ detEqUniv g r} := fun j =>
    F.continuousAtInProof_2.comp (continuous_apply j).continuousOn fun τ h => h j
  have := ((((continuousOn_const.sub (cc true)).sub (continuousOn_const.sub (cc false))) (fun _ => b)
    fun _ => hb).mono M.mem).mem_closure cl key
  rw [(OptimalSubvarieties.integralBound _).closed_of_finiteDimensional.closure_eq] at this
  simpa using this

end OptimalSubvarieties.ThetaGaloisOrbits.G
