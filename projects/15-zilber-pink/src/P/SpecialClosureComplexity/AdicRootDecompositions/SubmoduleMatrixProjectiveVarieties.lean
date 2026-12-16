import P.SpecialClosureComplexity.AdicGaloisRepresentations.DecExtIffMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.subsemiringDep
open Matrix subfieldInProof_3
open L (MvPolynomialIsHomogeneousCondition matrixInProof_14 mulVecDotProductEq toCMemIntegralBound detNeZero traceIdentity mvPolynomialIdentity_4)
open SpecialClosureComplexity (aevalIdentity_2 algebraMapIdentity_3 MatrixOverCondition MatrixSubmoduleCondition_5)
open InvariantKernel (matrixInProof_8)
section
variable {n m : ℕ} {U : CoeffConstantZeroCondition n}
def submoduleMatrixProjectiveVarieties (n : ℕ) : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem integralBoundLeLinearMap {P : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} : integralBound U ≤ P ↔ ∀ a ∈ U, submoduleMatrixProjectiveVarieties n a ∈ P := Submodule.span_le.trans Set.image_subset_iff
theorem matrixIdentity_785 (A : Matrix (Fin m) (Fin n) ℚ) (a : MatrixMvPolynomialCondition n ℚ) : matrixInProof_8 A *ᵥ submoduleMatrixProjectiveVarieties n a = submoduleMatrixProjectiveVarieties m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem matrixMemIntegralBound_3 {V : CoeffConstantZeroCondition m} {A : Matrix (Fin m) (Fin n) ℚ} (h : ∀ a ∈ U, A *ᵥ a ∈ V) : ∀ a ∈ integralBound U, matrixInProof_8 A *ᵥ a ∈ integralBound V :=
  (integralBoundLeLinearMap (P := (integralBound V).comap (matrixInProof_8 A).mulVecLin)).2 fun a u => show matrixInProof_8 A *ᵥ submoduleMatrixProjectiveVarieties n a ∈ integralBound V by
    rw [matrixIdentity_785]
    exact integralBoundLeLinearMap.1 le_rfl _ (h a u)
theorem integralBoundMembership_2 (σ : ℂ ≃+* ℂ) : ∀ x ∈ integralBound U, σ ∘ x ∈ integralBound U := fun _ h =>
  toCMemIntegralBound.2 fun φ => toCMemIntegralBound.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem valueEqZero_120 {L : LieLattice n} {ε : FlipCondition n ℂ} (h : ε ∈ cenImpl L ℂ) (a : MatrixMvPolynomialCondition n ℂ) : ad L ℂ (ε *ᵥ a) = ε * ad L ℂ a := ext_iff_mulVec.2 fun b => by
  rw [mulVecDotProductEq, mulVec_mulVec, ← h b, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq a, mulVec_neg]
theorem matrixIdentity_191 {L : LieLattice n} {ε : FlipCondition n ℂ} (h : ε ∈ cenImpl L ℂ) : εᵀ * isKillingDistinct L ℂ = isKillingDistinct L ℂ * ε := mvPolynomialIdentity_4 fun a b => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a εᵀ, vecMul_transpose, traceIdentity, traceIdentity, valueEqZero_120 h, valueEqZero_120 h, ← mul_assoc, h a]
end
section
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {e : FlipCondition D.n ℂ}
theorem matrixMemCen {ω : FlipCondition D.n ℚ} (h : ω ∈ W.TrdegOverCondition_2 D) : matrixInProof_8 ω ∈ cenImpl D.L ℂ := valueEqZero_288 fun a => by
  have : (ω * _).map (Rat.castHom ℂ) = (_ * ω).map (Rat.castHom ℂ) := congrArg (·.map (Rat.castHom ℂ)) (h (toSubmoduleInProof ℚ a))
  rwa [Matrix.map_mul, Matrix.map_mul, toSubmoduleIdentity_3, matrixMapIntCastEq] at this
theorem submoduleLeW {P : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} : integralBound (aevalIdentity_2 D U) ≤ P ↔ ∀ ω ∈ W.TrdegOverCondition_2 D, ∀ a ∈ integralBound U, matrixInProof_8 ω *ᵥ a ∈ P :=
  ⟨fun h ω u a m => h (matrixMemIntegralBound_3 (V := aevalIdentity_2 D U) (fun a m => Submodule.subset_span (by exact ⟨ω, u, a, m, rfl⟩)) a m), fun h => integralBoundLeLinearMap.2
    ((Submodule.span_le (p := (P.restrictScalars ℚ).comap (submoduleMatrixProjectiveVarieties D.n))).2 fun _ ⟨ω, u, a, m, q⟩ =>
      show submoduleMatrixProjectiveVarieties D.n _ ∈ P by
        rw [q, ← matrixIdentity_785]
        exact h ω u _ (integralBoundLeLinearMap.1 le_rfl a m))⟩
theorem mapMatrixIdentity_5 {k : GL (Fin D.n) ℂ} (a : k ∈ G D.L ℂ) (h : ∀ a ∈ integralBound U, k.1 *ᵥ a ∈ integralBound U) : ∀ a ∈ integralBound (aevalIdentity_2 D U), k.1 *ᵥ a ∈ integralBound (aevalIdentity_2 D U) :=
  (submoduleLeW (P := (integralBound (aevalIdentity_2 D U)).comap k.1.mulVecLin)).2 fun ω u x m => show k.1 *ᵥ matrixInProof_8 ω *ᵥ x ∈ integralBound (aevalIdentity_2 D U) by
    rw [mulVec_mulVec, ← (iffSubmoduleMemIInf.1 a).2 _ (matrixMemCen u), ← mulVec_mulVec]
    exact submoduleLeW.1 le_rfl ω u _ (h x m)
theorem valuationSubringInProof_3 (h : MatrixOverCondition D U e) : valuationSubringInProof_5 D.L (integralBound (aevalIdentity_2 D U)) e := ⟨h.1, h.2.1, fun x => h.2.2.1.2.1 ⟨x, rfl⟩,
  (integralBoundLeLinearMap (P := (LinearMap.mulRight ℂ e ∘ₗ LinearMap.mulLeft ℂ e ∘ₗ matrixInProof_14 D.L ℂ).eqLocus (LinearMap.mulRight ℂ e ∘ₗ matrixInProof_14 D.L ℂ))).2
    fun a m => show e * ad D.L ℂ (submoduleMatrixProjectiveVarieties _ a) * e = ad D.L ℂ (submoduleMatrixProjectiveVarieties _ a) * e from ext_iff_mulVec.2 fun x => by
      obtain ⟨y, q⟩ := h.2.2.1.2.2 a m _ ⟨x, rfl⟩
      rw [show ad D.L ℂ (submoduleMatrixProjectiveVarieties _ a) = matrixInProof_8 (ad D.L ℚ a) from algebraMapIdentity_2 (Rat.castHom ℂ) a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        ← show e *ᵥ y = matrixInProof_8 (ad D.L ℚ a) *ᵥ e *ᵥ x from q, mulVec_mulVec, h.1]⟩
end
theorem subsemiringDep_9 : SubgroupEquivComapCondition := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (FlipCondition D.n ℂ)).factorial *
    (Module.finrank ℂ (FlipCondition D'.n ℂ)).factorial), fun i q s τ l hl Γ _ ρ ρ' ϱ overSpec h => by
  obtain ⟨-, -, -, tendstoGtAtTop, -, -, N, -, polynomialInProof⟩ := τ.pl l hl
  intro Γ₁
  have lieSubalgebra : ∀ g, (∀ a ∈ integralBound (algebraMapIdentity_3 D i.U i.t), (matrixValuationSubring (τ.v l) (ϱ g)).1 *ᵥ a = a) →
      matrixValuationSubring (τ.v l) (ϱ g) ∈ ⨅ a ∈ integralBound (algebraMapIdentity_3 D i.U i.t), rangeIdentity_2 a := fun g f =>
    Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.2 fun m => aIdentity_7.2 (f a m)
  have tor : ∀ (𝔱 : CoeffConstantZeroCondition D.n) (R : MemLineSpanInclData D.L (integralBound 𝔱)) w, R.submoduleInProof_25 i.e → algebraMapIdentity_3 D i.U i.t ≤ 𝔱 → w ∈ integralBound 𝔱 → (∀ j,
      CondSuccCondition (τ.v l).toVal (τ.r l) (lo D.L w j) (lo D.L τ.h j) ∧ CondSuccCondition (τ.v l).toVal (τ.r l) (lo D.L τ.h j) (lo D.L w j)) →
      (∀ g, MatrixSubmoduleCondition_5 𝔱 (ρ g)) → Γ₁.index = 1 := fun 𝔱 R w sl le m N f => Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => by
    have a := kroneckerMapEqTrace h (τ.v l) g
    have t := aevalEqU h (τ.v l) g (f g)
    refine ⟨⟨⟨a.1, mulIff_2.2 ?_⟩, lieSubalgebra g fun a m => t a (integralBoundLeLinearMap.2 (fun a m => integralBoundLeLinearMap.1 le_rfl a (le m)) m)⟩,
      mvPolynomialIff tendstoGtAtTop.le N a (aIdentity_7.2 (t w m))⟩
    rintro _ ⟨σ, rfl⟩
    refine specIdentity_2 R (fun x u => ?_) (iffSubmoduleMemIInf.1 a.1).1 t
    rw [← unfoldIfNeg σ x, applySymmApplyMatrixEq, mulIdentity_132, mulIdentity_132, sl.1 _ (integralBoundMembership_2 _ _ u)])
  have one : Γ₁.index = 1 → Γ₁.index ≠ 0 ∧ Γ₁.index ≤ (2 * c + 1) ^ D.n * ((Module.finrank ℂ (FlipCondition D.n ℂ)).factorial *
      (Module.finrank ℂ (FlipCondition D'.n ℂ)).factorial) := fun e => by
    rw [e]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨detBound, le', psImpl, sl, sl', -⟩ := s.detBound
  obtain f | f | ⟨rep, f⟩ := overSpec.2
  · exact one (tor _ s.R τ.h sl detBound.mu.2.2.2.2.2 τ.evalEqSuccAbove.mem.1 (fun _ => ⟨isOpenMemTarget tendstoGtAtTop.le _, isOpenMemTarget tendstoGtAtTop.le _⟩) f)
  · exact one (tor _ s.R' τ.hw sl' le' τ.evalEqSuccAbove.w.1 N f)
  obtain ⟨realInProof_38, h'⟩ := ex l rep
  have mapDomainEqDegree := s.hy.2.2.1
  have d : (isKillingDistinct D.L ℂ).det ≠ 0 := detNeZero D.mem
  have caImpl := fun g => aevalIff_3 h (τ.v l) g (f g).1
  have prodEqZero := fun g => prodEqZero h (τ.v l) g h' (f g).2.2
  have ca' : ∀ g, ∀ a ∈ integralBound i.U', (matrixValuationSubring (τ.v l) (realInProof_38 g)).1 *ᵥ a ∈ integralBound i.U' := fun g =>
    (integralBoundLeLinearMap (P := (integralBound i.U').comap (matrixValuationSubring (τ.v l) (realInProof_38 g)).1.mulVecLin)).2 fun a m => by
      obtain ⟨b, u, rfl⟩ := mapDomainEqDegree.iso.1.ge m
      have u' := integralBoundLeLinearMap.1 le_rfl b u
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← matrixIdentity_785, prodEqZero g _ u']
      exact matrixMemIntegralBound_3 (fun a m => mapDomainEqDegree.iso.1.le ⟨a, m, rfl⟩) _ (caImpl g _ u')
  obtain ⟨A, A0Impl, A1, A2⟩ := adjoinLeSubmodule d ((Units.coeHom _).comp ((matrixValuationSubring (τ.v l)).comp ϱ)) (fun g => (iffSubmoduleMemIInf.1 (kroneckerMapEqTrace h _ g).1).1)
    fun g => mapMatrixIdentity_5 (kroneckerMapEqTrace h _ g).1 (caImpl g)
  obtain ⟨B, constantZeroImpl, B1Impl, B2Impl⟩ := adjoinLeSubmodule (detNeZero D'.mem) ((Units.coeHom _).comp ((matrixValuationSubring (τ.v l)).comp realInProof_38)) (fun g => (iffSubmoduleMemIInf.1 (kroneckerMapEqTrace h' _ g).1).1)
    fun g => mapMatrixIdentity_5 (kroneckerMapEqTrace h' _ g).1 (ca' g)
  have toSubmoduleInProof_2 := mulVecMulVecValuationSubring psImpl.1 (valuationSubringInProof_3 mapDomainEqDegree.fac.1)
  have ce : ∀ g ∈ A, i.e * (matrixValuationSubring (τ.v l) (ϱ g)).1 = (matrixValuationSubring (τ.v l) (ϱ g)).1 * i.e := fun g m => A2 g m _ toSubmoduleInProof_2
  have hMulIdentity_70 : ∀ g ∈ B, i.e' * (matrixValuationSubring (τ.v l) (realInProof_38 g)).1 = (matrixValuationSubring (τ.v l) (realInProof_38 g)).1 * i.e' := fun g m =>
    B2Impl g m _ (mulVecMulVecValuationSubring psImpl.2.1 (valuationSubringInProof_3 mapDomainEqDegree.fac.2))
  have eeImpl : i.ψ * s.ε = i.ψ := by
    rw [← mapDomainEqDegree.psi.1, Matrix.mul_assoc, swap d psImpl.1.2.1 (matrixIdentity_191 detBound.fa.2.2.1) detBound.fa.2.1]
  have eq : ∀ g ∈ A ⊓ B, ∀ y, i.ψ *ᵥ (matrixValuationSubring (τ.v l) (ϱ g)).1 *ᵥ y = (matrixValuationSubring (τ.v l) (realInProof_38 g)).1 *ᵥ i.ψ *ᵥ y := fun g m y => by
    have := (submoduleLeW (P := (i.ψ.mulVecLin ∘ₗ (matrixValuationSubring (τ.v l) (ϱ g)).1.mulVecLin).eqLocus
      ((matrixValuationSubring (τ.v l) (realInProof_38 g)).1.mulVecLin ∘ₗ i.ψ.mulVecLin))).2 (fun ω u a v => ?_) (toSubmoduleInProof_2.1.2.2.1 y)
    · replace this : i.ψ *ᵥ (matrixValuationSubring (τ.v l) (ϱ g)).1 *ᵥ i.e *ᵥ y = (matrixValuationSubring (τ.v l) (realInProof_38 g)).1 *ᵥ i.ψ *ᵥ i.e *ᵥ y := this
      rwa [mulVec_mulVec y, ← ce g m.1, ← mulVec_mulVec, mulVec_mulVec _ i.ψ i.e, mulVec_mulVec _ i.ψ i.e, mapDomainEqDegree.psi.1] at this
    · obtain ⟨z, hz⟩ := detBound.fa.2.2.2 _ (matrixMemCen u)
      have k : ∀ b, i.ψ *ᵥ matrixInProof_8 ω *ᵥ b = z • i.ψ *ᵥ b := fun b => by
        rw [mulVec_mulVec, ← eeImpl, Matrix.mul_assoc, hz, Matrix.mul_smul, smul_mulVec]
      show i.ψ *ᵥ (matrixValuationSubring (τ.v l) (ϱ g)).1 *ᵥ matrixInProof_8 ω *ᵥ a = (matrixValuationSubring (τ.v l) (realInProof_38 g)).1 *ᵥ i.ψ *ᵥ matrixInProof_8 ω *ᵥ a
      rw [mulVec_mulVec a, ← (iffSubmoduleMemIInf.1 (kroneckerMapEqTrace h _ g).1).2 _ (matrixMemCen u), ← mulVec_mulVec, k, k, mulVec_smul, mapDomainEqDegree.psi.2 _ (caImpl g a v),
        mapDomainEqDegree.psi.2 a v, ← prodEqZero g a v, mulVec_mulVec _ i.e', hMulIdentity_70 g m.2, ← mulVec_mulVec]
  obtain ⟨expSymElim, SubDegCondition⟩ := polynomialInProof ((A ⊓ B).map ((matrixValuationSubring (τ.v l)).comp ϱ)) ⟨by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨kroneckerMapEqTrace h _ g, mulIff_2.2 fun z u => u ▸ ce g m.1⟩, by
    rintro _ ⟨g, m, rfl⟩ y r b j
    have := (int h' (τ.v l) g).inlIdentity b one_pos.le (((τ.v l).ν.nonneg _).trans (b j)) j
    rwa [one_mul, ← eq g m] at this⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right] at expSymElim SubDegCondition
  have natDegreeBound := Subgroup.index_dvd_of_le (K := Γ₁) (H := (intermediateFieldAlgebraicClosure D.L (τ.v l).toVal τ.h (τ.r l)).comap ((matrixValuationSubring (τ.v l)).comp ϱ) ⊓ (A ⊓ B))
    fun g m => ⟨⟨⟨(kroneckerMapEqTrace h _ g).1, mulIff_2.2 (by
      rintro _ ⟨σ, rfl⟩
      exact A2 g m.2.1 _ (toSubmoduleInProof_2.map σ integralBoundMembership_2))⟩, lieSubalgebra g (aevalEqU h _ g (f g).2.1)⟩, m.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right] at natDegreeBound
  have ne := mul_ne_zero expSymElim (Subgroup.index_inf_ne_zero A0Impl constantZeroImpl)
  exact ⟨ne_zero_of_dvd_ne_zero ne natDegreeBound, (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) natDegreeBound).trans
    (Nat.mul_le_mul SubDegCondition (Subgroup.index_inf_le.trans (Nat.mul_le_mul A1 B1Impl)))⟩⟩⟩
end PureShimura.AdicIndexBounds.subsemiringDep
