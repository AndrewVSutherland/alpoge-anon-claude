import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.SiegelModularVarieties.ThetaValueFields.ValuationSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : CardZModCondition C m} {x : MatrixMvPolynomialCondition D.n ℝ} {c₀ : Fin (C.r 3)} {g : MatrixMvPolynomialMatrixZeroLocus}
  {Λ : Ls C ζ m₀ l Y'} {R : PrImpl D g}

theorem powIdentity_2 (C : D.BaseBaseIsAlgebraicYData) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem arithmeticActionMembership_3 (γ : D.subMembership 3) (h : x ∈ D.X) : arithmeticAction γ.1 x ∈ D.X := TorCondition.aevalMemO (((L.canonicalHeights D 3).1 _).1 γ.2).1 h
theorem arithmeticActionEqPow_2 (γ : D.subMembership 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) :
    C.θ 3 (arithmeticAction γ.1 x) c₀ ≠ 0 ∧ totalDegreeEqAeval (C.θ 3) c₀ (arithmeticAction γ.1 x) = totalDegreeEqAeval (C.θ 3) c₀ x := by
  obtain ⟨s, s0, e⟩ := ((powIdentity_2 C).sep x h _ (arithmeticActionMembership_3 γ h)).2 ⟨γ, γ.2, rfl⟩
  exact ⟨e ▸ mul_ne_zero s0 h0, funext fun c => by rw [totalDegreeEqAeval, e]; exact mul_div_mul_left _ _ s0⟩
theorem intermediateFieldIdentity_7 {y : MatrixMvPolynomialCondition D.n ℝ} (h : x ∈ D.X) (h' : y ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) (h1 : C.θ 3 y c₀ ≠ 0)
    (e : totalDegreeEqAeval (C.θ 3) c₀ x = totalDegreeEqAeval (C.θ 3) c₀ y) : ∃ γ : D.subMembership 3, y = arithmeticAction γ.1 x :=
  let ⟨γ, a, b⟩ := ((powIdentity_2 C).sep x h y h').1 ⟨_, div_ne_zero h1 h0, funext fun c =>
    ((div_eq_iff h1).1 (congrFun e c).symm).trans (by rw [totalDegreeEqAeval, Pi.smul_apply, smul_eq_mul]; ring)⟩
  ⟨⟨γ, a⟩, b⟩
theorem arithmeticActionIdentity_129 (γ : D.subMembership 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) : Λ.U c₀ (arithmeticAction γ.1 x) = Λ.mapDomainEqDegree (Λ.ι γ)⁻¹ (Λ.U c₀ x) :=
  funext fun a => (div_eq_div_iff (pow_ne_zero _ (arithmeticActionEqPow_2 γ h h0).1) (pow_ne_zero _ h0)).2 (by
    simpa using Λ.matrixEqExp γ x h a.1 ((Λ.ι γ)⁻¹.1 a.2) c₀)

theorem mvPolynomialIffValuation {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) :
    (∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧ ∀ U : Bool → Λ.A → E,
      (∀ g, ValuationSubmonoidCondition Λ U (O.comap ι) g ↔ ValuationSubmonoidCondition Λ (fun j => ι ∘ U j) O g) ∧
      ∀ v v' (ξ : Fin m → E) t, ConjugateOrCentralizeCase Λ v v' ξ U (O.comap ι) t ↔ ConjugateOrCentralizeCase Λ v v' (ι ∘ ξ) (fun j => ι ∘ U j) O t := by
  have k1Impl : ∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1 := fun z => (Valuation.isEquiv_of_val_le_one
    (v' := O.valuation.comap ι) fun x => ((O.comap ι).valuation_le_one_iff x).trans
      (O.valuation_le_one_iff (ι x)).symm).lt_one_iff_lt_one
  have k2Impl : ∀ (U : Bool → Λ.A → E) g, ValuationSubmonoidCondition Λ U (O.comap ι) g ↔ ValuationSubmonoidCondition Λ (fun j => ι ∘ U j) O g := fun U g =>
    forall_congr' fun a => (k1Impl _).trans (by rw [map_sub]; rfl)
  refine ⟨k1Impl, fun U => ⟨k2Impl U, fun v v' ξ t => ?_⟩⟩
  have k3 : ∀ (W : Λ.A → E) (P : MvPolynomial _ ℤ), aeval (Sum.elim (ι ∘ ξ) (ι ∘ W)) P = ι (aeval (Sum.elim ξ W) P) :=
    fun W P => by rw [← Sum.comp_elim]; exact (comp_aeval_apply _ ι.toIntAlgHom P).symm
  cases t
  · refine forall_congr' fun g => imp_congr_left (forall₂_congr fun P Q => ?_)
    rw [show Λ.mapDomainEqDegree g (ι ∘ U false) = ι ∘ Λ.mapDomainEqDegree g (U false) from rfl]
    simp only [k3, k1Impl, ← map_div₀, ← map_sub, map_eq_zero, ValuationSubring.mem_comap]
  exact exists_congr fun g => and_congr_left' (k2Impl U g)

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (submoduleInProof_26 g n m)} {Γ : Subgroup (submoduleAddSubmonoid g)} (h : MvPolynomialSubmoduleSubgroupData I ζ T ξ Y J R S Γ) {p : submoduleInProof_26 g n m}
include h
theorem castLeExpLeExp {Z : ℕ} (l : Y ≤ Z) : MvPolynomialSubmoduleSubgroupData I ζ T ξ Z J R S Γ :=
  have e : (Y : ℝ) ≤ Z := Nat.cast_le.2 l
  { h with
    nd := ⟨h.nd.1, ⟨h.nd.2.1.1.trans e, h.nd.2.1.2.trans (Real.exp_le_exp.2 e)⟩, h.nd.2.2.trans l⟩
    evalEqFderiv := ⟨h.evalEqFderiv.1, h.evalEqFderiv.2.1, fun w => (h.evalEqFderiv.2.2.1 w).imp fun _ => And.imp_left (·.trans e), h.evalEqFderiv.2.2.2⟩ }
theorem memOneMemMem (a : p ∈ S) : p.2.1 ∈ g.X := (h.evalEqFderiv.1.mem p a).2 1 Γ.one_mem
theorem submoduleIdentity_30 (a : p ∈ S) (γ : submoduleAddSubmonoid g) (j : Bool) :
    Λ.U I.c₀ (R.pt j (submoduleInProof_13 γ p.2.1)) = Λ.mapDomainEqDegree (Λ.ι (R.ρ j γ))⁻¹ (Λ.U I.c₀ (R.pt j p.2.1)) := by
  rw [(R.mem j _ (memOneMemMem h a)).2]
  exact arithmeticActionIdentity_129 _ ((h.pts p a).1.2 j).1 ((h.pts p a).1.2 j).2.1

end PureShimura.H.E
