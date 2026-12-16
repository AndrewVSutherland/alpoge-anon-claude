import P.IntegralShimuraModels.IntegralLieConnections.CompAlgebraMapIterateFrobenius
import P.PureShimuraBounds.SpreadingOutSubrings.AwayOfNatLe
import P.SiegelModularVarieties.AnalyticZeroLoci.AtPrimeOptionEquivLeft

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.C.submoduleInProof_25
open Matrix MvPolynomial PureShimura PureShimura.IntegralLieConnections K K.P AckLeAckLtAckRightTheory
open matrixInProof_3 (DepTauCardDepData)
open Ideal.Quotient (mk)
attribute [local irreducible] finrankEqSubmodule
variable {c : Sc} {s : DepTauCardDepData} {σ τ B U U' : Type} [Fintype σ] [Fintype τ] [CommRing B] [CommRing U] [CommRing U'] {R m : ℕ} {ρ : σ → B}
  {P : RangeIsAlgClosedCondition B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {υ : τ → U} {φ : B →+* U} {J : Fin s.N → Fin s.N × Fin s.N}
  {S : Finset (FlipCondition s.N ℚ)}

variable (P φ) in
def evalCastRingHom_9 (y : Yv s → U) (z : Fin s.N → U) (Q : MvPolynomial (Fin s.N) ℤ) : U := eval z (constantCoeffEqAdd (Int.castRingHom U) (idealIdentity y) Q - map φ (P.τ Q))
theorem mapEvalMapSubEq (ψ : U →+* U') (y z Q) : ψ (evalCastRingHom_9 P φ y z Q) = evalCastRingHom_9 P (ψ.comp φ) (ψ ∘ y) (ψ ∘ z) Q := by
  rw [evalCastRingHom_9, map_eval, map_sub, mvPolynomialEqCastRingHom_3, MvPolynomial.map_map]; rfl
theorem aevalIdentity_750 (y z Q) : evalCastRingHom_9 P φ y z Q = aeval (idealIdentity y *ᵥ z) Q - ∑ e ∈ (P.τ Q).support, φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i := by
  rw [evalCastRingHom_9, map_sub, eval_map, eval₂_eq' φ, constantCoeffEqAdd, eval₂_comp_left, aeval_def]
  congr 2
  · exact RingHom.ext_int _ _
  · ext i; simp [mulVec, dotProduct]
theorem idealIdentityIdentity_16 (y : Yv s → U) (i j) : idealIdentity y i j = y (some (i, j)) := rfl
theorem isUnitInProof_86 {V : ValuationSubring ℂ} {p : ℕ} (hp : p.Prime) (v : V.valuation p < 1) {M : ℤ} (h : ¬(p : ℤ) ∣ M) : IsUnit (M : V) := by
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).map (Int.castRingHom V)
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u =>
    v.ne (by simpa using (V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right u)))
section
variable [r : mulIdentity c R 0] (smImpl : MatrixDerivationCondition s.L R)
include r smImpl
theorem boundRangeBound_2 : mulIdentity c s.N 0 := ⟨smImpl.1.trans r.le⟩
theorem mulIdentityNatAbs_2 (i j k) : mulIdentity c (s.L.c i j k).natAbs 0 := ⟨(Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (smImpl.2 i j k))).trans r.le⟩
variable [mulIdentity c (Fintype.card τ) 8] [mulIdentity c m 0]
theorem subringDet {g : FlipCondition s.N U} (h : ∀ i j, subringInProof c υ (g i j) 9) :
    (∀ i j, subringInProof c υ (MulSemiringActionCarrier J g i j) 15) ∧ subringInProof c υ (PureShimura.isKillingDistinct s.L U).det 20 ∧ subringInProof c υ (detIdealIdentity m J g) 25 := by
  have := boundRangeBound_2 (c := c) smImpl
  have := mulIdentityNatAbs_2 (c := c) smImpl
  have a (i j : Fin s.N) : subringInProof c υ (MulSemiringActionCarrier J g i j) 15 := by rw [MulSemiringActionCarrier, of_apply]; exact .subringLinearMap 15
  have b (i j : Fin s.N) : subringInProof c υ (PureShimura.isKillingDistinct s.L U i j) 15 := by
    rw [show PureShimura.isKillingDistinct s.L U i j = ∑ p : Fin s.N × Fin s.N, (s.L.c i p.1 p.2 : U) * s.L.c j p.2 p.1 by
      simp [PureShimura.isKillingDistinct, trace, mul_apply, Fintype.sum_prod_type]]
    exact .subringLinearMap 15
  exact ⟨a, .subringLinearMap 20, by rw [detIdealIdentity]; exact .subringLinearMap 25⟩
variable (pd : TotalDegreeCoeffCondition_3 R ρ P 𝒬) (hρ : ∀ i, subringInProof c υ (φ (ρ i)) 8) {n z : Fin s.N → U} {y : Yv s → U} (hy : ∀ j, subringInProof c υ (y j) 8)
include pd hρ
omit smImpl in
theorem subringInProof_414 {a : B} (h : AnalyticOnNhdBallMapsToKroneckerData R ρ a) : subringInProof c ρ a 8 ∧ subringInProof c υ (φ a) 9 := by
  obtain ⟨f, p, rfl⟩ := h
  have := subringInProof.logHeightLeFinrank_2 (c := c) (υ := ρ) (j := 8) (n := ⟨pd.1.1.trans (subgroupEquivEval c R 8)⟩) p
  exact ⟨this, this.ev φ hρ⟩
include hy
theorem subringInProof_417 (hn : ∀ b, subringInProof c υ (n b) 9) (i) : subringInProof c υ (aevalNeEval P m J φ n y i) 30 := by
  have := boundRangeBound_2 (c := c) smImpl
  have := mulIdentityNatAbs_2 (c := c) smImpl
  have := (subringDet (m := m) (J := J) (g := idealIdentity y) smImpl fun i j => (hy _).up).2.2
  have (i : Fin s.N) := (subringInProof_414 pd hρ (pd.2.2.1 i).1).2
  have (i j k : Fin s.N) := (subringInProof_414 pd hρ ((pd.2.2.1 i).2 j k)).2
  rcases i with _ | b | ⟨_ | i, p⟩
  · rw [aevalNeEval]; exact .subringLinearMap 30
  · rw [aevalNeEval]; exact .subringLinearMap 30
  all_goals
    simp only [aevalNeEval, Matrix.sub_apply, mul_apply, idealIdentity, of_apply, RangeIsAlgClosedCondition.ad, continuousInProof_2, PureShimura.ad, matrixMembership, diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Function.comp]
    exact .subringLinearMap 30
theorem subringInProof_375 (hz : ∀ b, subringInProof c υ (z b) 8) {Q} (q : Q ∈ 𝒬) (h : TotalDegreeCondition R Q) : subringInProof c υ (evalCastRingHom_9 P φ y z Q) 30 := by
  have := boundRangeBound_2 (c := c) smImpl
  have : subringInProof c υ (aeval (idealIdentity y *ᵥ z) Q) 13 := subringInProof.ev (.id U) (n := ⟨subgroupEquivEval c _ 12⟩) (.logHeightLeFinrank_2 (n := ⟨subgroupEquivEval c _ 12⟩) h) fun t => by
    simp only [RingHom.id_apply, mulVec, dotProduct, idealIdentity, of_apply]; exact .subringLinearMap 12
  have d := (pd.2.2.2 Q q).1.trans r.le
  have : mulIdentity c (P.τ Q).support.card 1 := ⟨(cardBound_8 (subgroupEquivEval c _ 0) d).trans (c.mulEqDiagonal 0 1)⟩
  have := subringInProof.mprInProof (c := c) (υ := υ) (t := (P.τ Q).support) (f := fun e => φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i) fun e u => by
    have := (subringInProof_414 pd hρ ((pd.2.2.2 Q q).2 e)).2
    have (i : Fin s.N) : mulIdentity c (e i) 0 := ⟨(monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ i).trans d)⟩
    exact .subringLinearMap 20
  rw [aevalIdentity_750]
  exact .subringLinearMap 30
theorem evalGtElim (h : aevalNeEval P m J φ n y = 0) {d : Derivation ℤ U U} (z : ∀ b, d (n b) = 0) {b a} (hd : ∀ j, d (φ (P.t j)) = if b = j then 1 else 0)
    (cn : addSubgroupLam P φ (idealIdentity y) d a) : (∀ i, subringInProof c υ (d (φ (ρ i))) 9) ∧ (∀ i, subringInProof c υ (a i) 30) ∧ ∀ j, subringInProof c υ (d (y j)) 50 := by
  have := boundRangeBound_2 (c := c) smImpl
  have := mulIdentityNatAbs_2 (c := c) smImpl
  have hg (i j : Fin s.N) : subringInProof c υ (idealIdentity y i j) 9 := (hy _).up
  obtain ⟨_, _, -⟩ := subringDet (m := m) (J := J) smImpl hg
  have (i : Fin s.N) := (subringInProof_414 pd hρ (pd.2.2.1 i).1).2
  have (i j : Fin s.N) := (subringInProof_414 pd hρ (((pd.2.1 b).2.2 i).2 j)).2
  have e1 : P.isIntegralToSubring φ d = (P.Γ b).map φ := by simp [RangeIsAlgClosedCondition.isIntegralToSubring, hd]
  have d1 (i : σ) : subringInProof c υ (d (φ (ρ i))) 9 := by
    rw [show d (φ (ρ i)) = φ (P.d b (ρ i)) by simp [cn.1 (ρ i), hd]]
    exact (subringInProof_414 pd hρ ((pd.2.1 b).2.1 i)).2
  have (i : Fin s.N) := subringInProof.aevalEqPolynomial φ (n := ⟨subgroupEquivEval c _ 9⟩) (subringInProof_414 pd hρ (pd.2.2.1 i).1).1.up (fun t => (hρ t).up) d d1
  have u : y none * detIdealIdentity m J (idealIdentity y) = 1 := sub_eq_zero.1 (congrFun h none)
  have d2 (i : Fin s.N) : subringInProof c υ (a i) 30 := by
    have e : a = (y none * (m * (2 * (PureShimura.isKillingDistinct s.L U).det) * (idealIdentity y).det)) • (MulSemiringActionCarrier J (idealIdentity y)).adjugate *ᵥ MulSemiringActionCarrier J (idealIdentity y) *ᵥ a := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, mul_assoc, mul_assoc _ (idealIdentity y).det, ← detIdealIdentity, u, one_smul]
    rw [e, mulIdentity_754 (mvPolynomialPolynomial_3 h) z cn, e1]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_apply, Matrix.map_apply, Pi.sub_apply, Function.comp, idealIdentityIdentity_16]
    exact .subringLinearMap 30
  have d3 (p : Fin s.N × Fin s.N) : subringInProof c υ (d (y (some p))) 40 := by
    rw [show d (y (some p)) = (PureShimura.ad s.L U a * idealIdentity y) p.1 p.2 - (idealIdentity y * P.isIntegralToSubring φ d) p.1 p.2 from
      congrFun₂ (eq_sub_of_add_eq cn.2) p.1 p.2, e1, mulEqSum_11]
    simp only [mul_apply, Matrix.map_apply]
    exact .subringLinearMap 40
  refine ⟨d1, d2, Option.forall.2 ⟨?_, fun p => (d3 p).up⟩⟩
  have : mulIdentity c (Fintype.card (Fin s.N × Fin s.N)) 8 := ⟨subgroupEquivEval c _ 8⟩
  have : subringInProof c υ (d (detIdealIdentity m J (idealIdentity y))) 44 := subringInProof.aevalEqPolynomial (x := fun p => y (some p)) (.id U) (n := ⟨subgroupEquivEval c _ 40⟩)
    (subringDet (g := idealIdentity y) smImpl fun i j => (subringInProof.existsArithmeticAbelianHeights (υ := fun p => y (some p)) (i, j)).up).2.2.up (fun t => (hy _).up) d d3
  rw [d.leibniz_of_mul_eq_one u, smul_eq_mul]
  exact .subringLinearMap 50
end
theorem elimCast {N : ℕ} (g : ContainsSpecialLinearImpl N) (l : R ≤ N) (smImpl : MatrixDerivationCondition s.L R) (pd : TotalDegreeCoeffCondition_3 R ρ P 𝒬) (ε : τ ≃ σ ⊕ Yv s) {n : Fin s.N → ℕ} (hn : ∀ b, n b ≤ N) :
    MatrixRootCondition (A 50 N) (Sum.elim (algebraMapIdeal P N J (.id B) (Nat.cast ∘ n) ∘ ρ) (derivationGtGt_2 P N J (.id B) (Nat.cast ∘ n)) ∘ ε) := by
  classical
  have : mulIdentity (sAImpl g) R 0 := ⟨l⟩
  have := boundRangeBound_2 (c := sAImpl g) smImpl
  have : mulIdentity (sAImpl g) (Fintype.card σ) 0 := ⟨pd.1.1.trans l⟩
  have : mulIdentity (sAImpl g) (Fintype.card τ) 8 := ⟨(Fintype.card_congr ε).trans_le (subgroupEquivEval _ _ 8)⟩
  have (b : Fin s.N) : mulIdentity (sAImpl g) (n b) 0 := ⟨hn b⟩
  have v (t) : subringInProof (sAImpl g) (Sum.elim (C ∘ ρ) X ∘ ε : _ → MvPolynomial (Yv s) B) (Sum.elim (C ∘ ρ) X t) 8 := ε.apply_symm_apply t ▸ .existsArithmeticAbelianHeights _
  choose f f1 f2 using fun i => (subringInProof_417 (m := N) (J := J) (φ := C.comp (.id B)) (n := C ∘ Nat.cast ∘ n) (y := X) smImpl pd
    (fun i => v (.inl i)) (fun j => v (.inr j)) (fun b => by simp only [Function.comp, map_natCast]; exact .subringLinearMap 9) i).toC
  refine ⟨subgroupEquivEval (sAImpl g) _ 50, eq_top_iff.2 fun a _ => ?_, ?_⟩
  · rw [ε.surjective.range_comp]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C a =>
      change algebraMapIdeal P N J (.id B) (Nat.cast ∘ n) a ∈ _
      refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (pd.1.2.1.ge (Subring.mem_top a)))
      exact Set.range_subset_iff.2 fun i => Subring.subset_closure ⟨.inl i, rfl⟩
    | add p q u w => exact add_mem (u trivial) (w trivial)
    | mul_X p j u => exact mul_mem (u trivial) (Subring.subset_closure ⟨.inr j, rfl⟩)
  obtain ⟨Z, hZImpl⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have supportEqUpdate : ElimCardValuationSubringCondition (A 50 N) fun ξ : τ → ℂ => Z (ξ ∘ ε.symm ∘ .inl) ∧ ∀ i, eval ξ (f i) = 0 := by
    have := (logDet.subringLinearMap (s := sAImpl g) (hZImpl ▸ pd.1.2.2 : ElimCardValuationSubringCondition R Z)).comp
    have := fun i => valuationSubringInProof.aevalEqEval (s := sAImpl g) (f1 i)
    exact mvPolynomialValuationSubring (sAImpl g) 50
  subst hZImpl
  convert supportEqUpdate using 2 with ξ
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.comp (algebraMapIdeal ..), funext fun i => by simp⟩, fun i => Eq.trans ?_ ((f2 i (x.comp (mk _))).symm.trans
      ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))).trans (map_zero x)))⟩
    exact congrArg (eval · (f i)) (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)
  · rintro ⟨⟨x, e⟩, h⟩
    have w : Sum.elim (x ∘ ρ) (ξ ∘ ε.symm ∘ .inr) ∘ ε = ξ := funext fun t => by
      rw [← e, ← Sum.comp_elim, ← Sum.comp_elim, Sum.elim_inl_inr]; simp
    generalize ξ ∘ ε.symm ∘ .inr = y at w
    have a : (eval₂Hom x y).comp C = x := RingHom.ext (eval₂Hom_C x y)
    have b : eval₂Hom x y ∘ X = y := funext (eval₂Hom_X' x y)
    obtain ⟨θ, rfl, rfl⟩ := aevalIdentity_23 (P := P) (m := N) (J := J) (φ := .id B) (n := Nat.cast ∘ n) (y := y) x (funext fun i => by
      have := (rowEqSum _ i).symm.trans (f2 i (eval₂Hom x y))
      rwa [← RingHom.comp_assoc, ← Function.comp_assoc, ← Function.comp_assoc _ _ ε, Sum.comp_elim, ← Function.comp_assoc _ _ ρ,
        ← RingHom.coe_comp, a, b, w, h] at this)
    exact ⟨θ, w.symm.trans (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)⟩
variable (g : ContainsSpecialLinearImpl R) (smImpl : MatrixDerivationCondition s.L R) (hQ : ∀ Q ∈ 𝒬, TotalDegreeCondition R Q)
include g smImpl hQ
theorem nz (h : ∀ δ ∈ S, ∀ i j, IsAlgebraicSubringCondition R (δ i j)) {p : ℕ} (l : A 4 R < p) (k : Type) [Field k] [CharP k p] : rootsInProof 𝒬 S k := fun δ d Q q e u => by
  have := boundRangeBound_2 (c := sAImpl g) smImpl
  have a : matrixInProof_9 ((sAImpl g).mvPolynomialInProof_3 2) (map (Int.castRingHom ℚ) Q) := matrixInProof_46 ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hQ Q q).1,
    fun m => by rw [coeff_map]; exact subringInProof_14 ((hQ Q q).2 m) (starIdentity g)⟩ (subgroupEquivEval _ R 2)
  have b := primePadicAlgCl_2.matrixAck (matrixInProof_46 (matrixBind (f := δ.map C *ᵥ X) (subgroupEquivEval _ _ 2) (subgroupEquivEval _ _ 2) (starIdentity ((sAImpl g).factorialBoundIdentity 2)) (fun t => matrixInProof_46 (matrixMonomial (subgroupEquivEval _ _ 1)
    fun j _ => matrixInProof_46 (matrixInProof_99 (subgroupEquivEval (sAImpl g) _ 0) (matrixMvPolynomial_4 (h δ d t j)) (matrixMvPolynomial_2 (starIdentity g) j) (starIdentity g)) ((sAImpl g).mulEqDiagonal 0 8)) ((sAImpl g).mulEqDiagonal 1 4)) a)
    ((sAImpl g).mulEqDiagonal 2 28)) (matrixInProof_46 a (sAImpl g).up) (starIdentity ((sAImpl g).factorialBoundIdentity 3))
  rw [show bind₁ _ _ = _ from (castRingHomEqMvPolynomial δ Q).symm] at b
  have := ((ForAllDataInProof.denIsIntegral _ _ (algebraMapIff_2 (Rat.castHom ℂ) ((matrixInProof_46 b ((sAImpl g).mulEqDiagonal 3 8)).2 e))).2.2.2.2.2.2 _ rfl).2
  exact Rat.num_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff k p _).1 u) (this.trans_lt (Int.ofNat_lt.2 l)))
variable (pd : TotalDegreeCoeffCondition_3 R ρ P 𝒬)
include pd
theorem existsMulIdentityCard : ∃ Φ : (Fin s.N → Fin s.N × Fin s.N) → ((σ → ℂ) × (Fin s.N → ℂ)) × (Yv s → ℂ) → Prop, (∀ J, ElimCardValuationSubringCondition (A 50 R) (Φ J)) ∧
    ∀ J ε n y, SubMatrixRelEqCases P J 𝒬 ε n y ↔ Φ J ((ε ∘ ρ, n), y) := by
  classical
  have := boundRangeBound_2 (c := sAImpl g) smImpl
  have : mulIdentity (sAImpl g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have : mulIdentity (sAImpl g) (Fintype.card (σ ⊕ Fin s.N ⊕ Yv s ⊕ Fin s.N)) 8 := ⟨subgroupEquivEval _ _ 8⟩
  have v := subringInProof.existsArithmeticAbelianHeights (c := sAImpl g) (υ := (Sum.elim (C ∘ ρ) X : _ → MvPolynomial (Fin s.N ⊕ Yv s ⊕ Fin s.N) B))
  choose f f1 f2 using fun J i => (subringInProof_417 (m := 1) (J := J) (φ := C) (n := X ∘ .inl) (y := X ∘ .inr ∘ .inl) smImpl pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => (v (.inr _)).up) i).toC
  choose e e1 e2 using fun Q : 𝒬 => (subringInProof_375 (φ := C) (z := X ∘ .inr ∘ .inr) (y := X ∘ .inr ∘ .inl) smImpl pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => v (.inr _)) Q.2 (hQ _ Q.2)).toC
  refine ⟨fun J p => ∀ z, (∀ i, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (f J i) = 0) ∧
    ∀ Q, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (e Q) = 0, fun J => ?_, fun J ε n y => ?_⟩
  · have := ForAllDataInProof.intermediateFieldInProof_11.sAImpl g
    have := fun i => valuationSubringInProof.aevalEqEval (s := sAImpl g) (f1 J i)
    have := fun Q => valuationSubringInProof.aevalEqEval (s := sAImpl g) (e1 Q)
    exact aMembership_2 (sAImpl g) 50
  have a (w : Fin s.N ⊕ Yv s ⊕ Fin s.N → ℂ) : (eval₂Hom ε w).comp C = ε ∧ eval₂Hom ε w ∘ X = w ∧
      Sum.elim (ε ∘ ρ) w = eval₂Hom ε w ∘ Sum.elim (C ∘ ρ) X :=
    ⟨RingHom.ext (eval₂Hom_C ε w), funext (eval₂Hom_X' ε w), funext fun t => by cases t <;> simp⟩
  simp only [(a _).2.2, ← f2, ← e2, rowEqSum, mapEvalMapSubEq, ← Function.comp_assoc, (a _).1, (a _).2.1]
  exact ⟨fun h z => ⟨congrFun h.1, fun Q => (congrArg (eval z) (sub_eq_zero.2 (h.2.2 Q Q.2))).trans (map_zero _)⟩,
    fun h => ⟨funext (h 0).1, (mvPolynomialPolynomial_3 (funext (h 0).1)).1, fun Q q => sub_eq_zero.1 (MvPolynomial.funext fun z =>
      ((h z).2 ⟨Q, q⟩).trans (map_zero _).symm)⟩⟩
variable (colLeSpan : ContainsSpecialLinearCardCondition) [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B] (hy : filterInProof_5 P 𝒬 S)
include colLeSpan hy
theorem subtypeBound : Ab (A 91 R) fun _ V => ∀ x : B →+* V, ∃ J, ∃ n : Fin s.N → ℕ, (∀ t, n t ≤ A 64 R) ∧ ∃ y, (∀ j, y j ∈ V) ∧
    SubMatrixRelEqCases P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨Φ, f1, f2⟩ := existsMulIdentityCard g smImpl hQ pd
  have := boundRangeBound_2 (c := sAImpl g) smImpl
  have : mulIdentity (sAImpl g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have f1 J := logDet.subringLinearMap (s := sAImpl g) (R := (sAImpl g).mvPolynomialInProof_3 50) (f1 J)
  obtain ⟨M, M0, h⟩ := valuationIdentity_6 hy (G := {n | ∀ t, n t ≤ A 64 R}) fun ε => by
    obtain ⟨J, b, b0Impl, h⟩ := charpolyIdentity hy ε
    have := ForAllDataInProof.intermediateFieldInProof_11.sAImpl g
    have := (f1 J).comp
    simp only [f2] at h ⊢
    exact ⟨J, normLePow colLeSpan ((sAImpl g).factorialBoundIdentity 60) (subgroupEquivEval _ _ 60) (subgroupEquivEval _ _ 60) (S := fun p => ∃ y, Φ J (p, y)) (aMembership_2 (sAImpl g) 60) b0Impl h⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have natDegreeBound : IntermediateFieldValuationSubring (A 90 R) fun V (_ : Unit) => ∀ ξ, Z ξ → (∀ i, ξ i ∈ V) → ∃ J, ∃ n : Fin s.N → Fin ((sAImpl g).mvPolynomialInProof_3 64 + 1), ∃ y, (∀ j, y j ∈ V) ∧
      Φ J ((ξ, fun t => (n t).1), y) := by
    have := ForAllDataInProof.intermediateFieldValuationSubring.sAImpl g
    have := (logDet.subringLinearMap (s := sAImpl g) (hZImpl ▸ pd.1.2.2 : ElimCardValuationSubringCondition R Z)).comapIffValuation.comp
    have := fun J => (f1 J).comapIffValuation.comp
    exact natDegreeBound (sAImpl g) 90
  subst hZImpl
  intro p hp l V v x
  obtain ⟨J, n, y, u, w⟩ := ForAllDataInProof.valuationEqOne_9 _ _ ((sAImpl g).factorialBoundIdentity 90) natDegreeBound (fun b => by
    obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (b + M.natAbs + 1)
    have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
    obtain ⟨V, v⟩ := Z.OptMemAlgebraicClosureIffTheory.surjectiveIffValuation (Int.castRingHom ℂ).injective_int (Ideal.span {(p : ℤ)})
    have v : V.valuation p < 1 := by simpa using (v p).2.2 (Ideal.mem_span_singleton_self _)
    refine ⟨p, hp, by omega, V, v, ?_⟩
    rintro _ ⟨x, rfl⟩ u
    obtain ⟨J, n, hn, y, u, w⟩ := h V (x.codRestrict V fun a => (Subring.closure_le (t := V.toSubring.comap x)).2
      (Set.range_subset_iff.2 u) (pd.1.2.1.ge trivial)) (isUnitInProof_86 hp v fun d => by
        have := Nat.le_of_dvd (Int.natAbs_pos.2 M0) (Int.natCast_dvd.1 d); omega)
    exact ⟨J, fun t => ⟨n t, Nat.lt_succ_of_le (hn t)⟩, y, u, (f2 ..).1 w⟩) p hp (((sAImpl g).up (j := 91)).trans_lt l) V v _ ⟨V.subtype.comp x, rfl⟩ fun i => (x _).2
  exact ⟨J, fun t => n t, fun t => Nat.le_of_lt_succ (n t).2, y, u, (f2 ..).2 w⟩
theorem sMemEval (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (ez : IntegralAffineCharts.SubmoduleSubalgebraMonoConditionData (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t)) {N p : ℕ} (inlInr_2 : 0 < N)
    (d : (A 91 R).factorial ∣ N) (hp : p.Prime) (u : ¬p ∣ N) (𝔪 : Ideal B) [𝔪.IsPrime] (h : (p : B) ∈ 𝔪) :
    ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : FlipCondition s.N U) (n : ℕ) (υ : Fin n → U) (q : Ideal U), subfieldInProof_2 s U ∧
      IsUnit (N : U) ∧ ι.Etale ∧ subsemiringDep P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ MatrixRootCondition (A 70 N) υ ∧ (∀ i, AnalyticOnNhdBallMapsToKroneckerData (A 70 N) υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → addSubgroupLam P ι g d a → (∀ i, AnalyticOnNhdBallMapsToKroneckerData (A 70 N) υ (d (υ i))) ∧ ∀ i, AnalyticOnNhdBallMapsToKroneckerData (A 70 N) υ (a i) := by
  obtain ⟨t, ht⟩ := (auImpl SiegelModularVarieties.F.AlgebraicNumbersImpl ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 s.m
  obtain ⟨ε, i⟩ := supIdentity ez R.factorial_ne_zero (ht.restrictScalars (RingHom.injective_int _))
  obtain ⟨V, v⟩ := Z.OptMemAlgebraicClosureIffTheory.surjectiveIffValuation i 𝔪
  have vp : V.valuation p < 1 := map_natCast ε p ▸ (v p).2.2 h
  have l := (Nat.self_le_factorial _).trans (Nat.le_of_dvd inlInr_2 d)
  have l' := (rBound_3 91 R).trans l
  have g' : ContainsSpecialLinearImpl N := g.trans l'
  obtain ⟨J, n, hn, y, y1Impl, y2⟩ := subtypeBound g smImpl hQ pd colLeSpan hy p hp (lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)) V vp
    (ε.codRestrict V fun a => (v a).1)
  obtain ⟨e, η, e1, e2, e3Impl, e4⟩ := comp (m := N) hy ez ((Nat.factorial_dvd_factorial (rBound_3 91 R)).trans d) _
    (Int.cast_natCast (R := V) N ▸ isUnitInProof_86 hp vp (mt Int.natCast_dvd_natCast.1 u)) y1Impl y2
  let κ := (Fintype.equivFin (σ ⊕ Yv s)).symm
  have primrecGtEncode := algebraMapLocalization_4 colLeSpan ((sAImpl g').factorialBoundIdentity 50) (elimCast (J := J) g' l' smImpl pd κ fun b => (hn b).trans (((sAImpl g).up (j := 91)).trans l)) e1
  have q := valueEqZero_522 (valueEqZero_682 P N J (.id B) (Nat.cast ∘ n)) (algebraMap _ (Localization.Away e))
  have w := isUnitSubfield (mvPolynomialPolynomial_3 q).2.2
  have : mulIdentity (sAImpl g') R 0 := ⟨l'⟩
  have := boundRangeBound_2 (c := sAImpl g') smImpl
  have : mulIdentity (sAImpl g') (Fintype.card σ) 0 := ⟨pd.1.1.trans l'⟩
  have : mulIdentity (sAImpl g') (Fintype.card (Fin (Fintype.card (σ ⊕ Yv s)))) 8 := ⟨subgroupEquivEval _ _ 8⟩
  have a (t) : subringInProof (sAImpl g') (algebraMap _ (Localization.Away e) ∘ Sum.elim (algebraMapIdeal P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (derivationGtGt_2 P N J (.id B) (Nat.cast ∘ n)) ∘ κ) (algebraMap _ _ (Sum.elim (algebraMapIdeal P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (derivationGtGt_2 P N J (.id B) (Nat.cast ∘ n)) t)) 8 := κ.apply_symm_apply t ▸ .existsArithmeticAbelianHeights _
  refine ⟨_, _, e2, _, _, _, _, (IsLocalRing.maximalIdeal V).comap η, w.2.1, w.1, IntegralAffineCharts.R.etaleInProof_2 (t2SpaceEqSource _ _ _ _ hy.ok)
    (RingHom.etale_algebraMap.2 (.of_isLocalizationAway e)), e4, inferInstance, ?_, primrecGtEncode, fun i => ((a (.inl i)).up (j := 69)).analyticAtIdentity,
    fun b d z o cn => ?_⟩
  · rw [Ideal.comap_comap, e3Impl]
    exact Ideal.ext fun b => (V.valuation_lt_one_iff _).trans (v b).2
  obtain ⟨d1, d2, d3⟩ := evalGtElim smImpl pd (fun i => a (.inl i)) (fun j => a (.inr j)) q (fun b => by simp) o cn
  refine ⟨fun i => subringInProof.analyticAtIdentity (c := sAImpl g') (j := 69) ?_, fun i => ((d2 i).up (j := 69)).analyticAtIdentity⟩
  obtain ⟨i | j, rfl⟩ := κ.symm.surjective i <;> simp only [Function.comp_apply (g := κ), Function.comp_apply (x := κ.symm _), κ.apply_symm_apply]
  exacts [(d1 i).up, (d3 j).up]
omit g smImpl hQ pd hy in
theorem isHomogeneousEqEval_3 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) {F : ℕ → ℕ} (grImpl : submoduleCompletion F) : SubsemiringDepAlgebraMapCondition (casesZero F) := fun R σ B _ _ _ _ ρ g primrecGtEncode s l H μ 𝒬 P sh ok pd ex ez N inlInr_2 d => by
  classical
  have : Algebra.FiniteType ℤ B := ⟨⟨Finset.univ.image ρ, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Algebra.adjoin_int, primrecGtEncode.2.1]; rfl⟩⟩
  obtain ⟨S, s1, s2⟩ := sh.out
  have hy : filterInProof_5 P 𝒬 S := ⟨ok, Ne.isUnit fun o => sh.hasFDerivAtIdentity.2.1.isKillingDistinct ((map_eq_zero (Rat.castHom ℂ)).1
    ((detIdentity_4 _ _).trans (sh.hasFDerivAtIdentity.1 ▸ o))), ex,
    fun ε g gi => mvPolynomialIdentity_314 P H 𝒬 sh.hasFDerivAtIdentity.1 sh.inv S s2 ε g gi (ex ε)⟩
  have d := (Nat.factorial_dvd_factorial (powBoundInProof_5 grImpl (j := 91) (n := 99) (by omega) R)).trans d
  have c := @sMemEval _ _ _ _ _ _ _ _ _ _ g sh.sz.1 sh.sz.2.2.2.2 pd colLeSpan _ _ _ hy auImpl ez N
  refine ⟨fun p e hp u he k _ _ _ x hx => ?_, fun 𝔪 h u => ?_⟩
  · have := RingHom.ker_isPrime x
    obtain ⟨U, _, _, ι, G, -, -, q, un, -, etaleLam, i, q1Impl, q2Impl, -⟩ := c inlInr_2 d hp u (RingHom.ker x)
      ((map_natCast x p).trans (CharP.cast_eq_zero k p))
    obtain ⟨y, rfl, -⟩ := IntegralAffineCharts.R.pts etaleLam x q1Impl q2Impl
    have l : A 91 R < p := lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)
    exact etaleEqPow hy hp he hx (subsemiringDep_22 i y) ⟨map_ofNat y 2 ▸ un.1.map y, detIdentity_4 s.L y ▸ un.2.map y⟩
      (nz g sh.sz.1 sh.sz.2.2.2.2 s1 (((sAImpl g).up (i := 4) (j := 91)).trans_lt l) k)
      (sh.hasFDerivAtIdentity.1 ▸ sh.lang p e k hp ((rBound_3 91 R).trans_lt l) he)
  let := Ideal.Quotient.field 𝔪
  obtain ⟨p, _⟩ := CharP.exists (B ⧸ 𝔪)
  obtain hp | rfl := CharP.char_is_prime_or_zero (B ⧸ 𝔪) p
  · have o : (p : B) ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans (CharP.cast_eq_zero _ p))
    obtain ⟨U, _, _, ι, G, n, υ, q, -, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5⟩ := c inlInr_2 d hp
      (fun v => u (𝔪.mem_of_dvd (Nat.cast_dvd_cast v) o)) 𝔪 o
    have l := powBoundInProof_5 grImpl (j := 70) (n := 99) (by omega) N
    have z {a : U} (h : AnalyticOnNhdBallMapsToKroneckerData (A 70 N) υ a) : AnalyticOnNhdBallMapsToKroneckerData (casesZero F N) υ a := h.imp fun _ h =>
      ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Int.ofNat_le.2 l)⟩, h.2⟩
    exact ⟨U, _, ‹_›, ι, G, n, υ, q, a1, a2, a3, a4Impl, ackBound_2, ⟨ackBound_3.1.trans l, ackBound_3.2.1, eqvAddSubmonoid ackBound_3.2.2 l⟩, fun i => z (a7 i),
      fun b d a o cn => (ackBound_5 b d a o cn).imp (fun h i => z (h i)) fun h i => z (h i)⟩
  · have := CharP.charP_to_charZero (B ⧸ 𝔪)
    have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P h => by
      rcases eq_or_ne P ⊥ with rfl | o
      · refine eq_bot_iff.2 fun x u => ?_
        have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 u x)
        exact show x = 0 by nlinarith [this.resolve_right (by nlinarith)]
      · have := h.isMaximal o
        exact Ideal.jacobson_eq_self_of_isMaximal
    have := finite_of_finite_type_of_isJacobsonRing ℤ (B ⧸ 𝔪)
    exact absurd (isField_of_isIntegral_of_isField (algebraMap ℤ (B ⧸ 𝔪)).injective_int (Field.toIsField _)) Int.not_isField

end PureShimuraBounds.C.submoduleInProof_25
