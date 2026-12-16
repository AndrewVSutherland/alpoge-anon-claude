import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.EvalZeroMapValZpowEqZpowVal
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PadicFrobenius (matrixInProof_24)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ Λ' : LtImpl l} {ν μ μ' η : Fin l → ℤ} {w : diagonalFMembershipDiagonal l}
theorem mapsToIdentity {α : Type} {N : ℕ} (φ : Fin N → α) {f : α → α} (i : Function.Injective f) (m : ∀ a, f (φ a) ∈ Set.range φ) (a) :
    f^[N.factorial] (φ a) = φ a := by
  classical
  have h : Set.MapsTo f (Set.range φ) (Set.range φ) := Set.forall_mem_range.2 m
  exact (h.coe_iterate_restrict ⟨_, a, rfl⟩ _).symm.trans (congrArg Subtype.val
    ((Function.isPeriodicPt_factorial_card_of_mem_periodicPts ((h.restrict_inj.2 i.injOn).mem_periodicPts ⟨_, a, rfl⟩)).trans_dvd
      (Nat.factorial_dvd_factorial ((Fintype.card_range_le φ).trans_eq (Fintype.card_fin N)))))
theorem oneIdentity_195 (σ : Std H) {ω : subalgebraEnd_2 l} (h : ∀ a, ω (H.wt a) = H.wt a) : ω = 1 := LinearMap.pi_ext' fun k => LinearMap.ext_ring (by
  obtain ⟨a, e⟩ := σ.base.1 k
  exact (e ▸ h a : ω (Pi.single k 1) = Pi.single k 1))
theorem aevalIdentity_3 {ω : subalgebraEnd_2 l} {e : ℕ} (e0 : 0 < e) (h : ω ^ e = 1) : ∃ χ, (∀ v, ω v ⬝ᵥ χ = v ⬝ᵥ χ) ∧
    ∀ μ, (∀ v, ω v ⬝ᵥ μ = v ⬝ᵥ μ) → ∀ a, H.wt a ⬝ᵥ χ = 0 → H.wt a ⬝ᵥ μ = 0 := by
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ : ∃ Ω, Ω = ∑ i ∈ Finset.range e, ω ^ i := ⟨_, rfl⟩
  obtain ⟨χ, a⟩ := gen (fun a : {a // Ω (H.wt a) ≠ 0} => Ω (H.wt a)) fun a => a.2
  have b : ∀ v, v ⬝ᵥ (fun k => Ω (Pi.single k 1) ⬝ᵥ χ) = Ω v ⬝ᵥ χ := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
  refine ⟨fun k => Ω (Pi.single k 1) ⬝ᵥ χ, fun v => ?_, fun μ c i d => ?_⟩
  · rw [b, b, ← Module.End.mul_apply, mvPowerSeriesPderiv, Finset.sum_mul]
    simp only [← pow_succ, toAdditiveInProof (ω ^ ·) (h.trans (pow_zero ω).symm)]
  have f : ∀ j v, (ω ^ j) v ⬝ᵥ μ = v ⬝ᵥ μ := fun j v => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, c, ih]
  have := congrArg (· ⬝ᵥ μ) (show Ω (H.wt i) = 0 from by_contra fun z => a ⟨i, z⟩ (b _ ▸ d))
  simpa [mvPowerSeriesPderiv, LinearMap.sum_apply, sum_dotProduct, f, e0.ne'] using this
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' u u' M : FlipCondition n R}
theorem mulIdentity_117 (γ : TwoFamGenSymData H R) (h : g ∈ G H Λ A) : g⁻¹ ∈ G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  let ⟨_, a, e⟩ := mulEqOne γ h; (inv_eq_right_inv e).symm ▸ ⟨a, e, mul_eq_one_comm.1 e⟩
theorem oneIdentity_15 {R' : Type} [CommRing R'] {Φ : Type} [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ) (e : g * g' = 1) :
    g.map φ * g'.map φ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero φ) (map_one φ)]
theorem overEqLift (e : g * g' = 1) (M : FlipCondition n R) : g * (g' * M) = M := by rw [← mul_assoc, e, one_mul]
theorem computableGtPow_5 (τ : R ≃+* R) (e : g * g' = 1) (h : ProjectiveVarietiesCondition H w (g' * g.map τ)) (j : ℕ) :
    ∀ a b, H.wt a ≠ (padicIntIffValuation w ^ j) (H.wt b) → (g' * g.map (τ ^ j : R ≃+* R)) a b = 0 := by
  induction j with
  | zero => exact fun a b f => (existsNeZeroInjective (mul_eq_one_comm.1 e) a b).trans (one_apply_ne fun z => f (by rw [z]; rfl))
  | succ j ih =>
    intro a b f
    rw [show g' * g.map (τ ^ (j + 1) : R ≃+* R) = g' * g.map τ * (g' * g.map (τ ^ j : R ≃+* R)).map τ by
      rw [Matrix.map_mul, mul_assoc, overEqLift (oneIdentity_15 τ e), pow_succ']; rfl, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases k : H.wt c = (padicIntIffValuation w ^ j) (H.wt b)
    · rw [h a c (by rw [k]; rwa [pow_succ'] at f), zero_mul]
    · rw [map_apply, ih c b k, map_zero, mul_zero]
theorem addIdentity_66 (γ : TwoFamGenSymData H R) {a b c : FlipCondition n R} (h : u ∈ mvPolynomialInProof_6 H Λ ⊤ η) (h' : u' ∈ mvPolynomialInProof_6 H Λ ⊤ η) (p : a ∈ G H (evalGt Λ η) ⊤)
    (q : b ∈ G H (evalGt Λ η) ⊤) (r : c ∈ G H (evalGt Λ η) ⊤) (t : R) (k : t • (a * u * b * u' * c) ∈ subringInProof_86 A) : t • (a * b * c) ∈ subringInProof_86 A := by
  obtain ⟨a1, a2, a3⟩ := mulIdentity_117 γ p
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := mulIdentity_117 γ (mul_mem p q)
  have s := gMemSubmodule (mul_mem (mul_mem p q) r)
  have := mulMemSubmodule (S'' := {v | v ⬝ᵥ η ≠ 0}) ((mvPolynomialIffSubmodule γ).1 (mul_mem (mulMemMvPolynomial_3 γ p a1 a2 h) (mulMemMvPolynomial_3 γ (mul_mem p q) b1Impl b2Impl h'))).2 s
    fun v f w f' => by simpa [add_dotProduct, (subalgebraIff.1 f').2] using f.2.ne'
  rw [sub_mul, one_mul, mul_assoc (a * u * _), mul_assoc (a * b * u'), overEqLift b3Impl, mul_assoc (a * u), mul_assoc a b u',
    mul_assoc a _ c, overEqLift a3, ← mul_assoc, ← mul_assoc] at this
  refine subringIff_6.2 fun i j => (eq_or_ne ((H.wt i - H.wt j) ⬝ᵥ η) 0).elim (fun z => ?_) fun z => ?_
  · rw [Matrix.smul_apply, ← sub_eq_zero.1 (this i j (not_not.2 z))]
    exact subringIff_6.1 k i j
  · rw [Matrix.smul_apply, s i j fun f => z f.2, smul_zero]
    exact zero_mem _
theorem zMembership (h : ProjectiveVarietiesCondition H w g) (e : g * g' = 1) (k : M ∈ submoduleInProof_7 H R (addSubgroupLam μ')) (d : ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ) : PadicFrobenius.AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g' * M * g) :=
  fun i j f => Matrix.mul_apply.trans (Finset.sum_eq_zero fun b _ => by
    by_cases p : H.wt b = w (H.wt j)
    · refine mul_eq_zero_of_left (Matrix.mul_apply.trans (Finset.sum_eq_zero fun a _ => ?_)) _
      by_cases q : H.wt i = w.symm (H.wt a)
      · refine mul_eq_zero_of_right _ (k a b fun z => f.not_ge ?_)
        rw [← d, ← d (H.wt i), q, w.apply_symm_apply, ← p, ← sub_nonneg, ← sub_dotProduct]
        exact z
      · rw [h.fderivIdentity e i a q, zero_mul]
    · rw [h b j p, mul_zero])
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring K} {ϖ : Kˣ} {g g' b t : FlipCondition n K} (γ : TopSubringTopEquivLeftInvEqRightData H O.toSubring)
include γ
theorem evalGtEqMul (η) (h : g ∈ G H Λ ⊤) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ η, ∃ m ∈ G H (evalGt Λ η) ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * m * k := by
  obtain ⟨ρ, a, b, -⟩ := γ.d.hasFDerivAtIdentity.refine η
  obtain ⟨u, u1, t, t1, k, k1Impl, rfl⟩ := γ.d.matrixEqSubmodule (fun i c _ => a i c) h
  obtain ⟨u, primrecGtUnpair, m, m1, rfl⟩ := (γ.map O.toSubring.subtype).d.toTwoFamGenSymData.mvPolynomialLeSubmonoid (Λ' := evalGt Λ η) (fun _ => subalgebraIff.1)
    (fun _ p q => subalgebraIff.2 ⟨p, q⟩) b u1
  exact ⟨u, primrecGtUnpair, _, mul_mem m1 (Decompositions.gMembership t1), k, k1Impl, by rw [mul_assoc u]⟩
theorem existsToSubringSubtype (h : g ∈ N H Λ O.toSubring) : ∃ w, ProjectiveVarietiesCondition H w g :=
  ((γ.map O.toSubring.subtype).d.gMemRangeFilter ⟨diffHj le_top h.1, h.2⟩).2.imp fun _ => And.left
variable (φ : MemToSubringFacToSubringData O ϖ)
include φ
theorem evalGtIdentity (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hb : ToMonoidHomUnderTheory.AddMonoidAlgebraCondition H Λ O.toSubring ϖ μ b) (h : g ∈ G H Λ ⊤)
    (k : g⁻¹ * b * g ∈ G H (evalGt Λ η) ⊤) : ∃ μ', submoduleSubmonoidEnd H (evalGt Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' ∧ (∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1) ∧
      ∃ s ∈ G H Λ O.toSubring, ∃ w, ProjectiveVarietiesCondition H w s ∧ ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ := by
  have δ := (γ.map O.toSubring.subtype).d.toTwoFamGenSymData
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := mulIdentity_117 δ h
  obtain ⟨u, u1, m, m1, y, y1Impl, e⟩ := evalGtEqMul γ η g1
  obtain ⟨u', primrecGtUnpair, wittVector⟩ := invInv δ u1
  obtain ⟨prodEqMul, maxLeMaxRightMap, modelInProof⟩ := mulIdentity_117 δ m1
  obtain ⟨y2, hRLeY, -⟩ := mulIdentity_117 δ y1Impl
  obtain ⟨μ', -, k1Impl, a1, k2Impl, a2, f⟩ := γ.d.toSubringMembership_3 φ (mul_mem (mul_mem prodEqMul k) m1)
  have le : ∀ {k}, k ∈ G H (evalGt Λ η) O.toSubring → k ∈ subringInProof_86 O.toSubring := mMemSubring γ
  have t1 : submoduleSubmonoidEnd H (evalGt Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' := by
    have := submoduleSubmonoidEnd.cjImpl φ δ prodEqMul modelInProof (((submoduleSubmonoidEnd.G (mulIdentity_117 δ a1).1).subalgebraGtMul (.finrankEqSubmodule μ')).addZeroSubmoduleMatrix (.G (mulIdentity_117 δ a2).1))
    rwa [f, mul_assoc k1Impl⁻¹, mul_assoc _ k2Impl, (mulIdentity_117 δ a2).2.1, mul_one, overEqLift (mulIdentity_117 δ a1).2.2, mul_assoc m⁻¹, overEqLift maxLeMaxRightMap, mul_assoc _ m,
      maxLeMaxRightMap, mul_one] at this
  obtain ⟨c1, b1Impl, c2, b2Impl, rfl⟩ := hb
  have t2 : ∀ i, -1 ≤ H.wt i ⬝ᵥ μ' := fun i => by
    have := subringIff_6.1 (addIdentity_66 (A := O.toSubring) δ primrecGtUnpair u1 (mul_mem (diffHj le_top a1) prodEqMul) k (mul_mem m1 (diffHj le_top a2)) ϖ.1 (by
      convert mul_mem (mul_mem (mul_mem (le a1) (mMemSubring γ (mul_mem y1Impl b1Impl))) (show ϖ.1 • H.finrankEqSubmodule μ ϖ ∈ _ from subringIff_6.2 fun i j => by
        rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, Matrix.smul_apply, diagonal_apply]
        split_ifs
        · rw [smul_eq_mul, ← Units.val_mul, ← _root_.zpow_one_add]
          exact (φ.pow _).2 (by have := abs_le.1 (c i); omega)
        · simp)) (mul_mem (mMemSubring γ (mul_mem b2Impl y2)) (le a2)) using 1
      have e' : ∀ M, g * (u * (m * M)) = y⁻¹ * M := fun M => by
        rw [← overEqLift g2 (y⁻¹ * M), e, mul_assoc, mul_assoc, overEqLift hRLeY]
      simp only [mul_assoc, e', mul_smul_comm, smul_mul_assoc]
      simp only [e, mul_assoc, overEqLift (mul_eq_one_comm.1 wittVector), overEqLift modelInProof])) i i
    rw [mul_assoc k1Impl, ← mul_assoc _ m, mul_assoc k1Impl, ← f, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      ← Units.val_mul, ← _root_.zpow_one_add, φ.pow] at this
    omega
  have t3Impl : ∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1 := fun i => abs_le.2 ⟨t2 i, by
    obtain ⟨j, e⟩ := topInProof γ.d.hasFDerivAtIdentity i
    have := t2 j
    rw [eqNegOfAddEqZeroRightNegDotProductEq e] at this
    omega⟩
  obtain ⟨ω, oneMemPow, powBoundInProof⟩ := existsCardStrongInductionOn (Λ' := Λ) γ.d.hasFDerivAtIdentity one_pos (subMemAddSubgroup φ γ (t1.mono fun _ a => a.1)
    (submoduleSubmonoidEnd.cjImpl φ δ h g2 (((submoduleSubmonoidEnd.G b1Impl).subalgebraGtMul (.finrankEqSubmodule μ)).addZeroSubmoduleMatrix (.G b2Impl)))) (fun i a => ⟨t3Impl i, fun _ => a⟩) (fun i _ => c i) (by simp)
  obtain ⟨s, s1, w, s2, s3Impl⟩ := existsExistsSubringTwo γ.x oneMemPow
  exact ⟨μ', t1, t3Impl, s, s1, w, s2, fun v => by rw [s3Impl, powBoundInProof]⟩
variable (τ : K →+* K) (i : ∀ a ∈ O.toSubring, τ a ∈ O.toSubring)
include i
theorem evalGtToSubring (f : Units.map τ ϖ = ϖ) (h : g ∈ G H Λ ⊤) (k : g⁻¹ * g.map τ ∈ G H (evalGt Λ η) ⊤) :
    submoduleSubmonoidEnd H (evalGt Λ η) O.toSubring ϖ (g⁻¹ * g.map τ) 0 := by
  have δ := (γ.map O.toSubring.subtype).d.toTwoFamGenSymData
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := mulIdentity_117 δ h
  obtain ⟨u, u1, m, m1, y, y1Impl, e⟩ := evalGtEqMul γ η g1
  obtain ⟨u', primrecGtUnpair, wittVector⟩ := invInv δ u1
  obtain ⟨prodEqMul, maxLeMaxRightMap, modelInProof⟩ := mulIdentity_117 δ m1
  obtain ⟨y2, hRLeY, -⟩ := mulIdentity_117 δ y1Impl
  have sizeInProof := supLeMaxBoundMem τ δ.two (A' := ⊤) (fun _ _ => trivial) m1
  obtain ⟨q, hq⟩ := submoduleSubmonoidEnd.ex φ m1
  have := (hq.addZeroSubmoduleMatrix (.G (γ.d.int (mul_mem (mul_mem prodEqMul k) sizeInProof) (subringIff_6 (A := O.toSubring).1 (by
    have := addIdentity_66 (A := O.toSubring) δ primrecGtUnpair (topMembership_2 τ δ.two u1) prodEqMul k sizeInProof 1 (by
      convert mul_mem (mMemSubring γ y1Impl) (mMemSubring γ (supLeMaxBoundMem τ δ.two i y2)) using 1
      rw [one_smul, ← overEqLift g2 y⁻¹, e]
      simp only [mul_assoc, hRLeY, mul_one, Matrix.map_mul, overEqLift (mul_eq_one_comm.1 wittVector), overEqLift modelInProof])
    rwa [one_smul] at this))))).mul ((f ▸ hq.map τ δ.two i).fderivIdentity δ (oneIdentity_15 τ maxLeMaxRightMap))
  rwa [add_neg_cancel, mul_assoc, mul_assoc, oneIdentity_15 τ maxLeMaxRightMap, mul_one, overEqLift maxLeMaxRightMap] at this
theorem subringMembership {u : Kˣ} (a : u ∈ O.toSubring.toSubmonoid.units) (f : Units.map τ ϖ = u * ϖ) (e : g * g' = 1) (c : b.map τ = b)
    (h : g' * g.map τ ∈ G H Λ O.toSubring) (m : ProjectiveVarietiesCondition H w (g' * g.map τ)) (ht : t ∈ T H O.toSubring)
    (d : g' * b * g = t * H.finrankEqSubmodule η ϖ) (v) : w v ⬝ᵥ η = v ⬝ᵥ η := by
  have δ := (γ.map O.toSubring.subtype).d.toTwoFamGenSymData
  obtain ⟨η', d'⟩ := evalIdentity_3 w η
  obtain ⟨t', t1, t2⟩ := Decompositions.mulEqOne_12 ht
  obtain ⟨h1, h2, -⟩ := mulIdentity_117 δ h
  have k := congrArg (fun M => t' * (g' * g.map τ * M.map τ * H.finrankEqSubmodule (-η) ϖ)) d
  simp only [Matrix.map_mul, c] at k
  rw [show (H.finrankEqSubmodule η ϖ).map τ = _ from mapMatrixEqUnits τ η ϖ, f, ← ofIsomorphicEquiv, mul_assoc (g'.map τ), mul_assoc g', overEqLift (oneIdentity_15 τ e), ← overEqLift e (g.map τ),
    ← mul_assoc b, ← mul_assoc g', ← mul_assoc g', d, overEqLift e, mul_assoc, m.finrankEqSubmodule (μ := -η') fun v => by
      rw [dotProduct_neg, dotProduct_neg, d'], mul_assoc t, overEqLift (mul_eq_one_comm.1 t2), ← mul_assoc, singleEqMul] at k
  simp only [mul_assoc, powIdentity_13, mul_one] at k
  have := mvPolynomialIdentity_48 φ γ.d.hasFDerivAtIdentity (q := η + -η') fun j => by
    have := Decompositions.aMembership_3 γ.d.two (mul_mem (mul_mem (Decompositions.gMembership t1) (mul_mem h (Decompositions.gMembership (mul_mem (maxBoundComapMem τ i ht) (submonoidSubsetClosureMem η a.1 a.2))))) h1) j j
    rwa [mul_assoc g', ← k, mul_assoc, h2, mul_one, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_apply_eq] at this
  rw [← d' v, add_neg_eq_zero.1 this]
end
end PureShimura.ChevalleyGroups.TwoValMulTheory
