import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.MaximalSpecialFiniteness.CenterInvariant

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.HeckeFrobenius.Lx
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3)
open AdelicGaloisAction (expSymIffCastRingHom expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4)
open PadicFrobenius.K (subMembershipLePow)
variable {D : Dt} {n M N Q R p j : ℕ} {γ β : memPts D.n} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {U U' : FlipCondition D.n ℤ}
theorem subringMonomialMembership_2 {b k : ℕ} {z : FlipCondition D.n ℂ} {a : Fin k → ℂ} {Y : Fin k → FlipCondition D.n ℤ} (ha : ∀ i, PureShimuraBounds.IsAlgebraicSubringCondition b (a i))
    (hY : ∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) (he : z = ∑ i, a i • idealEqFinrank (isAlgebraicIff (Y i))) :
    PureShimuraBounds.Ab b fun _ V => ∀ N (U : FlipCondition D.n ℤ), ElimZeroCondition N U → ∀ i j, (subringMonomial (torsionPoints_4 U) * z - z * subringMonomial (torsionPoints_4 U) : FlipCondition D.n ℂ) i j ∈ Dv V N := by
  replace he : z = ∑ t, a t • subringMonomial (torsionPoints_4 (Y t)) := he
  refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.haveIOfFiniteGt fun t => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem (ha t)) fun p V _ _ h N U c i j => ?_
  rw [he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact mulEqEval (h t) (subringMonomialMembership (c _ (hY t)) i j)
theorem existsReplaceContainsSpecialLinear {ℱ : ℕ → ℕ} (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ) {R : ℕ} (s₀ : PureShimuraBounds.mvPowerSeries_3 D R) :
    PureShimuraBounds.Ab (ℱ R) fun _ V => ∀ N (U : FlipCondition D.n ℤ), ElimZeroCondition N U → subgroupEquiv_3 V N U := by
  obtain ⟨e, subIdentity_4, -, -⟩ := epImpl D
  have ce := (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ofRealIdentity_6 subIdentity_4).map Complex.ofRealHom
  obtain ⟨al, k₀, a₀, Y₀, ha₀, hValuationIdentity_5, he₀⟩ := en D R e s₀ subIdentity_4
  replace he₀ : e.map Complex.ofRealHom = ∑ i, a₀ i • idealEqFinrank (isAlgebraicIff (Y₀ i)) := he₀
  refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (subringMonomialMembership_2 ha₀ hValuationIdentity_5 he₀) (PureShimuraBounds.M.haveIOfFiniteGt fun q : _ × _ => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem (c := e.map Complex.ofRealHom q.1 q.2) (al q.1 q.2)))
    fun p V _ _ ⟨a, b⟩ N U c x inlInProof toSubringInProof => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.xEqZero_2 D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ comapIdentity (e.col k)) (g := 0) ?_ i
    rw [L.mulVecDotProductEq, neg_eq_zero, ← mulVec_single_one]
    have := (subIdentity_4.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact toSubringInProof y h
    | zero => rw [show comapIdentity (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.valueEqZero, zero_mulVec]
    | add s t _ _ h h' => rw [show comapIdentity (s + t) = comapIdentity s + comapIdentity t from funext fun _ => Complex.ofReal_add _ _, L.addIdentity_2, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show comapIdentity (s • t) = (s : ℂ) • comapIdentity t from funext fun _ => Complex.ofReal_mul _ _, L.matrixMapSmulEq, smul_mulVec, h, smul_zero])
  have impMulDivCan := vMembership_18 (subringMonomialMemV U) inlInProof
  refine ⟨subringMonomial (torsionPoints_4 U) *ᵥ x - e.map Complex.ofRealHom *ᵥ subringMonomial (torsionPoints_4 U) *ᵥ x, fun i => sub_mem (impMulDivCan i) (vMembership_18 (fun i k => b (i, k)) impMulDivCan i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), Dt.ofRealIdentity_2, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ comapIdentity y = comapIdentity y from
      (L.comapIdentityEqOfReal e y).symm.trans (congrArg comapIdentity (subIdentity_4.1 y h)), sub_self]
  · have := neg_mem (sumMemUnivMem (a N U c) inlInProof i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (subringMonomial (torsionPoints_4 U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem equivFinSubmoduleSubfield {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (valuationLtOne : FinrankValuationConditionCondition) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) : PureShimuraBounds.M.ExpSymCoprimeCondition (PureShimuraBounds.casesZero ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, M3Impl, is, _, _⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule z₀.sd.1
  refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (existsReplaceContainsSpecialLinear epImpl en z₀.sd) (logLeNatAbs D C M T o m R z₀).2.1) fun p V hp _ ⟨cm, logLeNatAbs⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', submoduleSubfield_3, -⟩ := logLeNatAbs lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (matrixEqZero_4 D (linExpSym C) σ y y' u k).1
  have inlInr_2 := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have LatticeSubmoduleCondition : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 inlInr_2
  have intermediateFieldFrame := Nat.mul_pos M0 LatticeSubmoduleCondition
  have isUnitComap : ∀ {σ y y' u} R, C.SrcTgtCoreConditionToRData σ y y' u → 0 < R → p ^ j ∣ R → subgroupEquiv_3 V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => expSym_4 d (tendstoGtAtTop_2 D C _ _ _ _ k z c R r)
  have grpOverEqSpan := fun {γ β g g' f} => centerInvariant (γ := γ) (β := β) (g := g) (g' := g') (f := f) valuationLtOne is M0 M3Impl k a LatticeSubmoduleCondition
    (fun g γ h e => (l g).2 ⟨γ, intCard h, e⟩) submoduleSubfield_3.2.1
  have fx : ∀ f, Ψ f ∈ T.aevalEqU A ↔ f ∈ T.aevalEqU A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (gam is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (gam is).1 hg'
    obtain ⟨β, hβ, c⟩ := existsSubMembershipExpSym k intermediateFieldFrame M3Impl (Dvd.intro _ rfl) hγ
    obtain ⟨b, evalIdentity⟩ := matIdentity_4 o hβ
    have factorialBoundIdentity := mul_mem (inv_mem hg') ((gam is).2 ⟨β, hβ, evalIdentity⟩)
    obtain ⟨s, sAImpl, w⟩ := totalDegreeEqAeval_2 (g := g'⁻¹ * b) submoduleSubfield_3.1 submoduleSubfield_3.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [mulIdentity_26, ← grpOverEqSpan hγ hβ e evalIdentity c r fun s a => by
        rw [← mulIdentity_26, show s * g = g * (g⁻¹ * s * g) by group, mulIdentity_26, r (g⁻¹ * s * g) (submoduleSubfield_3.2.2.conj_mem' ⟨s, submoduleSubfield_3.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← mulIdentity_26, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (submoduleSubfield_3.2.1 sAImpl)) factorialBoundIdentity) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace sAImpl := (yEqX (γ := t) l (by rw [map_mul, evalIdentity, fderivIdentityMulNonsingInv_2, e', ← fderivIdentityMulNonsingInv_2, ← map_mul, inv_mul_cancel_left])).1 sAImpl
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.zModIdentity _ _ intermediateFieldFrame d).1
    replace c := expSym_2 (expSym_5 co expSym_3) (expSym_2 (expSym_4 d c) (expSym_5 expSym_3 (isSymmInProof co)))
    rw [e, e', show isAlgebraicIff _ * existsIsUnitFactorial γ = torsionPoints_4 _ from (map_mul torsionPoints_4 _ _).symm, show existsIsUnitFactorial γ' * isAlgebraicIff _ = torsionPoints_4 _ from (map_mul torsionPoints_4 _ _).symm]
    refine ⟨?_, addMemCardIdentity (torsionPoints_15 (expSym_4 (Dvd.intro_left _ rfl) c)) (torsionPoints_27 (isUnitComap _ k inlInr_2 (Dvd.intro_left _ rfl)) γ'.1 sAImpl.2)⟩
    choose Z hZImpl using expSym_2 (expSym_4 (Dvd.intro _ rfl) c) (expSym_5 (expSym_5 (expSym_3 (A := γ'.1))
      (expSym_4 (Dvd.intro_left _ rfl) (zModEqOne sAImpl.1))) expSym_3)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (hZImpl s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.idealMembership_2 f
    obtain ⟨A₂, o₂, f₂⟩ := T.idealMembership_2 (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q LatticeSubmoduleCondition
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := subMembershipLePow (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := existsSubMembershipExpSym k (Nat.mul_pos M0 q') M3Impl (Dvd.intro _ rfl) hM
    obtain ⟨b, evalIdentity⟩ := matIdentity_4 o hβ
    exact Ψ.injective ((centerInvariant valuationLtOne is M0 M3Impl k a q' (fun g γ h => hQ g γ (subMembershipLePow (Dvd.intro _ rfl) h)) inf_le_left hM hβ e evalIdentity c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, subringInProof_200 d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (isUnitComap _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, evalIdentity⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := subMembershipLePow (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := existsSubMembershipExpSym k' intermediateFieldFrame M3Impl (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := matIdentity_4 o hγ
    have := r g ((l g).2 ⟨γ, subringInProof_200 (Dvd.intro_left _ rfl) (wf.inv _ intermediateFieldFrame).1 c (isUnitComap _ k intermediateFieldFrame ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← grpOverEqSpan hγ hM eg e (expSym_29 (wf.inv _ intermediateFieldFrame).1 (wf.inv _ intermediateFieldFrame).2 c) r (this.symm ▸ r), this]
end PureShimura.HeckeFrobenius.Lx
