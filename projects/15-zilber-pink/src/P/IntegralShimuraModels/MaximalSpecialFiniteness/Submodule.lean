import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.MaximalSpecialFiniteness.MvPolynomialAlgebraicNumbers
import P.IntegralShimuraModels.MaximalSpecialFiniteness.SubmoduleMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P
open PureShimura.GradedRingModels Matrix
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open matrixInProof_3 (DenEqvCondition Eqv DimFinrankCondition isAlgebraicIff idealEqFinrank)
variable {Fs : ℕ → ℕ} {IsSymmSubCondition : EvenAevalIdentityValuationData}

theorem mvPolynomialAlgebraicNumbers_5 {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {C : D.BaseBaseIsAlgebraicYData} {M : ℕ} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} (hOne : One D 𝔱) (hM : 0 < M)
    (h3 : 3 ∣ M) (hIs : Is o 1 C M m) : m.DifferentiableExpCondition_2 ⊤ := by
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ AlgebraicNumbersImpl), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ AlgebraicNumbersImpl →ₐ[AlgebraicNumbersImpl] T.R) := by
    intro i
    refine mvPolynomialMembership_36 _ m.χ (fun w hw hmonImpl => ?_) i
    by_contra hw0
    obtain ⟨c, hc, algebraMapInProof_149⟩ := supportNeZero hOne hM h3 hIs w hw0 fun P hP => hw P hP
    have := hmonImpl c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (algebraMapInProof_149 i hi)) this
  choose N b hb using hns
  have hAevalEqBy : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A ⊤ ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    exact ⟨trivial, by simp⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), hAevalEqBy i c hc⟩ : m.A ⊤ ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl
theorem submoduleValuationBound (grImpl : PureShimuraBounds.submoduleCompletion Fs) (subtypeEqIdeal : PureShimuraBounds.M.FullCondition_2 Fs) : PureShimuraBounds.M.UltrafilterFilterCondition (PureShimuraBounds.casesZero Fs) IsSymmSubCondition := fun _ _ _ _ _ T _ m submoduleInProof_30 submoduleInProof_2 z =>
  PureShimuraBounds.M.withReducibleLeRfl_8 ((subtypeEqIdeal T m submoduleInProof_30 z.mvPolynomialIdentity_20.1).2.2 (mvPolynomialAlgebraicNumbers_5 submoduleInProof_2.1 z.toLexIdentity.1 z.toLexIdentity.2.1 z.is)) (grImpl.valuationBound 1)

theorem submoduleInProof_363 (grImpl : PureShimuraBounds.submoduleCompletion Fs) (psImpl : RangeAlgebraMapCondition) (matrixInProof_26 : BijOnClosedCondition) (ta : SubringMvPolynomialCondition_4) (sp : PureShimuraBounds.M.SubgroupSubmoduleCondition Fs) (it : PureShimuraBounds.M.ElimMatrixCondition Fs) (de : PureShimuraBounds.M.RationalPointAlgebraicNumbers_2 Fs IsSymmSubCondition)
    (mulIdentity_8 : PureShimuraBounds.M.SubsemiringDepMatrixCondition_3 Fs IsSymmSubCondition) (subtypeEqIdeal : PureShimuraBounds.M.FullCondition_2 Fs) (nb : PureShimuraBounds.M.mulIdentityEqMatrix Fs) : PureShimuraBounds.M.logHeightDistinct (PureShimuraBounds.casesZero Fs) IsSymmSubCondition := by
  classical
  intro D 𝔱 ρ C M T o m submoduleInProof_30 submoduleInProof_2 z
  have ch := grImpl.subMemSubmodule z.sd.1
  obtain ⟨M0, M3Impl, is, -⟩ := z.toLexIdentity
  have on := submoduleInProof_2.1
  have m0 := z.mvPolynomialIdentity_20.1
  obtain ⟨π, s, d, F, dl, -, sp⟩ := sp T m submoduleInProof_30 z.mvPolynomialIdentity_20
  have d2 := grImpl.mul (Fs submoduleInProof_30) (a := 2) (c := Fs submoduleInProof_30)
  obtain ⟨x, x1, xs, de⟩ := de D M T o m (Fs (Fs submoduleInProof_30)) z.withLpEqStar.up 𝔱 ρ submoduleInProof_2.up
  have x2Impl := xs.totalDegreeEqAeval
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 M3Impl is x x1
  have al : ∀ f, T.ev x f ∈ AlgebraicNumbersImpl := fun f => mem_algebraicClosure_iff.2 (((m.isIntegralInProof_2 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbersImpl fun a => m.powBoundInProof_5 (S := AlgebraicNumbersImpl.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ AlgebraicNumbersImpl by rw [AlgHom.commutes]; exact c.2) x2Impl a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, hS⟩ : ∃ S : Set T.X, S = {y | ∃ g, PureShimuraBounds.subalgebraInProof_3 (Fs (Fs (Fs submoduleInProof_30))) (o.mat g) ∧ Commute (o.mat g) (isAlgebraicIff ρ.ω) ∧ g • x = y} := ⟨_, rfl⟩
  have subgroupInProof_7 : ∀ y ∈ S, PureShimuraBounds.M.elimInProof_4 m (Fs (Fs (Fs (Fs (Fs submoduleInProof_30))))) y := fun y a => by
    obtain ⟨g, u, -, rfl⟩ := hS.le a
    exact ((subtypeEqIdeal T m (Fs (Fs (Fs (Fs submoduleInProof_30)))) m0.up).1 m g m0.up ((mulIdentity_8 (Fs (Fs (Fs submoduleInProof_30))) T D D o 1 M m z.withLpEqStar.up).1 D 1 M m g _ z.withLpEqStar.up u
      (by rw [mul_one, one_mul]))).2.2.1 x xs.up
  have it' := it T m (Fs (Fs (Fs (Fs (Fs submoduleInProof_30))))) m0.up (d + 2) (by omega) S subgroupInProof_7 fun f a k u =>
    de (d + 2) (by omega) f a k fun g b c => u _ (hS.ge ⟨g, b, c, rfl⟩)
  obtain ⟨K1, sp⟩ := sp (Fs (Fs (Fs (Fs (Fs submoduleInProof_30))))) (by omega)
  have e1 : ∀ g, PureShimuraBounds.subalgebraInProof_3 (Fs (Fs (Fs submoduleInProof_30))) (o.mat g) → DenEqvCondition D D (Fs (Fs (Fs (Fs submoduleInProof_30)))).factorial (o.mat g) := fun g a =>
    PureShimuraBounds.M.factorialInProof_2 grImpl (PureShimuraBounds.M.castLeMatrix z.sd) a ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec
  have e0 := (Fs (Fs (Fs (Fs submoduleInProof_30)))).factorial_pos
  have el := grImpl.cardEqAlgebraMap (Fs (Fs (Fs (Fs submoduleInProof_30)))) (a := (Fs (Fs (Fs (Fs submoduleInProof_30)))))
  generalize (Fs (Fs (Fs (Fs submoduleInProof_30)))).factorial = e at e0 e1 el
  have e2 : DenEqvCondition D D e (o.mat 1) := by
    have := denCastMul (subMembershipAddIff (one_mem (D.subMembership M))) e0
    rwa [one_mul, show isAlgebraicIff (1 : memPts D.n).1 = o.mat 1 from (Matrix.map_one _ Int.cast_zero Int.cast_one).trans (map_one _).symm] at this
  have e3Impl := grImpl.pow (Fs (Fs (Fs (Fs (Fs submoduleInProof_30))))) (a := e) (c := 2)
  refine ⟨e ^ 2, x, by omega, pow_pos e0 2, x1, xs.up, fun p hp n V h => ?_⟩
  obtain ⟨valuationLtOne, co⟩ := sp p hp (by omega) V h
  have cp := (subtypeEqIdeal T m submoduleInProof_30 m0).2.2 (mvPolynomialAlgebraicNumbers_5 on M0 M3Impl is) p hp (by omega) V h
  have i1Impl := it' p hp (by omega) V h
  have i2Impl := fun y a => (subgroupInProof_7 y a).mvPolynomialEqAeval p hp (by omega) V h
  have pt := xs.mvPolynomialEqAeval p hp (by omega) V h
  have nb := nb D 𝔱 ρ M submoduleInProof_30 z.sd submoduleInProof_2 z.mvPolynomialInProof_3 p hp (by omega) V h
  have G : TwoFamGenSymData m V p := ⟨hp, _, π, s, K1, valuationLtOne⟩
  have hMatIdentity_2 := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.subMembership g)
    fun γ a => (o.inj.2 _).2 ⟨1, subMembershipAddIff a⟩
  refine ⟨G, cp, pt, hMatIdentity_2, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, DenEqvCondition D D e (o.mat g) → Commute (o.mat g) (isAlgebraicIff ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ (Nat.coprime_of_lt_prime e0.ne' (by omega) hp).symm a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 l2Impl expLeNorm logLeMul addBound_3 using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => matrixInProof_26 T m m V p κ κ r r G G R R o.can.1 cp _ (hMatIdentity_2 _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := valuationEqOne_33 pt
      have q := mulIdentity_93 (t j) (δ j • x) i
      rw [expLeNorm, ← inv_inv (δ j), ← smulInvSmulMulIdentityEq] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (valuationIffCoeff.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (l2Impl j)) ⟨pt, (expLeNorm j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : FamImpl p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨expLeNorm j, fun i => addBound_3 i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨logLeMul j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, hcoordEach, NumberFieldLamCondition⟩ := co κ r R
  refine ⟨t, Φ, φ, fa, psImpl T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S hcoordEach (NumberFieldLamCondition 1) i1Impl fun y a =>
    ⟨i2Impl y a, fun i => hK _ ((subgroupInProof_7 y a).cardFactorial (by omega) i) ((i2Impl y a).1 i), fun j => ?_⟩⟩
  obtain ⟨g, g0Impl, g1, rfl⟩ := hS.le a
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 g g0Impl) g1)
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  simp [mul_smul, ← T.mvPolynomialNeAeval, (T.mvPolynomialNeAeval _ _ _).trans (expLeNorm j)]
end PureShimura.IntegralExpansions.P
