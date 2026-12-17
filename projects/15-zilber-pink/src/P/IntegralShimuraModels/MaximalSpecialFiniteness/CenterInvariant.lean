import P.IntegralShimuraModels.AutomorphicGradedModel.MatDvdMul
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.Lx
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3)
open AdelicGaloisAction (expSymIffCastRingHom expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4)
open PadicFrobenius.K (subMembershipLePow)
variable {D : Dt} {n M N Q R p j : ℕ} {γ β : memPts D.n} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {U U' : FlipCondition D.n ℤ}

def ElimZeroCondition (N : ℕ) (U : FlipCondition D.n ℤ) : Prop := ∀ z : FlipCondition D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → expSym N (U * z) (z * U)
theorem subringMonomialMembership_3 {z : FlipCondition D.n ℂ} (a : ∀ i j, IsAlgebraic ℚ (z i j)) (c : GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.subalgebraMatrix D z) :
    PrimeValuationSubringCondition fun _ V => ∀ N (U : FlipCondition D.n ℤ), ElimZeroCondition N U → ∀ i j, (subringMonomial (torsionPoints_4 U) * z - z * subringMonomial (torsionPoints_4 U) : FlipCondition D.n ℂ) i j ∈ Dv V N := by
  let W := Submodule.span ℚ (Set.range fun q : _ × _ => z q.1 q.2)
  have : FiniteDimensional ℚ W := .span_of_finite ℚ (Set.finite_range _)
  let b := Module.finBasis ℚ W
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  choose d w _ d0 hw _ using fun k => AdelicGaloisAction.existsElimInl_2 (z.map (φ k)) (z.map (φ k))
  have d1 : ∀ k, (d k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.2 (d0 k).ne'
  have e : z = ∑ k, ((b k).1 / d k) • subringMonomial (torsionPoints_4 (w k)) := Matrix.ext fun i j => by
    have := congrArg Subtype.val (b.sum_repr ⟨z i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    rw [Matrix.sum_apply]
    refine this.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [show torsionPoints_4 (w k) = _ from hw k, ← b.coord_apply, ← show φ k (z i j) = _ from LinearMap.congr_fun (hφ k) ⟨z i j, _⟩]
    simp [Rat.smul_def]; field_simp [d1 k]
  have padicIntDistinct : ∀ k x, w k * ad D.L ℤ x = ad D.L ℤ x * w k := fun k x => PadicFrobenius.K.injectiveInProof_5 (show torsionPoints_4 _ = torsionPoints_4 _ by
    have := c (Int.cast ∘ x)
    rw [show ad D.L ℂ (Int.cast ∘ x) = (ad D.L ℤ x).map Int.cast from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]] at this
    rw [map_mul, map_mul, show torsionPoints_4 (w k) = _ from hw k, smul_mul_assoc, mul_smul_comm]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    have := congrArg (fun A => φ k (A i j)) this
    simp only [mul_apply, map_apply, mul_comm (z _ _), ← zsmul_eq_mul, map_sum, map_zsmul] at this
    simpa [mul_apply, mul_comm] using this.symm)
  refine impOnePos (haveIOfFiniteGt fun k => isFractionRingIsAlgebraicIffMem (c := (b k).1 / d k) (mem_algebraicClosure_iff.1 (div_mem ((Submodule.span_le
    (p := AlgebraicNumbersImpl.toSubalgebra.toSubmodule)).2 (by rintro _ ⟨q, rfl⟩; exact mem_algebraicClosure_iff.2 (a _ _)) (b k).2)
      (natCast_mem _ _)))) fun p V _ _ h N U k i j => ?_
  rw [e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact mulEqEval (h t) (subringMonomialMembership (k _ (padicIntDistinct t)) i j)
def subgroupEquiv_3 (V : ValuationSubring ℂ) (N : ℕ) (U : FlipCondition D.n ℤ) : Prop := ∀ x, (∀ i, x i ∈ V) → CutOutInWeightContainsSpecial D x → ∃ x', (∀ i, x' i ∈ V) ∧ CutOutInWeightContainsSpecial D x' ∧
  ∀ i, (subringMonomial (torsionPoints_4 U) *ᵥ x - x') i ∈ Dv V N
theorem comapIffValuation_2 (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (D : Dt) : PrimeValuationSubringCondition fun _ V => ∀ N (U : FlipCondition D.n ℤ), ElimZeroCondition N U → subgroupEquiv_3 V N U := by
  obtain ⟨e, subIdentity_4, al, -⟩ := epImpl D
  have ce := (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ofRealIdentity_6 subIdentity_4).map Complex.ofRealHom
  replace al : ∀ i j, IsAlgebraic ℚ (e.map Complex.ofRealHom i j) := fun i j => (al i j).algebraMap
  refine impOnePos (maxGt_3 (subringMonomialMembership_3 al ce) (haveIOfFiniteGt fun q : _ × _ => isFractionRingIsAlgebraicIffMem (al q.1 q.2))) fun p V _ _ ⟨a, b⟩ N U c x inlInProof toSubringInProof => ?_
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
theorem torsionPoints_27 (c : subgroupEquiv_3 v.V (p ^ j) U) (A : FlipCondition D.n ℤ) (h : subalgebraMvPolynomial v D j (torsionPoints_4 γ.1) 1) : subalgebraMvPolynomial v D j (torsionPoints_4 (A * γ.1 * U)) (torsionPoints_4 (A * U)) :=
  iffElimCondition.2 fun x inlInProof toSubringInProof => by
    obtain ⟨x', a, b, e⟩ := c x inlInProof toSubringInProof
    have := sumMemUnivMem_2 (subringMonomialMemV A) fun i => add_mem (sub_mem (sumMemUnivMem_2 (subringMonomialMemV γ.1) e i) (e i)) (subringMonomialMemPow.1 h x' a b i)
    convert this using 3
    simp only [map_mul, ← mulVec_mulVec, ← mulVec_sub]
    congr 1; ext i; simp only [mulVec_sub, Pi.sub_apply]; ring
theorem addMemCardIdentity {α β δ : FlipCondition D.n ℚ} (a : subalgebraMvPolynomial v D j α β) (b : subalgebraMvPolynomial v D j β δ) : subalgebraMvPolynomial v D j α δ := iffElimCondition.2 fun x m c i => by
  simpa using add_mem (iffElimCondition.1 a x m c i) (iffElimCondition.1 b x m c i)
abbrev cardIdentity_2 (N : ℕ) : FlipCondition n ℤ →+* FlipCondition n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem expSymIffCastRingHom_2 {A B : FlipCondition n ℤ} : expSym N A B ↔ cardIdentity_2 N A = cardIdentity_2 N B := expSymIffCastRingHom
theorem expSym_7 {A B U U' : FlipCondition n ℤ} (i : expSym N (U * U') 1) (c : expSym N (U * A) (B * U)) : expSym N B (U * A * U') := by
  rw [expSymIffCastRingHom_2] at *
  rw [map_mul, c, ← map_mul, mul_assoc, map_mul, i, map_one, mul_one]
theorem expSym_29 {A B U U' : FlipCondition n ℤ} (i : expSym N (U * U') 1) (i' : expSym N (U' * U) 1) (c : expSym N (U * A) (B * U)) : expSym N (U' * B) (A * U') := by
  have := expSym_7 i c
  rw [expSymIffCastRingHom_2] at *
  rw [map_mul, this, ← map_mul, mul_assoc, ← mul_assoc U', map_mul, i', map_one, one_mul]
theorem addIdentity_85 {A B U U' : FlipCondition n ℤ} (i : expSym N (U * U') 1) (c : expSym N (U * A) (B * U)) (a : expSym N A 1) : expSym N B 1 :=
  expSym_2 (expSym_7 i c) (expSym_2 (by simpa using expSym_5 (expSym_5 (expSym_3 (A := U)) a) (expSym_3 (A := U'))) i)
theorem subringInProof_200 (d : N * p ^ j ∣ R) (i : expSym R (U * U') 1) (c : expSym R (U * γ.1) (β.1 * U)) (k : subgroupEquiv_3 v.V (p ^ j) U') (b : β ∈ D.subMembership M)
    (a : γ ∈ mvPolynomialInProof_3 v D N j) : β ∈ mvPolynomialInProof_3 v D N j :=
  have d₁ := (Dvd.intro _ rfl).trans d; have d₂ := (Dvd.intro_left _ rfl).trans d
  ⟨subMembershipMembership_2 b (addIdentity_85 (expSym_4 d₁ i) (expSym_4 d₁ c) (zModEqOne a.1)),
    addMemCardIdentity (torsionPoints_15 (expSym_4 d₂ (expSym_7 i c))) (addMemCardIdentity (torsionPoints_27 k U a.2) (map_one torsionPoints_4 ▸ torsionPoints_15 (expSym_4 d₂ i)))⟩

variable {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {C : D.BaseBaseIsAlgebraicYData} {g g' : T.G} {A : Subgroup T.G} {f : T.R} {σ : ℂ ≃+* ℂ} {y y' : MatrixMvPolynomialCondition D.n ℝ}
  {u : ℕ → FlipCondition D.n ℤ} {Ψ : T.R ≃+* T.R}
theorem existsSubMembershipExpSym (k : C.SrcTgtCoreConditionToRData σ y y' u) (intermediateFieldFrame : 0 < R) (M3Impl : 3 ∣ M) (d : M ∣ R) (h : γ ∈ D.subMembership M) :
    ∃ β ∈ D.subMembership M, expSym R (u R * γ.1) (β.1 * u R) := by
  obtain ⟨⟨u', wf, -⟩, w, l, -⟩ := matrixEqZero_4 D (linExpSym C) σ y y' u k
  obtain ⟨z, v, n, c⟩ := (linExpSym C).tot R σ y y' u intermediateFieldFrame (M3Impl.trans d) k _ (C.wf _ _ _ _ (l γ (subMembershipLePow M3Impl h)).2).1
  obtain ⟨β, b, -, e⟩ := w γ (subMembershipLePow M3Impl h) z v n
  have := expSym_2 (expSym_5 (isSymmInProof c) expSym_3) (e R intermediateFieldFrame)
  exact ⟨β, subMembershipMembership_2 b (addIdentity_85 (expSym_4 d (wf.inv R intermediateFieldFrame).2) (expSym_4 d this) (zModEqOne h)), this⟩
theorem centerInvariant (valuationLtOne : FinrankValuationConditionCondition) (is : Is o 1 C M m) (M0 : 0 < M) (M3Impl : 3 ∣ M) (k : C.SrcTgtCoreConditionToRData σ y y' u) (a : ClosedAppSubAppData C o m M σ u Ψ) (q : 0 < Q)
    (hA : ∀ g, ∀ γ ∈ D.subMembership Q, o.mat g = isAlgebraicIff γ.1 → g ∈ A) (le : A ≤ m.Γ) (hγ : γ ∈ D.subMembership M) (hβ : β ∈ D.subMembership M) (e : o.mat g = existsIsUnitFactorial γ)
    (e' : o.mat g' = existsIsUnitFactorial β) (c : expSym (M * Q) (u (M * Q) * γ.1) (β.1 * u (M * Q))) (r : f ∈ T.aevalEqU A) (r' : T.ρ g f ∈ T.aevalEqU A) :
    Ψ (T.ρ g f) = T.ρ g' (Ψ f) := by
  have mv := a.2.2 Q A q hA
  have mvPolynomialSubring : ∀ (t : ℂˣ) x i, T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := fun t x i => (m.z1Impl i t x).trans (by rw [pow_one])
  have zzImpl : ∀ {x x'}, T.SubgroupEquivSubmoduleCondition σ Ψ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => fMembership_2 m i g (le a), a.2.1]
  have mvPolynomialInProof : ∀ x x' w, C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x') w → expSym (M * Q) (w (M * Q)) (u (M * Q)) →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.SubgroupEquivSubmoduleCondition σ Ψ A x x' := fun x x' w a b e => by
    obtain ⟨s, q⟩ := mv x x' w a b
    obtain ⟨I, n, -⟩ := m.imm x'
    obtain rfl : s = 1 := Units.ext ((mul_eq_right₀ (left_ne_zero_of_mul (map_mul (T.ev x') _ _ ▸ n))).1
      ((mvPolynomialSubring s x' _).symm.trans ((zzImpl q _).trans (e _).symm)))
    rwa [one_smul] at q
  have eg : ∀ g ∈ m.Γ, ∀ x i, T.ev (g • x) (m.z i) = T.ev x (m.z i) := fun g a x i => by rw [← T.algebraicNumbersIdentity g (m.z i) x, fMembership_2 m i g a]
  refine sub_eq_zero.1 ((valuationLtOne T).1 _ fun x' => ?_)
  obtain ⟨x', rfl⟩ := MulAction.surjective g' x'
  obtain ⟨_, w, n, b⟩ := AdelicGaloisAction.ShimuraDatumOperations.totImpMem matrixEqZero_4 (T := linExpSym C) k (Nat.mul_pos M0 q) (M3Impl.mul_right _) _ (o.im.1.le ⟨x', rfl⟩)
  obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' w n b
  have z1Impl : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [mvPolynomialSubring, ← zzImpl q i]
  rw [(o.im.2 x _).2 ⟨Units.map σ.symm.toMonoidHom s⁻¹, rfl⟩] at n
  generalize Units.map σ.symm.toMonoidHom s⁻¹ • x = x at n z1Impl
  rw [map_sub, T.algebraicNumbersIdentity, mvPolynomialInProof _ _ w n b z1Impl f r, mvPolynomialInProof (g • x) _ _ (by
    rw [arithmeticActionIdentity_60 e, arithmeticActionIdentity_60 e']; exact arithmeticActionGtMul ((matrixEqZero_4 _ (linExpSym C) _ _ _ _ n).2.2.1 γ (subMembershipLePow M3Impl hγ)).2 (subMembershipLePow M3Impl hβ)) (by
      rw [expSymIffCastRingHom_2] at b c ⊢
      rw [map_mul, map_mul, b, ← mul_assoc, ← map_mul, ← c, ← map_mul, mul_assoc, γ.mul_inv, mul_one]) (fun i => by
    rw [eg _ ((gam is).2 ⟨_, hγ, e⟩), eg _ ((gam is).2 ⟨_, hβ, e'⟩), z1Impl]) _ r', T.algebraicNumbersIdentity, sub_self]

theorem submoduleSubfieldSubgroup (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (valuationLtOne : FinrankValuationConditionCondition) (logLeNatAbs : SubmoduleCompletionCoprimeCondition) : ExpSymCoprimeCondition := fun D C M T o m M0 M3Impl is => by
  refine impOnePos (maxGt_3 (comapIffValuation_2 epImpl D) (logLeNatAbs D C M T o m M0 M3Impl is).2.1) fun p V hp _ ⟨cm, logLeNatAbs⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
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
