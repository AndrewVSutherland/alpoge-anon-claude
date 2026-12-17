import P.PadicFrobeniusMethod.PadicCompleteAlgebras.ToWDiagonalPow
import P.PadicFrobeniusMethod.LocalFrobeniusData.MatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.subringInProof_3
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over DisjointRenamingCondition isAlgebraicIff)
variable {p d N M M' : ℕ} [Fact p.Prime] {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {α α' β β' : FlipCondition D.n ℚ} {e : padicAlgCl D 𝒞 p} {E E' Z Z' : subringInProof_4 e}
  {y : MatrixMvPolynomialCondition D.n ℝ} {b : MvPolynomialTotalDegreeCondition e (3 * M)} {b' : MvPolynomialTotalDegreeCondition e (3 * M')} {n n' : submoduleSystemCoprime e} {x : ℂ}
theorem subalgebraInProof_32 : ValuationSubmonoidCondition e.w E E' → subalgebraInProof_9 e.w.V E E' := fun ⟨_, u, _, r⟩ => r ▸ subalgebraInProof_71 (f := e.w.V.subtype) (fun w => w.2) u
theorem matrixMemExistsSingle_4 : TwoFamGenSymData e N α y → DenEqvCondition D D (p ^ (2 * N)) α ∧ matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 e.w 𝒞 y ∧ matrixInProof_10 p α ∈ existsSingle D p 3 :=
  fun ⟨v, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, o, _⟩ => ⟨h, subringMatrix_2 o, matrixMemExistsSingle h v⟩
theorem mulEqPow_9 (γ : ChevalleyGroups.TwoFamGenSymData e.H e.W) : n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N → ∃ m, n * m = (p : e.W) ^ (4 * N) • 1 ∧ m * n = (p : e.W) ^ (4 * N) • 1 := by
  rintro ⟨ν, g, ⟨h, -⟩, l, rfl⟩
  obtain ⟨g', -, a, b⟩ := γ.mulEqOne h
  obtain ⟨r, k⟩ : ∃ r, sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * diagonal r = (p : e.W) ^ (4 * N) • 1 := ⟨_, by
    rw [sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg diagonal (funext fun i => pow_mul_pow_sub _ (Int.toNat_le.2 ?_))
    have := abs_le.1 (l i)
    have := mul_le_mul_of_nonneg_left (abs_le.1 (singleEqAdd e.tosubmoduleInProof_7 i)).1 (Int.natCast_nonneg N)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    omega⟩
  exact ⟨g' * diagonal r, by rw [mul_assoc, ← mul_assoc g, a, one_mul, k], by
    rw [mul_assoc, ← mul_assoc _ _ g, sumSubDistribSubEqAddNegGt, commute_diagonal, ← sumSubDistribSubEqAddNegGt, k, smul_mul_assoc, one_mul, mul_smul_comm, b]⟩
theorem isUnitEqMul_3 (w : IsRegularIsAdicCompleteCondition p e.W) {m g ε : submoduleSystemCoprime e} (h : m * n = (p : e.W) ^ (4 * N) • 1) (u : IsUnit g) (c : affineHeightIdeal p (4 * N + 1) g ε) :
    ∃ k, IsUnit k ∧ n * ε = k * (n * g) := by
  choose r k using fun i j => Ideal.mem_span_singleton.1 (c i j)
  obtain ⟨g', a⟩ := u.exists_left_inv
  refine ⟨1 - (p : e.W) • (n * of r * g' * m), (isUnit_iff_isUnit_det _).2 (isUnitInProof_2 w.2 isUnit_one (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq.1 ?_))), ?_⟩
  · rw [RingHom.map_det, map_sub, map_one, map_one, show (Ideal.Quotient.mk _).mapMatrix ((p : e.W) • _) = 0 from Matrix.ext fun _ _ =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)), sub_zero, det_one]
  · rw [sub_mul, one_mul, smul_mul_assoc, mul_assoc _ m, ← mul_assoc m, h, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', a, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub, ← show g - ε = _ • of r from Matrix.ext k, sub_sub_cancel]
theorem isUnitEqMul_4 {m m' : submoduleSystemCoprime e} (h : n * m = (p : e.W) ^ N • 1) (h' : n' * m' = (p : e.W) ^ N • 1) (r : subalgebraInProof_9 e.w.V (padicIntDistinct e n) (padicIntDistinct e n')) :
    ∃ g, IsUnit g ∧ n' = g * n := by
  have t : ∀ {n n' m : submoduleSystemCoprime e} {k}, n * m = (p : e.W) ^ N • 1 → subalgebraInProof e.w.V k → padicIntDistinct e n' = k * padicIntDistinct e n → ∃ G, padicIntDistinct e G = k := fun {n n' m k} h u r => by
    have : k = ((p : ℂ) ^ N)⁻¹ • padicIntDistinct e (n' * m) := by
      rw [mulIdentity_33, r, mul_assoc, ← mulIdentity_33, h, powIdentity_354, oneIdentity_28, mul_smul_comm, mul_one, inv_smul_smul₀ (valuationBound_7 N)]
    exact ⟨of fun i j => ⟨⟨k i j, this ▸ mul_mem (inv_mem (pow_mem (natCast_mem e.K p) N)) ((n' * m) i j).1.2⟩, u i j⟩, rfl⟩
  obtain ⟨k, k', u, u', i, r⟩ := r
  obtain ⟨G', rfl⟩ := t h' u' (n' := n) (by rw [r, ← mul_assoc, i, one_mul])
  obtain ⟨G, rfl⟩ := t h u r
  rw [← mulIdentity_33] at i r
  exact ⟨G, .of_mul_eq_one G' (mul_eq_one_comm.1 (injectiveInProof_11 (i.trans oneIdentity_28.symm))), injectiveInProof_11 r⟩
variable (x α Z) in
def addSubgroupInProof_2 : Prop := ∃ β, PIntegralAutomorphism D p β ∧ ∃ M, M.Coprime p ∧ ∃ b ∈ e.𝒜 (3 * M), ∃ ξ E, b.subringInProof_3 ξ (algebraicIndependentEqZero (β * α) D.y₀) E ∧
  subalgebraInProof_9 e.w.V Z (x • (E * idealEqFinrank (β * α)))
theorem addSubgroupInProof_2.subringLinearMap (k : PIntegralAutomorphism D p β) : addSubgroupInProof_2 (β * α) Z x → addSubgroupInProof_2 α Z x := fun ⟨_, k', r⟩ => ⟨_, submoduleSystem_4 k' k, by rwa [mul_assoc]⟩
section
variable (h3 : 3 < p) (up : matrixInProof_3.LieFinrankCondition e.𝒜)
include h3 up
theorem existsSubringSubalgebra (c : M.Coprime p) (m : b ∈ e.𝒜 _) {ξ} (o : b.subringInProof_3 ξ y E) : ∃ a ∈ e.𝒜 3, ∃ x E', a.subringInProof_3 x y E' ∧ subalgebraInProof_9 e.w.V E E' := by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  have t := adjoinIff y
  obtain ⟨a, measureInProof_2, x, E', u⟩ := e.matrixInProof_50.cover 1 y (Nat.coprime_one_left p) (subringMatrix_2 o)
  obtain ⟨a', ma', x', η, g, ⟨F, u'⟩, rfl, w⟩ := up _ M l c a measureInProof_2 x y E' u
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.matrixInProof_50.meet _ a' ma' b m x' ξ y F E u' o
  have A := eIdentityCastOne h3 l l v u'' (t.symm ▸ u')
  have B := eIdentityCastOne h3 l l v' u'' (t.symm ▸ o)
  have B' := eIdentityCastOne h3 l dvd_rfl w u' (t.symm ▸ u)
  rw [singleIdentity_4, Matrix.mul_one] at A B B'
  exact ⟨a, measureInProof_2, _, E', u, (subalgebraInProof_32 B).symm.trans ((subalgebraInProof_32 A).trans (subalgebraInProof_32 B'))⟩
theorem addSubgroupInProof_2.submoduleEqM : addSubgroupInProof_2 α Z x → addSubgroupInProof_2 α Z' x → subalgebraInProof_9 e.w.V Z Z' := by
  rintro ⟨β, k, M, c, b, m, ξ, E, o, r⟩ ⟨β', k', M', c', b', m', finiteIndexInProof, E', o', r'⟩
  obtain ⟨a, measureInProof_2, _, F, u, s⟩ := existsSubringSubalgebra h3 up c m o
  obtain ⟨a', ma', _, F', u', s'⟩ := existsSubringSubalgebra h3 up c' m' o'
  obtain ⟨d, cd, h⟩ := submoduleSystem_4 k' (submoduleSystem_8 k)
  have q : β' * β⁻¹ * (β * α) = β' * α := by rw [mul_assoc, ← mul_assoc _ β, mulEqOne_2 k.choose_spec.2, one_mul]
  have := (s.trans ((subalgebraInProof_32 (yMembershipSubringMatrix h3 measureInProof_2 ma' cd h u (by rwa [← mulIdentity_6, q]))).trans (s'.symm.mul _))).mul (idealEqFinrank (β * α))
  rw [Matrix.mul_assoc, ← castEqMatrix, q] at this
  exact (r.trans (this.smul x)).trans r'.symm
end
def FlipClosedCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => (∀ N α y β β' α', TwoFamGenSymData e N α y → PIntegralAutomorphism D p β → PIntegralAutomorphism D p β' → α' * β = β' * α →
    DenEqvCondition D D (p ^ (2 * N)) α' → matrixInProof_3.Eqv p 3 α' 1 → TwoFamGenSymData e N α' (algebraicIndependentEqZero β y)) ∧
  ∀ N α β y, TwoFamGenSymData e N α (algebraicIndependentEqZero β y) → PIntegralAutomorphism D p β → ∃ β' α₀, PIntegralAutomorphism D p β' ∧ β' * α₀ = α * β ∧ TwoFamGenSymData e N α₀ y
theorem injectivePolynomial (existsSubalgebraIsAlgebraic : SubringComapIdentityCondition) (gp : AddSubgroupMatrixCondition) : FlipClosedCondition := submoduleAbsLeGt existsSubalgebraIsAlgebraic <| submoduleAbsLeGt gp <| langSilvermanConjectureCanonical fun D C p _ e _ h3 _ gp _ existsSubalgebraIsAlgebraic => by
  refine (fun h k => ⟨h, k h⟩ : _ → (_ → _) → _) (fun N α y β β' α' g k k' q h v => ?_) fun t N α β y g k => ?_
  · have c := Nat.coprime_one_left p
    have i := e.valuationLePow _ _ _ k.choose_spec.2 (matrixMemExistsSingle_4 g).2.1
    obtain ⟨a, m, ξ, E, o⟩ := e.matrixInProof_50.cover 1 _ c i
    obtain ⟨a', m', finiteIndexInProof, E', o'⟩ := e.matrixInProof_50.cover 1 _ c (e.valuationLePow _ _ _ h i)
    obtain ⟨U, x, x', Γ, f, z, s, rfl, rfl, t⟩ := existsSubalgebraIsAlgebraic N α y β β' α' g k k' q h 1 c a m a' m' ξ finiteIndexInProof E E' o o'
    exact ⟨v, 1, c, a, m, a', m', U, x, x', Γ, f, z, s, t⟩
  have h := (matrixMemExistsSingle_4 g).1
  have b := k.choose_spec.2
  obtain ⟨-, d, β', c, b', u⟩ := gp.2.2.1 _ (matrixMemSubgroupZMod (mulApplyOfRealAdd h b))
  have k' : PIntegralAutomorphism D p β' := ⟨d, c, b'⟩
  rw [matrixIdentity_45 b', ← matrixIdentity_17] at u
  have := t N α _ _ _ (β'⁻¹ * (α * β)) g (submoduleSystem_8 k) (submoduleSystem_8 k') (by rw [mul_assoc, mul_assoc, mulEqOne_3 b, mul_one])
    (existsCoprime e.w (mulApplyOfRealAdd (addIff b') (mulApplyOfRealAdd h b)) u (by
      rw [castEqMatrix, castEqMatrix, ← mul_smul_comm, ← smul_mul_assoc]
      exact (submoduleSystemSubalgebra _ (submoduleSystem_8 k')).mul ((subalgebraInProof_98 _ h).mul (submoduleSystemSubalgebra _ k))) (by
      rw [inv_eq_right_inv (ChevalleyGroups.Decompositions.mulEqOne_6 (mulEqOne_2 b') (ChevalleyGroups.Decompositions.mulEqOne_6 (mulEqOne_3 h) (mulEqOne_3 b))), castEqMatrix, castEqMatrix, ← smul_mul_assoc, ← mul_smul_comm]
      exact ((submoduleSystemSubalgebra _ (submoduleSystem_8 k)).mul (subalgebraInProof_98 _ (addIff h))).mul (submoduleSystemSubalgebra _ k'))) (eqvInProof_5 three_pos (by rw [matrixIdentity_22]; exact u.2.1))
  rw [← mulIdentity_6, mulEqOne_2 b, adjoinIff] at this
  exact ⟨β', _, k', by rw [← mul_assoc, mulEqOne_3 b', one_mul], this⟩
def EvalSubmoduleCondition_2 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ N E₀, SubmoduleMatrixCondition e E₀ → ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∃ α, TwoFamGenSymData e N α D.y₀ ∧ addSubgroupInProof_2 α (padicIntDistinct e n * E₀) (p ^ (2 * N))
theorem surjectiveMulVec (w : SubringCountableCondition) (mvPolynomialSubring : ProdSymCondition) (matrixInProof_23 : MatrixLiftCondition_2) (cn : IsUnitSubringCondition) (nb : mulIdentityEqMatrix) (integrableGt : EvalConditionCondition) (ge : SubfieldSubringCondition) (isHomogeneousIdentity : SubgroupEquivMatrixCondition) (tr : FlipClosedCondition) : EvalSubmoduleCondition_2 :=
  submoduleAbsLeGt matrixInProof_23 <| submoduleAbsLeGt (toE (toP cn)) <| submoduleAbsLeGt nb <| submoduleAbsLeGt integrableGt <| submoduleAbsLeGt ge <| submoduleAbsLeGt isHomogeneousIdentity <| submoduleAbsLeGt tr <| submoduleAbsLeGt (toE (toP matrixValuationSubring)) <|
    langSilvermanConjectureCanonical fun D C p _ e _ h3 _ K _ tr _ isHomogeneousIdentity _ ge _ integrableGt _ nb _ cn _ matrixInProof_23 N E₀ rtImpl n hn => by
  have c := Nat.coprime_one_left p
  have W := valuationSubringInProof_3 w e.toLoc
  obtain ⟨-, finrankEqSubmodule, -, hCardIdentity_7, -⟩ := w.2 p e.toLoc
  obtain ⟨-, -, -, ⟨i, ch, -⟩, -⟩ := e.oneLtLog.idealIdentity_2.2
  obtain ⟨a₀, m₀, mvPolynomialInProof_1018, F, finiteIndexInProof_14⟩ := e.matrixInProof_50.cover 1 _ c ⟨i, ch⟩
  obtain ⟨φ₀, l₀⟩ := (matrixInProof_23 _ a₀ m₀).1
  have t := (adjoinIff D.y₀).symm
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨F', o⟩, -, l, fl⟩ := e.matrixInProof_50.can _ a₀ m₀ φ₀ mvPolynomialInProof_1018 _ F l₀ finiteIndexInProof_14 (e.matrixInProof_50.hs _ a₀ m₀ φ₀ 1 1 mvPolynomialInProof_1018 F l₀ c botLtIdentity (t ▸ finiteIndexInProof_14))
  have ok := ((matrixInProof_23 _ a m).2 φ l).1
  obtain ⟨x₀, -, rfl, -⟩ := rtImpl.2 1 c a m 1 ξ F' submoduleSystem_7 (t ▸ o)
  obtain ⟨-, ⟨U, x, n1, n2Impl⟩, toNNRealSubmodule⟩ := nb 1 c a m
  obtain ⟨y, -⟩ := n2Impl e.W (.id _) x₀ finrankEqSubmodule.2 ⟨_, _, _, o, fun c _ => ⟨_, rfl, rfl⟩⟩
  obtain ⟨J, I, π, ⟨h1, h2, -, h4⟩, -, -⟩ := (toNNRealSubmodule U x n1).2.2 φ (4 * N + 1) l (mapDetIsRegularEq x ▸ (isUnitInProof_4 (singleEqAdd e.tosubmoduleInProof_7) a.aevalMemSubmodule_2 ok.wn fun i j h =>
    fl i j (by
      have := e.hH.2.2 i
      have := e.hH.2.2 j
      rw [Fin.lt_def]
      omega)).map x)
  have pt : ∀ {V : supportSup e} {𝒪}, V.MvPolynomialIsHomogeneousCondition_2 𝒪 → ¬ (p : V.S) ∣ 1 → ∃ z, z ∈ 𝒪 := fun h k => by_contra fun q => k (h 1 fun z _ o => (q ⟨z, o⟩).elim)
  have valuationIdentity_7 : ∀ {A : Type} [CommRing A], (idealValuationSubring p A).IsPrime → ¬ (p : A) ∣ 1 := fun h k =>
    h.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 k))
  obtain ⟨z₀, -⟩ := pt (mvPolynomialSubring p _ _ J W).2.2.2.1 fun k => valuationIdentity_7 W.2.2.1.isPrime (map_one y ▸ mapDvdIsSaturatedDvd y (h4 1 (by rwa [map_one])))
  obtain ⟨V₀, π₀, -, g1, g2, -⟩ := aevalIdentity_5 W mvPolynomialSubring finrankEqSubmodule.2 W.2.2.1.isPrime z₀
  have pl := fun U I => ((cn _ _ _ ok e.W rfl e.toRingHomSubtype U W hCardIdentity_7).2 (4 * N + 1) I).1
  obtain ⟨I₀, -, i1Impl, -⟩ := pl J I V₀ π₀ g1
  obtain ⟨a', κ, V, π', x', g, ⟨m', hExistsSingleMembership_2, s1, s2, fa⟩, complexDimension⟩ := ge N 1 c a m V₀ φ I₀ l (by rw [i1Impl, h2]; exact (n1.pull h1).pull g1) g2 n hn
  obtain ⟨I₁, -, j1Impl, j2Impl, -⟩ := pl V₀ I₀ V π' s1
  rw [← j1Impl, ← j2Impl] at fa
  obtain ⟨z, s, β, E, ε, hAddBoundIdentity, v, rfl, cp⟩ := pt (integrableGt _ E₀ rtImpl 1 c a m V φ I₁ l fa.nb.1 1 ⟨one_mem _, map_one e.toRingHomSubtype.mapMatrix⟩) (valuationIdentity_7 complexDimension)
  obtain ⟨α, y, -, t⟩ := (isHomogeneousIdentity 1 c a m a' m' N κ V _ x' _ fa).2.2.2.2.1 _ (ringHomCompAssocEq s)
  obtain ⟨γ, -, t⟩ := existsSubMembership_2 (fun _ => existsSingleNormNonneg hExistsSingleMembership_2) t v
  obtain ⟨-, t2, E₁, E', v₁, v₂, q⟩ := id t
  obtain ⟨β', α₀, k', r, valuationLtOne⟩ := tr.2 N _ β _
    ⟨matrixEqv dvd_rfl hExistsSingleMembership_2 t, 1, c, a, m, a', m', V, _, x', _, fa.continuousAtGt (isSymmInProof t2), z, s, monoInProof_7 (isSymmInProof t2) t⟩ hAddBoundIdentity
  refine ⟨α₀, valuationLtOne, β', k', 1, c, a', m', _, E', by rwa [r, mulIdentity_6], ?_⟩
  obtain ⟨n', -, a1⟩ := mulEqPow_9 (K _ e.W (isUnitComap e.w e.K.subtype)).1 hn
  obtain ⟨k, u, a2⟩ := isUnitEqMul_3 finrankEqSubmodule a1 (I₁.fr.1.1.1.map z.mapMatrix) cp
  rw [one_mul] at a2
  change _ = padicIntDistinct e (Matrix.map _ z) * E₁ at q
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, s, eIdentity_3 h3 dvd_rfl v₁ v, mul_assoc, mulIdentity_33, Matrix.mul_assoc] at q
  rw [r, castEqMatrix _ β, ← Matrix.mul_assoc E', ← Matrix.smul_mul, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc (padicIntDistinct e n), ← mulIdentity_33, a2, mulIdentity_33 k,
    Matrix.mul_assoc (padicIntDistinct e k)]
  exact ((subalgebraInProof_85 u).symm.trans (subalgebraInProof_85 (s2.1.map z.mapMatrix))).mul _

theorem valuationEqOne_15 (w : SubringCountableCondition) (existsCastSubmatrix : ValuationSubringIsHomogeneous) (rtImpl : LogHeightCondition) (grImpl : FinrankValuationConditionCondition) (up : MatrixCondition_50) (tr : FlipClosedCondition) (injectiveIdentity : EvalSubmoduleCondition_2) : SubringPullCondition_2 :=
  submoduleAbsLeGt (toE existsCastSubmatrix) <| submoduleAbsLeGt rtImpl <| submoduleAbsLeGt grImpl <| submoduleAbsLeGt up <| submoduleAbsLeGt tr <| submoduleAbsLeGt injectiveIdentity <| submoduleAbsLeGt (toE (toP matrixValuationSubring)) <|
    langSilvermanConjectureCanonical fun D C p _ e _ h3 _ K _ injectiveIdentity _ tr _ up _ grImpl _ ⟨E₀, rtImpl⟩ _ existsCastSubmatrix N β hAddBoundIdentity => by
  obtain ⟨-, finrankEqSubmodule, -⟩ := w.2 p e.toLoc
  obtain ⟨g1, s, sl, g2⟩ := existsCastSubmatrix N
  choose! A A1 A2 using injectiveIdentity N E₀ rtImpl
  obtain ⟨F, t, ht, f, rfl⟩ := rtImpl.1
  obtain ⟨S, hS⟩ := f.sec
  obtain ⟨t', -, tt⟩ := ChevalleyGroups.Decompositions.mulEqOne_12 ht
  have siImpl : ∀ n ∈ s, ∀ n' ∈ s, subalgebraInProof_9 e.w.V (padicIntDistinct e n * (t * padicIntDistinct e F)) (padicIntDistinct e n' * (t * padicIntDistinct e F)) → n = n' := fun n a n' a' r => by
    have := (r.mul (padicIntDistinct e S)).mul t'
    simp only [Matrix.mul_assoc _ _ (padicIntDistinct e S), finiteDimensionalAdjoin hS, mul_one, mul_assoc, tt] at this
    obtain ⟨_, b, -⟩ := mulEqPow_9 (K _ e.W (isUnitComap e.w e.K.subtype)).1 (sl a)
    obtain ⟨_, b', -⟩ := mulEqPow_9 (K _ e.W (isUnitComap e.w e.K.subtype)).1 (sl a')
    exact (g2 n' (sl a')).unique ⟨a, isUnitEqMul_4 b b' this⟩ ⟨a', 1, isUnit_one, (one_mul _).symm⟩
  have leCiSupBddAboveRangeLe : ∀ {x Z}, x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N → subalgebraInProof_9 e.w.V (padicIntDistinct e x * padicIntDistinct e F) Z → ∃ n : s, subalgebraInProof_9 e.w.V (padicIntDistinct e n.1 * padicIntDistinct e F) Z := fun a r => by
    obtain ⟨n, ⟨b, g, u, rfl⟩, -⟩ := g2 _ a
    rw [mulIdentity_33, Matrix.mul_assoc] at r
    exact ⟨⟨n, b⟩, (subalgebraInProof_85 u).trans r⟩
  have B : ∀ α, TwoFamGenSymData e N α D.y₀ → ∃ n : s, subalgebraInProof_9 e.w.V (padicIntDistinct e n.1 * padicIntDistinct e F) ((p : ℂ) ^ (2 * N) • (padicIntDistinct e F * idealEqFinrank α)) := fun α g => by
    obtain ⟨-, h1, j, j0Impl, h2⟩ := grImpl N α g
    obtain ⟨Γ, a, b, r⟩ := detLog hS f finrankEqSubmodule (K _ _ (isUnitComap e.w _)).2 (matrixMemExistsSingle_4 g).1 h1 j0Impl h2
    obtain ⟨x, c, k, u, q⟩ := g1 Γ a fun i j => by rw [b, sub_self]; exact zero_mem _
    rw [q, mulIdentity_33, Matrix.mul_assoc] at r
    exact leCiSupBddAboveRangeLe c ((subalgebraInProof_85 u.1).trans r)
  choose φ hφ using fun n : s => B _ (A1 n (sl n.2))
  have ijImpl : ∀ {d α} (n : s), DenEqvCondition D D d α → DisjointRenamingCondition e.w D α → matrixInProof_10 p α ∈ existsSingle D p 3 →
      subalgebraInProof_9 e.w.V (padicIntDistinct e (φ n).1 * padicIntDistinct e F) ((p : ℂ) ^ (2 * N) • (padicIntDistinct e F * idealEqFinrank α)) → ∃ γ ∈ D.subMembership 3, α = algebraMapIffMul γ * A n := fun n h o k r =>
    have g := A1 n (sl n.2)
    inj hS f h3 (matrixMemExistsSingle_4 g).1 h (grImpl N _ g).1 o (matrixMemExistsSingle_4 g).2.2 k (.overEqLift (valuationBound_7 _) ((hφ n).symm.trans r))
  have sj : Function.Surjective φ := Finite.surjective_of_injective fun n n' q => by
    have g := A1 n' (sl n'.2)
    obtain ⟨γ, m, z⟩ := ijImpl n (matrixMemExistsSingle_4 g).1 (grImpl N _ g).1 (matrixMemExistsSingle_4 g).2.2 (q ▸ hφ n')
    exact Subtype.ext (siImpl _ n.2 _ n'.2 ((A2 n (sl n.2)).submoduleEqM h3 up (.subringLinearMap (submoduleSystem_13 m) (z ▸ A2 n' (sl n'.2)))))
  refine ⟨fun α ⟨d, β₁, β', τ, h, cd, hb, hb', y, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18⟩ k v => ?_, fun α α' g g' M c b m M' c' b' m' ξ finiteIndexInProof E E' k o o' u q => ?_⟩
  · obtain ⟨q, ν, r, hr, l, z⟩ := f.ty1 N τ ⟨h, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩
    have hDelIdentity := coprimeOneLeftSucc f.del.1 f.del.2 N
    obtain ⟨n, a⟩ := leCiSupBddAboveRangeLe (x := r * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W) ⟨ν, r, ⟨ChevalleyGroups.gMembership hr.1, hr.2⟩, l, by
      obtain ⟨r, rfl⟩ := gEqDiagonal hr.1
      exact commute_diagonal _ _⟩ .reflImpl
    obtain ⟨n, rfl⟩ := sj n
    obtain ⟨γ, m, i⟩ := ijImpl n (mulApplyOfRealAdd powBoundInProof hDelIdentity.1) (mulVecMulVecSubmoduleSystem hDelIdentity.1 q hDelIdentity.2) (matrixIdentity_17 τ _ ▸ mulMemExistsSingle (matrixMemExistsSingle powBoundInProof oneMemPow.2.2.1) (N.rec
      (by rw [pow_zero, matrixIdentity_22]; exact oneMemExistsSingle) fun N ih => by
        rw [pow_succ, matrixIdentity_17]; exact mulMemExistsSingle ih (matrixMemExistsSingle e.oneLtLog.mulEqPow_2.1.choose_spec e.oneLtLog.mulEqPow_2.2.2.1))) (by rwa [z, mulIdentity_33 _ F])
    exact y ▸ tr.1 N _ _ β₁ _ α (A1 n (sl n.2)) ⟨d, cd, hb⟩ (submoduleSystem_4 ⟨d, cd, hb'⟩ (submoduleSystem_13 m)) (by rw [powBoundInProof_18, i, mul_assoc]) k v
  have T : ∀ {α M} {b : MvPolynomialTotalDegreeCondition e (3 * M)} {ξ E}, TwoFamGenSymData e N α (matrixInProof_3.algebraicIndependentEqZero β D.y₀) → M.Coprime p → b ∈ e.𝒜 _ → b.subringInProof_3 ξ (matrixInProof_3.algebraicIndependentEqZero α (matrixInProof_3.algebraicIndependentEqZero β D.y₀)) E →
      ∃ n ∈ s, ∃ β', PIntegralAutomorphism D p β' ∧ β' * A n = α * β ∧ subalgebraInProof_9 e.w.V (padicIntDistinct e n * (t * padicIntDistinct e F)) ((p : ℂ) ^ (2 * N) • (E * idealEqFinrank α * idealEqFinrank β)) :=
    fun {α M b ξ E} g c m o => by
      obtain ⟨β', α₀, k', r, g⟩ := tr.2 N α β _ g hAddBoundIdentity
      obtain ⟨n, a⟩ := B _ g
      obtain ⟨n, rfl⟩ := sj n
      obtain ⟨γ, l, rfl⟩ := ijImpl n (matrixMemExistsSingle_4 g).1 (grImpl N _ g).1 (matrixMemExistsSingle_4 g).2.2 a
      rw [← mul_assoc] at r
      have k := submoduleSystem_4 k' (submoduleSystem_13 l)
      exact ⟨n, n.2, _, k, r, (A2 n (sl n.2)).submoduleEqM h3 up ⟨_, k, M, c, b, m, ξ, E, by rwa [r, mulIdentity_6], by
        rw [r, castEqMatrix, Matrix.mul_assoc]; exact .reflImpl⟩⟩
  obtain ⟨n, a, β₁, k₁, r₁, s₁⟩ := T g c m o
  obtain ⟨n', a', β₂, k₂, r₂, s₂⟩ := T g' c' m' o'
  rw [q, Matrix.mul_assoc _ E] at s₂
  obtain rfl := siImpl n a n' a' ((s₁.trans (((subalgebraInProof_71 (f := e.w.V.subtype) (fun w => w.2) u).mul _).smul _)).trans s₂.symm)
  have h := (matrixMemExistsSingle_4 g).1
  have z : β₂ * β₁⁻¹ = α' * α⁻¹ := by
    rw [← mul_one (β₂ * β₁⁻¹), ← ChevalleyGroups.Decompositions.mulEqOne_6 (mulEqOne_3 h) (mulEqOne_3 hAddBoundIdentity.choose_spec.2), ← r₁, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc β₂,
      mulEqOne_2 k₁.choose_spec.2, mul_one, r₂, mul_assoc α', mulEqOne_3 hAddBoundIdentity.choose_spec.2, mul_one]
  obtain ⟨d, cd, i⟩ := submoduleSystem_4 k₂ (submoduleSystem_8 k₁)
  obtain ⟨γ, l, y⟩ := ratLog i cd three_pos (c3Impl h3) (by rw [z, matrixIdentity_17, ← matrixIdentity_45 h]; exact mulMemExistsSingle (matrixMemExistsSingle_4 g').2.2 (existsSingleMembership h3 (matrixMemExistsSingle_4 g).2.2))
  exact ⟨γ, l, (by rw [← y, z, mul_assoc, mulEqOne_2 h, mul_one] : α' = algebraMapIffMul γ * α)⟩
theorem ackMembership (w : SubringCountableCondition) (mvPolynomialSubring : ProdSymCondition) (matrixInProof_23 : MatrixLiftCondition_2) (gp : AddSubgroupMatrixCondition) (cn : IsUnitSubringCondition) (existsCastSubmatrix : ValuationSubringIsHomogeneous) (up : MatrixCondition_50) (nb : mulIdentityEqMatrix) (rtImpl : LogHeightCondition) (integrableGt : EvalConditionCondition) (isHomogeneousIdentity : SubgroupEquivMatrixCondition)
    (ge : SubfieldSubringCondition) (existsSubalgebraIsAlgebraic : SubringComapIdentityCondition) (grImpl : FinrankValuationConditionCondition) : SubringPullCondition_2 := valuationEqOne_15 w existsCastSubmatrix rtImpl grImpl up (injectivePolynomial existsSubalgebraIsAlgebraic gp) (surjectiveMulVec w mvPolynomialSubring matrixInProof_23 cn nb integrableGt ge isHomogeneousIdentity (injectivePolynomial existsSubalgebraIsAlgebraic gp))

end PureShimura.PadicEtaleCharts.subringInProof_3
