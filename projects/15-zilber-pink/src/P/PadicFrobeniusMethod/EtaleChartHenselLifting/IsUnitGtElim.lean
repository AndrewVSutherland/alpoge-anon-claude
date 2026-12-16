import P.PadicFrobeniusMethod.EtaleChartHenselLifting.Subring

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.N
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open MvPolynomial (eval₂Hom)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' L'' d : ℕ} {a : MvPolynomialTotalDegreeCondition e L} {b : MvPolynomialTotalDegreeCondition e L'} {c : MvPolynomialTotalDegreeCondition e L''}
  {α β : FlipCondition D.n ℚ} {T : supportSup e} (κ : X.submoduleSubmonoidEnd e)
include κ

theorem overGeneralLinearGroup (ha : a ∈ e.𝒜 L) (l : 3 ∣ L) {η g θ h} (o : Over c a η g α) (o' : Over a b θ h β) :
    Over c b (η.comp θ) (GeneralLinearGroup.map η h * g) (β * α) := by
  obtain ⟨φ, u⟩ := submoduleInProof_18.existsMatrixLift e ha
  rw [matrixInProof_3.Over, show (GeneralLinearGroup.map η h * g).1 = h.1.map η * g.1 from rfl]
  refine ⟨fun i => ?_, (X.matrixIff_15 e.tosubmoduleInProof_7).2 (mulEqSubmodule (kerRange (X.matrixIffOver o') η) (X.matrixIffOver o)), fun x => (one_smul _ _).trans
    (e.hH.2.1 ▸ (addMemIsUnitNonsingInvIff (aevalIdentity_7 (X.isUnitOneSmul o') η) (X.isUnitOneSmul o)).1.2 x), fun x y E h => ?_⟩
  · have := PureShimura.FrobeniusLifts.flatInProof_2 (X.prodIdentityMatrix o (.id _) φ i) (valuationBoundFlatMap (submoduleInProof_18.phiReplace e ha u) o' ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ η φ (.id _) (c.d i))
    rw [← e.hH.2.1, ← X.prodIdentity_3 (a := c) i]
    exact this
  · obtain ⟨F, F', u, u', v⟩ := o.2.2.2 x y E h
    obtain ⟨F'', w, w'⟩ := X.subringEqSubtype κ.submoduleSubgroup l o' u'
    rw [Nat.cast_one, one_smul] at v
    refine ⟨F, F'', u, mulIdentity_6 β α y ▸ w, ?_⟩
    rw [Nat.cast_one, one_smul, castEqMatrix, ← Matrix.mul_assoc, w', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
    exact congrArg (· * F) (Matrix.map_mul (f := e.w.V.subtype.comp x)).symm
theorem evalEqFderiv {M N : ℕ} {b : MvPolynomialTotalDegreeCondition e (3 * M)} (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 _) (countableMvPolynomial : M.Coprime p) (cd : d.Coprime p) (h : DenEqvCondition D D d β)
    (cN : N.Coprime p) (l : L ∣ 3 * N) (l' : M * d ^ 2 ∣ N) {ξ finiteIndexInProof y E E'} (o : a.subringInProof_3 (e.ι.comp ξ) y E) (o' : b.subringInProof_3 finiteIndexInProof (algebraicIndependentEqZero β y) E') :
    ∃ c ∈ e.𝒜 (3 * N), ∃ η g η' g', ∃ ζ : c.R →+* e.W, ∃ E₁, Over c a η g 1 ∧ Over c b η' g' β ∧ ζ.comp η = ξ ∧
      (e.ι.comp ζ).comp η' = finiteIndexInProof ∧ c.subringInProof_3 (e.ι.comp ζ) y E₁ := by
  obtain ⟨b₁, m₁, x₁, η₁, g₁, ⟨_, u₁⟩, rfl, o₁⟩ := e.matrixInProof_50.subringEqOver M d β y b hb finiteIndexInProof E' countableMvPolynomial cd h (X.yMembership o) o'
  obtain ⟨b₂, m₂, x₂, η₂, g₂, ⟨_, lamSubmodule⟩, rfl, o₂⟩ := e.matrixInProof_50.up _ N (mul_assoc 3 M _ ▸ mul_dvd_mul_left 3 l') cN b₁ m₁ _ y _ u₁
  obtain ⟨a₂, m₃, x₃, η₃, g₃, ⟨_, u₃⟩, t, curInProof⟩ := e.matrixInProof_50.up _ N l cN a ha _ y _ o
  obtain ⟨c, m, η, η', g, g', ζ, v, v', rfl, rfl, E₁, u⟩ := e.matrixInProof_50.meet _ a₂ m₃ b₂ m₂ _ _ y _ _ u₃ lamSubmodule
  have v := overGeneralLinearGroup κ m₃ (dvd_mul_right _ _) v curInProof
  have v' := overGeneralLinearGroup κ m₂ (dvd_mul_right _ _) v' (overGeneralLinearGroup κ m₁ ((dvd_mul_right _ _).mul_right _) o₂ o₁)
  simp only [mul_one] at v v'
  obtain ⟨ζ, rfl⟩ := κ.existsBasis m ha v t
  exact ⟨c, m, _, _, _, _, ζ, E₁, v, v', RingHom.ext fun f => injectiveInProof_9 _ (DFunLike.congr_fun t f), rfl, u⟩
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
theorem etaleLamEval : EtaleIdealCondition p η := intermediateFieldDiagonal ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ a.etaleLam ⟨b.aevalMemSubmodule_2, b.tendstoGtCompletion⟩ b.etaleLam a.dt (κ.arithmeticEqMvPolynomial ha hb o)
theorem evalGt_16 (e3Impl : IsHausdorffCondition) {x : a.R →+* T.S} {f : _ → a.R} (t : ∀ i, x (f i) = T.t i) : EtaleIdealCondition p (eval₂Hom T.j fun i => x (η (b.t i))) := by
  obtain ⟨-, δ, d1, -, d3⟩ := e3Impl p _ _ T (valuationSubringInProof_3 κ.elimBound _)
  have k : ∀ f : Fin e.s.m → a.R, (of fun i l => δ i (x (f l))) = (of fun i l => δ i (x (a.t l))) * x.mapMatrix (of fun j l => a.d j (f l)) :=
    fun f => Matrix.ext fun i l => (chartAtEqFderiv ha T.pad.2.toIsHausdorff x _ _).trans (by simp [Matrix.mul_apply])
  refine d3 _ ?_
  rw [k, det_mul, ← x.map_det]
  exact (isUnit_det_of_right_inverse ((k f).symm.trans (Matrix.ext fun i l => (congrArg _ (t l)).trans ((d1 i).2 l)))).mul
    ((κ.arithmeticEqMvPolynomial ha hb o).map x)
omit κ ha hb o

theorem isUnitGtElim (elimBound : SubringCountableCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (e3Impl : IsHausdorffCondition) : SubmoduleAdjoinCondition := (subfieldInProof_5 elimBound).mono fun {D _ p _} e κ M countableMvPolynomial a ha M' cM' b hb => by
  have w := valuationSubringInProof_3 elimBound e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨etaleLamEval κ ha hb o, (aevalIdentity_7 (X.isUnitOneSmul o) x).1, kerRange (X.matrixIffOver o) x,
    (submoduleInProof_18.existsMatrixLift e ha).elim fun _ l => valuationBoundFlatMap (submoduleInProof_18.phiReplace e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.matrixNat ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb hEdge u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.subringEqSubtype κ.submoduleSubgroup (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (countableMvPolynomial.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := evalEqFderiv κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, isSymmOneUnivIdentity, q⟩ := powIdentity_2 (W := e.W) toAffinePoint w.1 ⟨b.aevalMemSubmodule_2, b.tendstoGtCompletion⟩ b.etaleLam
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := toAffinePoint p _ _ U.S η w.1 ⟨c.aevalMemSubmodule_2, c.tendstoGtCompletion⟩ (etaleLamEval κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := toAffinePoint p _ _ B₁ π₀ w.1 V.pad ((e3Impl p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (isSymmOneUnivIdentity i)).symm.trans (hEdge.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => injectiveInProof_9 _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, zilberPinkConjectureEqToL, rfl⟩ := aevalIdentity_5 (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.jjImpl w₃).symm.trans s, o, o', hm, zilberPinkConjectureEqToL, ?_, ?_, evalGt_16 κ m m X.overInProof_6 e3Impl t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert evalGt_16 κ m hb o' e3Impl t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (hEdge.1 i))).symm

end PureShimura.PadicEtaleCharts.N
