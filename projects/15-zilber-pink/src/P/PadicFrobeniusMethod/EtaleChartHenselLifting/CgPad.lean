import P.PadicFrobeniusMethod.EtaleChartHenselLifting.IsUnitGtElim

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.N
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K PadicFrobenius.A
open Dt hiding mk
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : PadEtaleLamMvPolynomialMvPowerData p W m} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {g g' G G' : FlipCondition n A}
theorem existsNotForallIdeal {ι : Type} [Fintype ι] (d : U.TrdegOverCondition) {𝒪 : ι → Set (U.S →+* W)} (h : U.MvPolynomialIsHomogeneousCondition_2 {z | ∃ i, z ∈ 𝒪 i}) : ∃ i, U.MvPolynomialIsHomogeneousCondition_2 (𝒪 i) := by
  by_contra! k
  simp only [PadEtaleLamMvPolynomialMvPowerData.MvPolynomialIsHomogeneousCondition_2, not_forall] at k
  choose f a b using k
  obtain ⟨i, -, t⟩ := Ideal.IsPrime.prod_mem_iff.1 (Ideal.mem_span_singleton.2 (h (∏ i, f i) fun z s ⟨i, o⟩ =>
    (a i z s o).trans (map_dvd z (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))))
  exact b i (Ideal.mem_span_singleton.1 t)
def existsEncArr (U : PadEtaleLamMvPolynomialMvPowerData p W m) {τ : Fin m → U.S} (h : EtaleIdealCondition p (eval₂Hom U.j τ)) : PadEtaleLamMvPolynomialMvPowerData p W m := ⟨U.S, U.j, τ, U.pad, h⟩
theorem hasSumGtMul (h : ∀ k j, H.wt k ⬝ᵥ μ ≠ 1 → H.wt j ⬝ᵥ μ = 1 → g' k j = 0) : coeffEqSum H μ (g * g') = coeffEqSum H μ g * coeffEqSum H μ g' := by
  refine (congrArg det (Matrix.ext fun i j => ?_)).trans (det_mul _ _)
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by rw [h k j k.2 j.2, mul_zero], add_zero]
  rfl
theorem isUnitIff_2 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (o : (p : A) = 0) (n : submoduleInProof_38 p H μ ⊤ G) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (u : IsUnit g.det) (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g')
    (u' : IsUnit g'.det) (h : G' * g = g' * G) : IsUnit (coeffEqSum H μ G) ↔ IsUnit (coeffEqSum H μ G') := by
  have k : ∀ {g g' : FlipCondition _ A}, AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g' → coeffEqSum H μ (g * g') = _ := fun f =>
    hasSumGtMul fun k j a b => f k j (b ▸ (abs_le.1 (w k)).2.lt_of_ne a)
  have v : ∀ {g : FlipCondition _ A}, AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g → IsUnit g.det → IsUnit (coeffEqSum H μ g) := fun f u => .of_mul_eq_one_right _ (by
    rw [← k f, nonsing_inv_mul _ u, coeffEqSum, submatrix_one _ Subtype.val_injective, det_one])
  obtain ⟨t, -, rfl⟩ := n
  have s := (k f).symm.trans ((congrArg _ h).trans (hasSumGtMul fun k j a _ => by
    have := (abs_le.1 (w k)).2
    rw [derivationSubmodule, diagonal_mul, o, zero_pow (by omega), zero_mul]))
  exact ⟨fun a => isUnit_of_mul_isUnit_left (s ▸ (v f' u').mul a :), fun a => isUnit_of_mul_isUnit_right (s ▸ a.mul (v f u) :)⟩
end

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : MvPolynomialTotalDegreeCondition e L} {b b' : MvPolynomialTotalDegreeCondition e L'} {c : MvPolynomialTotalDegreeCondition e L''}
  {α α' β β' : FlipCondition D.n ℚ} {U : supportSup e} {A : Type} [CommRing A] {y y' y'' : MatrixMvPolynomialCondition D.n ℝ} {k k' : FlipCondition D.n (expAevalIdentity p)} {E E' : subringInProof_4 e}
  {ξ : a.R →+* e.w.V} {finiteIndexInProof : a'.R →+* e.w.V} {Γ : FlipCondition e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} 
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
theorem xInProof_6 {x : a.R →+* A} {x' x'' s t} (h : dualNumber a b x x' s) (k : dualNumber b c x' x'' t) : dualNumber a c x x'' (t * s) :=
  fun φ φ' d => PureShimura.FrobeniusLifts.flatInProof_2 (h φ (.id _) d) (k _ φ' d)
theorem invEqLeftInvOfMulEqOne {x : a.R →+* A} {x'} (h : dualNumber a b x x' (g.1.map x)) : dualNumber b a x' x (g⁻¹.1.map x) :=
  fun φ φ' d => inv_eq_left_inv (X.mulEqOne_18 (g := g) x) ▸ nonsingInvMulMulNonsingInv (.of_mul_eq_one _ (X.mulEqOne_23 x)) (h φ' φ d)
theorem hint (h : DenEqvCondition D D (p ^ j) α) (q) : PosLinMonLinData q 1 (matrixInProof_10 p α) := (matrixInProof_229 h).mono (by rw [Nat.cast_pow, norm_pow, valuationIdentity_7 mvPolynomialIsHomogeneous, one_pow, inv_one])
variable (D j) in
theorem idealInclusion [NeZero L] : ∃ k : FlipCondition D.n (ZMod L) → FlipCondition D.n (expAevalIdentity p), ∀ α, DenEqvCondition D D (p ^ j) α → ∃ s, SubfieldCoprimeCondition L (matrixInProof_10 p α) (k s) :=
  ⟨fun s => matrixInProof_10 p (((p : ℚ) ^ j)⁻¹ • s.map fun v => ((v.val : ℤ) : ℚ)), fun α h => by
    obtain ⟨Z, z⟩ := (addIff_2.1 h).2.2.2.2.1
    refine ⟨Z.map Int.cast, matrixInProof_124 mvPolynomialIsHomogeneous ⟨j, Z.map (· / L), ?_⟩⟩
    rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)), ← Nat.cast_pow, ← z]
    ext i l
    simp only [SubgroupZModCondition.isAlgebraicIff, Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul, ZMod.val_intCast]
    exact_mod_cast sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm⟩
theorem arithmeticActionMemSubMembership (c : d.Coprime p) (h : DenEqvCondition D D d β) (h' : DenEqvCondition D D d β') : SingleLieSubalgebraCases e N α y → SingleLieSubalgebraCases e N (β' * α * β⁻¹) (algebraicIndependentEqZero β y) :=
  fun ⟨_, _, _, τ, w, r1, r2, addBound, zMod_4, hboundaryEq, hideal, baseInProof_2, baseInProof_4, hENNRealIdentity_3⟩ => ⟨_, _, _, τ, w, c.mul_left r1, mulApplyOfRealAdd h r2, mulApplyOfRealAdd h' addBound,
    by rw [zMod_4, mulIdentity_6], hboundaryEq, hideal, baseInProof_2, baseInProof_4, by rw [mul_assoc, ← mul_assoc β⁻¹, mulEqOne_2 h, one_mul, mul_assoc, hENNRealIdentity_3, mul_assoc]⟩
theorem existsY (t : ConstVarSaturationData e N a a' k α y ξ finiteIndexInProof Γ) (u : a.subringInProof_3 ξ y' E) (u' : a'.subringInProof_3 finiteIndexInProof y'' E') :
    ∃ β, y'' = algebraicIndependentEqZero β y' ∧ ConstVarSaturationData e N a a' k β y' ξ finiteIndexInProof Γ ∧ (SingleLieSubalgebraCases e N α y → SingleLieSubalgebraCases e N β y') := by
  obtain ⟨h, cg, F, F', v, v', t⟩ := t
  obtain ⟨γ, m, rfl, rfl⟩ := (X.subringIffEval v).1 u
  obtain ⟨γ', m', rfl, rfl⟩ := (X.subringIffEval v').1 u'
  have s : algebraicIndependentEqZero (algebraMapIffMul γ') (algebraicIndependentEqZero α y) = algebraicIndependentEqZero (algebraMapIffMul γ' * α * (algebraMapIffMul γ)⁻¹) (algebraicIndependentEqZero (algebraMapIffMul γ) y) := by rw [mulIdentity_6, X.yIdentity_18 (subMembershipAddIff m), mulIdentity_6]
  refine ⟨_, s, ⟨by simpa using mulApplyOfRealAdd (mulApplyOfRealAdd (subMembershipAddIff m') h) (addIff (subMembershipAddIff m)), expSym_2 ?_ cg, E, E', u, s ▸ u', ?_⟩,
    arithmeticActionMemSubMembership (Nat.coprime_one_left p) (subMembershipAddIff m) (subMembershipAddIff m')⟩
  · have := expSym_7 (fun q => (hint (p := p) h q).valuationIdentity_13 (matrixInProof_127 γ⁻¹)) (matrixInProof_200 m' mvPolynomialIsHomogeneous)
    rw [one_mul] at this
    have := expSym_2 this (mulSubZeroLeOne (hint h) (matrixInProof_200 (inv_mem m) mvPolynomialIsHomogeneous))
    rwa [mul_one, ← matrixIdentity_17, ← matrixIdentity_17, ← invEqRightInvMemPtsEq, ← mul_assoc] at this
  · refine X.eIdentity_10 (subMembershipAddIff m) ?_
    rw [Matrix.mul_assoc _ E, ← t, Matrix.smul_mul, Matrix.mul_assoc E', Matrix.mul_assoc E', ← castEqMatrix, ← castEqMatrix, mul_assoc,
      mulEqOne_2 (subMembershipAddIff m), mul_one]
variable (κ : X.submoduleSubmonoidEnd e) (expLeNorm : 3 ∣ L)
include κ expLeNorm
theorem eIdentitySubmoduleSubgroupEq (notBallCountable : PureShimura.E.SubfieldExplicitInequalities D) (t : ConstVarSaturationData e N a a' k α y ξ finiteIndexInProof Γ) (t' : ConstVarSaturationData e N a a' k' α' y ξ finiteIndexInProof Γ) (s : algebraicIndependentEqZero α y = algebraicIndependentEqZero α' y) : α = α' := by
  obtain ⟨-, -, F, F', v, v', t⟩ := t
  obtain ⟨-, -, _, _, u, u', t'⟩ := t'
  obtain rfl := X.eIdentity_6 κ.submoduleSubgroup expLeNorm u v
  obtain rfl := X.eIdentity_6 κ.submoduleSubgroup expLeNorm u' (s ▸ v')
  have t := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (mvPolynomialIsHomogeneous (p := p)).ne_zero)) (t.trans t'.symm)
  refine Matrix.ext fun i j => sub_eq_zero.1 (congrFun (notBallCountable (fun i => α i j - α' i j) fun y m => funext fun i => ?_) i)
  have := ((a'.fr _ _ _ v').2.1.2.2.1 (comapIdentity (isAdicCompleteIdeal fun i => α i j - α' i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, comapIdentity, isAdicCompleteIdeal, mul_sub, sub_eq_zero, Matrix.mul_apply] using congrFun₂ t r j) y m
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ i).trans (B.algebraMapIdentity_2 Complex.ofRealHom y ▸ congrFun this i))
theorem adjoinIffSingleIdentity (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (l : 3 ∣ L') (u : a.subringInProof_3 ξ y E) (u' : a'.subringInProof_3 finiteIndexInProof (algebraicIndependentEqZero α y) E')
    (t : ConstVarSaturationData e N b b' k α y (ξ.comp η) (finiteIndexInProof.comp η') Γ) (cg : SubfieldCoprimeCondition L (matrixInProof_10 p α) k') {Γ'} (s : Γ' = g'⁻¹.1.map finiteIndexInProof * (Γ * g.1.map ξ)) :
    ConstVarSaturationData e N a a' k' α y ξ finiteIndexInProof Γ' := by
  subst s
  obtain ⟨h, -, F, F', v, v', t⟩ := t
  obtain rfl := X.eIdentity_6 κ.submoduleSubgroup l (X.subringSubtype_2 κ.submoduleSubgroup expLeNorm o u) v
  obtain rfl := X.eIdentity_6 κ.submoduleSubgroup l (X.subringSubtype_2 κ.submoduleSubgroup expLeNorm o' u') v'
  refine ⟨h, cg, E, E', u, u', ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← t, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.map_mul, X.mulEqOne_18, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem matrixInProof_339 (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : DenEqvCondition D D d β) (h' : DenEqvCondition D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : DenEqvCondition D D (p ^ j) α) (r' : DenEqvCondition D D (p ^ j) (β' * α * β⁻¹)) (u : ConstVarSaturationData e N a a' k α' y ξ finiteIndexInProof Γ) (cg : SubfieldCoprimeCondition L (matrixInProof_10 p α) k) {Γ'}
    (s : Γ' = g'.1.map finiteIndexInProof * (Γ * g⁻¹.1.map ξ)) :
    ConstVarSaturationData e N b b' (matrixInProof_10 p (β' * α * β⁻¹)) (β' * α' * β⁻¹) (algebraicIndependentEqZero β y) (ξ.comp η) (finiteIndexInProof.comp η') Γ' := by
  subst s
  obtain ⟨k, cg', E, E', w, w', u⟩ := u
  obtain ⟨F, z, s⟩ := X.subringEqSubtype κ.submoduleSubgroup expLeNorm o w
  obtain ⟨F', z', s'⟩ := X.subringEqSubtype κ.submoduleSubgroup expLeNorm o' w'
  have cg := expSym_2 cg' (isSymmInProof cg)
  have lieLeNorm : ∀ γ, β * γ⁻¹ * β'⁻¹ = (β' * γ * β⁻¹)⁻¹ := fun γ => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_3 h), mul_assoc]
  have c1 := X.expSymIff_2 l h h' cg
  have c2 := X.expSymIff_2 l h' h (normIff_2.2 fun q => onePosOneMul (normIff_2.1 cg q) (norm_nonneg _) (matrixEqOne_8 k) (matrixEqOne_13 r)
    (hint (addIff k) q) (hint (addIff r) q))
  simp only [← matrixIdentity_17] at c1
  simp only [← matrixIdentity_17, lieLeNorm] at c2
  refine ⟨X.existsCoprime (mul_right_comm d _ d ▸ mulApplyOfRealAdd (mulApplyOfRealAdd h' k) (addIff h)) (c.mul_left c) (fun q => (normIff_2.1 c1 q).subAddCancelMono (normLeHouse q _)
    (hint r' q)) fun q => (normIff_2.1 c2 q).subAddCancelMono (normLeHouse q _) (hint (addIff r') q), c1, F, F', z, ?_, X.eIdentity_10 h ?_⟩
  · rwa [mulIdentity_6, X.yIdentity_18 h, mulIdentity_6]
  · rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc (g'.1.map finiteIndexInProof), mul_assoc Γ, X.mulEqOne_18, mul_one,
      Matrix.map_mul, Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← castEqMatrix, ← castEqMatrix, mul_assoc, mulEqOne_2 h, mul_one]
omit expLeNorm
variable (ha : a ∈ e.𝒜 L)
include ha
theorem existsSubring_18 (e1 : ProdSymCondition) (e2 : SubmoduleNonnegativeCondition) (e3Impl : IsHausdorffCondition) (zilberPinkConjectureEqToL : U.TrdegOverCondition) {x : a.R →+* U.S} {w} (s : w ∈ U.mvPowerSeries_2) (o : a.subringInProof_3 ((e.ι.comp w).comp x) y E)
    (z : U.S →+* e.w.V) (t : z.comp U.j = e.ι) : ∃ y E, a.subringInProof_3 (z.comp x) y E := by
  obtain ⟨n, ε, _, h⟩ := coeffEqSupport (valuationSubringInProof_3 κ.elimBound _) e1 e2 e3Impl U
  obtain ⟨i, (u : ε i = 1)⟩ := comapEqValuation h.1 (nontrivialOfNeNeTop U.pad.2.toIsHausdorff zilberPinkConjectureEqToL) (.id _)
  exact subringInProof_91 ha h x (i := i) (u ▸ map_one _) (u ▸ map_one _) (t.trans (freeAlgebraLePow s).symm) o
theorem matrixMapMulEq_5 (P : IsRegularIsAdicCompleteCondition p A) {ψ φ x G} (l : Lift p ψ) (l' : matrixInProof_3.Lift a φ) (h : MatrixLiftCondition e a ψ x G) {B : Type} [CommRing B] (o : (p : B) = 0)
    (z : A →+* B) : G.map z = (e.Φ a φ).map (z.comp x) := by
  obtain ⟨Y, t, rfl⟩ := κ.submodulePhiReplace ha P l h l'
  rw [Matrix.map_mul, show Y.map z = (1 : FlipCondition _ A).map z from Matrix.ext fun i j => sub_eq_zero.1 ((map_sub z _ _).symm.trans
    (idealBound z (I := ⊥) o ((κ.subalgebraIdeal ha (κ.pderivEqTotalDegree P) t.1 (X.submoduleNilCons t)).2 i j))), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
theorem isUnitIff_12 (c : d.Coprime p) (h : DenEqvCondition D D d β) (x : a.R →+* U.S) {φ φ'} (l : matrixInProof_3.Lift a φ) (l' : matrixInProof_3.Lift b φ') :
    IsUnit (coeffEqSum e.H e.μ ((e.Φ a φ).map x)) ↔ IsUnit (coeffEqSum e.H e.μ ((e.Φ b φ').map (x.comp η))) := by
  have P : IsRegularIsAdicCompleteCondition p a.R := ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩
  have k : ∀ G : FlipCondition _ U.S, IsUnit (coeffEqSum e.H e.μ G) ↔ IsUnit (coeffEqSum e.H e.μ (G.map (mk (idealValuationSubring p U.S)))) := fun G => by
    rw [mapDetIsRegularEq]; exact ⟨(·.map _), isUnitIdentity (U.pad.2.le_jacobson_bot _)⟩
  obtain ⟨G, u⟩ := κ.existsSubmodulePhiReplace ha P l (.id _)
  obtain ⟨G', u'⟩ := κ.existsSubmodulePhiReplace hb P l ((RingHom.id _).comp η)
  have t := congrArg (·.map ((mk (idealValuationSubring p U.S)).comp x)) (κ.matrixNat ha P l hb c h o u u')
  simp only [Matrix.map_mul, matrixMapMulEq_5 κ ha P l l u valuationBound_7, matrixMapMulEq_5 κ hb P l l' u' valuationBound_7] at t
  obtain ⟨s, as, v⟩ := (submoduleInProof_18.phiReplace e ha l).wn
  rw [k, k]
  exact isUnitIff_2 (singleEqAdd e.tosubmoduleInProof_7) valuationBound_7 ⟨_, aevalIdentity_7 as ((mk _).comp x), (congrArg (·.map ((mk (idealValuationSubring p U.S)).comp x)) v).trans
    (Matrix.map_mul.trans (by rw [derivationSubmoduleIdentity]))⟩ (kerRange (X.matrixIffOver o) ((mk _).comp x)) (analyticAtGtDet (aevalIdentity_7 (X.isUnitOneSmul o) _))
    (kerRange (X.matrixIffOver o) (((mk _).comp x).comp φ)) (analyticAtGtDet (aevalIdentity_7 (X.isUnitOneSmul o) _)) t
theorem ext (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (x : b.R →+* U.S) (z : U.S →+* e.W) (ζ : a.R →+* e.W) (t : ζ.comp η = z.comp x) :
    ∃ (T : supportSup e) (π : _) (x' : a.R →+* T.S) (w : T.S →+* e.W), MvPolynomialIsHomogeneousCondition U T π ∧ T.TrdegOverCondition ∧ x'.comp η = π.comp x ∧ w.comp π = z ∧ w.comp x' = ζ := by
  have w := valuationSubringInProof_3 κ.elimBound e.toLoc
  obtain ⟨B, _, i, y, P, f, k, r⟩ := toAffinePoint p _ _ U.S η w.1 ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ (etaleLamEval κ ha hb o) x U.pad.1
  obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := r _ z ζ w.2.1.2 t
  obtain ⟨T, π, v, hm, zilberPinkConjectureEqToL, rfl⟩ := aevalIdentity_5 (U := U.up _ P f) w e1 w.2.1.2 w.2.2.1.isPrime v
  exact ⟨T, π.comp i, π.comp y, v, hm, zilberPinkConjectureEqToL, congrArg π.comp k, rfl, rfl⟩
theorem submoduleElim_7 (x : a.R →+* U.S) : dualNumber a b x (x.comp η) (g.1.map x) :=
  (submoduleInProof_18.existsMatrixLift e ha).elim fun _ l => valuationBoundFlatMap (submoduleInProof_18.phiReplace e ha l) o U.pad x
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (e3Impl : IsHausdorffCondition) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : FlipCondition e.s.N U.S}
omit κ ha hb in
theorem ofRealIdentity_4 (z : U.S →+* A) (s : FlipCondition _ a'.R) (u : FlipCondition e.s.N a.R) : (s.map x' * (G * u.map x)).map z =
    s.map (z.comp x') * (G.map z * u.map (z.comp x)) := Matrix.map_mul.trans (congrArg _ Matrix.map_mul)
include ha' hb' e3Impl expLeNorm
theorem existsEval_2 [NeZero L] (l : 3 ∣ L') (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (zilberPinkConjectureEqToL : U.TrdegOverCondition) (fa : AddSubgroupDiffDifferentiableData b N b' k U (x.comp η) (x'.comp η') G)
    (on : ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → (∃ y E, a.subringInProof_3 (z.comp x) y E) ∧ ∃ y E, a'.subringInProof_3 (z.comp x') y E) :
    ∃ τ, ∃ h : EtaleIdealCondition p (eval₂Hom U.j τ), ∃ k', AddSubgroupDiffDifferentiableData a N a' k' (existsEncArr U h) x x' (g'⁻¹.1.map x' * (G * g.1.map x)) := by
  obtain ⟨k, hk⟩ := idealInclusion (p := p) (L := L) D (2 * N)
  obtain ⟨ψ, lb⟩ := submoduleInProof_18.existsMatrixLift e hb
  obtain ⟨i, totalDegreeIffEval⟩ := existsNotForallIdeal zilberPinkConjectureEqToL (𝒪 := fun i => {z | ∃ α y, SingleLieSubalgebraCases e N α y ∧ ConstVarSaturationData e N a a' (k i) α y ((e.ι.comp z).comp x)
      ((e.ι.comp z).comp x') ((g'⁻¹.1.map x' * (G * g.1.map x)).map (e.ι.comp z))}) (fa.totalDegreeIffEval.mono fun z s ⟨α, y, rangeLeStar, t⟩ => by
    obtain ⟨⟨_, _, u⟩, _, _, u'⟩ := on _ (freeAlgebraLePow s)
    obtain ⟨α, rfl, t, hTopUniqueIdentity⟩ := existsY t (X.subringSubtype_2 κ.submoduleSubgroup expLeNorm o u) (X.subringSubtype_2 κ.submoduleSubgroup expLeNorm o' u')
    obtain ⟨i, cg⟩ := hk α t.1
    exact ⟨i, α, _, hTopUniqueIdentity rangeLeStar, adjoinIffSingleIdentity κ expLeNorm o o' l u u' t cg (ofRealIdentity_4 _ _ _)⟩)
  exact ⟨_, evalGt_16 κ ha ha X.overInProof_6 e3Impl fa.nb.1.1, k i, ⟨⟨fun _ => rfl, fun z j => (on z j).1⟩, fun φ l =>
    (isUnitIff_12 κ ha hb o (Nat.coprime_one_left p) botLtIdentity x l lb).2 (fa.nb.2 ψ lb)⟩, totalDegreeIffEval,
    xInProof_6 (xInProof_6 (submoduleElim_7 κ ha hb o x) fa.fl) (invEqLeftInvOfMulEqOne (submoduleElim_7 κ ha' hb' o' x'))⟩
theorem existsEvalMatrix (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : DenEqvCondition D D d β) (h' : DenEqvCondition D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : DenEqvCondition D D (p ^ j) α) (r' : DenEqvCondition D D (p ^ j) (β' * α * β⁻¹)) (fa : AddSubgroupDiffDifferentiableData a N a' k U x x' G) (cg : SubfieldCoprimeCondition L (matrixInProof_10 p α) k) :
    ∃ τ, ∃ h : EtaleIdealCondition p (eval₂Hom U.j τ), AddSubgroupDiffDifferentiableData b N b' (matrixInProof_10 p (β' * α * β⁻¹)) (existsEncArr U h) (x.comp η) (x'.comp η')
      (g'.1.map x' * (G * g⁻¹.1.map x)) := by
  obtain ⟨φ, la⟩ := submoduleInProof_18.existsMatrixLift e ha
  refine ⟨_, evalGt_16 κ ha hb o e3Impl fa.nb.1.1, ⟨⟨fun _ => rfl, fun z j => ?_⟩, fun φ' l => (isUnitIff_12 κ ha hb o c h x la l).1 (fa.nb.2 φ la)⟩,
    fa.totalDegreeIffEval.mono fun z _ ⟨_, _, rangeLeStar, u⟩ => ⟨_, _, arithmeticActionMemSubMembership c h h' rangeLeStar, matrixInProof_339 κ expLeNorm c l h h' o o' r r' u cg (ofRealIdentity_4 _ _ _)⟩,
    xInProof_6 (xInProof_6 (invEqLeftInvOfMulEqOne (submoduleElim_7 κ ha hb o x)) fa.fl) (submoduleElim_7 κ ha' hb' o' x')⟩
  obtain ⟨_, _, u⟩ := fa.nb.1.2 z j
  exact ⟨_, (X.subringEqSubtype κ.submoduleSubgroup expLeNorm o u).imp fun _ => And.left⟩
omit κ ha hb ha' hb' e3Impl expLeNorm

theorem mulIdentityCard (elimBound : SubringCountableCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (e2 : SubmoduleNonnegativeCondition) (e3Impl : IsHausdorffCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (matrixEtaleLam : SubgroupEquivMatrixCondition) : SubringComapIdentityCondition :=
  (((subfieldInProof_5 elimBound).depGt (Q := fun {D _ _ _} _ => PureShimura.E.SubfieldExplicitInequalities D) (langSilvermanConjectureCanonical fun D _ _ _ e s _ => (derivationEqTop D _ s e.factorialBound).1)).depGt matrixEtaleLam).mono
    fun {D _ p _} e ⟨⟨κ, notBallCountable⟩, matrixEtaleLam⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', hContDiffOnEqBy, h'⟩ r r'
      M countableMvPolynomial a ha a' ha' ξ finiteIndexInProof E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ DenEqvCondition D D d β ∧ DenEqvCondition D D d β' :=
    ⟨_, cd.mul_left hContDiffOnEqBy, X.mulOneInProof_3 h h'.1, mul_comm d' d ▸ X.mulOneInProof_3 h' h.1⟩
  obtain ⟨L, algebraMapInProof, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (countableMvPolynomial.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← mulIdentity_6, r, mulIdentity_6] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, mulEqOne_3 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := evalEqFderiv κ (ξ := z.comp x) hb ha countableMvPolynomial cd h algebraMapInProof l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := evalEqFderiv κ (ξ := z.comp x') hb' ha' countableMvPolynomial cd h' algebraMapInProof l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, zilberPinkConjectureEqToL, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : supportSup e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      MvPolynomialIsHomogeneousCondition U T π ∧ T.TrdegOverCondition ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, k1Impl, rfl, rfl⟩ := ext κ m hb o toAffinePoint e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, zilberPinkConjectureEqToL, k2Impl, rfl, rfl⟩ := ext κ m' hb' o' toAffinePoint e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, zilberPinkConjectureEqToL, congrArg π.comp k1Impl.symm, k2Impl.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.mvPowerSeries_2 := (hm.jjImpl w).symm.trans s
  have fa := (matrixEtaleLam M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change ConstVarSaturationData e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have expLeNorm := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.powIdentity_29 algebraMapInProof))
  obtain ⟨_, etaleLam, k, fa⟩ := existsEval_2 κ expLeNorm m hb m' hb' e3Impl (dvd_mul_right _ _) o o' zilberPinkConjectureEqToL fa fun z j =>
    ⟨existsSubring_18 κ m e1 e2 e3Impl zilberPinkConjectureEqToL s v z j, existsSubring_18 κ m' e1 e2 e3Impl zilberPinkConjectureEqToL s v' z j⟩
  have t := adjoinIffSingleIdentity κ expLeNorm o o' (dvd_mul_right _ _) v v' t expSym_3 (ofRealIdentity_4 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (matrixEtaleLam L algebraMapInProof c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (freeAlgebraLePow s)
  obtain ⟨_, e', t', -⟩ := existsY t' v v'
  obtain rfl := eIdentitySubmoduleSubgroupEq κ expLeNorm notBallCountable t t' e'
  obtain ⟨_, _, fa⟩ := existsEvalMatrix κ expLeNorm m ha m' ha' e3Impl cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, matrixInProof_339 κ expLeNorm cd l' h h' q q' r r' t expSym_3 (ofRealIdentity_4 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩

end PureShimura.PadicEtaleCharts.N
