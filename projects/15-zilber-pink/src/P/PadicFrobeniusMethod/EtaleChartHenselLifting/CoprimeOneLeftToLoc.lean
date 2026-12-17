import P.PadicFrobeniusMethod.EtaleChartHenselLifting.CenterInvariant
import P.PadicFrobeniusMethod.PadicCompleteAlgebras.CompAssocG

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.MatrixDetCondition
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank DisjointRenamingCondition submoduleInProof_49 MvPolynomialSubringCondition)

theorem mulEqPow_47 {n : ℕ} {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] {x : R →+* A} {x' : R' →+* A} {φ φ' σ} {G G'} {Γ : FlipCondition n A}
    (h : x.comp φ = RingHom.comp σ x) (h' : x'.comp φ' = σ.comp x') (c : CommuteIsHomogeneousCondition σ (G.map x) (G'.map x') Γ) (j : ℕ) :
    (submonoidCharZero φ' G' j).map x' * Γ = Γ.map (σ ^ j : A →+* A) * (submonoidCharZero φ G j).map x := by
  induction j with
  | zero => simp [submonoidCharZero, matrixEqOne_4]
  | succ j ih =>
    have u : ∀ g : FlipCondition n R, (g.map φ).map x = (g.map x).map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h _
    have u' : ∀ g : FlipCondition n R', (g.map φ').map x' = (g.map x').map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h' _
    rw [submonoidCharZero, submonoidCharZero, Matrix.map_mul, Matrix.map_mul, u, u', mul_assoc, c, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, mul_assoc, pow_succ']
    rfl
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N d k : ℕ} {α β : FlipCondition D.n ℚ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {E E' : subringInProof_4 e}
  {κ κ' : FlipCondition D.n (expAevalIdentity p)}
theorem existsCoprime (h : DenEqvCondition D D (d * p ^ k) α) (c : d.Coprime p) (u : ∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α)) (u' : ∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α⁻¹)) : DenEqvCondition D D (p ^ k) α := by
  have t : ∀ α : FlipCondition D.n ℚ, (∃ A, SubgroupZModCondition.isAlgebraicIff A = ((d * p ^ k : ℕ) : ℚ) • α) → (∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α)) → ∃ A, SubgroupZModCondition.isAlgebraicIff A = ((p ^ k : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => isIntegralIffPolynomial.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ k : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (Nat.pos_of_mul_pos_left (logDiscrNonneg c)).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine denDivisibility (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (normLeHouse _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := addIff_2.1 h
  exact addIff_2.2 ⟨pow_pos mvPolynomialIsHomogeneous.pos k, h1, h2, h3, t _ h4 u, t _ h5 u'⟩
theorem valuationBound {a : e.w.V} (h : IsUnit a) : 1 ≤ e.v.ν a.1 := by
  obtain ⟨u, h⟩ := h.exists_right_inv
  have := congrArg (fun z : e.w.V => e.v.ν z.1) h
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuationLePow_2 _).1 u.2)
theorem mulEqE {a : MvPolynomialTotalDegreeCondition e L} {ξ} (h : a.subringInProof_3 ξ y E) (h' : a.subringInProof_3 ξ y' E') : ∃ γ ∈ D.subMembership L, E' * idealEqFinrank (algebraMapIffMul γ) = E :=
  let ⟨γ, g, _, u⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'; ⟨γ, g, castInProof_4 γ ▸ u⟩
theorem hs2Impl {A : Type} [CommRing A] (G : FlipCondition e.s.N A) : coeffEqSum e.H e.μ G = (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    show _ ↔ _ = 2
    omega) (of fun i j : {c // e.s.w c = 2} => G i.1 j.1)
theorem powMemExistsSingle (N : ℕ) : matrixInProof_10 p (e.δ ^ N) ∈ existsSingle D p 3 := by
  induction N with
  | zero => rw [pow_zero, matrixIdentity_22]; exact oneMemExistsSingle
  | succ N u => rw [pow_succ, matrixIdentity_17]; exact mulMemExistsSingle u (e.oneLtLog.mulEqPow_2.1.elim fun _ h => matrixMemExistsSingle h e.oneLtLog.mulEqPow_2.2.2.1)
theorem powIdentity_709 (N : ℕ) : algebraicIndependentEqZero (e.δ ^ N) D.y₀ = D.y₀ := by
  induction N with
  | zero => exact adjoinIff _
  | succ N u => rw [pow_succ, mulIdentity_6, matIdentity e.oneLtLog.mulEqPow_2.2.1, u]
variable (e) in
abbrev ofRealEqOne : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem powEqToRingHom (n : ℕ) (w) : ofRealEqOne e ((e.toRingHomSubtype ^ n) w) = (e.v.σ.toRingHom ^ n) (ofRealEqOne e w) :=
  RingHom.congr_fun (computablePredGt (x := ofRealEqOne e) (φ := e.toRingHomSubtype) (σ := e.v.σ.toRingHom) (RingHom.ext fun w => e.hK.1 w.1) n) w
section
variable {a a' : MvPolynomialTotalDegreeCondition e L} {ξ finiteIndexInProof Γ}
theorem subEqZeroMatrixEq_2 (notBallCountable : PureShimura.E.SubfieldExplicitInequalities D) (o : a.subringInProof_3 ξ y E) (h : (p : ℂ) ^ k • (E * idealEqFinrank α) = (p : ℂ) ^ k • (E * idealEqFinrank β)) : α = β := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => congrFun (notBallCountable (fun i => (α - β) i j) fun y' m => funext fun r => ?_) i)
  have := ((a.fr _ _ _ o).2.1.2.2.1 (comapIdentity (isAdicCompleteIdeal fun i => (α - β) i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, mul_apply, comapIdentity, isAdicCompleteIdeal, mul_sub, sub_eq_zero] using congrFun₂ (smul_right_injective _ (valuationBound_7 (K := ℂ) (p := p) k) h) r j) y' m
  rw [ofRealIdentity_2, PureShimura.L.comapIdentityEqOfRealHom] at this
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ r).trans (congrFun this r))
theorem cartanMatrixIdentity (notBallCountable : PureShimura.E.SubfieldExplicitInequalities D) (t : ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ) (t' : ConstVarSaturationData e N a a' κ' β y' ξ finiteIndexInProof Γ) (o : DisjointRenamingCondition e.w D β) : DisjointRenamingCondition e.w D α := by
  obtain ⟨-, -, E, E', u, u', t⟩ := t
  obtain ⟨h, -, F, F', v, v', t'⟩ := t'
  obtain ⟨γ, g, rfl⟩ := mulEqE u v
  obtain ⟨γ', g', rfl⟩ := mulEqE v' u'
  rw [subEqZeroMatrixEq_2 (α := α) (β := algebraMapIffMul γ' * β * algebraMapIffMul γ) (k := 2 * N) notBallCountable u' (by
    rw [t, ← Matrix.mul_assoc, ← t', castEqMatrix, castEqMatrix, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])]
  exact mulVecMulVecSubmoduleSystem (subMembershipAddIff g) (mulVecMulVecSubmoduleSystem h (sumMemMulMem_3 ⟨1, Nat.coprime_one_left p, subMembershipAddIff g'⟩) o) (sumMemMulMem_3 ⟨1, Nat.coprime_one_left p, subMembershipAddIff g⟩)
variable (elimBound : SubringCountableCondition) {φ : a.R →+* a.R} (l : matrixInProof_3.Lift a φ) {x : a.R →+* e.W}
include elimBound l
theorem sumCongrDotProductSmulEq (K : submoduleInProof_18.submoduleSubmonoidEnd p e.H e.μ ⊤) (m : a ∈ e.𝒜 L) (f : matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf (e.Φ a φ)) (h : ∀ G, MatrixLiftCondition e a e.toRingHomSubtype x G → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ G) :
    x.comp φ = e.toRingHomSubtype.comp x ∧ MatrixLiftCondition e a e.toRingHomSubtype x ((e.Φ a φ).map x) := by
  obtain ⟨-, P, -, hInlIdentity_18, -⟩ := elimBound.2 p e.toLoc
  have o := submoduleInProof_18.phiReplace e m l
  have d := submoduleInProof_18.factorialMemIdeal K.hp.1 K.hp.2 P
  have q := submoduleInProof_18.idealSpan_17 (x := x) l hInlIdentity_18
  obtain ⟨⟨Y, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d q
  obtain ⟨g, elimMono, eg⟩ := o.wn
  have r := K.normLePadicAlgCl o d q t (aIdentityAddMem (kerRange (filterInProof_4.1 f) x) (by
    rw [show e.Φ a φ = _ from eg, Matrix.map_mul, derivationSubmoduleIdentity, det_mul, derivationSubmodule, det_diagonal]
    exact (IsRegular.prod fun _ _ => P.1.pow _).mul (analyticAtGtDet (aevalIdentity_7 elimMono x)).isRegular) (h _ ⟨φ, l, Y, t, rfl⟩))
  exact ⟨r, φ, l, 1, r ▸ K.ackMembership o d _, (one_mul _).symm⟩
theorem powIdentity_46 (h : x.comp φ = e.toRingHomSubtype.comp x) : ∃ n, 0 < n ∧ ∀ r, (e.toRingHomSubtype ^ n) (x r) = x r := by
  obtain ⟨-, P, -, -, bjImpl, -⟩ := elimBound.2 p e.toLoc
  obtain ⟨f, etaleLam, -⟩ := a.etaleLam
  obtain ⟨n, n0, u⟩ := finiteTypeEqSpec _ (idealValuationSubring p e.W) f etaleLam x (FrobeniusLifts.atomBound x) e.toRingHomSubtype (FrobeniusLifts.atomBound _) fun w => by
    obtain ⟨b, hb, l⟩ := (e.hK.2 w.1.1).1 w.1.2 1 one_pos
    obtain ⟨n, n0, hn⟩ := powEqB e.v.σ.toRingHom mvPolynomialIsHomogeneous hb
    have ν : ∀ n c, e.v.ν ((e.v.σ.toRingHom ^ n) c) = e.v.ν c := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n u => exact fun c => pow_succ e.v.σ.toRingHom n ▸ (u _).trans (e.v.fr c).1
    refine ⟨n, n0, by_contra fun k => (valuationBound ((isUnitInProof_3 P (valuationSubringInProof_3 elimBound _).2.2.1 (mt Ideal.mem_span_singleton.2 k)).map e.ι)).not_gt ?_⟩
    show e.v.ν (ofRealEqOne e _) < 1
    rw [map_sub, powEqToRingHom, ← sub_add_sub_cancel _ b]
    nth_rw 1 [← hn]
    exact (e.v.sumLeMul _ _).trans_lt (max_lt (by rwa [← map_sub, ν]) (by rwa [e.v.ν.map_sub]))
  have := P.2
  exact ⟨n, n0, RingHom.congr_fun (normLePadicAlgCl mvPolynomialIsHomogeneous bjImpl l (x := (e.toRingHomSubtype ^ n).comp x) (by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.mul_def, ← RingHom.mul_def, pow_mul_comm']) h
    fun r => Ideal.mem_span_singleton.1 (u r))⟩
end
variable {a a' : MvPolynomialTotalDegreeCondition e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : DenEqvCondition D D p e.δ ∧ DisjointRenamingCondition e.w D e.δ) (m : a ∈ e.𝒜 3) (l : matrixInProof_3.Lift a φ)
  (f : matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf (e.Φ a φ))
include h3 hδ m l f
theorem isHomogeneousEqMatrix (o : Prop) (c : d.Coprime p) (N : ℕ) : ∀ x β E, (o → DenEqvCondition D D d β) → a.subringInProof_3 x (algebraicIndependentEqZero β D.y₀) E → ∃ α β' E', DenEqvCondition D D (p ^ N) α ∧
    matrixInProof_10 p α ∈ existsSingle D p 3 ∧ (o → DenEqvCondition D D d β') ∧ α * β = β' * e.δ ^ N ∧ a.subringInProof_3 (x.comp (φ ^ N)) (algebraicIndependentEqZero α (algebraicIndependentEqZero β D.y₀)) E' ∧
    (p : ℂ) ^ N • (E' * idealEqFinrank α) = ((submonoidCharZero φ (e.Φ a φ) N).map x).map e.w.V.subtype * E := by
  induction N with
  | zero => exact fun x β E h u => ⟨1, β, E, botLtIdentity, pow_zero e.δ ▸ powMemExistsSingle 0, h, by simp, by rwa [adjoinIff], by
      rw [submonoidCharZero, matrixEqOne_4, matrixEqOne_4, singleIdentity_4, pow_zero, one_smul, Matrix.mul_one, Matrix.one_mul]⟩
  | succ N ih =>
    intro x β E h u
    obtain ⟨γ, g, β₁, h₁, r, F, F', v, v', w⟩ : ∃ γ ∈ D.subMembership 3, ∃ β', (o → DenEqvCondition D D d β') ∧ e.δ * algebraMapIffMul γ * β = β' * e.δ ∧
        matrixInProof_3.ChartFrameTransition a a p φ (e.Φ a φ) (e.δ * algebraMapIffMul γ) x (algebraicIndependentEqZero β D.y₀) := by
      by_cases n : o
      · obtain ⟨γ, g, β', k⟩ := e.matrixInProof_50.mvPolynomialDistinct_4 a m φ d β x E l f c (h n) u
        exact ⟨γ, g, β', fun _ => k.1, k.2⟩
      · obtain ⟨γ, g, -, k⟩ := e.matrixInProof_50.ord a m φ l f x _ E u
        exact ⟨γ, g, e.δ * algebraMapIffMul γ * β * e.δ⁻¹, fun z => (n z).elim, by rw [mul_assoc _ _ e.δ, mulEqOne_2 hδ.1, mul_one], k⟩
    obtain rfl := eIdentity_3 h3 dvd_rfl v u
    have t : algebraicIndependentEqZero (e.δ * algebraMapIffMul γ) (algebraicIndependentEqZero β D.y₀) = algebraicIndependentEqZero β₁ D.y₀ := by rw [← mulIdentity_6, r, mulIdentity_6, matIdentity e.oneLtLog.mulEqPow_2.2.1]
    obtain ⟨α, β', E', a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := ih _ β₁ F' h₁ (t ▸ v')
    refine ⟨α * (e.δ * algebraMapIffMul γ), β', E', by simpa only [pow_succ, mul_one] using mulApplyOfRealAdd a1 (mulApplyOfRealAdd hδ.1 (subMembershipAddIff g)), by
      rw [matrixIdentity_17, matrixIdentity_17]; exact mulMemExistsSingle a2 (mulMemExistsSingle (pow_one e.δ ▸ powMemExistsSingle 1) (kMemExistsSingle h3 (matrixMembership_2 g))), a3,
      by rw [mul_assoc, r, ← mul_assoc, a4Impl, mul_assoc, pow_succ], by rwa [mulIdentity_6, t, pow_succ'], ?_⟩
    rw [castEqMatrix, pow_succ', mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, ackBound_3, Matrix.mul_assoc, ← Matrix.mul_smul, w, submonoidCharZero,
      Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    rfl
omit h3 hδ m l f in
theorem inlIdentity_94 (G : FlipCondition e.s.N a.R) {ξ} {finiteIndexInProof : a'.R →+* e.w.V} {Γ} : (G.map fun r => .X (.inl r)).map (evalElim e.ι ξ finiteIndexInProof Γ) = G.map ξ :=
  Matrix.ext fun _ _ => evalElimIdentity_2 ..
theorem mvPolynomialGtInl {ξ finiteIndexInProof Γ} (g : SubfieldCoprimeCondition 3 κ (matrixInProof_10 p 1)) (o : SingleLieSubalgebraCases e N α y) (t : ConstVarSaturationData e N a a' κ α y ξ finiteIndexInProof Γ) : KInProof k (MvPolynomialSubringCondition e.w D 3 N False 1) MvPolynomial.C
    (fun r => .X (.inl ((φ ^ N) r))) (fun r => .X (.inr (.inl r))) ((p : PadicFrobenius.ValuationSubmonoidCondition e a a') ^ N • (submonoidCharZero φ (e.Φ a φ) N).map fun r => .X (.inl r))
    ((p : PadicFrobenius.ValuationSubmonoidCondition e a a') ^ k • inrEvalElim a a') (evalElim e.ι ξ finiteIndexInProof Γ) := by
  obtain ⟨d, β, β', τ, -, cd, b, b', rfl, -, hτ, -, -, r⟩ := o
  obtain ⟨t1, t2, E, E', o, o', t⟩ := t
  obtain ⟨α₁, β₁, F, a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := isHomogeneousEqMatrix h3 hδ m l f True cd N ξ β E (fun _ => b) o
  have hk := mulApplyOfRealAdd (mulApplyOfRealAdd b' hτ) (addIff (a3 trivial))
  have q : β' * τ * β₁⁻¹ * α₁ = α := by
    rw [← mul_one α, ← mul_one α₁, ← mulEqOne_3 b, ← mul_assoc α, ← mul_assoc α₁, r, a4Impl, mul_assoc β₁, mul_assoc _ β₁⁻¹, ← mul_assoc β₁⁻¹,
      mulEqOne_2 (a3 trivial), one_mul, ← mul_assoc, ← mul_assoc]
  generalize β' * τ * β₁⁻¹ = θ at q hk
  subst q
  have isNonarchimedeanFactorial := matrixMemExistsSingle t1 (eqvInProof_5 three_pos (expSym_2 t2 g))
  rw [matrixIdentity_17] at isNonarchimedeanFactorial
  replace isNonarchimedeanFactorial := bMemExistsSingle h3 a2 isNonarchimedeanFactorial
  have condInrFilterGt := existsSingleMembership h3 isNonarchimedeanFactorial
  rw [matrixIdentity_45 hk] at condInrFilterGt
  rw [mul_right_comm] at hk
  have u := isUnitIdentity ackBound_2 a1 ackBound_3
  rw [mulIdentity_6] at o'
  rw [two_mul, pow_add, castEqMatrix, ← Matrix.mul_assoc] at t
  have w := (smul_mul_smul_comm ((p : ℂ) ^ k / p ^ N) _ ((p : ℂ) ^ N) _).trans
    (congrArg₂ (· • ·) (div_mul_cancel₀ _ (valuationBound_7 N)) (nonsing_inv_mul_cancel_right _ (Γ.map e.w.V.subtype) u))
  refine ⟨evalElimEqJ .., θ, ⟨existsCoprime hk (cd.mul_left cd) (fun _ => existsSingleNormNonneg isNonarchimedeanFactorial) fun _ => existsSingleNormNonneg condInrFilterGt, eqvInProof_5 three_pos ?_, False.elim⟩,
    ξ.comp (φ ^ N), finiteIndexInProof, _, F, E', _, funext fun r => (evalElimIdentity_2 e.ι ξ finiteIndexInProof Γ _).symm, funext fun r => (evalElimIdentity e.ι ξ finiteIndexInProof Γ r).symm, ackBound_2, o',
    (toFunInvFun_2 (valuationBound_7 N) (valuationBound_7 k) (mulEqOne_7 a1) ackBound_3 w).2 t, ?_⟩
  · rw [matrixIdentity_22]; exact isNonarchimedeanFactorial.2.1
  · rw [aevalEquivEqMinpoly, aevalEquivEqMinpoly, aevalEquivEqMinpoly, aevalEquivEqMinpoly, evalElimIdentity_3, inlIdentity_94, w]
variable (notBallCountable : PureShimura.E.SubfieldExplicitInequalities D) (m' : a' ∈ e.𝒜 3)
include notBallCountable m'
theorem univIdentity_2 {ξ finiteIndexInProof Γ} (g : SubfieldCoprimeCondition 3 κ (matrixInProof_10 p 1)) (t : ConstVarSaturationData e N a a' κ α (algebraicIndependentEqZero 1 D.y₀) ξ finiteIndexInProof Γ) (h : ∀ f, (∀ α y ζ ζ' Γ', SingleLieSubalgebraCases e N α y →
    ConstVarSaturationData e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ finiteIndexInProof Γ f = 0) : DenEqvCondition D D (p ^ N) (α * (e.δ ^ N)⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ : ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ k c, submoduleInProof_49 a a' (MvPolynomialSubringCondition e.w D 3 N False 1) B ι ι' ω ζ k c :=
    e.matrixInProof_50.tg 1 c1 a m a' m' N False 1
  obtain ⟨-, β, u, x, x', y, F, F', c', h1, h2, o, o', k1Impl, k2Impl⟩ := mulIdentitySubtype T (evalElim e.ι ξ finiteIndexInProof Γ) (evalElimEqJ e.ι ξ finiteIndexInProof Γ) fun f' u =>
    h f' fun α y ξ finiteIndexInProof Γ o t => u _ (mvPolynomialGtInl h3 hδ m l f g o t)
  obtain rfl : x = ξ.comp (φ ^ N) := RingHom.ext fun r => (congrFun h1 r).trans (evalElimIdentity_2 ..)
  obtain rfl : x' = finiteIndexInProof := RingHom.ext fun r => (congrFun h2 r).trans (evalElimIdentity ..)
  obtain ⟨-, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F₁, a1, -, a3, a4Impl, ackBound_2, ackBound_3⟩ := isHomogeneousEqMatrix h3 hδ m l f True c1 N ξ 1 E (fun _ => botLtIdentity) v
  obtain ⟨γ, g, rfl⟩ := mulEqE ackBound_2 o
  obtain ⟨γ', g', rfl⟩ := mulEqE o' v'
  rw [aevalEquivEqMinpoly, aevalEquivEqMinpoly, aevalEquivEqMinpoly, aevalEquivEqMinpoly, evalElimIdentity_3, inlIdentity_94] at k2Impl
  have := (toFunInvFun_2 (F := E' * idealEqFinrank (algebraMapIffMul γ' * β * algebraMapIffMul γ)) (valuationBound_7 N) (valuationBound_7 k) (mulEqOne_7 a1) ackBound_3 k2Impl).1 (by
    rw [← Matrix.mul_assoc c', ← k1Impl, castEqMatrix, castEqMatrix, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])
  rw [← pow_add, ← two_mul, ← t, Matrix.mul_assoc, ← castEqMatrix] at this
  rw [← subEqZeroMatrixEq_2 notBallCountable v' this, ← mul_one α₁, a4Impl, ← mul_assoc, mul_assoc _ (e.δ ^ N), mulEqOne_3 (coprimeOneLeftSucc hδ.1 hδ.2 N).1, mul_one]
  simpa only [one_mul, mul_one] using mulApplyOfRealAdd (mulApplyOfRealAdd (mulApplyOfRealAdd (subMembershipAddIff g') u.1) (subMembershipAddIff g)) (a3 trivial)
theorem continuousLinearMapInProof (elimBound : SubringCountableCondition) {φ'} (l' : matrixInProof_3.Lift a' φ') (f' : matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf (e.Φ a' φ')) {x : a.R →+* e.W} {x' : a'.R →+* e.W} {Γ : submoduleSystemCoprime e}
    (t : ConstVarSaturationData e N a a' κ α (algebraicIndependentEqZero 1 D.y₀) (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)) (h : x.comp φ = e.toRingHomSubtype.comp x) (h' : x'.comp φ' = e.toRingHomSubtype.comp x')
    (c : CommuteIsHomogeneousCondition e.toRingHomSubtype ((e.Φ a φ).map x) ((e.Φ a' φ').map x') Γ) : ∃ j, 0 < j ∧ DenEqvCondition D D (p ^ j) (α * e.δ ^ j * α⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨n, n0, hn⟩ := powIdentity_46 elimBound l h
  have hc : HsInProof e N a a' κ (ofRealEqOne e) ((ofRealEqOne e).comp x) ((ofRealEqOne e).comp x') (Γ.map (ofRealEqOne e)) := fun f u =>
    (unfoldSearchProcedureGt e.w.V.subtype e.ι (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι) f).symm.trans (congrArg Subtype.val (u _ _ _ _ _ t))
  have al : ∀ i j, IsAlgebraic ((ofRealEqOne e).comp x).range (ofRealEqOne e (Γ i j)) := (vanishingIdealIff (M := 1) c1 m m' ℂ _ _ _ _ hc).2.1
  obtain ⟨j, j0Impl, hj⟩ := valuePos_154 (fun (s : Bool ⊕ _ × _) j => ∀ w ∈ s.elim (cond · (Set.range x) (Set.range x')) fun i => {Γ i.1 i.2},
      (e.toRingHomSubtype ^ j) w = w) (Sum.rec (Bool.rec ((powIdentity_46 elimBound l' h').imp fun _ u => ⟨u.1, Set.forall_mem_range.2 u.2⟩)
      ⟨n, n0, Set.forall_mem_range.2 hn⟩) fun i => by
    obtain ⟨s, s0, u⟩ := powEqU (e.v.σ.toRingHom ^ n) (RingHom.injective _) Subtype.val_injective (RingHom.ext fun ⟨_, r, z⟩ => by
      subst z
      exact (powEqToRingHom n (x r)).symm.trans (congrArg (ofRealEqOne e) (hn r))) (al i.1 i.2)
    exact ⟨n * s, Nat.mul_pos n0 s0, fun _ z => z ▸ injectiveInProof_9 e.toLoc (Subtype.ext ((powEqToRingHom _ _).trans (pow_mul e.v.σ.toRingHom n s ▸ u)))⟩)
    fun _ b c u v w z => by rw [pow_add, RingHom.mul_def, RingHom.comp_apply, v w z, u w z]
  have i := congrArg (ofRealEqOne e).mapMatrix (mulEqPow_47 h h' c j)
  rw [show Γ.map (e.toRingHomSubtype ^ j : _ →+* _) = Γ from Matrix.ext fun r s => hj (.inr (r, s)) _ rfl, map_mul, map_mul] at i
  obtain ⟨hα, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F, -, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := isHomogeneousEqMatrix h3 hδ m l f True c1 j _ 1 E (fun _ => botLtIdentity) v
  obtain ⟨α₂, -, F', b1Impl, -, -, -, pointSubmoduleLePow, phiInProof⟩ := isHomogeneousEqMatrix h3 hδ m' l' f' False c1 j _ α E' False.elim (adjoinIff D.y₀ ▸ v')
  rw [RingHom.comp_assoc, computablePredGt h, show RingHom.comp _ x = x from RingHom.ext fun r => hj (.inl true) _ ⟨r, rfl⟩] at ackBound_2
  rw [RingHom.comp_assoc, computablePredGt h', show RingHom.comp _ x' = x' from RingHom.ext fun r => hj (.inl false) _ ⟨r, rfl⟩] at pointSubmoduleLePow
  rw [mul_one] at a4Impl
  subst a4Impl
  obtain ⟨γ, g, rfl⟩ := ratLog (a3 trivial) c1 three_pos (c3Impl h3) (bMemExistsSingle h3 (powMemExistsSingle j) (matrixIdentity_17 (p := p) β₁ _ ▸ a2))
  rw [adjoinIff, mulIdentity_6, powIdentity_709, arithmeticActionMulIdentity] at ackBound_2
  rw [castEqMatrix, ← Matrix.mul_assoc, eIdentity_3 h3 dvd_rfl (subringInProof_75 g ackBound_2) (adjoinIff D.y₀ ▸ v)] at ackBound_3
  obtain ⟨γ', g', rfl⟩ := mulEqE pointSubmoduleLePow v'
  refine ⟨j, j0Impl, ?_⟩
  rw [subEqZeroMatrixEq_2 (α := α * e.δ ^ j) (β := algebraMapIffMul γ' * α₂ * α) (k := j + 2 * N) notBallCountable v' ?_, mul_assoc, mulEqOne_3 hα, mul_one]
  · simpa only [one_mul] using mulApplyOfRealAdd (subMembershipAddIff g') b1Impl
  rw [pow_add, mul_smul, mul_smul, castEqMatrix, castEqMatrix, castEqMatrix, ← Matrix.mul_assoc, ← Matrix.smul_mul, t, Matrix.mul_assoc, ← Matrix.mul_smul, ackBound_3,
    smul_comm, ← Matrix.mul_assoc E', ← Matrix.mul_assoc E', ← Matrix.smul_mul, phiInProof, Matrix.mul_assoc, ← Matrix.mul_smul, t,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * E) i.symm
omit h3 hδ m l f notBallCountable m' in
theorem matrixMembership (elimBound : SubringCountableCondition) (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (rtImpl : LogHeightCondition) (matrixEtaleLam : SubgroupEquivMatrixCondition) (mulIdentityCard : SubringComapIdentityCondition) : FinrankValuationConditionCondition := fun D 𝒞 g s => by
  obtain ⟨c1, _, rtImpl⟩ := rtImpl D 𝒞 g s
  obtain ⟨c2, -, matrixEtaleLam⟩ := matrixEtaleLam D 𝒞 g s
  obtain ⟨c3Impl, -, mulIdentityCard⟩ := mulIdentityCard D 𝒞 g s
  obtain ⟨ofNatCond, -, K⟩ := toE (toP (submoduleInProof_18.subfieldInProof_5 ty nat idealIdentity)) D 𝒞 g s
  refine ⟨c1 + c2 + c3Impl + ofNatCond, by omega, fun p _ e u l N α valuationLtOne => ?_⟩
  have c := Nat.coprime_one_left p
  have one : PIntegralAutomorphism D p 1 := ⟨1, c, botLtIdentity⟩
  replace K : submoduleInProof_18.submoduleSubmonoidEnd p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, etaleLam, -⟩, rtImpl⟩ := rtImpl p e u (by omega)
  replace matrixEtaleLam := matrixEtaleLam p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, hScInProof_31, -⟩ := id valuationLtOne
  replace mulIdentityCard := mulIdentityCard p e u (by omega) N α D.y₀ 1 1 α valuationLtOne one one (by simp) hα 1 c
  have notBallCountable := (derivationEqTop D _ s e.factorialBound).1
  obtain ⟨-, P, -, hInlIdentity_18, -⟩ := elimBound.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.matrixInProof_50.cover 1 (algebraicIndependentEqZero 1 D.y₀) c (by rw [adjoinIff]; exact subringMatrix_2 o₁)
  obtain ⟨φ₀, l₀⟩ := submoduleInProof_18.existsMatrixLift e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.matrixInProof_50.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.matrixInProof_50.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c botLtIdentity u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.matrixInProof_50.cover 1 (algebraicIndependentEqZero α (algebraicIndependentEqZero 1 D.y₀)) c (by rw [adjoinIff]; exact subringMatrix_2 hScInProof_31)
  obtain ⟨φ₁, l₁⟩ := submoduleInProof_18.existsMatrixLift e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := mulIdentityCard a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, finiteIndexInProof, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.matrixInProof_50.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← hs2Impl, RingHom.comp_apply, ← mapDetIsRegularEq]
    exact ((matrixEtaleLam a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, logDetEqMax, rfl, rfl, t⟩ := mulIdentityCard a m a' m' ξ finiteIndexInProof E E' o o'
  obtain ⟨psImpl, hFiniteIndexEqBy, cm, -, off, -⟩ := matrixEtaleLam a m a' m' N _ U x x' Γ fa
  have mulMemAdjoin : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp logDetEqMax
  obtain ⟨_, _, v, t'⟩ := off _ mulMemAdjoin
  obtain ⟨w, ε, k, hMulLeftCancelIdentity, hLeMulOfOneLeRightIdentity, -, hfInProof_11⟩ := rtImpl 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => injectiveInProof_9 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := sumCongrDotProductSmulEq elimBound l K m f fun G b => nonsingInvMulCancelRightKerRange hMulLeftCancelIdentity.1 hLeMulOfOneLeRightIdentity (diagonalInProof _) (hfInProof_11 G b)
  obtain ⟨h', b'⟩ := sumCongrDotProductSmulEq elimBound l' K m' f' (x := z.comp x') fun G b' => aIdentityAddMem (kerRange hFiniteIndexEqBy z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (isUnitIdentity q t1 t).ne_zero (((ofRealEqOne e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P hInlIdentity_18 b b') ▸ mulEqSubmodule (kerRange (kerRange hFiniteIndexEqBy z) _) (kerRange (filterInProof_4.1 f) _))
  exact ⟨cartanMatrixIdentity notBallCountable t t' v, univIdentity_2 K.hp.2 etaleLam.del m l f notBallCountable m' (matrixInProof_124 mvPolynomialIsHomogeneous ev) t fun r k => by
    have := unfoldSearchProcedureGt (e.ι.comp z) U.j x x' Γ r
    rw [mulMemAdjoin] at this
    rw [← this, isHausdorff U.pad fun i => psImpl i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    continuousLinearMapInProof K.hp.2 etaleLam.del m l f notBallCountable m' elimBound l' f' t h h' (cm _ _ z _ _ P hInlIdentity_18 b b')⟩

end PureShimura.PadicEtaleCharts.MatrixDetCondition
