import P.PadicFrobeniusMethod.FrobeniusEigenvalues.MbM
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LagrangeCastSmulEqNsmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Finset Dt PureShimura.L Complex Polynomial
open matrixInProof_3 (Frame EtaleCoordinates Over DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open PadicFrobenius (padicAlgCl MatrixLiftCondition subringInProof_4)

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {d d' : ℕ} {x : MatrixMvPolynomialCondition D.n ℝ} {δ α β : FlipCondition D.n ℚ} {γ : memPts D.n}
theorem castEqMatrix (α β : FlipCondition D.n ℚ) : idealEqFinrank (α * β) = idealEqFinrank α * idealEqFinrank β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem mulIdentity_6 (α β : FlipCondition D.n ℚ) : algebraicIndependentEqZero (D' := D) (α * β) x = algebraicIndependentEqZero (D' := D) α (algebraicIndependentEqZero (D' := D) β x) :=
  (congrArg (· *ᵥ x) (mulIdentity_4 α β)).trans (mulVec_mulVec x _ _).symm
theorem arithmeticActionMulIdentity : algebraicIndependentEqZero (D' := D) (algebraMapIffMul γ) x = arithmeticAction γ x := congrFun (TorCondition.matrixEqArithmeticAction γ) x
theorem mulApplyOfRealAdd (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d' β) : DenEqvCondition D D (d * d') (α * β) := by
  obtain ⟨a, b, α', c, l, r, i⟩ := h
  obtain ⟨a', b', β', c', l', r', i'⟩ := h'
  have m : ∀ {α β}, D.Hom D α → D.Hom D β → D.Hom D (α * β) := fun {α β} h h' =>
    ⟨MvPolynomialIsHomogeneousCondition.mul h.1 h'.1, fun y k => (congrArg (· ∈ D.X) (mulIdentity_6 α β)).mpr (h.2 _ (h'.2 y k))⟩
  have n : ∀ {d d' : ℕ} {α β : FlipCondition D.n ℚ}, (∀ i j, (d * α i j).den = 1) → (∀ i j, (d' * β i j).den = 1) → ∀ i j,
      ((d * d' : ℕ) * (α * β) i j).den = 1 := fun {d d' α β} h h' i j => by
    rw [show (d * d' : ℕ) * (α * β) i j = (∑ k, (d * α i k).num * (d' * β k j).num : ℤ) by
      simp only [Int.cast_sum, Int.cast_mul, Rat.coe_int_num_of_den_eq_one (h _ _), Rat.coe_int_num_of_den_eq_one (h' _ _),
        mul_apply, mul_sum, Nat.cast_mul, mul_mul_mul_comm (d : ℚ) d'], Rat.den_intCast]
  exact ⟨mul_pos a a', m b b', β' * α', m c' c, by rw [mul_assoc, ← mul_assoc α', l, one_mul, l'],
    by rw [mul_assoc, ← mul_assoc β, r', one_mul, r], fun j k => ⟨n (fun j k => (i j k).1) (fun j k => (i' j k).1) j k,
      mul_comm d' d ▸ n (fun j k => (i' k j).2) (fun j k => (i k j).2) k j⟩⟩
theorem subMembershipAddIff (lv : F.CanonicalHeightsImpl) (h : γ ∈ D.subMembership 3) : DenEqvCondition D D 1 (algebraMapIffMul γ) :=
  have k : ∀ γ ∈ D.subMembership 3, D.Hom D (algebraMapIffMul γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, algebraMapIffMul γ⁻¹, k _ (inv_mem h), (idealIdentityIdentity γ).2, (idealIdentityIdentity γ).1, fun i j => by simp [algebraMapIffMul]⟩
theorem topCardGt (c : d.Coprime p) (h : ∀ i j, (d * α i j).den = 1) : ValuationSubringValuationCondition e.v (idealEqFinrank α) := fun i j => by
  have := Top.TopAdjoinIUnionTheory.cardGt_5 e.v.sumLeMul (d * α i j).num
  rwa [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (h i j), Rat.cast_mul, Rat.cast_natCast, map_mul, ← Int.cast_natCast,
    Top.TopAdjoinIUnionTheory.mvPolynomialIdentity e.v.sumLeMul e.v.hp.1 (valuationLePow_4 _) (Int.natCast_dvd_natCast.not.2 (e.v.hp.1.coprime_iff_not_dvd.1 c.symm)), one_mul] at this
theorem subringPos_3 (A : FlipCondition D.n ℤ) : ValuationSubringValuationCondition e.v (idealEqFinrank (matrixInProof_3.isAlgebraicIff A)) := topCardGt p.coprime_one_left fun i j => by simp
theorem aevalIdentity_687 {N : ℕ} {w : Fin N → Fin 3} {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // w a = j})
    {k : FlipCondition N ℂ} (h : filterPadicAlgCl w k) (f : ℂ[X]) : filterPadicAlgCl w (aeval k f) ∧ detEqFromCols q (aeval k f) = aeval (detEqFromCols q k) f := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun i j l => smul_eq_zero_of_right a (one_apply_ne fun z => l.ne (by rw [z])), matrixInProof_278 (R := ℂ) q ▸ rfl⟩
  | add f g a b =>
    rw [map_add, map_add, ← a.2, ← b.2]
    exact ⟨fun i j l => (congrArg₂ (· + ·) (a.1 i j l) (b.1 i j l)).trans (add_zero _), rfl⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, aeval_X, aeval_X, ← ih.2]
    exact ⟨ih.1.mul h, fromBlocksIdentity_2 q ih.1 h⟩

variable (H : filterInProof_5 e) {c : EtaleCoordinates e.w C e.s 3} (matrixInProof_8 : c ∈ e.𝒜 3) {E : subringInProof_4 e}
include H matrixInProof_8
theorem yIdentity_15 (auImpl : DetMatrixCondition_2) (R : CoeffEvalCondition e x δ) {ξ : c.R →+* e.w.V} (o : c.subringInProof_3 ξ x E) :
    ∃ finiteIndexInProof G, e.ι.comp finiteIndexInProof = ξ ∧ MatrixLiftCondition e c e.toRingHomSubtype finiteIndexInProof G ∧ filterPadicAlgCl e.s.w (G.map (ofRealIdentity e e.ι)) := by
  classical
  obtain ⟨-, ⟨d, cd, hk⟩, fx, wt, hw, hr⟩ := R
  obtain ⟨M, a, measureInProof_2, z, η, η', K, k, s, s', r, r', g, eq⟩ := starIdentity H matrixInProof_8 matrixInProof_8 cd hk o ((congrArg (c.subringInProof_3 ξ · E) fx).mpr o)
  have F := (c.fr _ _ _ o).2.1
  have grImpl := matrixMembership F (yMembership_13 o) (e.hH.2.1 ▸ e.hH.1.isKillingDistinct)
  have sp := (auImpl D x (yMembership_13 o) δ hk.2.1.1 (det_ne_zero_of_left_inverse hk.2.2.choose_spec.2.1) fx).2.1
  have pairIdentity : aeval (idealEqFinrank δ) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := (aeval_map_algebraMap ℂ _ _).trans
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  have matrixInProof_6 : ∀ b, ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).eval b = 0 → b ∈ rtImpl δ := fun b h =>
    mem_rootSet.2 ⟨sp.ne_zero, (eval_map_algebraMap _ b).symm.trans h⟩
  obtain ⟨P, ev, hEval_11⟩ : ∃ P : ℂ[X], (∀ b ∈ rtImpl δ, P.eval b = wt b) ∧ P.map (mvPolynomialPolynomial_3 e) = P := by
    let S := (rootSet_finite (minpoly ℚ δ) ℂ).toFinset
    have ev : ∀ b ∈ S, (Lagrange.interpolate S id fun b => (wt b : ℂ)).eval b = wt b := fun b m =>
      Lagrange.eval_interpolate_at_node (fun b => (wt b : ℂ)) (Set.injOn_id _) m
    have dg := Lagrange.degree_interpolate_lt (s := S) (fun b => (wt b : ℂ)) (Set.injOn_id _)
    refine ⟨_, fun b m => ev b ((Set.Finite.mem_toFinset _).2 m),
      eq_of_degrees_lt_of_eval_finset_eq S (degree_map_le.trans_lt dg) dg fun b m => ?_⟩
    have : mvPolynomialPolynomial_3 e b = b := sub_eq_zero.1 (e.v.ν.eq_zero.1 ((e.v.ν.nonneg _).eq_of_not_lt' fun l => by
      obtain ⟨q, t⟩ := (hr b ((Set.Finite.mem_toFinset _).1 m)).1 _ l
      have := Top.TopAdjoinIUnionTheory.subStrictBound_2 e.v.sumLeMul ((e.v.fr _).1.trans_lt t) t
      rw [map_sub e.v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
      exact this.false))
    exact (congrArg (Polynomial.eval · _) this.symm).trans ((eval_map_apply _ b).trans (by rw [ev b m, map_intCast]))
  have a0 : ad D.L ℂ (I • comapIdentity x) = aeval (idealEqFinrank δ) P := bIdentity_10 sp.map pairIdentity fun b z h t => by rw [hw z b h, aevalEqEval_10 h, ev b (matrixInProof_6 b t)]
  have hP : prodMemF e.s E x = aeval k P := overEqLift F ((F.2.1 _).symm.trans (a0 ▸ aevalIdentity_235 eq P))
  have mvPolynomialInProof : aeval k ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 :=
    overEqLift F ((aevalIdentity_235 eq _).symm.trans (by rw [pairIdentity, Matrix.mul_zero, Matrix.zero_mul]))
  obtain ⟨ζ, rfl⟩ := xIdentity_74 e H.valuationEqMinpoly H.elimBound a z (fun j => η' (c.t j) - η (c.t j)) (isUnitGtDet (z := ξ)
    (B := (detEqFromCols e.s.low k - 1) * detEqFromCols e.s.low K) (by
      rw [sub_mul, one_mul, ← fromBlocksIdentity_2 _ g.1 r.valuationLtOne.1, transpose_sub, mul_sub, ← r.evalInProof, ← r'.evalInProof, s, s', ← sub_mul]
      exact congrArg (· * _) (Matrix.ext fun i j => (congrArg (ofRealIdentity e z) (map_sub (a.d i) _ _)).trans (map_sub _ _ _))) (by
      rw [det_mul, map_mul]
      refine one_le_mul_of_one_le_of_one_le (detBound_5 fun b y y0Impl h => not_lt.1 fun l => ?_)
        (detBound_5 fun b y y0Impl h => (r.valuationLtOne.mulEqDiagonal_2 _ b y y0Impl h).ge)
      replace h : detEqFromCols e.s.low k *ᵥ y = (b + 1) • y := by rw [add_smul, one_smul, ← h, sub_mulVec, one_mulVec, sub_add_cancel]
      have m := matrixInProof_6 _ ((smul_eq_zero.1 ((aevalEqEval_10 h _).symm.trans (by
        rw [← (aevalIdentity_687 _ g.1 _).2, mvPolynomialInProof]; exact zero_mulVec y))).resolve_right y0Impl)
      have u : detEqFromCols e.s.low (prodMemF e.s E x) *ᵥ y = (1 : ℂ) • y := by rw [grImpl.detEqFromCols]; simp
      have x0 : comapIdentity x ≠ 0 := fun t => y0Impl (by
        rw [prodMemF, t, smul_zero, mulVec_zero, valueEqZero, one_smul] at u; exact u.symm.trans (zero_mulVec y))
      have traceEqZero : idealEqFinrank δ *ᵥ comapIdentity x = (1 : ℂ) • comapIdentity x := by
        rw [one_smul]; exact (comapIdentityEqOfReal (matrixInProof_4 δ) x).symm.trans (congrArg comapIdentity fx)
      rw [hP, (aevalIdentity_687 _ g.1 _).2, aevalEqEval_10 h, ev _ m, (hr _ m).2 1 (matrixInProof_6 _ ((smul_eq_zero.1 ((aevalEqEval_10 traceEqZero _).symm.trans (by
        rw [pairIdentity, zero_mulVec]))).resolve_right x0)) (by rwa [add_sub_cancel_right]), (smul_eq_zero.1 ((hw _ 1 traceEqZero).symm.trans (by
          rw [matrixMapSmulEq, smul_mulVec, valueEqZero_5, smul_zero]))).resolve_right x0, zero_smul, one_smul] at u
      exact y0Impl u.symm)) fun j => ⟨0, (map_zero _).trans ((map_sub z _ _).trans (sub_eq_zero.2
        (DFunLike.congr_fun (s'.trans s.symm) (c.t j)))).symm⟩
  obtain ⟨G₀, u₀⟩ := canonicalHeights_5 H measureInProof_2 ζ
  obtain ⟨G, u⟩ := canonicalHeights_5 H matrixInProof_8 (ζ.comp η)
  have t : ζ.comp η = ζ.comp η' := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1)
    (DFunLike.congr_fun (s.trans s'.symm) y)))
  have v := r'.fr ζ G₀ G rfl u₀ (t ▸ u)
  obtain ⟨K', -, i⟩ := r.valuationLtOne.fderivIdentity
  rw [Matrix.map_mul, mul_assoc, ← r.fr ζ G₀ G rfl u₀ u, ← mul_assoc, ← mul_assoc,
    (IsUnit.of_mul_eq_one_right K' i).mul_left_inj] at v
  refine ⟨_, G, s, u, zMembership grImpl (h' := (prodMemF e.s E x).map (mvPolynomialPolynomial_3 e)) (fun i j l => (congrArg (mvPolynomialPolynomial_3 e) (grImpl i j l)).trans (by
    split_ifs <;> simp)) ?_⟩
  rw [hP, aevalIdentity_235 v, ← congrArg (aeval (k.map (mvPolynomialPolynomial_3 e))) hEval_11]
  exact congrArg (· * _) (map_aeval_eq_aeval_map (ψ := (mvPolynomialPolynomial_3 e).mapMatrix) (RingHom.ext fun a => Matrix.ext fun i j => by
    simp [algebraMap_matrix_apply, apply_ite e.v.σ]) P k).symm

theorem subringEqRingHom {ξ : c.R →+* e.W} {G : FlipCondition e.s.N e.W} (o : c.subringInProof_3 (e.ι.comp ξ) x E) (u : MatrixLiftCondition e c e.toRingHomSubtype ξ G)
    (fl : filterPadicAlgCl e.s.w (G.map (ofRealIdentity e e.ι))) : ∃ b ∈ e.𝒜 3, ∃ finiteIndexInProof φ E', b.subringInProof_3 (e.ι.comp finiteIndexInProof) x E' ∧ matrixInProof_3.Lift b φ ∧ matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf (e.Φ b φ) ∧
      e.toRingHomSubtype.comp finiteIndexInProof = RingHom.comp finiteIndexInProof φ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  have inj : ∀ y, ofRealIdentity e e.ι y = 0 → y = 0 := fun y h => Subtype.ext (Subtype.ext h)
  obtain ⟨φ, f, t⟩ := id u
  obtain ⟨g, ⟨⟨isUnitDet_2, -⟩, -⟩, rfl⟩ := H.wn 3 c matrixInProof_8 φ f ξ G t
  obtain ⟨Y, t, eq⟩ := t
  have fg : filterPadicAlgCl e.s.w g := fun i j l => inj _ ((mul_eq_zero.1 (((map_mul _ _ _).symm.trans (congrArg _
    (diagonal_mul _ g i j).symm)).trans (fl i j l))).resolve_left (by rw [map_pow, map_natCast]; exact pow_ne_zero _ p0))
  obtain ⟨g', i⟩ := isUnitDet_2.exists_left_inv
  let q := Equiv.refl {a // e.s.w a = 2}
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have hMap_4 : Y.map ρ = 1 := (Matrix.ext fun i j => sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (by
    obtain ⟨y, h⟩ := Ideal.mem_span_singleton'.1 ((H.ty 3 c matrixInProof_8 φ f _ _ Y t).1 i j)
    exact (congrArg ρ h.symm).trans (by
      rw [map_mul, show ρ p = 0 from (IsLocalRing.residue_eq_zero_iff _).2 ((isUnitIff_6 e).not.2 (not_le.2
        ((congrArg e.v.ν (map_natCast (ofRealIdentity e e.ι) p)).trans_lt (valuationLePow_4 _)))), mul_zero])))).trans (Matrix.map_one ρ ρ.map_zero ρ.map_one)
  obtain ⟨b, submoduleInProof_8, η, k, y, φ', pMemIdeal, ⟨E', o'⟩, s, f', hFiniteIUnionIdentity⟩ := e.matrixInProof_50.can 3 c matrixInProof_8 φ _ x E f o
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
      have := (isUnit_det_of_left_inverse ((fromBlocksIdentity_2 q (fg.fderivIdentity i) fg).symm.trans ((congrArg (detEqFromCols q) i).trans (matrixInProof_278 q)))).map ρ
      refine fun z => this.ne_zero (Eq.trans ?_ z)
      refine (ρ.map_det _).trans ((congrArg det (Matrix.ext fun i j => ?_)).trans ((ρ.comp ξ).map_det _).symm)
      have := congrFun (congrFun ((congrArg (Matrix.map · ρ) eq).trans (Matrix.map_mul.trans (by rw [hMap_4, one_mul]))) i) j
      have w := e.hH.2.2 i
      rw [map_apply, PadicFrobenius.derivationSubmodule, diagonal_mul, show (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 0 by have := i.2; omega, pow_zero, one_mul] at this
      exact this))
  obtain ⟨K, r, -⟩ := finiteDimensionalNeIsIntegral H submoduleInProof_8 matrixInProof_8 dvd_rfl dvd_rfl p.coprime_one_left (botLtIdentity one_pos) pMemIdeal o' (by rw [s, adjoinIff]; exact o)
  obtain ⟨ζ, rfl⟩ := xIdentity_74 e H.valuationEqMinpoly H.elimBound b y _ (isUnitGtDet r.evalInProof (detBound_5 fun b y y0Impl h => (r.valuationLtOne.mulEqDiagonal_2 _ b y y0Impl h).ge))
    fun j => ⟨_, (DFunLike.congr_fun s (c.t j)).symm⟩
  obtain rfl : ζ.comp η = ξ := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) (DFunLike.congr_fun s y)))
  obtain ⟨_, Y', t', rfl⟩ := H.fb 3 b submoduleInProof_8 φ' f' ζ
  have v := r.fr ζ _ _ rfl ⟨φ', f', Y', t', rfl⟩ u
  obtain ⟨K', g', i'⟩ := r.valuationLtOne.fderivIdentity
  obtain ⟨-, -, h, hΦ⟩ := (e.matrixInProof_50.phi 3 b submoduleInProof_8).2.2 φ' f'
  obtain ⟨Ψ, j⟩ : ∃ Ψ, Ψ * (e.Φ b φ').map (ofRealIdentity e (e.ι.comp ζ)) = 1 := IsUnit.exists_left_inv (by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]
    exact (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by rw [map_pow, map_natCast]; exact (pow_ne_zero _ p0).isUnit)).mul
      (h.isUnit.map (ofRealIdentity e (e.ι.comp ζ)).mapMatrix))
  have := ((g'.1.map (map_zero (mvPolynomialPolynomial_3 e))).mul (fl.mul r.valuationLtOne.1)).mul ((filterPadicAlgCl.map hFiniteIUnionIdentity (map_zero _)).fderivIdentity j)
  rw [v, ← mul_assoc, ← Matrix.map_mul, i', Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, mul_assoc] at this
  change filterPadicAlgCl e.s.w (Y'.map (ofRealIdentity e e.ι) * ((e.Φ b φ').map (ofRealIdentity e (e.ι.comp ζ)) * Ψ)) at this
  rw [mul_eq_one_comm.1 j, mul_one] at this
  exact ⟨b, submoduleInProof_8, ζ, φ', E', o', f', hFiniteIUnionIdentity, (H.ty 3 b submoduleInProof_8 φ' f' _ _ Y' t').2 ((dualIff e).2 fun i k l => inj _ (this i k l))⟩

omit H matrixInProof_8
theorem traceEqSum (valuationEqMinpoly : PadicFrobenius.CoprimeSubalgebraConditionCondition) (elimBound : PadicFrobenius.SubringCountableCondition) (lv : F.CanonicalHeightsImpl) (c2 : F.C2Impl) (m0 : AdelicGaloisAction.modelInProof_2) (auImpl : DetMatrixCondition_2) (ok : PadicFrobenius.MatrixLiftCondition_2) (ty : PadicFrobenius.PointsUniformCondition)
    (nat : PadicFrobenius.MatrixConditionMatrixCondition) (fb : PadicFrobenius.MvPolynomialSubringCondition_2) (idealIdentity : PadicFrobenius.ValuationConditionInlCondition) : CanonicalHeightsSubgroupZMod := fun D C g S => (elimDistinct valuationEqMinpoly elimBound c2 ok ty nat fb idealIdentity D C g S).imp
  fun _ h => ⟨h.1, fun p _ e s l x δ R x' u mk => by
  have H := h.2 p e s l
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  obtain ⟨c, matrixInProof_8, ξ, E, o⟩ := e.matrixInProof_50.cover 1 x p.coprime_one_left R.1
  obtain ⟨ξ, G, rfl, t, fl⟩ := yIdentity_15 H matrixInProof_8 auImpl R o
  obtain ⟨b, submoduleInProof_8, ζ, φ, E', o', f, hFiniteIUnionIdentity, cm⟩ := subringEqRingHom H matrixInProof_8 o t fl
  obtain ⟨γ, hγ, fr, E₁, E₂, o₁, o₂, eq⟩ := e.matrixInProof_50.ord b submoduleInProof_8 φ f hFiniteIUnionIdentity _ x E' o'
  obtain ⟨i, θ, co, -⟩ := e.matrixInProof_50.fn 3 b submoduleInProof_8
  obtain ⟨j, hδ⟩ := e.oneLtLog.mulEqPow_2.1
  replace hδ := mulApplyOfRealAdd hδ (subMembershipAddIff lv hγ)
  change DenEqvCondition D D _ (e.δ * matrixInProof_3.isAlgebraicIff γ.1) at hδ
  generalize e.δ * matrixInProof_3.isAlgebraicIff γ.1 = α at fr o₂ eq hδ
  have MatrixPderivGtNotAndCases : e.w.ValuationValuationSubringCondition e.v.σ := fun y h => (comapIffValuation_14 e).2 ((e.v.fr y).2 ((e.valuationLePow_2 y).1 h))
  obtain ⟨r, tendstoGtAtTop, hr⟩ := ((C.ex 3 _ three_pos dvd_rfl (e.oneLtLog.fix _ (.inl MatrixPderivGtNotAndCases)).1).2 _ _ _ mk (C.wf _ _ _ _ mk).2.2.1).2.2
  obtain ⟨c1, q1Impl⟩ := co _ _ _ o₁
  obtain ⟨c2, q2Impl⟩ := co _ _ _ o₂
  obtain ⟨γ', hγ', rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ c2.1 _ (C.wf _ _ _ _ mk).2.1).1
    ⟨r * e.v.σ (C.θ 3 x i) / C.θ 3 (algebraicIndependentEqZero α x) i, div_ne_zero (mul_ne_zero tendstoGtAtTop ((_root_.map_ne_zero _).2 c1.2.1)) c2.2.1, hr.trans (_root_.funext fun k => by
      have := (q2Impl k).symm.trans (((congrArg (ofRealIdentity e e.ι) (DFunLike.congr_fun cm (θ k))).symm.trans (e.hK.1 _)).trans (congrArg e.v.σ (q1Impl k)))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, map_div₀, mul_assoc,
        mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 c1.2.1)])⟩
  refine ⟨algebraMapIffMul γ' * α, ⟨j, by simpa only [one_mul, mul_one] using mulApplyOfRealAdd (subMembershipAddIff lv hγ') hδ⟩, (mulIdentity_6 _ _).trans arithmeticActionMulIdentity,
    fun M _ countableMvPolynomial => ?_, fun d β cd hβ hx z k a z0 hz ha => ?_⟩
  · obtain ⟨γ₁, h₁, sp, ⟨n, A, ev⟩, -⟩ := fr _ _ u MatrixPderivGtNotAndCases mk M 0 countableMvPolynomial
    have lc := (((e.oneLtLog.towerImpl M 0 countableMvPolynomial).1 _ _ ⟨_, sp.choose_spec.2.1, sp.choose_spec.2.1, fun _ _ _ => by
      rw [sub_self, map_zero]; exact zero_lt_one⟩).2 (γ₁ * γ'⁻¹) (mul_mem h₁ (inv_mem hγ')) (by
        rwa [← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right])).1
    choose B hB using (((lv D _).1 _).1 (inv_mem lc)).2
    refine eqvInProof_10 (dvd_mul_left M 3) ((C.wf _ _ _ _ mk).2.2.2.1 M _ (by omega) (dvd_mul_left M 3))
      ⟨n, (γ₁ * γ'⁻¹)⁻¹.1 * A + p ^ n • (of B * u (3 * M)), ?_⟩
    have w : algebraMapIffMul (γ₁ * γ'⁻¹)⁻¹ - 1 = ((3 * M : ℕ) : ℚ) • SubgroupZModCondition.isAlgebraicIff (of B) := Matrix.ext fun i k => by
      simpa [algebraMapIffMul, SubgroupZModCondition.isAlgebraicIff, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hB i k)
    have w' : algebraMapIffMul γ' = algebraMapIffMul (γ₁ * γ'⁻¹)⁻¹ * algebraMapIffMul γ₁ := (congrArg algebraMapIffMul (by group)).trans (idealIdentityIdentity_2 _ _)
    change (p : ℚ) ^ n • (algebraMapIffMul γ₁ * α - SubgroupZModCondition.isAlgebraicIff (u (3 * M))) = _ • SubgroupZModCondition.isAlgebraicIff A at ev
    rw [castRingHomIdentity_7 (_ + _), map_add, map_nsmul, map_mul, map_mul, ← castRingHomIdentity_7 A, ← castRingHomIdentity_7 (of B), ← castRingHomIdentity_7 (u _), smul_add, ← mul_smul_comm,
      ← ev, smul_comm, ← smul_mul_assoc, ← w, w', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_smul_comm, ← smul_add]
    exact congrArg _ (by change _ = algebraMapIffMul _ * _ + _; noncomm_ring)
  have F := (b.fr _ _ _ o₁).2.1
  by_cases z1Impl : E₁ *ᵥ z = 0
  · have cp := (F.2.2.1 z).1 z1Impl
    obtain rfl : k = 0 := Int.cast_eq_zero.1 ((smul_eq_zero.1 (hz.symm.trans (by
      rw [matrixMapSmulEq, smul_mulVec]; exact smul_eq_zero_of_right _ (cp x c1.1)))).resolve_right z0)
    obtain ⟨γ₁, h₁, -, -, off⟩ := fr _ _ u MatrixPderivGtNotAndCases mk 1 1 p.coprime_one_left
    obtain ⟨-, -, B', -, iMemRules, -, totalDegreeIffEval⟩ := mulApplyOfRealAdd hβ (subMembershipAddIff lv (mul_mem hγ' (inv_mem h₁)))
    rw [mul_one] at totalDegreeIffEval
    obtain ⟨u', wf, -⟩ := (m0 D (AdelicGaloisAction.linExpSym C) _ _ _ u mk).1
    choose Z hZImpl using (wf.inv p e.v.hp.1.pos).1
    obtain ⟨s, i, s1, s2⟩ := monicEqAlgebraMap e.v z0
    choose y hy eyImpl using off (s • z) (fun i => (e.valuationLePow_2 _).2 (s2 i)) fun y h => by rw [mulVec_smul, cp y h, smul_zero]
    replace ha : idealEqFinrank (β * algebraMapIffMul (γ' * γ₁⁻¹)) *ᵥ idealEqFinrank (algebraMapIffMul γ₁ * α) *ᵥ (s • z) = a • s • z := by
      rw [mulVec_mulVec, ← castEqMatrix, mul_assoc, ← mul_assoc _ (algebraMapIffMul γ₁), show algebraMapIffMul (γ' * γ₁⁻¹) * algebraMapIffMul γ₁ = algebraMapIffMul γ' from
        (idealIdentityIdentity_2 _ _).symm.trans (congrArg algebraMapIffMul (inv_mul_cancel_right γ' γ₁)), mulVec_smul, ha, smul_comm]
    generalize s • z = z at s1 s2 eyImpl ha
    have smImpl : ∀ {y : ℂ}, e.v.ν y ≤ 1 → e.v.ν (p * y) < 1 := fun h =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (valuationLePow_4 _) h)
    have differentiableOnGtEval : ∀ i, e.v.ν ((idealEqFinrank (algebraMapIffMul γ₁ * α) *ᵥ z) i - (idealEqFinrank (matrixInProof_3.isAlgebraicIff (u p)) *ᵥ z) i) < 1 := fun i => by
      have := eyImpl i
      simp only [pow_one] at this
      rw [← Pi.sub_apply, ← sub_mulVec, ← Matrix.map_sub _ Rat.cast_sub]
      exact (congrArg e.v.ν this).trans_lt (smImpl ((e.valuationLePow_2 _).1 (hy i)))
    have le : ∀ {U}, ValuationSubringValuationCondition e.v U → ∀ {z : MatrixMvPolynomialCondition D.n ℂ}, (∀ i, e.v.ν (z i) ≤ 1) → ∀ i, e.v.ν ((U *ᵥ z) i) ≤ 1 := fun h _ k i =>
      le_of_forall_gt fun r l => h.valuationStrictBound (one_pos.trans l) (fun j => (k j).trans_lt l) i
    have a1 := le (topCardGt cd fun i j => (totalDegreeIffEval i j).1) (fun i => sub_add_cancel _ ((idealEqFinrank (matrixInProof_3.isAlgebraicIff (u p)) *ᵥ z) i) ▸
      (e.v.sumLeMul _ _).trans (max_le (differentiableOnGtEval i).le (le (subringPos_3 _) s2 i))) i
    rw [ha, Pi.smul_apply, s1, smul_eq_mul, mul_one] at a1
    refine a1.eq_of_not_lt fun l => ?_
    have a2 := (topCardGt cd fun i j => (totalDegreeIffEval j i).2).valuationStrictBound one_pos (z := a • z) fun i =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) l (s2 i))
    rw [← ha, mulVec_mulVec, ← castEqMatrix, iMemRules, singleIdentity_4, one_mulVec] at a2
    have a3 := Top.TopAdjoinIUnionTheory.subStrictBound_2 e.v.sumLeMul ((subringPos_3 (u' p)).valuationStrictBound one_pos (fun i => sub_sub_cancel _ ((idealEqFinrank (matrixInProof_3.isAlgebraicIff (u p)) *ᵥ z) i) ▸
      Top.TopAdjoinIUnionTheory.subStrictBound_2 e.v.sumLeMul (a2 i) (differentiableOnGtEval i)) i) (smImpl (le (subringPos_3 (of Z)) s2 i))
    rw [mulVec_mulVec, show idealEqFinrank (matrixInProof_3.isAlgebraicIff (u' p)) * idealEqFinrank (matrixInProof_3.isAlgebraicIff (u p)) = (p : ℂ) • idealEqFinrank (matrixInProof_3.isAlgebraicIff (of Z)) + 1 from
      eq_add_of_sub_eq (Matrix.ext fun i k => by simpa [mul_apply, one_apply] using congrArg (Int.cast : ℤ → ℂ) (hZImpl i k)),
      add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, s1, map_one] at a3
    exact a3.false
  obtain ⟨-, -, -, -, -, -, -, K, -, -, -, -, dotProductInProof, eK⟩ := starIdentity H submoduleInProof_8 submoduleInProof_8 ((mul_one d).symm ▸ cd) (mulApplyOfRealAdd hβ (subMembershipAddIff lv hγ')) o₂
    (by rw [mulIdentity_6, arithmeticActionMulIdentity, hx]; exact o₁)
  obtain ⟨-, -, h, hΦ⟩ := (e.matrixInProof_50.phi 3 b submoduleInProof_8).2.2 φ f
  have hConeEquivFrame : (e.Φ b φ).map (ofRealIdentity e (e.ι.comp ζ)) = diagonal (fun c => (p : ℂ) ^ (2 - e.s.w c : ℕ)) * h.1.map (ofRealIdentity e (e.ι.comp ζ)) := by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]; simp only [map_pow, map_natCast]
  have mvPolynomialPowerSeries := filterPadicAlgCl.map (f := ofRealIdentity e (e.ι.comp ζ)) hFiniteIUnionIdentity (map_zero _)
  have submoduleInProof_71 := exceptionalInl (e.ι.comp ζ) h.isUnit fun i j l => (mul_eq_zero.1 ((diagonal_mul _ _ i j).symm.trans
    ((congrFun (congrFun hConeEquivFrame i) j).symm.trans (mvPolynomialPowerSeries i j l)))).resolve_left (pow_ne_zero _ p0)
  have ev : (K * (e.Φ b φ).map (ofRealIdentity e (e.ι.comp ζ))) *ᵥ E₁ *ᵥ z = (p * a) • E₁ *ᵥ z := by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← show _ = (e.Φ b φ).map (ofRealIdentity e (e.ι.comp ζ)) * E₁ from eq, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← eK, Matrix.mul_assoc, ← castEqMatrix, mul_assoc, smul_mulVec, ← mulVec_mulVec, ha, mulVec_smul, smul_smul]
  have submoduleGt_4 := canonicalHeightsIdentity_2 F z
  rw [hz, mulVec_smul] at submoduleGt_4
  have grImpl := matrixMembership F c1.1 (e.hH.2.1 ▸ e.hH.1.isKillingDistinct)
  generalize E₁ *ᵥ z = y at z1Impl ev submoduleGt_4
  obtain ⟨i, hi, aevalEqZero⟩ := exists_min_image (univ.filter fun i => y i ≠ 0) e.s.w ((Function.ne_iff.1 z1Impl).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, h⟩)
  replace hi := (mem_filter.1 hi).2
  let q := Equiv.refl {a // e.s.w a = e.s.w i}
  have y0Impl : ∀ c, e.s.w c < e.s.w i → y c = 0 := fun c l => by_contra fun z => (aevalEqZero c (mem_filter.2 ⟨mem_univ _, z⟩)).not_gt l
  have k1Impl := congrFun (consIdentity q grImpl.linearMapIff y0Impl) ⟨i, rfl⟩
  rw [grImpl.detEqFromCols, submoduleGt_4, smul_mulVec, one_mulVec] at k1Impl
  obtain rfl : 1 - ((e.s.w i : ℕ) : ℤ) = k := by exact_mod_cast mul_right_cancel₀ hi k1Impl
  have k2Impl := consIdentity q (dotProductInProof.1.mul mvPolynomialPowerSeries) y0Impl
  rw [ev, fromBlocksIdentity_2 q dotProductInProof.1 mvPolynomialPowerSeries, show detEqFromCols q ((e.Φ b φ).map (ofRealIdentity e (e.ι.comp ζ))) = (p : ℂ) ^ (2 - e.s.w i : ℕ) •
    detEqFromCols q (h.1.map (ofRealIdentity e (e.ι.comp ζ))) from Matrix.ext fun a c => (congrFun (congrFun hConeEquivFrame a) c).trans
      ((diagonal_mul _ _ _ _).trans (by rw [a.2]; rfl)), mul_smul_comm, ← fromBlocksIdentity_2 q dotProductInProof.1 submoduleInProof_71.1, smul_mulVec,
    ← eq_inv_smul_iff₀ (pow_ne_zero _ p0)] at k2Impl
  have k3 := (dotProductInProof.mul submoduleInProof_71).mulEqDiagonal_2 q _ _ (fun z => hi (congrFun z ⟨i, rfl⟩)) (k2Impl.trans (smul_smul _ (p * a) _))
  have ρ := (e.v.ν.pos p0).ne'
  rw [map_mul, map_inv₀, map_pow, map_mul, inv_mul_eq_one₀ (pow_ne_zero _ ρ)] at k3
  refine mul_left_cancel₀ ρ (k3.symm.trans ?_)
  rw [← zpow_one_add₀ ρ, ← zpow_natCast]
  exact congrArg _ (by omega)⟩

end PureShimura.SpecialPointFrobenius
