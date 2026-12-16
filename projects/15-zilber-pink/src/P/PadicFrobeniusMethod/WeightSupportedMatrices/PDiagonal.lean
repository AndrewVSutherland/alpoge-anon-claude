import P.PadicFrobeniusMethod.WeightSupportedMatrices.JacobsonFactorial
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Restrict
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices GMemOfEqOfMemTheory
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G T)
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)

variable {n l m m' p c : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {g g' k P P' P'' : FlipCondition n A} {φ : A →+* A}
theorem isUnitDet (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem topIffTor (a : IsUnitCondition H.L g) (b : IsUnitCondition H.L g') : IsUnitCondition H.L (g * g') := (addMemIsUnitNonsingInvIff (topIff_2.2 a) (topIff_2.2 b)).1
theorem topIffTor_2 (a : IsUnitCondition H.L g) : IsUnitCondition H.L g⁻¹ := (isAlgebraicValuation (topIff_2.2 a)).1
theorem tor (γ : ChevalleyGroups.Decompositions.StdIsUnitSepKaData H A) (a : IsUnitCondition H.L g) (h : ∀ i j, g i j ≠ 0 → H.wt i = H.wt j) : g ∈ T H ⊤ :=
  γ.tor a.2 (mul_nonsing_inv _ (isUnitDet a.1)) (fun i j e => by_contra fun z => e (sub_eq_zero.2 (h i j z))) fun _ => trivial
theorem cardPolynomialIdentity {d : Fin n → A} (i j) (h : diagonal d i j ≠ 0) : H.wt i = H.wt j := by_contra fun e => h (diagonal_apply_ne _ fun z => e (z ▸ rfl))
theorem matrixSumApply_2 {f : A →+* B} (i : Function.Injective f) (h : L.MvPolynomialIsHomogeneousCondition H.L (g.map f)) : L.MvPolynomialIsHomogeneousCondition H.L g := fun x => Matrix.map_injective i (by
  simpa only [Matrix.map_mul, ← algebraMapIdentity_2, ringHomMapMulVecEq] using h (f ∘ x))
theorem subalgebraIffIdeal {I : Ideal A} : ChevalleyGroups.ForAllDataStdCondition I g g' ↔ g.map (Ideal.Quotient.mk I) = g'.map (Ideal.Quotient.mk I) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem oneIdentity_15 (f : A →+* B) : (1 : FlipCondition n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem subringBound_12 (f : A →+* B) [IsLocalHom f] (s : Function.Surjective f) (h2 : IsUnit (2 : A)) :
    G H Λ (⊤ : Subring B) ≤ (G H Λ (⊤ : Subring A)).map f.mapMatrix :=
  sup_le (ChevalleyGroups.maxBound fun ν u _ _ => by
    obtain ⟨a, e⟩ := s u
    exact ⟨_, ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem ν (u := (isUnit_of_map_unit f a (e ▸ u.isUnit)).unit) trivial trivial),
      (ChevalleyGroups.mapMatrixEqUnits f ν _).trans (congrArg _ (Units.ext e))⟩) (ChevalleyGroups.monotoneLe fun i a b r _ => by
    obtain ⟨r, rfl⟩ := s r
    exact ⟨_, ChevalleyGroups.leSupRightMvPolynomialMem a b trivial, ChevalleyGroups.mapMatrixIdentity_3 f h2 i r⟩)
theorem mulIdentity_1352 {S S' : Subring A} (a : g ∈ T H S) (b : g' ∈ T H S') : g * g' = g' * g := by
  obtain ⟨_, rfl⟩ := ChevalleyGroups.tEqDiagonal a
  obtain ⟨_, rfl⟩ := ChevalleyGroups.tEqDiagonal b
  exact commute_diagonal _ _
theorem diagonalInProof (d : Fin n → A) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem gInProof (h : CommuteIsHomogeneousCondition φ P P' g) (k : CommuteIsHomogeneousCondition φ P' P'' g') : CommuteIsHomogeneousCondition φ P P'' (g' * g) := by
  rw [CommuteIsHomogeneousCondition, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem mulNonsingInvCancelRightMulAssoc (u : g * g' = 1) (h : CommuteIsHomogeneousCondition φ P P' g) : CommuteIsHomogeneousCondition φ P' P g' := by
  rw [CommuteIsHomogeneousCondition, ← mul_one (_ * P'), ← u, mul_assoc, ← mul_assoc P', h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 u,
    oneIdentity_15, one_mul]
theorem valueEqZero_376 (σ : ChevalleyGroups.Std H) {i} (h : H.wt i ≠ 0) : ∃ j, H.wt j = 0 := by
  obtain ⟨a, -⟩ := Function.ne_iff.1 h
  obtain ⟨j, e⟩ := Finset.card_pos.1 (σ.rank.symm ▸ a.pos)
  exact ⟨j, (Finset.mem_filter.1 e).2⟩

section
variable {F : Type} [Field F] {O : ValuationSubring F} {s : FlipCondition n F}
theorem subringEqDiagonal (κ : polynomialInProof_3 H c) (u : IsUnit (c.factorial : O)) (lb : ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → ∃ b ∈ O, b * (η i i - 1) = 1) →
      ∀ g ∈ G H ⊤ (⊤ : Subring F), ∀ k ∈ G H ⊤ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, (t * g) i j ∈ O ∧ (t * g)⁻¹ i j ∈ O)
    (hs : s ∈ G H ⊤ ⊤) {x : FlipCondition n O} (a : IsUnitCondition H.L x) {d : Fin n → O} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1))
    (e : (diagonal d).map O.subtype * s = s * x.map O.subtype) :
    ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H ⊤ (⊤ : Subring O), k.map O.subtype = t * s ∧ diagonal d * k = k * x := by
  obtain ⟨γ, δ⟩ := κ.existsIsUnitFactorial F (isUnitFactorial_3 u O.subtype)
  have as := γ.lieInProof_4 hs
  have natDegreeLeIffCoeffEqZeroCoeffEq : (diagonal d).map O.subtype ∈ T H ⊤ := tor δ (by
    rw [← mul_nonsing_inv_cancel_right s (Matrix.map _ _) (isUnitDet as.1), e]; exact topIffTor (topIffTor as (mapMatrixInProof_2 a _)) (topIffTor_2 as)) (by
    rw [diagonal_map (map_zero _)]; exact cardPolynomialIdentity)
  have aevalInProof_93 := κ.loc O u x a F O.subtype (by
    rw [← nonsing_inv_mul_cancel_left s (Matrix.map _ _) (isUnitDet as.1), ← e]; exact mul_mem (emptyMembership γ.toTwoFamGenSymData hs) (mul_mem (ChevalleyGroups.gMembership natDegreeLeIffCoeffEqZeroCoeffEq) hs))
  obtain ⟨t, ht, h⟩ := lb _ natDegreeLeIffCoeffEqZeroCoeffEq (fun i z => let ⟨b, w⟩ := (v i z).exists_left_inv
    ⟨b, b.2, by simpa using congrArg O.subtype w⟩) s hs _ (supLeMaxBoundMem O.subtype (κ.existsIsUnitFactorial O u).1.two (fun a _ => a.2) aevalInProof_93) e
  have analyticAtId := mul_mem (ChevalleyGroups.gMembership ht) hs
  have polynomialInProof := γ.lieInProof_4 analyticAtId
  have i := O.subtype_injective
  refine ⟨t, ht, of fun i j => ⟨_, (h i j).1⟩, κ.loc O u _ ⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse
    (B := of fun i j => ⟨_, (h i j).2⟩) (Matrix.map_injective i ?_)), matrixSumApply_2 i polynomialInProof.2⟩ F O.subtype analyticAtId, rfl, Matrix.map_injective i ?_⟩
  · exact Matrix.map_mul.trans ((mul_nonsing_inv _ (isUnitDet polynomialInProof.1)).trans (oneIdentity_15 _).symm)
  · refine Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)
    change _ * (t * s) = t * s * _
    rw [← mul_assoc, mulIdentity_1352 natDegreeLeIffCoeffEqZeroCoeffEq ht, mul_assoc, e, mul_assoc]
end
theorem diagonalEqMul [IsLocalRing A] [IsDomain B] (κ : polynomialInProof_3 H c) (u : IsUnit (c.factorial : A)) {I : Ideal A} (m : I.IsMaximal) {ι : A →+* B}
    (i : Function.Injective ι) {ρ : B →+* A ⧸ I} (r : ρ.comp ι = Ideal.Quotient.mk I)
    (reg : ∀ t₀ ∈ T H (⊤ : Subring A), (∀ i, H.wt i ≠ 0 → IsUnit (t₀ i i - 1)) → ∀ g ∈ G H ⊤ (⊤ : Subring A), ChevalleyGroups.ForAllDataStdCondition I g t₀ →
      ∃ k ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring A), ChevalleyGroups.ForAllDataStdCondition I k 1 ∧ k * g = t * k)
    (a : IsUnitCondition H.L g) {d : Fin n → A} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1)) (v' : ∀ i j, H.wt i ≠ H.wt j → IsUnit (d i - d j))
    {k : FlipCondition n B} (hk : k ∈ G H ⊤ ⊤) (e : (diagonal d).map ι * k = k * g.map ι) :
    diagonal d ∈ T H ⊤ ∧ ∃ ε ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring B), ε.map ι = t * k := by
  obtain ⟨γ, δ⟩ := κ.existsIsUnitFactorial A u
  obtain ⟨γ', δ'⟩ := κ.existsIsUnitFactorial B (isUnitFactorial_3 u ι)
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalRing.eq_maximalIdeal m ▸ inferInstanceAs (IsLocalHom (IsLocalRing.residue A))
  have ackBound_6 := γ'.lieInProof_4 hk
  have hPowIdentity_18 := isUnitDet ackBound_6.1
  have natDegreeLeIffCoeffEqZeroCoeffEq : diagonal d ∈ T H ⊤ := tor δ ⟨(isUnit_iff_isUnit_det _).2 (by
    have := congrArg det e
    rw [det_mul, det_mul, mul_comm, hPowIdentity_18.mul_right_inj] at this
    exact i ((ι.map_det _).trans (this.trans (ι.map_det _).symm)) ▸ isUnitDet a.1), matrixSumApply_2 i (by
    rw [← mul_nonsing_inv_cancel_right k (Matrix.map _ _) hPowIdentity_18, e]; exact (topIffTor (topIffTor ackBound_6 (mapMatrixInProof_2 a _)) (topIffTor_2 ackBound_6)).2)⟩ cardPolynomialIdentity
  obtain ⟨y, hy, (w : y.map _ = _)⟩ := subringBound_12 _ Ideal.Quotient.mk_surjective γ.two (supLeMaxBoundMem ρ γ'.two (fun _ _ => trivial) hk)
  have ay := γ.lieInProof_4 hy
  have mm : ∀ z : FlipCondition n A, (z.map ι).map ρ = z.map (Ideal.Quotient.mk I) := fun z => r ▸ rfl
  have e1 : (y * g * y⁻¹).map (Ideal.Quotient.mk I) = (diagonal d).map (Ideal.Quotient.mk I) := by
    rw [Matrix.map_mul, Matrix.map_mul, w, ← mm g, ← Matrix.map_mul, ← e, Matrix.map_mul, mm, ← w, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ (isUnitDet ay.1), oneIdentity_15, mul_one]
  obtain ⟨z, hz, t, ht, z1Impl, e2⟩ := reg _ natDegreeLeIffCoeffEqZeroCoeffEq (fun i h => diagonal_apply_eq d i ▸ v i h) _ (by
    letI := Ideal.Quotient.field I
    refine κ.loc A u _ (topIffTor (topIffTor ay a) (topIffTor_2 ay)) _ (Ideal.Quotient.mk I) ?_
    rw [e1]; exact supLeMaxBoundMem _ γ.two (fun _ _ => trivial) (ChevalleyGroups.gMembership natDegreeLeIffCoeffEqZeroCoeffEq)) (subalgebraIffIdeal.2 e1)
  obtain ⟨t, rfl⟩ := ChevalleyGroups.tEqDiagonal ht
  have e3Impl : (z * y).map ι * k⁻¹ * (diagonal d).map ι = (diagonal t).map ι * ((z * y).map ι * k⁻¹) := by
    rw [← mul_assoc, ← Matrix.map_mul, ← mul_assoc, ← e2, mul_assoc z, nonsing_inv_mul_cancel_right _ _ (isUnitDet ay.1), ← mul_assoc,
      Matrix.map_mul (M := g), mul_assoc, mul_assoc, ← nonsing_inv_mul_cancel_left k (g.map ι) hPowIdentity_18, ← e, mul_assoc,
      mul_nonsing_inv_cancel_right _ _ hPowIdentity_18]
  have e4 : ((z * y).map ι * k⁻¹).map ρ = 1 := by
    rw [Matrix.map_mul, mm, Matrix.map_mul, subalgebraIffIdeal.1 z1Impl, oneIdentity_15, one_mul, w, ← Matrix.map_mul, mul_nonsing_inv _ hPowIdentity_18, oneIdentity_15]
  refine ⟨natDegreeLeIffCoeffEqZeroCoeffEq, _, mul_mem hz hy, _, tor δ' (topIffTor (mapMatrixInProof_2 (γ.lieInProof_4 (mul_mem hz hy)) ι) (topIffTor_2 ackBound_6)) fun a b h => ?_,
    (nonsing_inv_mul_cancel_right _ _ hPowIdentity_18).symm⟩
  generalize (z * y).map ι * k⁻¹ = M at e3Impl e4 h
  have e5 : ∀ a b, M a b ≠ 0 → d b = t a := fun a b h => i (mul_left_cancel₀ h (by
    simpa [diagonal_map (map_zero ι), mul_comm] using congrFun₂ e3Impl a b))
  by_contra f
  have := v' a b f
  rw [e5 a b h, e5 a a fun z => by simpa [z] using congrFun₂ e4 a a, sub_self] at this
  exact not_isUnit_zero this

section
variable {q : Fin m → Fin n} (i : Function.Injective q) (w : ∀ a, -1 ≤ H.wt a ⬝ᵥ μ) (r : ∀ a, a ∈ Set.range q ↔ H.wt a ⬝ᵥ μ = -1)
include i w r
theorem lowIdentity_3 (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (v : MatrixMvPolynomialCondition n A) (j) : ∑ a, g (q j) a * v a = ∑ a, g (q j) (q a) * v (q a) :=
  (Fintype.sum_of_injective q i _ _ (fun a h => by
    rw [f _ _ (((r _).1 ⟨j, rfl⟩).trans_lt ((w a).lt_of_ne' (mt (r a).2 h))), zero_mul]) fun _ => rfl).symm
theorem fromBlocksIdentity_2 (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) : (g * g').submatrix q q = g.submatrix q q * g'.submatrix q q :=
  Matrix.ext fun a b => lowIdentity_3 i w r f (fun c => g' c (q b)) a
theorem isUnitSubmatrix {d : Fin n → A} (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k) (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (u : IsUnit (k * g)) (v : ∀ a, H.wt a ≠ 0 → IsUnit (d a - 1))
    (e : k * g' = diagonal d * (k * g)) : IsUnit (g'.submatrix q q - g.submatrix q q).det := by
  refine isUnit_of_mul_isUnit_right (x := (k.submatrix q q).det) ?_
  rw [← det_mul, mul_sub, ← fromBlocksIdentity_2 i w r f, ← fromBlocksIdentity_2 i w r f, e, fromBlocksIdentity_2 i w r (diagonalInProof d), ← sub_one_mul, det_mul,
    submatrix_diagonal _ _ i, ← diagonal_one, diagonal_sub, det_diagonal]
  refine (IsUnit.prod_univ_iff.2 fun a => v _ fun z => ?_).mul (isUnit_det_of_right_inverse (B := (k * g)⁻¹.submatrix q q) ?_)
  · simpa [z] using (r _).1 ⟨a, rfl⟩
  · rw [← fromBlocksIdentity_2 i w r (mulEqSubmodule f f'), mul_nonsing_inv _ (isUnitDet u), submatrix_one _ i]
end
theorem flipCondition (γ : FrobeniusMatrices.TwoFamGenSymData H μ A) {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {d x y} (h : MvPowerSeriesLiftCondition H a b d x y g) (u : IsUnitCondition H.L g) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) {i}
    (z : H.wt i ⬝ᵥ μ = -1) : (∑ j, d (y (b.t j)) • fun c => y (b.A j c)) i = (g *ᵥ ∑ j, d (x (a.t j)) • fun c => x (a.A j c)) i := by
  rw [MvPowerSeriesLiftCondition, u.2, ← eq_sub_iff_add_eq, ← sub_mul, ← L.subIdentity] at h
  by_contra e
  have : 0 ≤ H.wt i ⬝ᵥ μ := γ.mvPolynomialInProof_9 (blockTriangularIff.1 (aIdentityAddMem f (isUnitDet u.1).isRegular
    fun a b t => (congrFun₂ h a b).symm.trans ((congrArg d (f a b t)).trans (map_zero d)))) i (sub_ne_zero.2 e)
  omega

end PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
