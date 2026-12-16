import P.PureShimuraBounds.CanonicalModels.SubmoduleCompletionCondition
import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.PureShimuraBounds.CanonicalModels.SmulEqMulDiagonalOperator
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.SiegelModularVarieties.PureShimuraAssembly.CcForallMemMap
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasStrictFDerivAtHasStrictFDerivAt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.EvalMvPolynomialBijTheory
open PureShimura PureShimura.H PureShimura.L PureShimura.H.MaxStepsIsLeTheory Matrix
open Complex hiding exp
open NormedSpace (exp)

variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {a : ℂ} {M M' N : FlipCondition D.n ℂ}

theorem mvPolynomialEqAlgebraMap_6 (σ : ℂ ≃+* ℂ) (a : ℂ) (M : FlipCondition D.n ℂ) : σ.mapMatrix (a • M) = σ a • σ.mapMatrix M := Matrix.ext fun _ _ => map_mul σ _ _
variable (D y) in
def J (σ : ℂ ≃+* ℂ) : FlipCondition D.n ℂ := ad D.L ℂ (σ ∘ comapIdentity y)
theorem mapMatrixIdentity_24 (σ : ℂ ≃+* ℂ) : σ.mapMatrix (homogeneousComponentEqBind D.L (comapIdentity y)) = σ I • J D y σ :=
  (mvPolynomialEqAlgebraMap_6 σ _ _).trans (congrArg (σ I • ·) (algebraMapIdentity_2 σ.toRingHom (comapIdentity y)))
theorem mapMatrixIdentity_2 (σ : ℂ ≃+* ℂ) : σ.mapMatrix (D.natDegreeNeEval_2 y) = (2 : ℂ)⁻¹ • (σ I • J D y σ * σ I • J D y σ - σ I • J D y σ) ∧
    σ.mapMatrix (D.pm y) = (2 : ℂ)⁻¹ • (σ I • J D y σ + σ I • J D y σ * σ I • J D y σ) := by
  simp only [comapIdentityIdentity_2, comapIdentityIdentity_5, noncommRing, noncommRing_2, mvPolynomialEqAlgebraMap_6, map_sub, map_add, map_mul, mapMatrixIdentity_24, map_inv₀, map_ofNat, and_self]
theorem mapMatrixIdentity_16 (σ : ℂ ≃+* ℂ) : (evalGtIdentity D y a).map σ = σ a • σ.mapMatrix (D.natDegreeNeEval_2 y) + (σ a)⁻¹ • σ.mapMatrix (D.pm y) +
    (1 - σ.mapMatrix (D.natDegreeNeEval_2 y) - σ.mapMatrix (D.pm y)) := by
  show σ.mapMatrix _ = _
  simp only [evalGtIdentity, mvPolynomialEqAlgebraMap_6, map_sub, map_add, map_one, map_inv₀]
theorem commuteMapMatrix {σ : ℂ ≃+* ℂ} (h : Commute (J D y σ) M) : Commute (σ.mapMatrix (D.natDegreeNeEval_2 y)) M ∧ Commute (σ.mapMatrix (D.pm y)) M := by
  have := h.smul_left (σ I)
  rw [(mapMatrixIdentity_2 σ).1, (mapMatrixIdentity_2 σ).2]
  exact ⟨((this.mul_left this).sub_left this).smul_left _, (this.add_left (this.mul_left this)).smul_left _⟩
theorem aevalEqU {x : MatrixMvPolynomialCondition D.n ℂ} (h : ∀ σ, J D y σ *ᵥ x = 0) (l : List (ℂ ≃+* ℂ)) :
    (l.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod *ᵥ x = x :=
  List.prod_induction (· *ᵥ x = x) (fun _ _ p q => by rw [← mulVec_mulVec, q, p]) (one_mulVec x) (List.forall_mem_map.2 fun σ _ => by
    simp only [mapMatrixIdentity_16, (mapMatrixIdentity_2 σ).1, (mapMatrixIdentity_2 σ).2, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_zero,
      add_zero, zero_add, one_mulVec])
variable (D y) in
def matrixInProof_7 (M : FlipCondition D.n ℂ) : Prop := ∃ Z, (∀ N, (∀ σ, Commute N (J D y σ)) → Commute N (ad D.L ℂ Z)) ∧ M = exp (ad D.L ℂ Z)
theorem matrixInProof_7.comapIffValuation_2 (h : matrixInProof_7 D y M) (k : ∀ σ, Commute N (J D y σ)) : Commute N M := let ⟨_, p, e⟩ := h; e ▸ commuteExp (p N k)
variable (c : D.FiniteDimensionalStarCondition y)
include c
theorem commuteInProof_53 (σ τ : ℂ ≃+* ℂ) : Commute (J D y σ) (J D y τ) := by
  have := mulIdentity_3 (L := D.L) (comapIdentity y) (σ.trans τ.symm ∘ comapIdentity y)
  rw [show ad D.L ℂ (comapIdentity y) *ᵥ _ = 0 from comapIdentityEqZero c _, valueEqZero] at this
  have := Commute.map (sub_eq_zero.1 this.symm).symm τ.toRingHom.mapMatrix
  rwa [algebraMapIdentity_2, algebraMapIdentity_2, show τ.toRingHom ∘ σ.trans τ.symm ∘ comapIdentity y = σ ∘ comapIdentity y from funext fun _ => τ.apply_symm_apply _] at this
theorem natDegreeIdentity (a0 : a ≠ 0) (σ : ℂ ≃+* ℂ) : matrixInProof_7 D y ((evalGtIdentity D y a).map σ) ∧
    (evalGtIdentity D y a).map σ * σ.mapMatrix (D.natDegreeNeEval_2 y) = σ a • σ.mapMatrix (D.natDegreeNeEval_2 y) ∧
    (evalGtIdentity D y a).map σ * σ.mapMatrix (D.pm y) = (σ a)⁻¹ • σ.mapMatrix (D.pm y) ∧ (evalGtIdentity D y a).map σ *
      (1 - σ.mapMatrix (D.natDegreeNeEval_2 y) - σ.mapMatrix (D.pm y)) = (1 : ℂ) • (1 - σ.mapMatrix (D.natDegreeNeEval_2 y) - σ.mapMatrix (D.pm y)) := by
  have h := congrArg σ.mapMatrix (comapIdentity_5 (connectedComponentIn_subset _ _ c.1) : MvPolynomialValuationCondition D.L (comapIdentity y))
  rw [map_mul, map_mul, mapMatrixIdentity_24] at h
  obtain ⟨e1, e2, e3Impl, e4⟩ := expIdentity h (mapMatrixIdentity_2 σ).1 (mapMatrixIdentity_2 σ).2 ((map_ne_zero σ).2 a0)
  rw [mapMatrixIdentity_16, ← e4]
  exact ⟨⟨-log (σ a) • σ I • σ ∘ comapIdentity y, fun N k => by rw [matrixMapSmulEq, matrixMapSmulEq]; exact ((k σ).smul_right _).smul_right _,
    by rw [matrixMapSmulEq, matrixMapSmulEq]; rfl⟩, e1, e2, e3Impl⟩
theorem matrixInProof_7.commuteInProof_31 (h : matrixInProof_7 D y M) (h' : matrixInProof_7 D y M') : Commute M M' := h'.comapIffValuation_2 fun σ => (h.comapIffValuation_2 (commuteInProof_53 c σ)).symm
theorem rangeEqPow_7 (a0 : a ≠ 0) (l : List (ℂ ≃+* ℂ)) : matrixInProof_7 D y (l.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod :=
  List.prod_induction (matrixInProof_7 D y) (fun _ _ ⟨Z, p, e⟩ ⟨Z', p', e'⟩ => ⟨Z + Z', fun N k => addIdentity_2 Z Z' ▸ (p N k).add_right (p' N k), by
    rw [e, e', addIdentity_2, exp_add_of_commute _ _ (p' _ fun σ => (p _ (commuteInProof_53 c σ)).symm)]⟩)
    ⟨0, fun N _ => by rw [valueEqZero]; exact .zero_right _, by rw [valueEqZero, NormedSpace.exp_zero]⟩
    (List.forall_mem_map.2 fun σ _ => (natDegreeIdentity c a0 σ).1)
theorem matrixInProof_7.sNeMass (h : matrixInProof_7 D y M) (r : M.map (starRingEnd ℂ) = M) : ∃ x, M * M = (exp (ad D.L ℝ x)).map ofReal := by
  obtain ⟨Z, p, e⟩ := h
  have k : (ad D.L ℂ Z).map (starRingEnd ℂ) = ad D.L ℂ (starRingEnd ℂ ∘ Z) := algebraMapIdentity_2 (starRingEnd ℂ) Z
  refine ⟨fun i => 2 * (Z i).re, ?_⟩
  rw [N.HasStrictFDerivAtExpZeroMapExpTheory.expIdentity_26, ← comapIdentityEqOfRealHom, show comapIdentity (fun i => 2 * (Z i).re) = Z + starRingEnd ℂ ∘ Z from funext fun i => (add_conj (Z i)).symm,
    addIdentity_2, exp_add_of_commute _ _ (p _ fun σ => ?_).symm, ← k, ← expIdentity_105, ← e, r]
  have := (p _ (commuteInProof_53 c (σ.trans starRingAut))).symm.map (starRingEnd ℂ).mapMatrix
  rwa [J, algebraMapIdentity_2, algebraMapIdentity_2, show starRingEnd ℂ ∘ σ.trans starRingAut ∘ comapIdentity y = σ ∘ comapIdentity y from funext fun _ => star_star _] at this
theorem top (a0 : a ≠ 0) {O : ValuationSubring ℂ} (l : List (ℂ ≃+* ℂ)) (h : ∀ σ ∈ l, O.valuation (σ a) = 1) :
    ∀ x, x ∈ S O (l.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod 1 := by
  induction l with
  | nil => exact fun x => integralBoundMembership_6 rfl ((one_mulVec x).trans (one_smul _ _).symm)
  | cons σ l ih =>
    intro x
    replace ih := ih fun τ m => h τ (List.mem_cons_of_mem _ m)
    obtain ⟨p, q⟩ := commuteMapMatrix ((rangeEqPow_7 c a0 l).comapIffValuation_2 (commuteInProof_53 c σ))
    obtain ⟨-, e1, e2, e3Impl⟩ := natDegreeIdentity c a0 σ
    have v := h σ List.mem_cons_self
    have := add_mem (add_mem (mulMembership_38 (π := 1) p e1 (by rw [v, map_one]) ih x) (mulMembership_38 q e2 (by rw [map_inv₀, v, inv_one, map_one]) ih x))
      (mulMembership_38 (((Commute.one_left _).sub_left p).sub_left q) e3Impl rfl ih x)
    rwa [← add_mulVec, ← add_mulVec, sub_sub, add_sub_cancel, one_mulVec] at this
theorem totalDegreeEqAeval {K : snocLast} [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrixInProof_172 : I ∈ K) (grpOverEqSpan : ∀ i, comapIdentity y i ∈ K) {s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ}
    (hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a) {l : List (K ≃ₐ[ℚ] K)} (l1 : l.Nodup) (l2Impl : ∀ τ, τ ∈ l) (isNonarchimedeanFactorial : a ∈ K) (a0 : a ≠ 0) :
    ∃ g : FlipCondition D.n ℚ, g.map Rat.cast = ((l.map s).map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod := by
  let ι : FlipCondition D.n K →+* FlipCondition D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have smImpl : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have tendstoGtAtTop : D.ofRealIdentity_2 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, grpOverEqSpan i⟩, algebraMapIdentity_2 _ _⟩
  have k2Impl : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.natDegreeNeEval_2 y ∈ ι.range := neg_mem (smImpl _ k2Impl _ (add_mem (smImpl _ matrixInProof_172 _ tendstoGtAtTop) (pow_mem tendstoGtAtTop 2)))
  have r2 : D.pm y ∈ ι.range := smImpl _ k2Impl _ (sub_mem (smImpl _ matrixInProof_172 _ tendstoGtAtTop) (pow_mem tendstoGtAtTop 2))
  obtain ⟨m, hm⟩ : evalGtIdentity D y a ∈ ι.range := add_mem (add_mem (smImpl _ isNonarchimedeanFactorial _ r1) (smImpl _ (inv_mem isNonarchimedeanFactorial) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (evalGtIdentity D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ =>
    Commute.of_map inj (by rw [← e, ← e]; exact (natDegreeIdentity c a0 _).1.commuteInProof_31 c (natDegreeIdentity c a0 _).1)
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (l2Impl τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, l2Impl _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  refine ⟨of g, ?_⟩
  rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
    ← List.map_map, ← map_list_prod]
  exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
theorem finrankEqProd (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (gp : InvariantKernel.IsHomogeneousAevalCondition) {K : snocLast} [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrixInProof_172 : I ∈ K) (grpOverEqSpan : ∀ i, comapIdentity y i ∈ K)
    {O : ValuationSubring ℂ} (isNonarchimedeanFactorial : a ∈ K) (a0 : a ≠ 0) (v1 : O.valuation a < 1)
    (v2 : ∀ σ : ℂ ≃+* ℂ, (∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ z : K, σ z = τ z) → O.valuation (σ a) = 1) :
    ∃ (g g' : FlipCondition D.n ℚ) (l : List (ℂ ≃+* ℂ)), l.length ≤ Module.finrank ℚ K ∧
      g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a⁻¹).map σ).prod ∧
      g'.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod ∧ (g * g)⁻¹ = g' * g' ∧ subringInProof_13 D y (g * g) := by
  classical
  obtain ⟨s, s1, hs⟩ : ∃ s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ, s 1 = .refl ℂ ∧ ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := by
    choose s hs using fun τ : K ≃ₐ[ℚ] K => (auImpl K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
      ((algebraMap K ℂ).comp (τ : K →+* K))
    refine ⟨fun τ => if τ = 1 then .refl ℂ else s τ, if_pos rfl, fun τ a => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [by rw [h]; rfl, hs τ a]
  obtain ⟨l, l1, l2Impl⟩ : ∃ l : List (K ≃ₐ[ℚ] K), (1 :: l).Nodup ∧ ∀ τ, τ ∈ 1 :: l := ⟨(Finset.univ.erase 1).toList,
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, fun τ => by simp [em]⟩
  have i0 := inv_ne_zero a0
  obtain ⟨g, e⟩ := totalDegreeEqAeval c matrixInProof_172 grpOverEqSpan hs l1 l2Impl (inv_mem isNonarchimedeanFactorial) i0
  obtain ⟨g', e'⟩ := totalDegreeEqAeval c matrixInProof_172 grpOverEqSpan hs l1 l2Impl isNonarchimedeanFactorial a0
  have mm : ∀ u w : FlipCondition D.n ℚ, (u * w).map (Rat.cast : ℚ → ℂ) = u.map Rat.cast * w.map Rat.cast := fun _ _ =>
    Matrix.map_mul (f := Rat.castHom ℂ)
  have u : g' * g = 1 := map_injective (Rat.cast_injective (α := ℂ)) ((mm _ _).trans (by
    rw [e, e', HeckeWronskians.PairwiseOfForallProdEqTheory.mvPolynomialEqRange (fun σ τ => (natDegreeIdentity c a0 σ).1.commuteInProof_31 c (natDegreeIdentity c i0 τ).1) fun σ =>
      (map_mul σ.mapMatrix _ _).symm.trans ((congrArg _ (powIdentityCharZero c.1 a0).2).trans (map_one _))]
    exact (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have primrecGtUnpair : g' * g' * (g * g) = 1 := by rw [mul_assoc, ← mul_assoc g' g, u, one_mul, u]
  have q : GaloisActionOnPoints.idealEqFinrank D (g * g) = g.map Rat.cast * g.map Rat.cast := (Matrix.ext fun _ _ => ofReal_ratCast _).trans (mm g g)
  have fx : ∀ x : MatrixMvPolynomialCondition D.n ℝ, (∀ σ, J D y σ *ᵥ comapIdentity x = 0) → W.aevalIff_2 (g * g) x = x := fun x h => funext fun i => ofReal_injective
    (congrFun (show comapIdentity (W.aevalIff_2 (g * g) x) = comapIdentity x from (comapIdentityEqOfReal _ x).trans ((congrArg (· *ᵥ comapIdentity x) q).trans
      (by rw [← mulVec_mulVec, e, aevalEqU h, aevalEqU h]))) i)
  obtain ⟨x, hx⟩ := ((congrArg (matrixInProof_7 D y) e).mpr (rangeEqPow_7 c i0 _)).sNeMass c (Matrix.ext fun i j => map_ratCast (starRingEnd ℂ) (g i j))
  have m : W.matrixInProof_6 (g * g) ∈ W.subgroupInProof_4 D := by
    rw [show W.matrixInProof_6 (g * g) = exp (ad D.L ℝ x) from map_injective ofReal_injective (q.trans hx)]; exact (gp D).2.1 x
  have aevalMemSubmodule := ((gp D).2.2.1 _ m).1
  refine ⟨g, g', _, ((List.length_map _).trans_le l1.length_le_card).trans AlgEquiv.card_le, e, e', inv_eq_left_inv primrecGtUnpair,
    ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 primrecGtUnpair))).trans (Fintype.card_fin _), rfl, AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.mapMatrixInProof (Rat.castHom ℝ) aevalMemSubmodule.1.2,
      aevalMemSubmodule.2⟩, fun z h => funext fun i => Rat.cast_injective (α := ℝ) (((Rat.castHom ℝ).map_mulVec _ z i).trans
        (congrFun (fx (isAdicCompleteIdeal z) fun σ => funext fun j => ?_) i))⟩, m, fx y fun σ => ?_, O, a * a, mul_ne_zero a0 a0,
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' v1.le).trans_lt v1), ?_⟩
  · have := σ.toRingHom.map_mulVec (ad D.L ℂ (comapIdentity y)) (comapIdentity (isAdicCompleteIdeal z)) j
    rw [show (ad D.L ℂ (comapIdentity y)).map σ.toRingHom = J D y σ from algebraMapIdentity_2 σ.toRingHom _, show σ.toRingHom ∘ comapIdentity (isAdicCompleteIdeal z) = comapIdentity (isAdicCompleteIdeal z) from
      funext fun k => by simp [comapIdentity, isAdicCompleteIdeal], comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, h y c.1] at this
    exact this.symm.trans (map_zero σ)
  · exact (mulVecDotProductEq _ _).trans (neg_eq_zero.2 (comapIdentityEqZero c σ))
  rintro _ ⟨z, rfl⟩
  rw [q]
  refine powIdentity_51 ?_
  rw [e, List.map_cons, List.map_cons, List.prod_cons, s1]
  exact mulMembership_38 (commuteMapMatrix (σ := .refl ℂ) ((rangeEqPow_7 c i0 _).comapIffValuation_2 (commuteInProof_53 c _))).2 (natDegreeIdentity c i0 (.refl ℂ)).2.2.1 (congrArg _ (inv_inv a))
    (top c i0 _ (List.forall_mem_map.2 fun τ k => by
      rw [map_inv₀, map_inv₀, v2 _ ⟨τ, fun o => (List.nodup_cons.1 l1).1 (o ▸ k), hs τ⟩, inv_one])) z
omit c

section
open AckLeAckLtAckRightTheory K.ForAllDataInProof
variable {R m : ℕ} {z w : ℂ}
theorem powBoundInProof_1027 (R : ℕ) : (R + 3) ^ 2 ≤ A 1 R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (specialisesElim R)
theorem factorialBound_62 (R : ℕ) : R.factorial ≤ A 1 R := R.factorial_le_pow.trans (((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (specialisesElim R))
theorem finrankInProof_5 {d : ℕ} (h : m ≤ R) (h' : d ≤ R) : m ^ d ≤ A 1 R := ((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (specialisesElim R)
theorem natDegreeNeEval (b : ContainsSpecialLinearImpl R) (e : A 1 R = m) {t : ℤ} (h : IsAlgebraicSubringCondition R z) (h' : IsAlgebraicSubringCondition R w) (l : |t| ≤ R) : IsAlgebraicSubringCondition m (z + t * w) :=
  have o : 2 ≤ R := le_trans (by norm_num) b
  subringMono (subringCard_3 (subringMono h (xLePow_2 4 R)) (subringCard_2 (subringInProof_14 l (one_le_two.trans o)) h' o) (o.trans (xLePow_2 4 R)))
    ((powBoundUnfold (k := 8) b).trans_eq e)
theorem mvPowerSeriesDvdDiagonal (b : ContainsSpecialLinearImpl R) (h : IsAlgebraicSubringCondition R z) : HsImpl R.factorial 1 z := ⟨(pow_one (R.factorial : ℂ)).symm ▸ (denIsIntegral R z h).2.2.2.2.1, fun σ =>
  (denIsIntegral R _ ((denIsIntegral R z h).2.2.2.1 σ)).1.trans (by
    rw [pow_one]; exact_mod_cast Nat.lt_factorial_self (le_trans (by norm_num) b))⟩
theorem monicXPowAddCTwoNeZero (b : ContainsSpecialLinearImpl R) : IsAlgebraicSubringCondition R I := ⟨.X ^ 2 + .C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, Polynomial.natDegree_X_pow_add_C.trans_le
  (le_trans (by norm_num) b), fun i => by
    have : 65536 ≤ R := b
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem comapIdentity_58 (h : MvPolynomialMatrixCondition ℝ R y) (i) : IsAlgebraicSubringCondition R (comapIdentity y i) := (h (i, ())).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply ofRealHom.toIntAlgHom _ P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem size (s : mvPowerSeries_3 D R) (h : MvPolynomialMatrixCondition ℝ R y) (k : IsAlgebraicSubringCondition R a) {g : FlipCondition D.n ℚ} {l : List (ℂ ≃+* ℂ)} (n : l.length ≤ R)
    (e : g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ).prod) : subalgebraInProof_3 (A 2 R) (g * g) := fun i j => by
  have b : 65536 ≤ R := s.1
  have f := Nat.self_le_factorial R
  have o : 2 ≤ R.factorial := by omega
  have n' := s.2.1.1.trans f
  have h0 : ModelElimCondition R.factorial (1 + 1 + 1) (ad D.L ℂ (comapIdentity y)) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact .mprInProof ((Fintype.card_fin _).trans_le n') fun k => (mvPowerSeriesDvdDiagonal b (comapIdentity_58 h k)).mul (mvPowerSeriesDvdDiagonal b (subringInProof_14 (s.2.1.2 k i j) (by omega)))
  have h1 : ModelElimCondition R.factorial 4 (homogeneousComponentEqBind D.L (comapIdentity y)) := (ModelElimCondition.smul (mvPowerSeriesDvdDiagonal b (monicXPowAddCTwoNeZero b)) h0 :)
  have h2 := mvPowerSeriesDvdDiagonal b (denIsIntegral R _ (subringInProof_14 (c := 2) (by rw [abs_two]; omega) (by omega))).2.2.1
  rw [Int.cast_ofNat] at h2
  have p : ModelElimCondition R.factorial 15 (D.natDegreeNeEval_2 y) := by rw [comapIdentityIdentity_2]; exact (ModelElimCondition.smul h2 ((h1.mul n' h1).intermediateFieldGt o h1) :)
  have q : ModelElimCondition R.factorial 15 (D.pm y) := by rw [comapIdentityIdentity_5]; exact (ModelElimCondition.smul h2 (h1.add o (h1.mul n' h1)) :)
  have u : ModelElimCondition R.factorial 66 (evalGtIdentity D y a) := (((ModelElimCondition.smul (mvPowerSeriesDvdDiagonal b k) p).add o (ModelElimCondition.smul (mvPowerSeriesDvdDiagonal b (denIsIntegral R a k).2.2.1) q)).add o
    ((ModelElimCondition.ackMembership.intermediateFieldGt o p).intermediateFieldGt o q) :)
  have v := ModelElimCondition.inlMemInr n' (f := fun σ : ℂ ≃+* ℂ => (evalGtIdentity D y a).map σ) (fun σ i j => (u i j).map σ) l
  rw [← e] at v
  replace v := v.mul n' v
  rw [show g.map (Rat.cast : ℚ → ℂ) * g.map Rat.cast = (g * g).map Rat.cast from (Matrix.map_mul (f := Rat.castHom ℂ)).symm] at v
  obtain ⟨t, t1, t2⟩ := HsImpl.totalDegreeEqAeval (q := (g * g) i j) (v i j)
  generalize hk : l.length * (66 + 1) + l.length * (66 + 1) + 1 = d at t1 t2
  have r : d + d ≤ (R + 3) ^ 2 := by nlinarith [Nat.mul_le_mul_right R b]
  have w : R.factorial ^ d * R.factorial ^ d ≤ A 2 R :=
    (pow_add _ _ _).ge.trans ((finrankInProof_5 (factorialBound_62 R) (r.trans (powBoundInProof_1027 R))).trans_eq (addIdentity_20 1 1 R))
  generalize A 2 R = B at w
  have finsuppStrictBound : 0 < R.factorial ^ d := by positivity
  refine PureShimuraBounds.K.CastNeZeroValInjectiveTheory.oneLeAbsPolynomial (a := (R.factorial ^ d : ℕ)) (b := t) ((Nat.mul_pos finsuppStrictBound finsuppStrictBound).trans_le w) (Int.natCast_ne_zero.2 finsuppStrictBound.ne')
    ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((Nat.le_mul_self _).trans w))) (t2.trans (by exact_mod_cast w)) (by rw [t1]; push_cast; rfl)

theorem containsSpecialLinearLeTrans_2 : SubmoduleCompletionCondition_5 := fun auImpl gp D R y s ⟨c, h⟩ => by
  have b : ∀ j, ContainsSpecialLinearImpl (A j R) := fun j => le_trans s.1 (rBound_3 j R)
  obtain ⟨f, -, ζ, z1Impl, z2Impl, powMemAddSubmonoid, -, finCasesExacts⟩ := detIdentity_2 R {z | IsAlgebraicSubringCondition R z} s.1 fun _ m => m
  obtain ⟨_, _⟩ := overSpec f (fun z ⟨P, p0, _, _, p⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, p0, p⟩).isIntegral)
    fun z ⟨P, p0, p1, p2, p⟩ w e => ⟨P, p0, p1, p2, (Polynomial.aeval_map_algebraMap ℚ w P).symm.trans
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z ((Polynomial.aeval_map_algebraMap ℚ z P).trans p)) e)⟩
  have matrixInProof_172 := IntermediateField.subset_adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition R z} (monicXPowAddCTwoNeZero s.1)
  have grpOverEqSpan := fun i => IntermediateField.subset_adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition R z} (comapIdentity_58 h i)
  generalize IntermediateField.adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition R z} = K at *
  have : NumberField K := {}
  have mulLeCast : ζ ∈ K := powMemAddSubmonoid.le (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have z0 : ζ ≠ 0 := by
    rintro rfl
    rw [← powMemAddSubmonoid, IntermediateField.adjoin_zero] at matrixInProof_172
    exact (IntermediateField.mem_bot.1 matrixInProof_172).elim fun q e => by simpa using congrArg im e
  have m1 : 3 * (A 1 R + 1) ≤ (A 2 R).factorial :=
    (le_trans (by nlinarith) ((powBoundInProof_1027 _).trans_eq (addIdentity_20 1 1 R))).trans (Nat.self_le_factorial _)
  have prodEqMul : (A 2 R).factorial ≤ A 3 R := (factorialBound_62 _).trans_eq (addIdentity_20 1 2 R)
  have li := fun z (a : IsAlgebraicSubringCondition (A 2 R) z) => (denIsIntegral _ z a).2.2.2.2.1
  generalize (A 2 R).factorial = m at m1 prodEqMul li
  have signIdentity : ∀ φ : K →+* ℂ, 1 < ‖φ (1 - m * ⟨ζ, mulLeCast⟩)‖ := fun φ => by
    obtain ⟨σ, e⟩ := (auImpl K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1 φ
    have := (denIsIntegral _ _ ((denIsIntegral _ ζ z1Impl).2.2.2.1 σ)).2.1 ((map_ne_zero σ).2 z0)
    have l := norm_sub_norm_le (m * σ ζ) 1
    rw [norm_mul, norm_natCast, norm_one, norm_sub_rev] at l
    rw [map_sub, map_mul, map_one, map_natCast, show φ ⟨ζ, mulLeCast⟩ = σ ζ from (e ⟨ζ, mulLeCast⟩).symm]
    nlinarith [mul_le_mul_of_nonneg_right (show (3 * ((A 1 R : ℕ) + 1) : ℝ) ≤ m by exact_mod_cast m1) (norm_nonneg (σ ζ))]
  obtain ⟨O, oneMemPow, powBoundInProof⟩ := surjectiveIffValuation signIdentity
  have k : IsAlgebraicSubringCondition (A 4 R) (1 - m * ζ) := by
    simpa [sub_eq_add_neg] using natDegreeNeEval (b 3) (addIdentity_20 1 3 R) (t := -m) (subringInProof_14 (c := 1) (Int.ofNat_le.2 (le_trans (by norm_num) (b 3)))
      (le_trans (by norm_num) (b 3))) (impOfNatLe z1Impl (monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) R)) (by simpa using prodEqMul)
  obtain ⟨g, g', l, l1, e, e', u, n⟩ := finrankEqProd c auImpl gp matrixInProof_172 grpOverEqSpan (a := 1 - m * ζ) (O := O) (1 - m * ⟨ζ, mulLeCast⟩ : K).2
    (norm_pos_iff.1 (one_pos.trans (signIdentity (algebraMap K ℂ)))) oneMemPow fun σ ⟨τ, t1, t2⟩ => by
      have a : IsAlgebraicSubringCondition (A 2 R) (ζ - σ ζ) := by
        simpa [sub_eq_add_neg] using natDegreeNeEval (b 1) (addIdentity_20 1 1 R) (t := -1) z1Impl ((denIsIntegral _ ζ z1Impl).2.2.2.1 σ) (Int.ofNat_le.2 (le_trans (by norm_num) (b 1)))
      rw [map_sub, map_mul, map_one, map_natCast]
      exact mvPolynomialIdentity oneMemPow (powBoundInProof _ (isIntegral_natCast m)) (powBoundInProof _ z2Impl) (fun q => t1 (AlgEquiv.coe_algHom_injective
        (IntermediateField.algHom_ext_of_eq_adjoin ℚ powMemAddSubmonoid.symm fun x w => Subtype.ext ((t2 _).symm.trans
          (show σ x = x by rw [show x = ζ from w]; exact (sub_eq_zero.1 q).symm))))) (powBoundInProof _ (li _ a)) (powBoundInProof _ (li _ (denIsIntegral _ _ a).2.2.1))
  have sz := fun a (k : IsAlgebraicSubringCondition (A 4 R) a) g e => subalgebraInProof_36 (size (ofNatLeSubsemiringDep s (rBound_3 4 R)) (monotoneIterateOfIdLe h (rBound_3 4 R)) k (g := g) (l := l)
    (l1.trans (finCasesExacts.1.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) R))) e) ((addIdentity_20 2 4 R).trans_le (monotoneIterateOfIdLeLtAckRightLe_2 (k := 20) (by norm_num) R))
  exact ⟨g * g, sz _ (denIsIntegral _ _ k).2.2.1 g e, u ▸ sz _ k g' e', n⟩
end

end PureShimuraBounds.CanonicalModels.EvalMvPolynomialBijTheory
