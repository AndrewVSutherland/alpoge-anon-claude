import P.SiegelThetaBounds.ThetaNullValues.OddIsLeft
import P.SiegelThetaBounds.ThetaCharacteristics.ScalarColumnImage
import P.SiegelThetaBounds.ThetaMapImages.SpanBoundSubmodule
import P.SiegelThetaBounds.ThetaCharacteristics.MatrixIdentity
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.colIdentityMemValuationSubring OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 submoduleInProof_74)
variable {g r M : ℕ}

theorem matrixLogIdentity_2 {T : Pt (g + r)} (h : T.IsSymm) (a : LtImpl (g + r)) (N : ℚ) :
    (linearIndependentEqInl T fun i => (a i : ℚ) / N) = intermediateFieldSubmatrix T ((N : ℂ)⁻¹ • zeroLocusGt a) := by
  rw [show (N : ℂ)⁻¹ • zeroLocusGt a = fun i => (((a i : ℚ) / N : ℚ) : ℂ) from funext fun i => by simp [matrixMatrixEq, div_eq_inv_mul], linearIndependentEqInl,
    inlIdentity_76 h _ (fun n j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(((a (.inr j) : ℚ) / N : ℚ) : ℂ))
      (fun n => funext fun i => (congrArg (· + _) (Fin.addCases_left i)).trans (sub_eq_add_neg _ _).symm)
      fun n => funext fun i => (congrArg (· + _) (Fin.addCases_right i)).trans (zero_add _)]
  refine tsum_congr fun n => congrArg ex ((sub_eq_add_neg _ _).trans (congrArg (HAdd.hAdd _) ?_))
  rw [← neg_div, ← neg_dotProduct]
  exact congrArg₂ (fun x y : Fin (g + r) → ℂ => x ⬝ᵥ y / 2) (funext fun j => neg_neg _) rfl
theorem inlEqCastAdd_2 (i : idealMvPowerSeries_2 g) : e3Impl g r (.inl i) = Sum.map (Fin.castAdd r) (Fin.castAdd r) i := by cases i <;> rfl
theorem elimIdentity_113 (η : LtImpl g) (x : idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r)) : inrGtEqMatrix η (e3Impl g r x) = Sum.elim η 0 x :=
  congrArg (Sum.elim η 0) ((e3Impl g r).symm_apply_apply x)
theorem elimIdentityInr (η : LtImpl g) : pPImpl (inrGtEqMatrix (r := r) η) = η := funext fun i => (congrArg (inrGtEqMatrix η) (inlEqCastAdd_2 i).symm).trans (elimIdentity_113 η _)
theorem elimIdentityInr_2 (η : LtImpl g) : evalGtIdentity (inrGtEqMatrix (r := r) η) = 0 := funext fun j => elimIdentity_113 η (.inr (.inr j))
theorem equivPerm_59 (η : LtImpl g) : equivPerm_2 (inrGtEqMatrix (r := r) η) = 0 := funext fun j => elimIdentity_113 η (.inr (.inl j))
theorem valueEqZero_383 {κ : Type} {a : κ → ℤ} (h : a = 0) : zeroLocusGt a = 0 := by rw [h, map_zero]
theorem submatrixIdentityGt {T : Pt (g + r)} (h : T.IsSymm) {a : LtImpl (g + r)} (e : evalGtIdentity a = 0) (N : ℚ) :
    (linearIndependentEqInl T fun i => (a i : ℚ) / N) = polynomialMvPolynomial (rankLeMinpoly T) fun i => ((pPImpl a i : ℤ) : ℚ) / N := (matrixLogIdentity_2 h a N).trans (submatrixIdentity_24 T e N)

theorem castNeZeroNe_4 : MatrixCoreConditionCondition := by
  intro g r h h0 T hT
  have hc : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a : LtImpl (g + r), (linearIndependentEqInl T fun i => (a i : ℚ) / (2 * h)) = intermediateFieldSubmatrix T (((2 * h : ℕ) : ℂ)⁻¹ • zeroLocusGt a) := fun a =>
    (matrixLogIdentity_2 hT.1 a _).trans (by push_cast; rfl)
  have h1 : ∀ m : LtImpl g, pPImpl (zeroLocusGt (inrGtEqMatrix (r := r) m)) = zeroLocusGt m := fun m => congrArg zeroLocusGt (elimIdentityInr m)
  have h2 : ∀ m : LtImpl g, evalGtIdentity (zeroLocusGt (inrGtEqMatrix (r := r) m)) = 0 := fun m => valueEqZero_383 (elimIdentityInr_2 m)
  have h3 : ∀ m : LtImpl g, equivPerm_2 (zeroLocusGt (inrGtEqMatrix (r := r) m)) = 0 := fun m => valueEqZero_383 (equivPerm_59 m)
  refine ⟨?_, fun a => ?_, fun a n => ?_, fun a j => ?_, fun a b c d y e => ?_, fun a => ?_⟩
  · simp only [submatrixIdentityGt hT.1 (elimIdentityInr_2 _), elimIdentityInr]
    exact (SiegelModularVarieties.InrInlCondition.castNeZeroNe_2 g h h0 _ hT.2).1
  all_goals simp only [u, mulMemOfReal h0]
  · rw [map_neg, smul_neg, equivPermMulVecNegEq]
  · rw [map_add, matrixMatrixEq_2, smul_add, smul_smul, show ((2 * h : ℕ) : ℂ)⁻¹ * ((2 * h : ℤ) : ℂ) = 1 by push_cast; field_simp,
      one_smul, addEqSubringIdentity T _ (h1 n) (h2 n), subringIdentityIdentity_2, SiegelModularVarieties.InrInlCondition.aevalIdentityIdentity_28, matrixInProof_49]
    congr 2; push_cast; field_simp; ring
  · rw [low, singleEqAevalIdentity, matrixInProof_49]
    congr 2; push_cast; field_simp; ring
  · simp only [map_add, smul_add]
    rw [subringIdentity_23 hT.2 h1 h2 h3 (y := ((2 * h : ℕ) : ℂ)⁻¹ • zeroLocusGt y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [subringIdentityIdentity, SiegelModularVarieties.InrInlCondition.aevalIdentityIdentity_28, matrixInProof_49]; congr 1; push_cast; field_simp; ring
  · exact addNeZero_7 hT.2 h1 h2 h3 _

theorem statement_eq_proof_type {T : Pt (g + r)} (h : T.IsSymm) {N : ℕ} (h0 : 0 < N) {a b : LtImpl (g + r)}
    (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : evalGtIdentity a = evalGtIdentity b) :
    (linearIndependentEqInl T fun i => (a i : ℚ) / N) = linearIndependentEqInl T fun i => (b i : ℚ) / N := by
  rw [matrixLogIdentity_2 h, matrixLogIdentity_2 h, Rat.cast_natCast, castNeZeroNeEq T h0 d e]
def elimAddCases_2 (k : elimAddCases g r M) : LtImpl (g + r) := Sum.elim (Fin.addCases (fun i => subringInProof_20 k.2 (.inl i)) fun _ => 0)
  (Fin.addCases (fun i => subringInProof_20 k.2 (.inr i)) fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -M else 0)
theorem addIdentity_11 (h : 0 < M) (T : Pt (g + r)) (k : elimAddCases g r M) : OptimalSubvarieties.co M T k = linearIndependentEqInl T fun i => (elimAddCases_2 k i : ℚ) / M := by
  refine congrArg (linearIndependentEqInl T) (funext fun i => ?_)
  obtain ⟨o, c⟩ := k
  rcases i with i | i <;> induction i using Fin.addCases <;> simp only [elimAddCases_2, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
    Fin.addCases_right, subringInProof_20, Int.cast_natCast, Int.cast_zero, zero_div]
  cases o
  · simp
  · simp only [Option.elim]
    split_ifs <;> simp [h.ne']
theorem equivPermEqZero (k : elimAddCases g r M) : equivPerm_2 (elimAddCases_2 k) = 0 := funext fun j => by simp [elimAddCases_2]
theorem castMulCastOfNat (c : toLexInProof g M) : evalGtIdentity (elimAddCases_2 (r := r) (none, c)) = 0 := funext fun j => by simp [elimAddCases_2]
theorem mulIdentity_432 (L : ℕ) (c₀ : toLexInProof g M) (T : Pt (g + r)) (a : LtImpl (g + r)) :
    mulNotMemNonunits L c₀ T a = (linearIndependentEqInl T fun i => (a i : ℚ) / (4 * L : ℕ)) / OptimalSubvarieties.co M T (none, c₀) := by rw [mulNotMemNonunits, Nat.cast_mul, Nat.cast_ofNat]

theorem mvPolynomialIdentity_540 (M0 : 0 < M) (c₀ : toLexInProof g M) {u : ℕ → matrixSymplecticGroup (g + r) ℤ} (hu : CoreCondition (2 * M) (coeffMembership (u (2 * M ^ 2))) 1) :
    ∃ k : ℕ, ∀ σ T T', SrcTgtPureClsData σ T T' u → OptimalSubvarieties.co M T (none, c₀) ≠ 0 → (CoreCondition (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k = 1) ∧
      ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → ∀ a, σ (mulNotMemNonunits L c₀ T a) = ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k * mulNotMemNonunits L c₀ T' (u N *ᵥ a) := by
  obtain ⟨n, hn⟩ := SiegelModularVarieties.InrInlCondition.addIdentity_159 hu (pPImpl (elimAddCases_2 (r := r) (none, c₀)))
  obtain ⟨k, hk⟩ := OfAssociativeAlgebraOfAssociativeTheory.powIdentity_83 M0 (-aevalIdentity_2 n (pPImpl (elimAddCases_2 (r := r) (none, c₀))))
  refine ⟨k, fun σ T T' m n0 => ?_⟩
  obtain ⟨κ, padicAlgCl_21, hκ⟩ := m.val
  have e1 := hκ M _ (by positivity) dvd_rfl (elimAddCases_2 (none, c₀))
  rw [← addIdentity_11 M0] at e1
  have e2 : OptimalSubvarieties.co M T' (none, c₀) = ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k * linearIndependentEqInl T' fun i => ((u (2 * M ^ 2) *ᵥ elimAddCases_2 (none, c₀)) i : ℚ) / M := by
    rw [addIdentity_11 M0, submatrixIdentityGt m.tgt.1 (castMulCastOfNat _), submatrixIdentityGt m.tgt.1 ((singleOneDotProductEquivPermEq (m.row _) _).trans (castMulCastOfNat _)),
      (submatrixIdentity_28 (equivPermEqZero _) (castMulCastOfNat _)).trans hn, SiegelModularVarieties.InrInlCondition.addEqAevalIdentity_3 _ _ _ M0, ThetaGaloisOrbits.mvPolynomialInProof_7, hk, ← mul_assoc, ← addEqMul, Int.cast_neg, neg_div, neg_add_cancel, oneIdentity, one_mul]
  have z0 : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k ≠ 0 := pow_ne_zero _ (valueNeZero _)
  have n1 := right_ne_zero_of_mul (e1.symm.trans_ne ((map_ne_zero σ).2 n0))
  refine ⟨fun h => ?_, fun L N inlInr_2 d a => ?_⟩
  · rw [addIdentity_11 M0, statement_eq_proof_type m.tgt.1 M0 (OfAssociativeAlgebraOfAssociativeTheory.subDivisibility_9 h _) (singleOneDotProductEquivPermEq (m.row _) _).symm] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [mulIdentity_432, mulIdentity_432, map_div₀, hκ (4 * L) N inlInr_2 (by convert d using 1; ring), e1, e2]
    field_simp

theorem inlMem (submoduleInProof_8 : MBImpl) (continuousLinearMapInProof : CoreConditionTCondition) : SubgroupCoreConditionCondition_2 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ c₀ γ hγ ofNatCond
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := submoduleInProof_8 g r M c 𝒯 G
  have P := ((B.mem γ).1 hγ).1
  have c2 := OfAssociativeAlgebraOfAssociativeTheory.coreCondition_34 ⟨32 * q, by omega⟩ ofNatCond ((B.idealIdentity_2 γ hγ).1.imp_right And.right)
  have c3Impl : CoreCondition 32 (coeffMembership γ.1) 1 := coreCondition ⟨4 * q, by omega⟩ c2
  have subIsSymm := SymplecticGroup.mem_iff'.1 γ.2
  have row := fun j => inrEqSingle γ (P j)
  obtain ⟨k, hk⟩ := mvPolynomialIdentity_540 G.maxIdentity.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨⟨hγ, c3Impl⟩, fun L => ⟨c3Impl, by rw [subIsSymm]; exact coreCondition_2 _ _, fun j => ⟨row j, fun i =>
    Dvd.dvd.trans ⟨4 * q, by omega⟩ ((B.idealIdentity_2 γ hγ).2 i j)⟩⟩, k, fun T hT n0 L hLNonneg => ?_⟩
  have m := (continuousLinearMapInProof g r).2 γ P ofNatCond T hT
  obtain ⟨z, h⟩ := hk _ _ _ m n0
  have h1 : ∀ a, mulNotMemNonunits L c₀ T a = _ := h L _ (by positivity) dvd_rfl
  refine ⟨h1, fun c => funext fun a => ?_⟩
  rw [h1, z (coreCondition ⟨16 * L ^ 2, by ring⟩ c), one_mul, mulIdentity_432, mulIdentity_432,
    statement_eq_proof_type m.tgt.1 (N := 4 * L) (by omega) (OfAssociativeAlgebraOfAssociativeTheory.subDivisibility_9 (coreCondition ⟨M ^ 2, by ring⟩ c) a) (singleOneDotProductEquivPermEq row a).symm]

theorem hTInl (submoduleInProof_8 : MBImpl) (idealIdentity : CoeffMembershipSingleCondition) (continuousLinearMapInProof : CoreConditionTCondition) : MvPolynomialCondition_4 := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ σ c₀ T hT T' hT' h0 hz hr
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := submoduleInProof_8 g r M c 𝒯 G
  have M0 := G.maxIdentity.1
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u₀, mk, k, k1Impl, k2Impl⟩ := G.overSpec σ _ hT.2
  have k4 := subDivisibility_12 p2 (k := k) (by
    push_cast; exact k2Impl.symm.trans (show σ (SiegelModularVarieties.mvPolynomialInProof_7 M) = SiegelModularVarieties.mvPolynomialInProof_7 M by rw [SiegelModularVarieties.InrInlCondition.mvPolynomialEqPow, map_pow]; exact congrArg (· ^ 4) hz))
  obtain ⟨T₁, u, m, -, u1, primrecGtUnpair⟩ := idealIdentity g r σ T τ₁ u₀ hT mk _ p2
  obtain ⟨s, -, hs⟩ := m.mul _ p2
  have cl := scalarColumnImage (((u1 _).trans k1Impl).symm.subst (motive := (CoreCondition (2 * M ^ 2) · 1)) (coreConditionFromBlocks k4)) (m.row _) primrecGtUnpair hs
  obtain ⟨κ, padicAlgCl_21, hκ⟩ := m.val
  have n1 : ∀ c, σ (OptimalSubvarieties.co M T c) = κ * OptimalSubvarieties.co M T₁ c := fun c => by
    rw [addIdentity_11 M0, addIdentity_11 M0, hκ M _ p2 dvd_rfl, statement_eq_proof_type m.tgt.1 M0 (cl.inlIdentity (equivPermEqZero c)) (singleOneDotProductEquivPermEq (m.row _) _)]
  have z1Impl : OptimalSubvarieties.co M T₁ (none, c₀) ≠ 0 := right_ne_zero_of_mul ((n1 _).symm.trans_ne ((map_ne_zero σ).2 h0))
  have z2Impl : OptimalSubvarieties.co M T' (none, c₀) ≠ 0 := fun z => by simpa [F.totalDegreeEqAeval, h0, z] using hr (none, c₀)
  obtain ⟨γ, hγ, rfl⟩ := B.sep T₁ m.tgt T' hT' ⟨_, div_ne_zero z2Impl z1Impl, funext fun c => by
    have := hr c
    rw [F.totalDegreeEqAeval, F.totalDegreeEqAeval, map_div₀, n1, n1, mul_div_mul_left _ _ padicAlgCl_21] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ z2Impl]⟩
  obtain ⟨ε, e0, e1, e2, e4⟩ : ∃ ε : submoduleAddSubmonoid (g + r), baseVarInProof ε ∧ CoreCondition (2 * M) (coeffMembership ε.1) 1 ∧ arithmeticActionImpl γ.1 T₁ = arithmeticActionImpl ε.1 T₁ ∧
      ∀ i j, (M : ℤ) ∣ ε.1 (e3Impl g r (.inl i)) (.inr (Fin.natAdd g j)) := by
    obtain a | ⟨rfl, a⟩ := (B.idealIdentity_2 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl, (B.idealIdentity_2 γ hγ).2⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, coreCondition_18 a, (arithmeticActionIdentity_11 _ _).symm, fun _ j => j.elim0⟩
  rw [e2]
  have prodEqMul : SrcTgtPureClsData σ T (arithmeticActionImpl ε.1 T₁) fun N => ε.1 * u N :=
    ((continuousLinearMapInProof g r).1 _ _ _ _ m).2.1 _ _ _ ((continuousLinearMapInProof g r).2 ε e0 (coreCondition ⟨32 * q, by omega⟩ e1) T₁ m.tgt)
  have c2 : CoreCondition (2 * M) (coeffMembership (ε.1 * u (2 * M ^ 2))) 1 := coreCondition_3 (coreCondition (N' := 2 * M ^ 2) ⟨M, by ring⟩
    fun i j => cl.mul ε.1 (matrixInProof g r i) fun x => (matrixNeInl j x).1) e1
  obtain ⟨k, hk⟩ := mvPolynomialIdentity_540 M0 c₀ (u := fun N => ε.1 * u N) c2
  refine ⟨_, prodEqMul, k, fun L N inlInr_2 hN => ⟨fun z => ?_, (hk _ _ _ prodEqMul h0).2 L N inlInr_2 hN⟩⟩
  have hLNonneg := Nat.pos_of_dvd_of_pos hN inlInr_2
  have x : CoreCondition 32 (ε.1 * u N) (ε.1 * u (2 * M ^ 2)) := coreCondition_3 (coreCondition_4 (prodEqMul.zModIdentity _ _ inlInr_2 ((dvd_mul_right _ _).trans hN)))
    (prodEqMul.zModIdentity _ _ p2 ⟨4 * q * M, by rw [hq]; ring⟩)
  obtain ⟨t, s1, s2⟩ := prodEqMul.mul _ hLNonneg
  have y := coreCondition_4 (prodEqMul.zModIdentity _ _ inlInr_2 hN)
  have e : matrixInProof_49 (2 * L) 1 = ex (1 / (32 * L ^ 2 : ℕ)) := congrArg ex (by push_cast; ring)
  rw [e] at z
  have y' : CoreCondition (32 * L ^ 2) (ε.1 * u N)ᵀ (ε.1 * u (32 * L ^ 2))ᵀ := fun i j => y j i
  refine ⟨coreCondition_3 (fun i j => x (matrixInProof g r i) (matrixInProof g r j)) (coreCondition ⟨4 * q, by omega⟩ c2),
    coreCondition_3 (matrixIffMulAssoc (matrixIffMulAssoc y' (coreCondition_2 _ _)) y) (coreCondition_3 s2 (coreCondition_39 (subDivisibility_12 hLNonneg (s1.symm.trans z)) _)),
    fun j => ⟨prodEqMul.row N j, fun i => ?_⟩⟩
  obtain ⟨a, ha⟩ := x (e3Impl g r (.inl i)) (.inr (Fin.natAdd g j))
  obtain ⟨b, hb⟩ := cl.mul ε.1 (e3Impl g r (.inl i)) (x := .inr (Fin.natAdd g j)) fun _ => Sum.inr_ne_inl
  obtain ⟨d, hd⟩ := e4 i j
  rw [Matrix.sub_apply] at ha
  have hq' : (M : ℤ) = 64 * q := by omega
  push_cast at ha hb
  exact ⟨2 * a + 8 * q * M * b + 4 * q * d, by linear_combination ha + hb + hd + (2 * M * b + d) * hq'⟩

end OptimalSubvarieties.InrInlCondition
