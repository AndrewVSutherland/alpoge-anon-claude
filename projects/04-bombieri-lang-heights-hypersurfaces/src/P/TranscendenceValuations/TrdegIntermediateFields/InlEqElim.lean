import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.UncountableBaseFields.Subalgebra
import P.TranscendenceValuations.TrdegIntermediateFields.MulSingleProdPiMulSingle

set_option autoImplicit false
namespace UniformPoints.MulLeMulValueGroupTheory.C
open IntermediateField Set UniformBounds UniformBoundedness.ReductionModP.J UniformPoints.W UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.W
open ValuationHeightToolkit (Over)

theorem evalEqFderiv (varAtlas : UniformPoints.W.SubmoduleCondition_20) (subMembership : UniformBounds.SubringSubCondition) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {u : σ → K}
    {E : σ → Derivation k K K} (f : subringInProof_4 u E) {T : Finset K} (powerSeries : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ MvPolynomialTotalDegreeCondition k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := varAtlas
  have f' := subringInProof_97 f (Fintype.equivFin σ).symm
  obtain ⟨s, θ, a, b, d, e, g⟩ := valuationLePow_3 subMembership f' T
  obtain ⟨Ξ, -, -, comapIffValuation⟩ := hc s _ k K _ θ T ⟨a, f'.tb, b, d, e, powerSeries, fun t m => g t (by simpa using m)⟩
  obtain ⟨A, β, h, -, m, ⟨p, q, D, mvPolynomialLam, r⟩⟩ := comapIffValuation O o
  exact ⟨A, β, h ∘ Fintype.equivFin σ, m, ⟨p.1, p.2.1, fun i => p.2.2 _⟩, fun O o m v t ht => q O o m v t (ht.imp_right fun x => range_comp_subset_range _ _ x),
    _, subringInProof_97 mvPolynomialLam _, fun i => r _⟩

theorem inlEqElim (varAtlas : UniformPoints.W.SubmoduleCondition_20) (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) (subgroupInProof_5 : UniformPoints.W.AddSubgroupRowCondition) (symGt : UniformPoints.W.SubalgebraValuationCondition_3) (uniformPoints_11 : UniformPoints.OverEvalCondition_2) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition)
    (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (subMembership : UniformBounds.SubringSubCondition) (log : UniformBounds.EncArrCondition) : UniformPoints.C.CharZeroMulIdentityCondition := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ _ lo cs f d p submoduleInProof_2 f' A μ g m m0 ⟨_, _, ⟨powMemMem, D, mvPolynomialLam, mvPolynomialIff⟩, IdealMvPolynomialCondition_12, only⟩ ⟨T, hT⟩ one idealIdentity
  obtain rfl : D = E := (vEqZero k L f.fg σ u f.tb).1.unique mvPolynomialLam f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have u0 := f.tb.1.ne_zero i
  have int : subalgebraInProof k A (u i ^ (m + 1) * g) := ht2Impl k L f.fg σ u D f A (ValueGroupValuationLeOneIffTheory.W.vanishingIdealIff f.tb powMemMem) _ fun U pa => by
    have kUImpl := fun a => (subgroupInProof_5 k L f.fg σ A U (D a) pa).1 (subalgebraInProof_46 k A) (fun b => subalgebraInProof_87) (adjoinEqTop_10 f.tb powMemMem)
    obtain ⟨CharZeroDetCondition, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := uniformBounds k L f.fg σ U t j dt
    have efImpl := (uniformPoints_11 k L f.fg σ u D f U u o.2 ⟨fun j => CharZeroDetCondition _ (powMemMem j), D, f, fun a => kUImpl a fun x hx => ⟨hx U o.2 CharZeroDetCondition, mvPolynomialIff a x hx⟩⟩).2.1
    simp only [evalEqOne_5 f, map_one, one_pow, mul_one] at efImpl
    have a := relativeInequalityAt_7 (idealIdentity U o π q)
    rcases ((U.valuation_le_one_iff _).2 (CharZeroDetCondition _ (powMemMem i))).eq_or_lt with e | l
    · rw [one U o CharZeroDetCondition e, cardIdentity_14, pow_zero, mul_one, efImpl] at a
      exact mul_mem (pow_mem (CharZeroDetCondition _ (powMemMem i)) _) ((U.valuation_le_one_iff _).1 a)
    · refine (U.valuation_le_one_iff _).1 (le_trans ?_ ((efImpl _ _ _).1 (relativeInequalityAt_10 q a)))
      rw [mul_comm, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (q.2.2 _ l) _)
  have isOpenInProof_34 : Over k O := fun c => (cs c).1
  refine ⟨fun U n o => ?_, int O isOpenInProof_34 IdealMvPolynomialCondition_12, fun P o π q => ?_⟩
  · have pl : (∀ a ∈ A, a ∈ U) → BoundedByJacobianPower D U 1 (u i)⁻¹ 1 := fun CharZeroDetCondition => (valuationEqOne_2 vEqZero uniformBounds valuationIff aevalEqPolynomial f o fun j => CharZeroDetCondition _ (powMemMem j)).resolve_right fun x => n (only U CharZeroDetCondition x)
    refine ⟨fun π q => ?_, pl⟩
    rw [instMulIdentityMatrix]
    by_cases CharZeroDetCondition : ∀ a ∈ A, a ∈ U
    · have := ((pl CharZeroDetCondition).pow (m + 1)).smul (g' := u i ^ (m + 1) * g * π ^ m) (γ' := 1) (by
        rw [one_pow, mul_one, U.valuation_le_one_iff]
        exact mul_mem (int U o.2 CharZeroDetCondition) (pow_mem ((U.valuation_le_one_iff _).1 q.2.1.le) _))
      rwa [mul_one, mul_comm, mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ u0)] at this
    · obtain ⟨a, x⟩ := not_forall.1 CharZeroDetCondition
      obtain ⟨ha, x⟩ := Classical.not_imp.1 x
      exact relativeInequalityAt_22 q x (relativeInequalityAt_20 (relativeInequalityAt_10 q (idealIdentity U o π q)) ⟨a, ha⟩)
  rw [instMulIdentityMatrix]
  obtain ⟨Q, hQ⟩ := comp φ P
  have hOverIdentity_3 : Over k Q := fun c => (hQ _).2 ⟨(cs c).1, (cs c).2 ▸ o.2 c⟩
  have hValuationLeOneIffIdentity_6 : π ∈ P := (P.valuation_le_one_iff _).1 q.2.1.le
  by_cases subringInProof_12 : ∀ a ∈ A, a ∈ Q
  · refine relativeInequalityAt_24 f' (fun j => ?_) (mul_mem ((hQ _).1 (int Q hOverIdentity_3 subringInProof_12)).2 (pow_mem hValuationLeOneIffIdentity_6 _))
    obtain ⟨j, rfl⟩ := ε.surjective j
    exact (submoduleInProof_2 j).2 ▸ ((hQ _).1 (subringInProof_12 _ (powMemMem j.1))).2
  obtain ⟨a, x⟩ := not_forall.1 subringInProof_12
  obtain ⟨ha, x⟩ := Classical.not_imp.1 x
  classical
  obtain ⟨B, β, h, basisDim, addBound_2⟩ := evalEqFderiv varAtlas subMembership f (Finset.notMem_erase 0 T) hOverIdentity_3
  obtain ⟨D', baseSuppIdentity, -⟩ := addBound_2.aevalEqPolynomial
  have J0Impl := ((vEqZero k L f.fg σ h baseSuppIdentity.tb).2 u D f).1
  have H : subalgebraInProof k B (a * g * ((∏ j, h j) / evalInProof D h) ^ (m + 1)) := ht2Impl k L f.fg σ u D f B (ValueGroupValuationLeOneIffTheory.W.vanishingIdealIff baseSuppIdentity.tb addBound_2.mem.2.2) _ fun U pa => by
    obtain ⟨c1, c2⟩ := (symGt k L f.fg σ h D' baseSuppIdentity _ B β addBound_2).2 U pa
    obtain ⟨SubmoduleNcardCondition, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := uniformBounds k L f.fg σ U t j dt
    rcases ((U.valuation_le_one_iff _).2 (SubmoduleNcardCondition _ addBound_2.mem.1)).eq_or_lt with e | l
    · have b := relativeInequalityAt_20 (idealIdentity U o π q) ⟨a, ha⟩
      rw [hT U o fun t m => ?_, cardIdentity_14, pow_zero, mul_one, (uniformPoints_11 k L f.fg σ u D f U h o.2 (c1 e)).2.1, one_mul, ← map_pow,
        ← ValueGroupValuationLeOneIffTheory.W.natDegreeBound (pow_ne_zero _ J0Impl)] at b
      · rw [div_pow, mul_div_left_comm]
        exact mul_mem (pow_mem (prod_mem fun j _ => SubmoduleNcardCondition _ (addBound_2.mem.2.2 j)) _) b
      · by_cases z : t = 0
        · exact z ▸ U.zero_mem
        · exact (U.valuation_le_one_iff _).1 (addBound_2.unit U o.2 SubmoduleNcardCondition e t (Or.inl (Finset.mem_erase.2 ⟨z, m⟩))).le
    · exact logLeNatAbs vEqZero uniformBounds uniformBounds_2 f baseSuppIdentity dt (c2 l) fun π q => (mul_assoc a g _).symm ▸ relativeInequalityAt_20 (relativeInequalityAt_10 q (idealIdentity U o π q)) ⟨a, ha⟩
  obtain ⟨hValuationLeOneIff, HP⟩ := (hQ _).1 (H Q hOverIdentity_3 basisDim)
  obtain ⟨r, erImpl, hr⟩ := injectiveGt vEqZero uniformBounds valuationIff aevalEqPolynomial log φ lo ε cs f d p submoduleInProof_2 f' (fun b => ((hQ _).1 (basisDim _ (addBound_2.mem.2.2 b))).1) baseSuppIdentity.tb.1.ne_zero
  refine relativeInequalityAt_22 q (a := φ ⟨a, IdealMvPolynomialCondition_12 a ha⟩) (fun y => x ((hQ a).2 ⟨_, y⟩)) ?_
  have := ((hr P π o q).pow (m + 1)).smul (γ' := 1) (by rw [one_pow, mul_one]; exact (P.valuation_le_one_iff _).2 HP)
  rw [mul_one, mul_pow, ← mul_assoc, ← map_pow, ← map_mul] at this
  rw [← mul_assoc, ← map_mul]
  convert this using 3
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => baseSuppIdentity.tb.1.ne_zero j
  refine Subtype.ext (show a * (u i ^ (m + 1) * g) = a * g * ((∏ j, h j) / evalInProof D h) ^ (m + 1) * (r : L) ^ (m + 1) from ?_)
  rw [erImpl, mul_assoc _ _ (_ ^ _), ← mul_pow, mul_left_comm _ (u i), div_mul_div_cancel₀ J0Impl, div_self P0]
  ring

end UniformPoints.MulLeMulValueGroupTheory.C
