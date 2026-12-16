import P.SpecialClosureComplexity.AuxiliaryModularForms.EqvAsymptotics
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix PureShimura.Z.subringInProof
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2 Eqv subringInProof)
open W (aevalIff_2)
open PureShimura.AdelicGaloisAction (expSym_2 isSymmInProof expSym_4 expSym_9 expSymIffCastRingHom)
variable {D : Dt} {n p E N q : ℕ} {g : FlipCondition D.n ℚ} {A S : FlipCondition n ℚ}

theorem idealIsGeneral (h : D.Hom D g) (d : g.det ≠ 0) : D.subsemiringDep D g := subsemiringDep_7 d.isUnit h.1 h.2
theorem detIff : MvPolynomialIsHomogeneousCondition_2 q A ↔ 0 < q ∧ A.det ≠ 0 ∧ q • A ∈ subringInProof_33 n ∧ q • A⁻¹ ∈ subringInProof_33 n := by
  simp only [MvPolynomialIsHomogeneousCondition_2, Nat.cast_smul_eq_nsmul]
  exact and_congr_right' (and_congr_right' ⟨fun ⟨a, b, x, y⟩ => ⟨⟨a, x⟩, b, y⟩, fun ⟨⟨a, x⟩, b, y⟩ => ⟨a, b, x, y⟩⟩)
theorem eqvIffResidueIdentity : Eqv p N A 1 ↔ ∃ j : ℕ, ∃ S ∈ subringInProof_33 n, p ^ j • (A - 1) = N • S := by
  simp only [Eqv, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact exists_congr fun _ => ⟨fun ⟨a, x⟩ => ⟨_, ⟨a, rfl⟩, x⟩, fun ⟨_, ⟨a, e⟩, x⟩ => ⟨a, x.trans (congrArg _ e.symm)⟩⟩
theorem subsemiringDep_11 (h : g ∈ submoduleResidueField D p E N) : D.subsemiringDep D g := idealIsGeneral h.1 h.2.1.choose_spec.2.2.1
theorem existsIsUnitFactorial (γ : memPts n) : algebraMapIffMul γ ∈ subringInProof_33 n := ⟨γ.1, rfl⟩
theorem mulEqOne_14 (γ : memPts n) : algebraMapIffMul γ * algebraMapIffMul γ⁻¹ = 1 := (map_mul (idealEqTop n) _ _).symm.trans ((congrArg _ γ.mul_inv).trans (map_one _))
theorem isRelPrimeBind (a : A ∈ subringInProof_33 n) (s : S ∈ subringInProof_33 n) (c : N.Coprime q) (e : q • A = N • S) : ∃ T ∈ subringInProof_33 n, A = N • T := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 c
  refine ⟨_, add_mem (zsmul_mem a x) (zsmul_mem s y), ?_⟩
  rw [smul_add, smul_comm N y, ← e, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm _ x, h, one_smul]
theorem mulIdentity_226 {γ δ : memPts D.n} {M : ℕ} (a : γ ∈ D.subMembership M) (b : δ ∈ D.subMembership M) (c : γ * δ ∈ D.subMembership N) (h : g ∈ submoduleResidueField D p E N) :
    algebraMapIffMul γ * g * algebraMapIffMul δ ∈ submoduleResidueField D p E N := by
  have i := subsemiringDep_2 (subsemiringDep_2 (subsemiringDep_4 a) (subsemiringDep_11 h)) (subsemiringDep_4 b)
  obtain ⟨-, ⟨j, l, d⟩, e⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := detIff.1 d
  obtain ⟨m, S, s, e⟩ := eqvIffResidueIdentity.1 e
  obtain ⟨T, t, c⟩ := addIdentity_85 (zModEqOne c)
  replace c : algebraMapIffMul γ * algebraMapIffMul δ = 1 + N • T := (map_mul (idealEqTop _) _ _).symm.trans c
  refine ⟨i.2.2, ⟨j, l, detIff.2 ⟨q0, (isUnitDet_4 i).ne_zero, ?_, ?_⟩⟩, eqvIffResidueIdentity.2 ⟨m, _, add_mem
    (mul_mem (mul_mem (existsIsUnitFactorial γ) s) (existsIsUnitFactorial δ)) (nsmul_mem t (p ^ m)), ?_⟩⟩
  · rw [← smul_mul_assoc, ← mul_smul_comm]
    exact mul_mem (mul_mem (existsIsUnitFactorial γ) d1) (existsIsUnitFactorial δ)
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (mulEqOne_14 γ), inv_eq_right_inv (mulEqOne_14 δ), ← mul_smul_comm,
      ← smul_mul_assoc]
    exact mul_mem (existsIsUnitFactorial _) (mul_mem d2 (existsIsUnitFactorial _))
  · rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← e, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, mul_sub,
      sub_mul, mul_one, c]
    congr 1
    abel

theorem idealInclusion : SubringNumberFieldCondition := by
  intro D p E N pp c
  classical
  refine ⟨fun g h γ a => ⟨mulIdentity_226 a (inv_mem a) (by rw [mul_inv_cancel]; exact one_mem _) h, fun b => ?_⟩, ?_⟩
  · have := mulIdentity_226 b (one_mem _) (by rwa [mul_one]) h
    rwa [show algebraMapIffMul (1 : memPts D.n) = 1 from map_one (idealEqTop _), mul_one] at this
  rcases eq_or_ne E 0 with rfl | subalgebraInProof_4
  · exact ⟨∅, Nat.zero_le _, by simp, fun g ⟨_, ⟨j, l, _⟩, _⟩ => ((pow_pos pp.pos j).not_ge l).elim⟩
  obtain ⟨j, l, d⟩ : ∃ j, p ^ j ≤ E ∧ ∀ g ∈ submoduleResidueField D p E N, p ^ j • g ∈ subringInProof_33 _ ∧ ∃ B, idealEqTop _ B = p ^ j • g⁻¹ :=
    ⟨Nat.log p E, Nat.pow_log_le_self p subalgebraInProof_4, fun g ⟨_, ⟨j, l, d⟩, _⟩ => by
      obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le pp.one_lt l)
      rw [e, pow_add, mul_smul, mul_smul]
      exact ⟨nsmul_mem (detIff.1 d).2.2.1 _, nsmul_mem (detIff.1 d).2.2.2 _⟩⟩
  choose! d B hB using d
  have q0 := pow_pos pp.pos j
  haveI : NeZero (p ^ j * p ^ j) := ⟨by positivity⟩
  let κ := fun g => (B g).map (Int.castRingHom (ZMod (p ^ j * p ^ j)))
  refine ⟨(Finset.univ.filter fun b => ∃ g ∈ submoduleResidueField D p E N, κ g = b).image (Function.invFunOn κ (submoduleResidueField D p E N)),
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_), fun g h => ?_, fun g h => ?_⟩
  · rw [show Fintype.card (FlipCondition D.n (ZMod (p ^ j * p ^ j))) = ((p ^ j * p ^ j) ^ D.n) ^ D.n by
      simp [Matrix, ZMod.card], ← pow_mul, ← sq, ← sq, ← pow_mul (p ^ j)]
    exact Nat.pow_le_pow_left l _
  · obtain ⟨b, m, rfl⟩ := Finset.mem_image.1 h
    exact Function.invFunOn_mem (Finset.mem_filter.1 m).2
  obtain ⟨h₀, e⟩ := Function.invFunOn_pos (f := κ) ⟨g, h, rfl⟩
  refine Exists.imp (fun γ a => ⟨a.1, _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, h, rfl⟩), a.2⟩)
    (?_ : ∃ γ ∈ D.subMembership N, g = algebraMapIffMul γ * Function.invFunOn κ (submoduleResidueField D p E N) (κ g))
  generalize Function.invFunOn κ (submoduleResidueField D p E N) (κ g) = g₀ at h₀ e
  obtain ⟨W, w, e⟩ := expSymIffSubring.1 (expSymIffCastRingHom.2 e)
  rw [hB g h, hB g₀ h₀, mul_smul, ← smul_add] at e
  have u := isUnitDet_4 (subsemiringDep_11 h₀)
  obtain ⟨m, S, s, e1⟩ := eqvIffResidueIdentity.1 h.2.2
  obtain ⟨m₀, S₀, s₀, e2⟩ := eqvIffResidueIdentity.1 h₀.2.2
  obtain ⟨T, t, e3Impl⟩ := isRelPrimeBind (A := g * g₀⁻¹ - 1) (q := p ^ m * p ^ m₀ * p ^ j) (by
      rw [xEqY_4 q0 e, mul_add, mul_nonsing_inv _ (isUnitDet_4 (subsemiringDep_11 h)), add_sub_cancel_left, mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem (d g h) w) (mul_mem (sub_mem (nsmul_mem s (p ^ m₀)) (nsmul_mem s₀ (p ^ m))) ⟨_, hB g₀ h₀⟩)
    (by rw [← pow_add, ← pow_add]; exact c.pow_right _) (by
      rw [← smul_mul_assoc, smul_sub N, smul_comm N, smul_comm N, ← e1, ← e2, smul_comm (p ^ m₀), ← smul_sub, ← smul_sub,
        smul_smul, smul_mul_smul_comm, sub_sub_sub_cancel_right, sub_mul, mul_nonsing_inv _ u])
  obtain ⟨γ, a, b⟩ := ratLog (subsemiringDep_2 (subsemiringDep_11 h) (subsemiringDep_3 (subsemiringDep_11 h₀))) t (eq_add_of_sub_eq' e3Impl)
  exact ⟨γ, a, by rw [b, nonsing_inv_mul_cancel_right _ _ u]⟩

theorem elimCard_6 {R : Type} [Ring R] {a b u u' s t : R} (h : a = b * u + s) (h' : u * u' = 1 + t) : b = a * u' - s * u' - b * t := by
  rw [h, add_mul, mul_assoc, h']; noncomm_ring

theorem matrixEqExp (pc : AdelicGaloisAction.submoduleInProof_14) (hk : AdelicGaloisAction.YPairCondition) : PtsCardCarrierCondition := by
  intro D C σ y u p E N _ ⟨inlInr_2, onePoint_2, _⟩ mk α h
  obtain ⟨u', wf, mk', fl⟩ := (AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym C) σ y y u mk).1
  obtain ⟨x, v, m, c⟩ := ((C.lin N _ _ _ _ inlInr_2 onePoint_2 mk').choose_spec.2 _ (h.1.2 y (C.wf _ _ _ _ mk).1)).1
  obtain ⟨β, i, ⟨d, A, B, d0, hA, hB, prodEqZero⟩, rfl, -⟩ := hk D D _ _ _ α y y x u' v (pc D D C C) (subsemiringDep_11 h) mk' m
  refine ⟨β, ?_, (fl N inlInr_2 _ _).2 ⟨v, m, c⟩⟩
  obtain ⟨v', -, lieLeNorm⟩ := C.inv _ _ _ _ m
  obtain ⟨e, B', -, e0, hB', -⟩ := AdelicGaloisAction.existsElimInl_2 β⁻¹ 0
  have M0 : 0 < d * (N * e) := by positivity
  have natDegreeBound : N ∣ d * (N * e) := (dvd_mul_right N e).mul_left d
  obtain ⟨S, s, k1Impl⟩ := expSymIffSubring.1 (prodEqZero _ M0)
  obtain ⟨T, t, k2Impl⟩ := addIdentity_85 (wf.inv _ M0).1
  obtain ⟨T', t', k3⟩ := addIdentity_85 (expSym_9 (lieLeNorm _ M0))
  obtain ⟨W, w, k4⟩ := expSymIffSubring.1 (expSym_2 (isSymmInProof ((C.wf _ _ _ _ m).2.2.2.1 N _ M0 natDegreeBound)) (expSym_2 c (wf.zModIdentity N _ M0 natDegreeBound).2))
  rw [Nat.cast_smul_eq_nsmul] at hA hB hB'
  rw [map_mul, map_mul, show idealEqTop _ A = _ from hA, show idealEqTop _ B = _ from hB, mul_smul_comm, smul_mul_assoc, mul_smul,
    ← smul_add] at k1Impl
  replace k1Impl := xEqY_4 d0 k1Impl
  rw [map_mul] at k2Impl k3
  have z := fun A : FlipCondition D.n ℤ => (idealEqTop D.n).mem_range_self A
  have b1Impl : d • β ∈ subringInProof_33 _ := ⟨B, hB⟩
  have b2Impl : e • β⁻¹ ∈ subringInProof_33 _ := ⟨B', hB'⟩
  have z1Impl := z (u (d * (N * e)))
  have z2Impl := z (u' (d * (N * e)))
  have powMemAddSubmonoid := z (v (d * (N * e)))
  have finCasesExacts := z (v' (d * (N * e)))
  generalize idealEqTop _ (u _) = U at k2Impl z1Impl
  generalize idealEqTop _ (u' _) = U' at k1Impl k2Impl k4 z2Impl
  generalize idealEqTop _ (v _) = V at k1Impl k3 k4 powMemAddSubmonoid
  generalize idealEqTop _ (v' _) = V' at k3 finCasesExacts
  obtain ⟨R, r, f1⟩ : ∃ R ∈ subringInProof_33 D.n, β = V * α * U - N • R := ⟨_, nsmul_mem (add_mem (mul_mem s z1Impl) (mul_mem b1Impl t)) e,
    (elimCard_6 k1Impl k2Impl).trans (by simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_sub, mul_comm d, mul_assoc N])⟩
  have arithmeticActionDistBound := isUnitDet_4 (subsemiringDep_11 h)
  obtain ⟨-, ⟨j, l, totalDegreeIffEval⟩, ev⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := detIff.1 totalDegreeIffEval
  obtain ⟨m, Y, hY, ev⟩ := eqvIffResidueIdentity.1 ev
  refine ⟨i.2.2, ⟨j, l, detIff.2 ⟨q0, (isUnitDet_4 i).ne_zero, ?_, ?_⟩⟩, eqvIffResidueIdentity.2 ⟨m, _, add_mem (mul_mem (mul_mem powMemAddSubmonoid hY) z1Impl)
    (nsmul_mem (sub_mem (add_mem (nsmul_mem t (d * e)) (mul_mem w z1Impl)) r) (p ^ m)), ?_⟩⟩
  · rw [f1, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem powMemAddSubmonoid d1) z1Impl) (nsmul_mem (nsmul_mem r _) _)
  · have f2 : (U' + N • (e • β⁻¹ * S)) * α⁻¹ = β⁻¹ * V + 0 := by
      rw [add_zero, ← mul_nonsing_inv_cancel_right _ (β⁻¹ * V) arithmeticActionDistBound, mul_assoc β⁻¹, k1Impl, mul_add,
        nonsing_inv_mul_cancel_left _ _ (isUnitDet_4 i), mul_smul_comm, mul_smul, smul_mul_assoc]
    have f3Impl : β⁻¹ * (d * (N * e)) • T' = (d * N) • (e • β⁻¹ * T') := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    have f4 := elimCard_6 f2 k3
    rw [f3Impl, zero_mul, sub_zero] at f4
    generalize e • β⁻¹ = Z at f4 b2Impl
    rw [f4, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem (add_mem z2Impl (nsmul_mem (mul_mem b2Impl s) _)) d2) finCasesExacts) (nsmul_mem (nsmul_mem (mul_mem b2Impl t') _) _)
  · rw [smul_add N, ← smul_mul_assoc, ← mul_smul_comm, ← ev, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, f1, mul_sub,
      sub_mul, mul_one, smul_sub N, smul_add N, smul_smul, mul_left_comm N, ← smul_mul_assoc, ← sub_eq_of_eq_add' k4,
      ← sub_eq_of_eq_add' k2Impl, sub_mul]
    congr 1
    abel

end PureShimura.IsAlgebraicSubringCondition_2.Q
