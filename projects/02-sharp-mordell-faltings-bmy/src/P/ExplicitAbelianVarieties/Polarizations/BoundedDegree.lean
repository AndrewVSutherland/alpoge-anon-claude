import P.ExplicitAbelianVarieties.Polarizations.LinearEquivSumArrowLequivProdArrow
import P.ExplicitAbelianVarieties.GoodReduction.IsAdmissible
import P.ExplicitAbelianVarieties.Polarizations.Saturation
import P.ExplicitAbelianVarieties.Polarizations.ExistsIsUnitDet
import P.ExplicitAbelianVarieties.Polarizations.CardPos
import P.ExplicitAbelianVarieties.Polarizations.Isomorphic
import P.ExplicitAbelianVarieties.Polarizations.AdjointEmbed
import P.ExplicitAbelianVarieties.Polarizations.DegLin

namespace ExplicitAbelianVarieties.AckCondition

open Matrix RealInnerProductSpaceRealInnerSmulTheory

open StarRingStarSubalgebraTheory Module in
theorem existsIsIntegralFunctionField : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
    Fintype.card κ ≤ N → MatrixSquareAlternatingBlockData j E → MatrixSubringMatrixCondition (blockDiagonal fun _ : Fin 4 => j) N →
    SubringMatrixAddSubgroupCondition j E (toRowsInProof N) := by
  intro κ _ _ j E N hN h hF T hT
  obtain ⟨_, hs⟩ := h.starEqMul_2
  let i : subringMatrix j →ₗ[ℤ] Matrix κ κ ℤ := (subringMatrix j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (subringMatrix j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (subringMatrix j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.matrixMatrix_5 h hs).nNeAddSubgroup (h.traceAddMonoidHomSubtype hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (subringMatrix j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.hMulIdentity_2, trace_mul_comm]

theorem mulEqFactorial : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
    Fintype.card κ ≤ t → MatrixSquareAlternatingBlockData j E → SubringMatrixAddSubgroupCondition j E t → ∀ e ∈ subringMatrix j, e * e = e →
      MatrixPosSemidefCondition_2 j e (factorialInProof_17 (t * t)).factorial := by
  intro κ _ _ j E t hκ hE hS e he eeImpl
  obtain ⟨F, adjoint, norm⟩ := hE.adjointEqAdj
  have submoduleMvPolynomial_4 : F.MatrixCondition_6 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (subringMatrix j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := submoduleMvPolynomial_4.adjointEqFactorial
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext eeImpl)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (factorialInProof_17 (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy =>
    ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix
      (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc,
      ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

section
open Polynomial Finset

theorem factorialIdentity_4 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (h : Matrix κ κ ℤ) (P : Matrix κ κ ℝ) (t : ℕ), Fintype.card κ ≤ t → P.PosDef →
    (P * h.map ((↑) : ℤ → ℝ)).PosDef → h.trace ≤ t → ∃ (r : ℕ) (q : Fin r → ℤ[X]),
      r ≤ (ackCondition_2 t).factorial ∧
      ∑ i, aeval h (q i) * h * aeval h (q i) = (ackCondition_2 t).factorial ^ 2 • 1 := by
  intro κ _ _ h P t hκ hP hh ht
  unfold ackCondition_2
  obtain ⟨l, hl, hχ, tr⟩ := charpolyEqTrace hP hh
  obtain ⟨n, c, E, O, hE, hO, dvd, sc, v⟩ := evalEqZero_15 hl hχ
  have lt (i) : l i ≤ t :=
    (single_le_sum (fun j _ => (hl j).le) (mem_univ i)).trans (tr.ge.trans (by exact_mod_cast ht))
  have valuationLePow (x : ℝ) (p : 0 < x) (q : x ≤ t + 1) : ∏ i, (x + l i) ≤ ((2 * t + 1) ^ t : ℕ) := by
    refine (prod_le_prod₀ (fun i _ => (add_pos p (hl i)).le) fun i _ =>
      add_le_add q (lt i)).trans ?_
    rw [prod_const, card_univ]
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hκ)
  obtain ⟨D, u, D₀, hD, a, ha⟩ :=
    cardPos_9 (E := E) (B := (2 * t + 1) ^ t) hχ fun i => by
    obtain ⟨b, hb⟩ := dvd
    have z : aeval (l i) h.charpoly = 0 := by
      rw [← eval_map_algebraMap, hχ, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have e := congrArg (aeval (l i)) hb
    have f := v (l i)
    rw [map_mul, z, zero_mul, map_sub] at e
    rw [map_add] at f
    have := prod_pos fun j (_ : j ∈ univ) => add_pos (hl i) (hl j)
    constructor <;> linarith [valuationLePow _ (hl i) ((lt i).trans (by linarith))]
  have B₀ : 0 < (2 * t + 1) ^ t := by positivity
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial D₀ (hD.trans (Nat.pow_le_pow_right B₀ (hκ.trans (Nat.le_add_right t 2))))
  let w (x : range n × range n) : ℕ :=
    (if Even x.1.1 then c x.1 else 0) * if Even x.2.1 then 0 else c x.2
  let q (j : Σ x, Fin (w x)) : ℤ[X] := (m : ℤ[X]) * u * X ^ ((j.1.1.1 + j.1.2.1) / 2)
  have e : ∑ j, q j * X * q j = ((m : ℤ[X]) * u) ^ 2 * (E * O) := by
    rw [Fintype.sum_sigma, hE, hO, ← sum_coe_sort (range n), ← sum_coe_sort (range n), sum_mul_sum,
      ← Fintype.sum_prod_type', mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [q, sum_const, card_univ, Fintype.card_fin, w]
    split_ifs with e₁ e₂ e₂
    · simp
    · obtain ⟨i, hi⟩ := e₁.add_odd (Nat.not_even_iff_odd.1 e₂)
      rw [smul_mul_smul_comm, ← pow_add, hi, show (2 * i + 1) / 2 = i by omega, mul_smul_comm]
      congr 1
      ring
    all_goals simp
  refine ⟨_, q ∘ (Fintype.equivFin _).symm, le_trans ?_ (Nat.self_le_factorial _), ?_⟩
  · have s : ∑ k ∈ range n, c k ≤ (2 * t + 1) ^ t :=
      Nat.cast_le (α := ℝ).1 (sc.trans_le (valuationLePow 1 one_pos (by linarith [t.cast_nonneg (α := ℝ)])))
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun x : range n × range n => c x.1 * c x.2) fun x _ => ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
    · rw [Fintype.sum_prod_type' (f := fun x y : range n => c x * c y), ← sum_mul_sum, sum_coe_sort,
        ← sq]
      exact (Nat.pow_le_pow_left s 2).trans (Nat.pow_le_pow_right B₀ (Nat.le_add_left 2 t))
  · obtain ⟨b, hb⟩ := dvd
    have f : ∑ j, q j * X * q j = ((D * m : ℕ) : ℤ[X]) ^ 2 +
        h.charpoly * ((m : ℤ[X]) ^ 2 * (a * (E * u + D) - u ^ 2 * E * b)) := by
      rw [e]
      push_cast
      linear_combination (m : ℤ[X]) ^ 2 * (E * u + D) * ha - (m : ℤ[X]) ^ 2 * u ^ 2 * E * hb
    have := congrArg (aeval h) f
    rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero, map_sum, map_pow,
      map_natCast] at this
    simp only [map_mul (aeval h) _ (q _), map_mul (aeval h) (q _), aeval_X] at this
    rw [hm, nsmul_eq_mul, mul_one, Nat.cast_pow, ← this]
    exact Equiv.sum_comp (Fintype.equivFin _).symm fun j => aeval h (q j) * h * aeval h (q j)

end

section
open Polynomial

theorem addSubgroupMatrix : ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
    (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → MatrixAddSubgroupCondition Λ W → BijectiveCondition (matrixInProof_84 W) j →
    SubringMatrixAddSubgroupCondition j (-J (Fin h) ℤ) t → ValuationSubringRegularOnCondition Λ Ω t.factorial →
      MatrixCondition_14 Ω W (ackConditionFactorial t).factorial := by
  have lastIdentity := factorialIdentity_4
  unfold ackConditionFactorial
  generalize ackCondition_2 = H at lastIdentity ⊢
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, hMulEqOne_4, hQ, hM⟩ p' span ⟨mvPowerSeriesPderiv, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := existsMatrixOfReal mvPowerSeriesPderiv
  obtain ⟨j'', p'', pderivCMul⟩ := existsMatrixOfReal hW
  obtain rfl : j' = j'' := p'.equivEqZero (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [hMulEqOne_4] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, submoduleSubfield_3⟩ :=
    BijectiveCondition.isUnitEqFinsupp p' p (T := N⁻¹ * Q) fun m => latticeIff.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (latticeIff.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, linearIndependentInProof_56⟩ :=
    BijectiveCondition.isUnitEqFinsupp p p' (T := M * (t.factorial • N)) fun m => latticeIff.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (latticeIff.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.encEqA pderivCMul (MatrixSquareAlternatingBlockData.adjointNorm pderivCMul card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') submoduleSubfield_3 linearIndependentInProof_56
      (BijectiveCondition.xEqY_23 p (by
      have c : (t.factorial • (1 : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ)).map ((↑) : ℤ →
        ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [castIdentity_2, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc,
        Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, hMulEqOne_4, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u,
          Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := lastIdentity _ _ _ (factorialInProof_56 t) (card.trans le_add_self) pr.positive
    (pr.posDefInProof_5 pderivCMul ha free) (by
      rw [trace_sum, factorialInProof_56]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ subringMatrix j := subringMatrixIff.1
    (sum_mem fun i _ => mulMemJ (pr.bMembership_2 pderivCMul (ha i)) (ha i))
  have pull := pr.aevalIdentity_154 pderivCMul.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (factorialInProof_56 t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x =>
    p.existsMatrix_11 p' (a := Φ x) (nsmul_mem (mulMemJ (ha _)
    (subringMatrixIff.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull,
    ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end

section

theorem matrixRingAut : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (subringMatrix j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
      Fintype.card κ ≤ t →
    Fintype.card G ≤ t → MatrixTraceCondition_2 j t.factorial → (∀ s, MatrixAlternatingPosDefComplexData j (E s) t.factorial) →
    (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
    (∀ γ s u (a b : subringMatrix j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
    ∃ (r : ℕ) (y : Fin r → subringMatrix j),
      MatrixAlternatingPosDefComplexData j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k))
        (factorialInProof_42 t).factorial := by
  intro κ G _ _ _ _ j α E t hκ hG dual hE tr move
  unfold factorialInProof_42
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := subringMatrixEqMul (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := isHomogeneousIffClosure hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have submoduleMvPolynomial_4 : F.MatrixCondition_6 (factorialInProof_52 t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := nNeAddSubgroup_2 dim PrimeCharPCondition_10.embedInProof (by
      positivity) (isIntegralDistinct_2 inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ :=
    submoduleMvPolynomial_4.adjointEqFactorial_2 (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := matrixEqMul_49 hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, matrixFactorial hE (by positivity) key⟩

end

theorem matrixZModCarrier_2 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ZModCarrier) (χ : G →* ZModCarrier) (E : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → MatrixTraceCondition_2 j t.factorial → MatrixAlternatingPosDefComplexData j E t.factorial →
      MatrixPosDefCondition_8 j ρ χ E →
    (∀ s a, ComplexCondition_2 j j a → ∃ a', ComplexCondition_2 j j a' ∧ ComplexCondition_3 (ρ s) (ρ s) a a') →
    ∃ E', MatrixAlternatingPosDefComplexData j E' (factorialInProof_43 t).factorial ∧ ∀ s,
      ComplexCondition (ρ s) (χ s) E' E' := by
  have h := matrixRingAut
  unfold factorialInProof_43
  generalize factorialInProof_42 = H at h ⊢
  intro κ G _ _ _ j ρ χ E t hκ dual mNePolynomial ⟨conj, keep⟩ lin
  obtain ⟨α, hα⟩ := matrixIdentity_200 lin
  choose F alt pos conj using conj
  have hF s := iffCancelMulAssoc.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (ZModCarrier.mulIdentity_10 (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ZModCarrier) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint (γ s u) (a b : subringMatrix j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := ZModCarrier.injectiveRingHom (by
    rw [zModCarrier, zModCarrier, transpose_map, hα, hα, hF, hF, mulIdentity_205,
      mulIdentity_205, ← hF, ← hF,
      ← mulIdentity_195, ← mulIdentity_193, ← transpose_map, ← zModCarrier,
        ← zModCarrier, e])
  let π : ZModCarrier →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 :=
    Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := ZModCarrier.injectiveRingHom (by
    rw [hF, hF, mulIdentity_205, ← iffCancelMulAssoc.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (mNePolynomial.symIdentity_5 (alt 1) (pos 1) (conj 1)).oneIdentity_40 t.factorial_ne_zero (trace u)
      (fun a b e => by
        simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by
        decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.actionInProof d)
    (by rintro ⟨s⟩; exact (mNePolynomial.symIdentity_5 (alt s) (pos s) (conj s)).actionInProof d) (by
      rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => iffCancelMulAssoc.2 ?_⟩
  change (Int.castRingHom ZModCarrier).mapMatrix _ = matrixZModCarrier ρ χ γ
    ((Int.castRingHom ZModCarrier).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → ZModCarrier) =
      matrixZModCarrier ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map
        (↑)) := by
    rw [zModCarrier, zModCarrier, transpose_map, hα, hF, mulIdentity_195,
      mulIdentity_193]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (mulIdentity_205 ρ χ γ s _).symm).trans (term (γ * s)).symm

end ExplicitAbelianVarieties.AckCondition

section

open ExplicitBounds ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AckCondition

open NumberField RealInnerProductSpaceRealInnerSmulTheory StarRingStarSubalgebraTheory Height

def factorialInProof_59 (b n S : ℕ) : ℕ := framesInProof_2 b n (factorialInProof_12 b S).factorial
  (factorialTowerConst_2 b n S (framesInProof b (factorialInProof_12 b S).factorial))

structure BoundedDegreeImpl (b n S : ℕ) : Prop where
  singleEqMul_2 : NumberFieldAlgebraicNumbersCondition_2 b n fun F => ∀ χ, AlgebraicNumbersCondition_2 χ →
    ∃ P, MatrixAlternatingPosDefComplexData F.complex P (factorialInProof_12 b S).factorial ∧ ∀ s,
      ComplexCondition (F.law s) (χ s) P P
  equations : ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K),
    Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    DimCondition_2 b n A → XIdentityAlgebraicNumbersCondition (factorialInProof_59 b n S) (logHeight₁ · ≤ factorialInProof_59 b n S) A
  classesTable : ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K), 2 ≤ n →
    Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → DimCondition_2 b n A →
      ∃ m, ∃ c : SpacePtsConditionCondition (topologicalKrullDimUnbotD A) (factorialInProof_12 b S).factorial m,
        c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (factorialInProof_22 b n S) ∧ c.DenMinpolyCondition A
  classes : ∀ g ≤ b, MatrixCondition_8 g (min b n) n (rangeFactorialFactorial b n S)

def BoundedDegreeCondition_9 : Prop :=
  ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → ∀ b n E, factorialRange e C b ≤ E →
    BoundedDegreeImpl b n (towerConstFactorial b n E)

end ExplicitAbelianVarieties.AckCondition

end

section

open ExplicitBounds ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties.AckCondition

open RealInnerProductSpaceRealInnerSmulTheory StarRingStarSubalgebraTheory

attribute [local irreducible] Computable

attribute [local fun_prop] BotLtDvdMulTheory.computableTowerConst computableInProof_2
    computableFactorial
  computableFactorial_3 computableFactorial_9 computableFactorial_7 computableFactorial_4

@[fun_prop] theorem computableSum : Computable sumInProof_2 :=
  NatRecNatMulTheory.computableGtSum_4 (NatRecNatMulTheory.computableGt_57 computableGtPow_2
    (NatRecNatMulTheory.computableGt_60 .snd))

@[fun_prop] theorem computableInProof_38 : Computable toRowsInProof := by
  unfold toRowsInProof
  fun_prop

@[fun_prop] theorem computableFactorial_19 : Computable factorialInProof_21 := by
  unfold factorialInProof_21
  fun_prop

@[fun_prop] theorem computableFactorial_23 : Computable BotLtDvdMulTheory.factorialInProof_4 := by
  unfold BotLtDvdMulTheory.factorialInProof_4
  fun_prop

@[fun_prop] theorem computableFactorial_16 : Computable factorialInProof_30 := by
  unfold factorialInProof_30
  fun_prop

@[fun_prop] theorem computableFactorial_6 : Computable factorialInProof_52 := by
  unfold factorialInProof_52
  fun_prop

@[fun_prop] theorem computableFactorial_22 : Computable factorialInProof_42 := by
  unfold factorialInProof_42
  fun_prop

@[fun_prop] theorem computableInProof_22 : Computable ackCondition_2 := by
  unfold ackCondition_2
  fun_prop

@[fun_prop] theorem computableInProof_24 : Computable ackCondition := by
  unfold ackCondition
  fun_prop

@[fun_prop] theorem computableFactorial_12 : Computable ackCondition_7 := by
  unfold ackCondition_7
  fun_prop

@[fun_prop] theorem computableFactorial_17 : Computable factorialInProof_33 := by
  unfold factorialInProof_33
  fun_prop

@[fun_prop] theorem computableFactorial_27 : Computable factorialInProof_38 := by
  unfold factorialInProof_38
  fun_prop

@[fun_prop] theorem computableSum_2 : Computable sumInProof_8 := by
  unfold sumInProof_8
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computableGt_103 : Computable fun a => towerConstFactorial_2 (b a) (S a) := by
  unfold towerConstFactorial_2
  fun_prop

@[fun_prop] theorem computableGt_75 : Computable fun a => denseInProof (b a) (S a) := by
  unfold denseInProof
  fun_prop

@[fun_prop] theorem computableGt_95 : Computable fun a => actionInProof_2 (b a) (S a) := by
  unfold actionInProof_2
  fun_prop

@[fun_prop] theorem computableGt_96 : Computable fun a => framesInProof (b a) (S a) := by
  unfold framesInProof
  fun_prop

@[fun_prop] theorem computableGtFactorial_7 :
    Computable fun a => factorialInProof_12 (b a) (S a) := by
  unfold factorialInProof_12 factorialInProof_43
  fun_prop

@[fun_prop] theorem computableGtFactorial_6 (hk : Computable k) :
    Computable fun a => factorialInProof_44 (b a) (S a) (k a) := by
  unfold factorialInProof_44 ackConditionFactorial
  fun_prop

@[fun_prop] theorem computableGtSum_6 (hk : Computable k) :
    Computable fun a => sumInProof_5 (b a) (S a) (k a) := by
  simp only [sumInProof_5, ← sumInProof_2.eq_1]
  fun_prop

@[fun_prop] theorem computableGtRangeFactorial (hk : Computable k) :
    Computable fun a => rangeFactorial_4 (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [rangeFactorial_4, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computableGt_21 : Computable fun a => towerConstFactorial (b a) (n a) (S a) := by
  simp only [towerConstFactorial]
  fun_prop

@[fun_prop] theorem computableGt_45 (hk : Computable k) :
    Computable fun a => framesInProof_2 (b a) (n a) (k a) (S a) := by
  unfold framesInProof_2
  fun_prop

@[fun_prop] theorem computableGt_113 (hk : Computable k) :
    Computable fun a => factorialTowerConst_2 (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + ackCondition B := by
    fun_prop
  have v : Computable fun x : ℕ × ℕ =>
    x.2 + 3 ^ (BotLtDvdMulTheory.towerConstImpl x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by
    fun_prop
  have w : Computable fun a => factorialInProof_44 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [factorialTowerConst_2] using u.comp (NatRecNatMulTheory.computableGt_6
    (NatRecNatMulTheory.computableGt_6 (v.comp (hn.pair d))
    (v.comp (hn.pair (computableFactorial_23.comp (NatRecNatMulTheory.computableGt_6 hb hk))))) w)

theorem computableGtFactorial_13 : Computable fun a => factorialInProof_59 (b a) (n a) (S a) := by
  unfold factorialInProof_59
  fun_prop

theorem computableGtFactorial_12 : Computable fun a => factorialInProof_22 (b a) (n a) (S a) := by
  have k := NatRecNatMulTheory.computableGtFactorial_2 (computableGtFactorial_7 hb hS)
  have l := computableGt_96 hb k
  have B := computableGt_113 hb hS hn l
  have D := NatRecNatMulTheory.computableGt_6 (NatRecNatMulTheory.computableGt_6
    (computableGt_45 hb B hn k)
    (NatRecNatMulTheory.computableGt_5 (NatRecNatMulTheory.computableGt_5 hn B)
      (NatRecNatMulTheory.computableGt_5 (.const 2) (NatRecNatMulTheory.computableGt_7 l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [factorialInProof_22] using
    NatRecNatMulTheory.computableGt_6 (u.comp (NatRecNatMulTheory.computableGt_7 (.const 3)
      (NatRecNatMulTheory.computableGt_5 D D))) (NatRecNatMulTheory.computableGt_6
      (NatRecNatMulTheory.computableGt_6 k D) D)

theorem computableGt_24 : Computable fun a => rangeFactorialFactorial (b a) (n a) (S a) := by
  unfold rangeFactorialFactorial
  fun_prop

end ExplicitAbelianVarieties.AckCondition

end
