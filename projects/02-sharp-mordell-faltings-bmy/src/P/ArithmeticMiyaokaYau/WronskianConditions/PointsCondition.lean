import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem pointsCondition : PointsCondition_2 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have sp := (T.loc.split L Ω F t₀ hB X b S M hM β).2
  obtain ⟨-, -, -, j2Impl, hValuationSubringGtPowerSeries, -⟩ := hI L Ω F t₀ hB X b S M hM β
  have := hB.char
  have := IrreducibleSubmoduleCondition.charZeroInProof (k := Ω) (F := F)
  have b2Impl : b.1 2⁻¹ = 1 := by simpa [map_ofNat] using b.algebraMapEqOne (inv_ne_zero (two_ne_zero' L))
  obtain ⟨c, c0, c1, c2⟩ := (hM.par β).2.2 hn
  have c3Impl := congrArg (M.v (S.topInProof β).1) c2
  rw [map_mul, (co _).2.2.1, mul_one, hM.ext] at c3Impl
  obtain ⟨ξ, rfl⟩ := hB.sIdentity_4 c two_pos
  have hOneIdentity_16 : ξ ≠ 0 := fun h => c0 (by simp [h])
  have hAlgebraMapEqIsLocalization : b.1 ξ < 1 := by
    rw [map_pow] at c1
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (by rwa [one_pow])
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have y1Impl : M.par (S.topInProof β) ∈ M.ring hC β := by
    have := (hM.par (S.topInProof β)).1
    rwa [M.topIdentity_4] at this
  have pt : ∀ ζ, ζ ^ 2 = ξ ^ 2 → b.1 ζ = b.1 ξ → ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.ring hC β,
      b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ ∀ a' ∈ M.ring hC β,
        l (M.par β * a + M.par (S.topInProof β) * a') = ζ * l (a + a') := fun ζ z1Impl z2Impl => by
    obtain ⟨p, ⟨p1, p2⟩, -⟩ := (co β).2.1 ζ ⟨z2Impl ▸ hAlgebraMapEqIsLocalization, fun _ => by
      rw [c3Impl, z2Impl, map_pow, sq]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hOneIdentity_16)) hAlgebraMapEqIsLocalization⟩
    let U : Submodule Ω F := ⟨⟨⟨{a | p.oneLeFinrank 0 a}, hC.addValuationWithTop Ω F p 0 _ _⟩, .inl rfl⟩, fun e a h => by
      simpa [Algebra.smul_def] using p.algebraMapInProof_3 hC.unfoldVAdd (p.algebraMapInProof_4 hC.ratFunc e) h⟩
    have va := fun {a a'} => p.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (a := a) (b := a')
    have zModMatrix := fun {a a'} => p.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (a := a) (b := a')
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := U)
      ⟨⟨fun a => p.val a.1, fun a a' => va a.2 a'.2⟩, fun e a => p.algebraMapIdentity_12 hC e a.2⟩
    have l1 : ∀ a ∈ M.ring hC β, l a = p.val a := fun a h => LinearMap.congr_fun hl ⟨a, h.1 p p1⟩
    have p3Impl : p.val (M.par (S.topInProof β)) = ζ := mul_left_cancel₀ (show ζ ≠ 0 from fun h => c0 (by simp [← z1Impl, h])) <| by
      rw [← sq, z1Impl, ← p2, ← zModMatrix (x1.1 p p1) (y1Impl.1 p p1), c2, p.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
    refine ⟨l, (l1 1 (one_mem _)).trans (p.valuationEqOne hC), fun a h => ⟨l1 a h ▸ (hm.value β a h).2 p p1, fun a' h' => ?_⟩⟩
    rw [map_add, map_add, l1 _ (mul_mem x1 h), l1 _ (mul_mem y1Impl h'), zModMatrix (x1.1 p p1) (h.1 p p1),
      zModMatrix (y1Impl.1 p p1) (h'.1 p p1), p2, p3Impl, l1 a h, l1 a' h', mul_add]
  obtain ⟨l, l1, l2Impl⟩ := pt ξ rfl rfl
  obtain ⟨m, m1, prodEqMul⟩ := pt (-ξ) (neg_sq ξ) (b.1.map_neg ξ)
  have le : ∀ l : F →ₗ[Ω] Ω, ∀ a, b.1 (l a - algebraMap L Ω (M.ev β a)) < 1 → b.1 (l a) ≤ 1 := fun l a h => by
    simpa using b.1.map_add_le h.le (b.algebraMapLeOne_2 (M.ev β a))
  have differentiableOnGtEval : ∀ a ∈ M.ring hC β, b.1 (l a - m a) ≤ b.1 ξ := fun a h => by
    obtain ⟨e, -, u, hu, v, hvImpl, rfl⟩ := sp a h
    have k := (M.ring hC β).add_mem hu hvImpl
    have : l (algebraMap Ω F e + M.par β * u + M.par (S.topInProof β) * v) -
        m (algebraMap Ω F e + M.par β * u + M.par (S.topInProof β) * v) = ξ * (l (u + v) + m (u + v)) := by
      rw [add_assoc, l.map_add, m.map_add, (l2Impl u hu).2 v hvImpl, (prodEqMul u hu).2 v hvImpl, Algebra.algebraMap_eq_smul_one,
        map_smul, map_smul, l1, m1]
      ring
    rw [this, map_mul]
    exact mul_le_of_le_one_right' (b.1.map_add_le (le l _ (l2Impl _ k).1) (le m _ (prodEqMul _ k).1))
  have smImpl : ∀ a, ParTopCondition M β a → b.1 (((2⁻¹ : Ω) • (l + m)) a) ≤ b.1 (ξ ^ 2) := by
    rintro _ ⟨u, hu, v, hvImpl, rfl⟩
    rw [LinearMap.smul_apply, LinearMap.add_apply, (l2Impl u hu).2 v hvImpl, (prodEqMul u hu).2 v hvImpl, smul_eq_mul, map_mul, b2Impl,
      one_mul, neg_mul, ← sub_eq_add_neg, ← mul_sub, sq, map_mul, map_mul]
    exact mul_le_mul_right (differentiableOnGtEval _ ((M.ring hC β).add_mem hu hvImpl)) _
  have oneMemPow : ((2⁻¹ : Ω) • (l + m)) 1 = 1 := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, l1, m1, smul_eq_mul]
    norm_num
  refine ⟨(2⁻¹ : Ω) • (l + m), oneMemPow, fun a h => ⟨?_, c3Impl ▸ ⟨smImpl a, fun h' => ?_⟩⟩⟩
  · have : ((2⁻¹ : Ω) • (l + m)) a - algebraMap L Ω (M.ev β a) =
        2⁻¹ * (l a - algebraMap L Ω (M.ev β a) + (m a - algebraMap L Ω (M.ev β a))) := by
      rw [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
      ring
    rw [this, map_mul, b2Impl, one_mul]
    exact b.1.map_add_lt (l2Impl a h).1 (prodEqMul a h).1
  · obtain ⟨e, -, u, hu, v, hvImpl, rfl⟩ := sp a h
    have k := b.1.map_sub_le h' (smImpl _ ⟨u, hu, v, hvImpl, rfl⟩)
    rw [← map_sub, add_assoc, add_sub_cancel_right, Algebra.algebraMap_eq_smul_one, map_smul, oneMemPow, smul_eq_mul,
      mul_one] at k
    refine ⟨u + M.par (S.topInProof β) * algebraMap Ω F (e / ξ ^ 2), (M.ring hC β).add_mem hu (mul_mem y1Impl
      (M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β (by rw [map_div₀]; exact div_le_one_of_le₀ k zero_le))), v, hvImpl, ?_⟩
    rw [mul_add, ← mul_assoc, c2, ← map_mul, mul_div_cancel₀ _ c0]
    ring

end Arithmetic.Parshin.Loc
