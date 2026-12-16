import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem meanInProof_4 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hC : CardInjectiveSupportMonomialPrimes) (hA : NormValuationMeanVData)
    (ht : ElimInrCondition L t) : Nonempty (FieldPointAbsoluteValueStrictData L t) := by
  obtain ⟨_, π, hπ, -⟩ := (hA.mean L Ω t ht).maximalIdealEqLog GenElimCondition.numberFieldEqOne
  obtain ⟨P⟩ := (hC.ratFunc_8 L (GenElimCondition.numberFieldEqOne (L := L) (t := t)).1).nonempty
  exact ⟨(hπ P).choose⟩

theorem ptsLeEval {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hA : NormValuationMeanVData) (ht : ElimInrCondition L t)
    (T : Finset Ω) : ∃ θ : FieldPointAbsoluteValueStrictData L t → ℝ≥0, (∀ b, 1 ≤ θ b) ∧ SubmoduleColIdentityCondition (fun b => logLeNatAbs (θ b)) ∧ ∀ b, ∀ a ∈ T, b.1 a ≤ θ b := by
  have hM := hA.mean L Ω t ht
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => le_rfl, by simp only [valueEqZero_15]; exact oneNeZeroMap, by simp⟩
  | insert a T _ ih =>
    obtain ⟨θ, h1, h2, h3⟩ := ih
    by_cases ha : a = 0
    · exact ⟨θ, h1, h2, by simpa [ha] using h3⟩
    refine ⟨fun b => max (θ b) (b.1 a), fun b => le_max_of_le_left (h1 b), ?_, fun b c hc => ?_⟩
    · convert hM.map₂ min _ _ (by simp) h2 (hM.product a ha).1 using 2 with b
      have p1 : 0 < θ b := one_pos.trans_le (h1 b)
      have p2 : 0 < b.1 a := zero_lt_iff.mpr (by simpa using ha)
      beta_reduce
      rcases le_total (θ b) (b.1 a) with h | h
      · rw [max_eq_right h, min_eq_right (negLeNegIffLogLeLogLe p1 h)]
      · rw [max_eq_left h, min_eq_left (negLeNegIffLogLeLogLe p2 h)]
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact le_max_right _ _
      · exact le_max_of_le_left (h3 b c hc)

theorem closedWittVector : BaseSubringCondition_2 := by
  intro ⟨hC, hA⟩ interInProof_2 hVolumeBound ihInProof_3 germInProof_18 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S₀ S a Z hW hCutEqMin
  have := hx.closed
  have hD := germInProof_18 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨hS, hmul, -⟩ := ihInProof_3 Ω F
  obtain ⟨n0, n1, hspImpl, hpos, hw⟩ := hW
  obtain ⟨hMap_304, u1, -, wittVector, -⟩ := hVolumeBound Ω F (natDegreeBound Ω S₀) Z
  have u4 := wittVector (by rw [hCutEqMin.card hC]; exact hw)
  have hex : ∀ P : Z, ∃ c : F → Ω, hMap_304 (∑ s ∈ S₀, c s • s) = Pi.single P 1 := fun P => by
    obtain ⟨e, he, h⟩ : Pi.single P 1 ∈ (pImpl Ω (natDegreeBound Ω S₀)).map hMap_304 := by rw [u4]; trivial
    rw [← hspImpl] at he
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp he
    exact ⟨c, h⟩
  choose c hc using hex
  obtain ⟨θ, t1, t2, t3Impl⟩ := ptsLeEval hA ht (Finset.univ.biUnion fun P : Z => S₀.image (c P))
  refine ⟨-(Z.card * eNNRealLeBall fun b => logLeNatAbs (θ b)), fun R N N' nR hP s1 s2 ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e1 := (hL.add _ _ _ hP.1 (submoduleInProof_139 n1) s1).1
  have e2 := (hL.add _ _ _ (submoduleInProof_139 n0) (submoduleInProof_139 nR) s2).1
  rw [(hL.cl S n1).1] at e1
  rw [(hL.cl S₀ n0).1, (hL.cl R nR).1] at e2
  have hSubmoduleIdentity_98 := (hP.1.add (submoduleInProof_139 n1)).congr s1
  have hP' : ElimInrCondition_2 L t y B N' := ⟨hSubmoduleIdentity_98, hP.2.trans (by
    rw [hL.deg _ hSubmoduleIdentity_98, hL.deg _ hP.1, e1, EqnLocallyOpensToBaseData.mLeAdd]; exact_mod_cast by omega)⟩
  have := hC.ratFunc_5 Ω F (E N)
  have toFunFinsupp : U = pImpl Ω (E N) :=
    Submodule.eq_of_le_of_finrank_eq ((hD _ hP).2 ν U hI).1 (by exact_mod_cast hr.trans (hD _ hP).1.symm)
  have hUBound := ((hD _ hP').2 ν' U' hI').1
  obtain ⟨ev, w1Impl, w2Impl, -, -⟩ := hVolumeBound Ω F (E N') Z
  have matrixInProof_54 : ∀ P : Z, CardNatAbsCondition (l (isAlgClosedIsLocalRing K R) P) := fun P => hL.size _ (submoduleInProof_139 nR) P
  have key : ∀ (b : FieldPointAbsoluteValueStrictData L t) (z : Z → Ω), ∃ φ ∈ U', ev φ = z ∧ ν' b φ ≤ θ b * wittVector_3 (fun P : Z => l (isAlgClosedIsLocalRing K R) P) b z := by
    intro b z
    have hr : ∀ P : Z, ∃ r ∈ R, b.1 (P.1.val (r * P.1.aevalIff_4 ^ natDegreeBound Ω R P)) = l (isAlgClosedIsLocalRing K R) P b := fun P => by
      obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset R) ⟨⟨_, nR.choose_spec.1⟩, Finset.mem_univ _⟩
        fun i => b.1 (P.1.val (i / P.1.aevalIff_4 ^ low (fun s : R => (s : F)) P.1))
      exact ⟨r, r.2, by rw [(hL.cl R nR).2, detLog, h, ((hS R nR).2.2 P).1, zpow_neg, div_eq_mul_inv]⟩
    choose r r1 r2 using hr
    have addBound : ∀ P : Z, P.1.val (r P * P.1.aevalIff_4 ^ natDegreeBound Ω R P) ≠ 0 := fun P h => by
      have := (matrixInProof_54 P).aIdentity b
      rw [← r2, h, map_zero] at this
      exact lt_irrefl _ this
    have weierstrassPIdentity := hI'.1.1 b
    have m : ∀ P : Z, (∑ s ∈ S₀, c P s • s) * r P ∈ U' ∧ ν' b ((∑ s ∈ S₀, c P s • s) * r P) ≤ θ b := fun P => by
      have q : ∀ s ∈ S₀, c P s • s * r P ∈ U' ∧ ν' b (c P s • s * r P) ≤ θ b := fun s hs => by
        obtain ⟨q1Impl, q2Impl⟩ := hH _ (Finset.mem_coe.mpr (Finset.mul_mem_mul hs (r1 P)))
        rw [smul_mul_assoc, symEq weierstrassPIdentity _ q1Impl]
        exact ⟨U'.smul_mem _ q1Impl, (mul_le_of_le_one_right' (q2Impl b)).trans (t3Impl b _ (Finset.mem_biUnion.mpr
          ⟨P, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩))⟩
      rw [Finset.sum_mul]
      exact ⟨sum_mem fun s hs => (q s hs).1, sumLeR weierstrassPIdentity _ q⟩
    refine ⟨∑ P : Z, (z P / P.1.val (r P * P.1.aevalIff_4 ^ natDegreeBound Ω R P)) • ((∑ s ∈ S₀, c P s • s) * r P),
      sum_mem fun P _ => U'.smul_mem _ (m P).1, ?_, sumLeR weierstrassPIdentity _ fun P _ => ⟨U'.smul_mem _ (m P).1, ?_⟩⟩
    · ext Q
      have q : ∀ P : Z, ev ((∑ s ∈ S₀, c P s • s) * r P) Q =
          (Pi.single P 1 : Z → Ω) Q * Q.1.val (r P * Q.1.aevalIff_4 ^ natDegreeBound Ω R Q) := fun P => by
        have m0 : ∑ s ∈ S₀, c P s • s ∈ pImpl Ω (natDegreeBound Ω S₀) := sum_mem fun s hs => Submodule.smul_mem _ _ ((hS S₀ n0).1 s hs)
        rw [w1Impl _ (hUBound (m P).1), e2, aevalIffIdentity_11 hC m0 ((hS R nR).1 _ (r1 P)), ← u1 _ m0, hc]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single Q]
      · rw [map_smul, Pi.smul_apply, q, Pi.single_eq_same, one_mul, smul_eq_mul, div_mul_cancel₀ _ (addBound Q)]
      · intro P _ h
        rw [map_smul, Pi.smul_apply, q, Pi.single_eq_of_ne' h, zero_mul, smul_zero]
      · simp
    · rw [symEq weierstrassPIdentity _ (m P).1, map_div₀, r2, mul_comm]
      exact mul_le_mul' (m P).2 (Finset.le_sup (f := fun P : Z => b.1 (z P) / l (isAlgClosedIsLocalRing K R) P b) (Finset.mem_univ P))
  obtain ⟨b₀⟩ := meanInProof_4 hC hA ht
  have gEqInl : U'.map ev = ⊤ := eq_top_iff.mpr fun z _ => let ⟨φ, h, e, _⟩ := key b₀ z; ⟨φ, h, e⟩
  have algebraMapIdentity_6 : pImpl Ω (E N') ⊓ LinearMap.ker ev = U.map (LinearMap.mulLeft Ω a) := by
    have : E N' - ∑ P ∈ Z, Finsupp.single P 1 = E N - evalLePow Ω a := by rw [e1, ← hCutEqMin.2.2]; abel
    rw [w2Impl, this, toFunFinsupp]
    ext φ
    refine ⟨fun h => ⟨a⁻¹ * φ, (hmul a _ hCutEqMin.1 _).mp ?_, mul_inv_cancel_left₀ hCutEqMin.1 φ⟩, ?_⟩
    · rwa [mul_inv_cancel_left₀ hCutEqMin.1]
    · rintro ⟨ψ, h, rfl⟩
      exact (hmul a _ hCutEqMin.1 _).mpr h
  have hInrIdentity_18 : U' = pImpl Ω (E N') := le_antisymm hUBound fun ψ hψ => by
    obtain ⟨φ, h, e, -⟩ := key b₀ (ev ψ)
    have : ψ - φ ∈ pImpl Ω (E N') ⊓ LinearMap.ker ev := ⟨sub_mem hψ (hUBound h), by simp [e]⟩
    rw [algebraMapIdentity_6] at this
    obtain ⟨χ, h1, h2⟩ := this
    have := add_mem (hm χ h1).1 h
    rwa [show a * χ = ψ - φ from h2, sub_add_cancel] at this
  refine ⟨by rw [hInrIdentity_18]; exact (hD _ hP').1, ?_⟩
  rw [← hInrIdentity_18] at algebraMapIdentity_6
  obtain ⟨q1Impl, q2Impl⟩ := (hA.degree L Ω t ht F (Z → Ω) F).parEqShift ν' ev U' hI'.1
  obtain ⟨g1, g2⟩ := interInProof_2 L Ω t ht Z _ matrixInProof_54
  rw [gEqInl] at q1Impl q2Impl
  have k1Impl := (hA.degree L Ω t ht (Z → Ω) (Z → Ω) F).map_le _ (fun b => adjoinRootMaximalIdeal (ν' b) ev U') LinearMap.id ⊤ θ g1
    (by rw [Submodule.map_id]; exact q1Impl) (fun b => one_pos.trans_le (t1 b)) t2 fun b z _ => by
      obtain ⟨φ, h, rfl, e⟩ := key b z
      exact (valuationBound_37 ev h).trans e
  rw [LinearMap.ker_id, inf_bot_eq, submoduleEqZero_2 hA ht, Submodule.map_id, q2Impl, g2, algebraMapIdentity_6, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.sum_coe_sort Z fun P => eNNRealLeBall fun b => logLeNatAbs (l (isAlgClosedIsLocalRing K R) P b)] at k1Impl
  have k2Impl := submoduleEqBotIffLe hA ht (ν' := ν') (LinearMap.mulLeft Ω a) hI.1 (degreeInProof hA ht hI'.1 (algebraMapIdentity_6 ▸ inf_le_left))
    (fun b v hvImpl => (hm v hvImpl).2 b) fun v _ h => (mul_eq_zero.mp h).resolve_left hCutEqMin.1
  linarith

end Arithmetic.Parshin.LatticeChernInequality
